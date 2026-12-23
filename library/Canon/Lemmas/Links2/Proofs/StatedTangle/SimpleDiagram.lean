/-
Official tangles over simple diagrams as framed curves.
-/
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.EdgeOrder
import Canon.Lemmas.Links2.Proofs.StatedTangle.BoundaryArc
import Canon.Lemmas.Links2.Proofs.StatedTangle.ClassEquiv
import Canon.Lemmas.Links2.Proofs.StatedTangle.VerticalArc
import Canon.Lemmas.Manifold.LocalCohomology.BoundaryPullback
import Canon.Lemmas.Skein.MullerBasisProof.Smoothing.Vertical
import Canon.Lemmas.Skein.MullerBasisProof.Straighten.Transverse
import Canon.Lemmas.Skein.Wall.CutFamily
import Canon.Lemmas.Surface.NormalCurve.SubCurve

/-!
# Tangles over simple diagrams

Officially a tangle over a simple diagram consists of bands that project to disjoint simple curves
without trivial components and meet every vertical line in an interval.  The projection may touch
the boundary of the surface at its end points.  In the proofs a tangle over a simple diagram
consists of framed curves with the vertical framing, which cross the boundary and project to
disjoint simple curves without trivial components.  Every official tangle of this kind is
represented by one of the proofs.

## Main results

* `Published2.Links.StatedTangle.exists_represents_of_isSimpleDiagram`: the framed curves of an
  official tangle over a simple diagram; their arcs are homotopic with fixed ends to the arcs of the
  diagram.
* `Published2.Links.StatedTangle.not_isTrivialArc_of_homotopicRelEnds`: arcs that are not trivial
  officially are not trivial in the sense of the proofs.
-/

open Set Function Canon.Skein Skein Skein.MarkedBridge Skein.KRel Skein.MullerSmoothing
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F}

/-- A chart at the boundary sends vectors across the boundary to vectors across the boundary. -/
theorem mfderiv_apply_zero_ne_zero {ψ : EuclideanHalfSpace 2 → F} (hψ : IsOrientedHalfDisc o ψ)
    {x : EuclideanHalfSpace 2} (hx : x.1 0 = 0) {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 ≠ 0) :
    (show EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x v) 0 ≠ 0 := by
  intro h0
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x
  have hinj : Injective D := (Surface.AnnulusExtension.bijective_mfderiv_of_preserves hψ.2.1 x).1
  set w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hw0 : w 0 = 0 := by simp [w]
  have hw : D w 0 = 0 := Manifold.LocalCohomology.mfderiv_apply_zero_of_eventually_boundary
    (hψ.1.mdifferentiableAt (by simp)) ((Manifold.mem_boundary_euclideanHalfSpace_iff x).2 hx)
    (.of_forall fun y hy => (hψ.2.2.2 y).2 ((Manifold.mem_boundary_euclideanHalfSpace_iff y).1 hy))
    hw0
  have hw1 : D w 1 ≠ 0 := fun h1 => by
    have : D w = D 0 := by
      rw [map_zero]
      ext i
      fin_cases i <;> assumption
    simpa [w] using congrArg (· 1) (hinj this)
  have e : D v = D ((D v 1 / D w 1) • w) := by
    rw [map_smul]
    ext i
    fin_cases i <;> simp [hw, hw1]
    exact h0
  exact hv (by simpa [hw0] using congrArg (· 0) (hinj e))

/-- At a transverse end the velocity of an arc goes across the boundary. -/
theorem mfderivWithin_apply_zero_ne_zero {m : ℕ} {γ : Fin m → ℝ → F} {k : Fin m} {b : Bool}
    (h : MullerSmoothing.IsTransverseEnd o γ (k, b))
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ k) (Icc 0 1) (endTime b)) :
    (show EuclideanSpace ℝ (Fin 2) from
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ k) (Icc 0 1) (endTime b) (1 : ℝ)) 0 ≠ 0 := by
  obtain ⟨ψ, w₀, X, Y, hψ, hw₀, hX, hY, hX0, hX', hwin₀⟩ := h
  set w := min w₀ 1
  have hw : 0 < w := lt_min hw₀ one_pos
  have hwin : ∀ τ ∈ Icc (0 : ℝ) w, 0 ≤ X τ ∧ γ k (fromEnd b τ) = ψ (halfPlanePt (X τ) (Y τ)) :=
    fun τ hτ => hwin₀ τ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) w := ⟨le_rfl, hw.le⟩
  have hb : fromEnd b 0 = endTime b := by cases b <;> simp [endTime]
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc 0 w) 0 :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc hw 0 h0)
  obtain ⟨s, -, hder⟩ := exists_hasDerivAt_fromEnd b
  have hφ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fromEnd b) (Icc 0 w) 0
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) s) :=
    (hder 0).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  have hmaps : Icc (0 : ℝ) w ⊆ fromEnd b ⁻¹' Icc (0 : ℝ) 1 := fun x hx =>
    fromEnd_mem_Icc b ⟨hx.1, hx.2.trans (min_le_right _ _)⟩
  rw [← hb] at hγ ⊢
  have hcomp := HasMFDerivWithinAt.comp 0 hγ.hasMFDerivWithinAt hφ hmaps
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasFDerivWithinAt f
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f 0)) (Icc 0 w) 0 := fun hf =>
    (hf.differentiable (by simp) 0).hasDerivAt.hasFDerivAt.hasFDerivWithinAt
  have hG := (hψ.1.mdifferentiableAt (by simp)
    (x := HalfPlaneBand.pt (X 0) (Y 0))).hasMFDerivAt.comp_hasMFDerivWithinAt 0
      (HalfPlaneBand.hasMFDerivWithinAt_pt h0 (hd hX) (hd hY) fun x hx => (hwin x hx).1)
  have heq : ∀ x ∈ Icc (0 : ℝ) w,
      (γ k ∘ fromEnd b) x = (ψ ∘ fun x => HalfPlaneBand.pt (X x) (Y x)) x := fun x hx => by
    show γ k (fromEnd b x) = _
    rw [(hwin x hx).2, halfPlanePt_eq_pt]
    rfl
  have e1 := DFunLike.congr_fun
    (hu.eq hcomp (hG.congr_of_eventuallyEq (Filter.mem_inf_of_right heq) (heq 0 h0))) (1 : ℝ)
  set D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ k) (Icc 0 1) (fromEnd b 0)
  set v : EuclideanSpace ℝ (Fin 2) := HalfPlaneBand.planeMap
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv X 0))
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv Y 0)) (1 : ℝ) with hv
  have hx0 : (HalfPlaneBand.pt (X 0) (Y 0)).1 0 = 0 := by
    rw [HalfPlaneBand.pt_val_zero, hX0, max_self]
  have hv0 : v 0 ≠ 0 := by
    rw [hv, HalfPlaneBand.planeMap_apply_zero]
    simpa using hX'
  have e2 : D s = (show EuclideanSpace ℝ (Fin 2) from
      mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ (HalfPlaneBand.pt (X 0) (Y 0)) v) := by
    have h1 : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) s) 1 = s := by simp
    rw [← h1]
    exact e1
  have e3 : D s = s • D 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  intro h
  refine mfderiv_apply_zero_ne_zero hψ hx0 hv0 ?_
  rw [← e2, e3]
  show s * (D 1) 0 = 0
  rw [show (D 1) 0 = 0 from h, mul_zero]


section VerticalBand

variable {γ : ℝ → F} {η : ℝ → ℝ} {ρ : ℝ}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The vertical band over a smooth arc is smooth. -/
theorem contMDiffOn_verticalArc (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1))
    (hη : ContDiffOn ℝ ∞ η (Icc 0 1)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (verticalBand γ η ρ) (Icc 0 1 ×ˢ univ) :=
  contMDiffOn_curve_height (D := Icc 0 1) (ζ := fun p => η p.1 + ρ * p.2) (fun _ hp => hp.1) hγ
    ((hη.comp contDiff_fst.contDiffOn fun _ hp => hp.1).add
      (contDiff_const.mul contDiff_snd).contDiffOn)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity across the vertical band over an arc. -/
theorem bandAcross_verticalArc (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1))
    (hη : ContDiffOn ℝ ∞ η (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    bandAcross (verticalBand γ η ρ) (t, 0) = (0, ρ) := by
  rw [bandAcross_of_vertical (contMDiffOn_verticalArc hγ hη) ht fun _ => rfl]
  ext <;> simp [verticalBand]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity along the vertical band over an arc lies over the velocity of the arc. -/
theorem bandVel_verticalArc (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1))
    (hη : ContDiffOn ℝ ∞ η (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (bandVel (verticalBand γ η ρ) (t, 0)).1 =
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) t (1 : ℝ) := by
  have hs := contMDiffOn_verticalArc (ρ := ρ) hγ hη
  rw [← arcVelocity_core (hs.mono (prod_mono_right (subset_univ _))) ht]
  have hd : ContDiff ℝ ∞ fun u : ℝ => (u, (0 : ℝ)) := by fun_prop
  exact arcVelocity_fst ht ((hs.comp hd.contMDiff.contMDiffOn
    fun u (hu : u ∈ Icc (0 : ℝ) 1) => ⟨hu, mem_univ _⟩).mdifferentiableOn (by simp) t ht)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity across the vertical band over a closed curve. -/
theorem loopAcross_verticalLoop {c : ℝ → F} {ζ : ℝ → ℝ} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c)
    (hζ : ContDiff ℝ ∞ ζ) (t : ℝ) : loopAcross (verticalBand c ζ ρ) (t, 0) = (0, ρ) := by
  refine (DFunLike.congr_fun (mfderiv_verticalBand ρ (hc.mdifferentiable (by simp) t)
    (hζ.differentiable (by simp) t)) ((0 : ℝ), (1 : ℝ))).trans ?_
  refine Prod.ext (map_zero (mfderiv 𝓘(ℝ) (𝓡∂ 2) c t)) ?_
  show deriv _ t * 0 + ρ * 1 = ρ
  ring

end VerticalBand


omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A component of a simple diagram that misses the boundary bounds no disc. -/
theorem not_boundsDisk_component [T2Space F] {D : Set F} (hD : IsSimpleDiagram (𝓡∂ 2) D) {x : F}
    (hx : x ∈ D) (hb : Disjoint (connectedComponentIn D x) ((𝓡∂ 2).boundary F)) :
    ¬ Surface.BoundsDisk (connectedComponentIn D x) := by
  obtain ⟨n, m, C, A, hC, hA, hCd, hAd, hCA, hU, -⟩ := hD.1
  let piece : Fin n ⊕ Fin m → Set F := Sum.elim C fun j => range (A j)
  have hpU : ⋃ k, piece k = D := by
    rw [hU, iUnion_sum]
    rfl
  have hcl : ∀ k, IsClosed (piece k) := by
    rintro (j | j)
    · obtain ⟨g, hg, hgr⟩ := (hC j).1
      rw [show piece (Sum.inl j) = range g from hgr.symm]
      exact (isCompact_range hg.continuous).isClosed
    · exact (isCompact_range (hA j).1.continuous).isClosed
  have hdis : Pairwise (onFun Disjoint piece) := by
    rintro (j | j) (j' | j') hjj
    exacts [hCd fun e' => hjj (congrArg Sum.inl e'), hCA j j', (hCA j' j).symm,
      hAd fun e' => hjj (congrArg Sum.inr e')]
  have hconn : ∀ k, IsPreconnected (piece k) := by
    rintro (j | j)
    · obtain ⟨g, hg, hgr⟩ := (hC j).1
      rw [show piece (Sum.inl j) = range g from hgr.symm]
      exact (isConnected_range hg.continuous).isPreconnected
    · exact (isConnected_range (hA j).1.continuous).isPreconnected
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hpU.ge hx)
  have heq : connectedComponentIn D x = piece k := by
    rw [← hpU]
    exact connectedComponentIn_iUnion_eq_of_isPreconnected hcl hdis hconn hk
  rcases k with j | j
  · rw [heq]
    exact (hC j).2.1
  · exact absurd (((hA j).2 0).2 (Or.inl rfl))
      (disjoint_left.1 hb (heq.ge (mem_range_self (0 : unitInterval))))

/-- **Tangles over simple diagrams.**  An official stated tangle over a simple diagram which meets
every vertical line in an interval is represented by framed curves with the vertical framing and
without double points.  None of the closed curves bounds a disc, every arc is homotopic with fixed
ends to an arc of the diagram, which is one of its components, and the ends lie over the ends of the
official tangle with the same states.  The heights are changed by the function `sigmoid`. -/
theorem exists_represents_of_isSimpleDiagram [T2Space F] (o : Canon.ManifoldOrientation (𝓡∂ 2) F)
    {T : StatedSurfaceTangle (𝓡∂ 2) F} (hD : IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.1.1))
    (hf : ∀ z : F, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected) :
    ∃ α : Canon.Skein.StatedTangle F, Represents α T ∧ α.IsEmbeddedDiagram ∧
      (∀ i, ¬ α.toTangle.IsTrivialLoop i) ∧
      (∀ i, ∃ γ : ℝ → F, IsSimpleArc γ ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          connectedComponentIn (Prod.fst '' T.1.1) (γ t) = γ '' Icc 0 1) ∧
        HomotopicRelEnds γ fun t => (α.arc i t).proj.1) ∧
      ∀ q : α.End, ∃ p ∈ T.1.2 (α.state q), (α.endPoint q).proj = squashMap p := by
  obtain ⟨n, m, c, γ₀, ζ, η, ρ, σ, h, hρ, hc, hsm, hd, hbd, hinj, hne, hζ, hη, hU, hmk, hsub⟩ :=
    exists_vertical_of_ordConnected T hD hf
  have hcl (i : Fin n) : IsClosed (range (c i)) := hc.isClosed_range i
  have hγ : IsArcFamily (𝓡∂ 2) (⋃ i, range (c i)) γ₀ := ⟨hsm, hd, hbd, hinj, fun k x hx hm => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
    exact hne k i t x hx ht.symm⟩
  obtain ⟨γ, h', hγ', htr, hends, hhom, hq⟩ := hγ.exists_mk_eq_transverse
    (o := Manifold.Orientation.ofOther o) (fun p hp => by
      obtain ⟨ψ, hψ, h0, -⟩ := exists_isPositiveHalfPlaneChart (o := o) hp Filter.univ_mem
      exact ⟨ψ, Export.isOrientedHalfDisc_of_isPositiveHalfPlaneChart hψ, by
        rw [← h0]
        exact congrArg ψ (Subtype.ext (by
          ext k; fin_cases k <;> simp [halfPlanePoint, halfPlanePt]))⟩)
    (isClosed_iUnion_of_finite hcl) (by
      rintro _ ⟨i, s, t, -, rfl⟩
      exact mem_iUnion.2 ⟨i, mem_range_self s⟩) hρ hη h
  -- the components of the diagram
  let piece : Fin n ⊕ Fin m → Set F := Sum.elim (fun i => range (c i)) fun k => γ₀ k '' Icc 0 1
  have hpU : ⋃ k, piece k = Prod.fst '' T.1.1 := by
    rw [← hU, iUnion_sum]
    rfl
  have hcomp : ∀ k, ∀ x ∈ piece k, connectedComponentIn (Prod.fst '' T.1.1) x = piece k := by
    intro k x hx
    rw [← hpU]
    refine connectedComponentIn_iUnion_eq_of_isPreconnected ?_ ?_ ?_ hx
    · rintro (i | k)
      exacts [hcl i, (isCompact_Icc.image_of_continuousOn (hsm k).continuousOn).isClosed]
    · rintro (i | k) (i' | k') hkk <;> refine disjoint_left.2 ?_
      · rintro _ ⟨x, rfl⟩ ⟨x', hx'⟩
        exact hkk (congrArg Sum.inl (hc.eq_imp i i' x x' hx'.symm).1)
      · rintro _ ⟨x, rfl⟩ ⟨x', hx', e'⟩
        exact hne k' i x x' hx' e'
      · rintro _ ⟨x, hx, rfl⟩ ⟨x', hx'⟩
        exact hne k i' x' x hx hx'.symm
      · rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e'⟩
        exact hkk (congrArg Sum.inr (hinj k k' x hx x' hx' e'.symm).1)
    · rintro (i | k)
      exacts [(isConnected_range (hc.contMDiff i).continuous).isPreconnected,
        isPreconnected_Icc.image _ (hsm k).continuousOn]
  -- the framed middle curves
  set b : Fin n → ℝ × ℝ → F × ℝ := fun i => verticalBand (c i) (ζ i) ρ with hb
  set a : Fin m → ℝ × ℝ → F × ℝ := fun k => verticalBand (γ k) (η k) ρ with ha
  have hent : EntersAcross (clampArc a) := fun k e => by
    rw [bandVel, mfderivWithin_clampArc]
    have hm := endTime_mem_Icc e
    refine (bandVel_verticalArc (ρ := ρ) (hγ'.contMDiffOn k) (hη k) hm ▸ ?_)
    exact mfderivWithin_apply_zero_ne_zero (htr (k, e))
      ((hγ'.contMDiffOn k).mdifferentiableOn (by simp) _ hm)
  have ht : IsTallTangle (fun i => loopCurve (b i)) fun j => arcCurve (a j) := by
    have := isTallTangle_core h'.isTangleGerm_clampArc hent
    rwa [show (fun j => arcCurve (clampArc a j)) = fun j => arcCurve (a j) from
      funext fun j => funext fun t => arcCurve_clampArc a j t] at this
  refine ⟨lower ht σ, (represents_core h' ht σ (StatedTangle.ofParam_val h' σ)).of_isotopic
    (.refl _) (KRel.isotopicB_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact (hmk.trans (hq σ)).symm)),
    ⟨fun i t => ?_, fun k t ht => ?_, fun i j s t e => ?_, fun i k s t ht e => ?_,
      fun k k' s hs t ht e => ?_⟩, fun i hi => ?_, fun k => ?_, ?_⟩
  · exact ⟨_, mul_pos (squashSpeed_pos (b i (t, 0)).2) hρ, congrArg
      (fun v : Vec3 => ((v.1, squashSpeed (b i (t, 0)).2 * v.2) : Vec3))
        (loopAcross_verticalLoop (hc.contMDiff i) (hζ i).1 t)⟩
  · exact ⟨_, mul_pos (squashSpeed_pos (a k (t, 0)).2) hρ, congrArg
      (fun v : Vec3 => ((v.1, squashSpeed (a k (t, 0)).2 * v.2) : Vec3))
        (bandAcross_verticalArc (hγ'.contMDiffOn k) (hη k) ht)⟩
  · exact hc.eq_imp i j s t e
  · exact hγ'.notMem k t ht (mem_iUnion.2 ⟨i, s, e⟩)
  · exact hγ'.eq_imp k k' s hs t ht e
  · have e : connectedComponentIn (Prod.fst '' T.1.1) (c i 0) = range (c i) :=
      hcomp (.inl i) _ (mem_range_self 0)
    have hx : c i 0 ∈ Prod.fst '' T.1.1 := hpU.le (mem_iUnion.2 ⟨.inl i, mem_range_self 0⟩)
    have hdis : Disjoint (range (c i)) ((𝓡∂ 2).boundary F) := disjoint_left.2 (by
      rintro _ ⟨t, rfl⟩
      exact ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left (hc.isInteriorPoint i t))
    exact not_boundsDisk_component hD hx (e ▸ hdis) (e ▸ hi)
  · exact ⟨γ₀ k, ⟨(hsm k).continuousOn, fun x hx x' hx' e => (hinj k k x hx x' hx' e).2, hbd k⟩,
      fun t ht => hcomp (.inr k) _ (mem_image_of_mem _ ht), hhom k⟩
  · rintro ⟨k, e⟩
    refine ⟨a k (endTime e, 0), hsub _ ⟨k, 0, by norm_num, ?_⟩, rfl⟩
    cases e
    · exact Or.inl ⟨rfl, Prod.ext (hends k).1.symm rfl⟩
    · exact Or.inr ⟨rfl, Prod.ext (hends k).2.symm rfl⟩


omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Simple arcs homotopic with fixed ends are parallel. -/
theorem IsSimpleArc.isParallel_of_homotopicRelEnds {γ γ' : ℝ → F} (hγ : IsSimpleArc γ)
    (h : HomotopicRelEnds γ γ') : IsParallel γ γ' := by
  obtain ⟨H, hH, h₀, h₁, he⟩ := h
  refine ⟨false, H, hH.mono (prod_mono_left (subset_univ _)), h₀,
    fun t ht => by simpa using h₁ t ht, fun b s _ => ?_⟩
  cases b
  · rw [show H (s, endTime false) = γ 0 from (he s).1]
    exact (hγ.mem_boundary_iff 0 (by simp)).2 (.inl rfl)
  · rw [show H (s, endTime true) = γ 1 from (he s).2]
    exact (hγ.mem_boundary_iff 1 (by simp)).2 (.inr rfl)

/-- **Trivial arcs.**  On a punctured bordered surface an arc that is homotopic with fixed ends to a
simple arc that cuts off no half-disc is not trivial in the sense of the proofs. -/
theorem not_isTrivialArc_of_homotopicRelEnds {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    {o : Manifold.Orientation (𝓡∂ 2) F} (hF : Surface.IsPuncturedBordered o) {T : Tangle F}
    {i : Fin T.numArcs} {γ : ℝ → F} (hγ : IsSimpleArc γ)
    (h : HomotopicRelEnds γ fun t => (T.arc i t).proj.1)
    (hn : ¬ Skein.IsTrivialArc (𝓡∂ 2) (γ '' Icc 0 1)) : ¬ T.IsTrivialArc i := by
  rintro ⟨H, hH, h₀, h₁, he, -⟩
  have hI (u : ℝ) : (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) ∈ Icc (0 : ℝ) 1 := Subtype.prop _
  have hT : HomotopicRelEnds (fun t => (T.arc i t).proj.1) fun t => H (1, t) := by
    refine ⟨fun q => H (projIcc (0 : ℝ) 1 zero_le_one q.1, q.2), hH.comp (Continuous.continuousOn
      (by fun_prop)) fun q hq => ⟨hI _, hq.2⟩, fun t ht => by simpa using h₀ t ht,
      fun t ht => by simp, fun u => he _ (hI u)⟩
  obtain ⟨G, hG, g₀, g₁, ge⟩ := h.trans hT
  refine hn (isTrivialArc_of_homotopy hF hγ (hG.mono (prod_mono_left (subset_univ _))) g₀
    (fun t ht => ?_) fun s _ => ge s)
  rw [g₁ t ht]
  exact h₁ t ht

end Published2.Links.StatedTangle
