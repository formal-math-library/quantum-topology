/-
Fields without zeros with homologous classes represent one Euler structure.
-/
import Canon.Bridge.Proofs.Manifold.PoincareDualityClosed
import Canon.Lemmas.FurtherProofs.RationalSurgery.EulerStructure.DifferenceClass.CapClass
import Canon.Lemmas.FurtherProofs.RationalSurgery.EulerStructure.DifferenceClass.LoopClass
import Canon.Lemmas.FurtherProofs.RationalSurgery.SeibergWitten.HalfClassFibre.Criterion
import Canon.Lemmas.FurtherProofs.RationalSurgery.SeibergWitten.HalfClassFibre.Proofs.Splitting
import Canon.Lemmas.SeibergWitten.DirectionHomotopy

/-!
# The class of a field in first homology

On a closed connected oriented three-manifold over three-space with a frame, the coordinates of a
field without zeros have a two-cochain and, with a fundamental cycle, a class in first homology.
Homologous fields have one class, and fields with one class are homologous: their cochains then
differ by a coboundary, so on the two sides of a splitting on which both lift to spinors the
differences of the turns give classes of maps to the circle, and these account for the difference
of the two transition classes.

Turaev, *Torsion invariants of Spin^c-structures on 3-manifolds*, section 1.1.

## Main definitions

* `SpinorCocycle.fieldMap`: the coordinates of a field.

## Main results

* `SpinorCocycle.capChain_sub_mem_of_homologous`: homologous fields.
* `SpinorCocycle.mk_eq_mk_of_capChain_sub_mem`: fields with one class.
-/

open scoped Manifold ContDiff Topology Simplicial
open Set Bruschlinsky PoleDegree EulerVect Manifold AlgebraicTopology SingularSimplex
  FloerAnalysis.SpinClass SeibergWitten FurtherProofs.RationalSurgery.SeibergWitten

noncomputable section

namespace FurtherProofs.RationalSurgery.SpinorCocycle

open FurtherProofs.RationalSurgery

variable {N : Type} [TopologicalSpace N]

/-- A lift to spinors rescaled to length one. -/
theorem exists_unit_lift {G : C(N, ℝ × ℂ)} (h0 : ∀ x, G x ≠ 0) {H : Set N} {s : N → ℂ × ℂ}
    (hs : ContinuousOn s H) (hl : ∀ x ∈ H, IsSpinor (G x) (s x) ∧ s x ≠ 0) :
    ∃ s' : N → ℂ × ℂ, IsLift G s' H ∧
      ∀ x ∈ H, Complex.normSq (s' x).1 + Complex.normSq (s' x).2 = 1 := by
  let d : N → ℝ := fun x => Complex.normSq (s x).1 + Complex.normSq (s x).2
  have hd : ∀ x ∈ H, 0 < d x := fun x hx => by
    rcases (not_and_or.1 fun h : (s x).1 = 0 ∧ (s x).2 = 0 => (hl x hx).2 (Prod.ext h.1 h.2))
      with h | h
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.2 h) (Complex.normSq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.2 h)
  let μ : N → ℂ := fun x => (((Real.sqrt (d x))⁻¹ : ℝ) : ℂ)
  have hμ : ContinuousOn μ H := by
    refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.inv₀ ?_ fun x hx =>
      (Real.sqrt_pos.2 (hd x hx)).ne')
    exact Real.continuous_sqrt.comp_continuousOn
      ((Complex.continuous_normSq.comp_continuousOn hs.fst).add
        (Complex.continuous_normSq.comp_continuousOn hs.snd))
  have h1 : ∀ x ∈ H, Complex.normSq (μ x * (s x).1) + Complex.normSq (μ x * (s x).2) = 1 :=
    fun x hx => by
      rw [map_mul, map_mul, ← mul_add, Complex.normSq_ofReal, ← mul_inv,
        Real.mul_self_sqrt (hd x hx).le, inv_mul_cancel₀ (hd x hx).ne']
  refine ⟨fun x => (μ x * (s x).1, μ x * (s x).2), ⟨(hμ.mul hs.fst).prodMk (hμ.mul hs.snd),
    fun x hx => ⟨h0 x, (hl x hx).1.mul _, fun h => ?_⟩⟩, h1⟩
  have h' := h1 x hx
  rw [show μ x * (s x).1 = 0 from congrArg Prod.fst h,
    show μ x * (s x).2 = 0 from congrArg Prod.snd h, map_zero, add_zero] at h'
  exact zero_ne_one h'

/-- The turns of a function only depend on its values on the simplex. -/
theorem factorCochain_congr {Y : Type} [TopologicalSpace Y] {c : N → ℂ} {c' : Y → ℂ}
    {σ : (TopCat.toSSet.obj (TopCat.of N)) _⦋1⦌} {σ' : (TopCat.toSSet.obj (TopCat.of Y)) _⦋1⦌}
    (h : c ∘ toMap σ = c' ∘ toMap σ') : factorCochain c σ = factorCochain c' σ' := by
  simp only [factorCochain, h, show ∀ t, c (toMap σ t) = c' (toMap σ' t) from congrFun h]

/-- The factor of two unit lifts as a map to the circle. -/
theorem exists_factor_circleMap {G : C(N, ℝ × ℂ)} {A : Set N} {s s' : N → ℂ × ℂ}
    (hs : IsLift G s A) (hs' : IsLift G s' A)
    (h1 : ∀ x ∈ A, Complex.normSq (s x).1 + Complex.normSq (s x).2 = 1)
    (h1' : ∀ x ∈ A, Complex.normSq (s' x).1 + Complex.normSq (s' x).2 = 1) :
    ∃ c : C(A, Circle), ∀ x : A, (c x : ℂ) = spinorFactor (s x) (s' x) := by
  have hc : ContinuousOn (fun x => spinorFactor (s x) (s' x)) A :=
    continuousOn_spinorFactor hs.continuousOn hs'.continuousOn fun x hx => (hs.lifts x hx).2.2
  have hn : ∀ x ∈ A, spinorFactor (s x) (s' x) ∈ Submonoid.unitSphere ℂ := fun x hx => by
    obtain ⟨g0, h, h0⟩ := hs.lifts x hx
    have e := eq_spinorFactor g0 h h0 (hs'.lifts x hx).2.1
    set c := spinorFactor (s x) (s' x)
    have e1 := h1' x hx
    rw [e, map_mul, map_mul, ← mul_add, h1 x hx, mul_one] at e1
    refine mem_sphere_zero_iff_norm.2 ?_
    rwa [Complex.norm_def, Real.sqrt_eq_one]
  exact ⟨⟨fun x => ⟨spinorFactor (s x) (s' x), hn x x.2⟩, hc.domRestrict.subtype_mk _⟩,
    fun _ => rfl⟩

/-- The turns of the changes of lifts on a loop in the common part. -/
theorem liftCochain_sub_ofPath {G : C(N, ℝ × ℂ)} {A : Set N} {s s' : N → ℂ × ℂ}
    (hs : IsLift G s A) (hs' : IsLift G s' A) {c : C(A, Circle)}
    (hc : ∀ x : A, (c x : ℂ) = spinorFactor (s x) (s' x)) {x₀ : A} (γ : Path x₀ x₀) :
    liftCochain G s' (ofPath (γ.map continuous_subtype_val)) -
        liftCochain G s (ofPath (γ.map continuous_subtype_val)) =
      loopPairing x₀ (cls c) (loopAb γ) := by
  set σ := ofPath (γ.map continuous_subtype_val) with hσ
  have hmap : ∀ t, toMap σ t = (toMap (ofPath γ) t : N) := fun t => by
    rw [hσ, toMap_ofPath, toMap_ofPath]
    rfl
  have hmem : ∀ t, toMap σ t ∈ A := fun t => hmap t ▸ (toMap (ofPath γ) t).2
  obtain ⟨k, hk⟩ := exists_liftCochain_sub hs hs'
  rw [hk σ hmem, ← factorCochain_ofPath c γ, show toMap σ (stdSimplex.vertex 1) =
    toMap σ (stdSimplex.vertex 0) by simp [hσ, toMap_ofPath, stdSimplex.vertex], sub_self, add_zero]
  refine factorCochain_congr (funext fun t => ?_)
  simp only [Function.comp_apply, hmap, hc]

/-- A cochain which is closed on the simplices in a piece homeomorphic to a handlebody has, on
loops there, the windings of a map of the piece to the circle. -/
theorem exists_circleMap_of_cocycle_on {H A : Set N} (hAH : A ⊆ H) {g : ℕ}
    (f : H ≃ₜ Manifold3.handlebody g) {a : singularCochain N ℤ 1}
    (ha : ∀ σ, (∀ t, toMap σ t ∈ H) → singularCoboundary ℤ N ℤ 1 a σ = 0) (x₀ : A) :
    ∃ b : C(H, Circle), ∀ γ : Path x₀ x₀, a (ofPath (γ.map continuous_subtype_val)) =
      loopPairing x₀ (pullback (ContinuousMap.inclusion hAH) (cls b)) (loopAb γ) := by
  let i : C(H, N) := ⟨Subtype.val, continuous_subtype_val⟩
  have hz : singularCoboundary ℤ H ℤ 1 (singularCochainMap ℤ ℤ 1 i a) = 0 := by
    rw [← singularCochainMap_singularCoboundary]
    funext σ
    rw [singularCochainMap_apply]
    exact ha _ fun t => (toMap σ t).2
  have : PathConnectedSpace ↥(Manifold3.handlebody g) :=
    isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_handlebody g)
  have : PathConnectedSpace H := f.symm.surjective.pathConnectedSpace f.symm.continuous
  obtain ⟨b, hb⟩ := exists_circleMap_of_cocycle f (ContinuousMap.inclusion hAH x₀) hz
  refine ⟨b, fun γ => ?_⟩
  have h := hb (γ.map (ContinuousMap.inclusion hAH).continuous)
  rw [singularCochainMap_apply] at h
  rw [pullback_cls]
  refine Eq.trans (Eq.trans (congrArg a (SingularSimplex.ext_toMap fun t => ?_)) h) ?_
  · show toMap (ofPath (γ.map continuous_subtype_val)) t =
      i (toMap (ofPath (γ.map (ContinuousMap.inclusion hAH).continuous)) t)
    rw [toMap_ofPath, toMap_ofPath]
    rfl
  · rfl

variable [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The coordinates of a continuous field in the frame. -/
def fieldMap (u : ∀ x : N, TangentSpace (𝓡 3) x)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u) : C(N, ℝ × ℂ) :=
  ⟨fun x => frameCoord he x (u x), continuous_frameCoord he hu.1⟩

omit [T2Space N] [CompactSpace N] in
/-- The coordinates depend continuously on the tangent vector. -/
theorem continuous_frameCoord_totalSpace :
    Continuous fun p : TangentBundle (𝓡 3) N => frameCoord he p.1 p.2 := by
  have hc := continuous_pi_iff.1 (continuous_frame_coeff_totalSpace he)
  exact (hc 0).prodMk (Complex.equivRealProdCLM.symm.continuous.comp ((hc 1).prodMk (hc 2)))

variable {u u' : ∀ x : N, TangentSpace (𝓡 3) x}
  (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
  (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u')

omit [T2Space N] [CompactSpace N] in
/-- The coordinates of a field without zeros have no zeros. -/
theorem fieldMap_ne_zero (x : N) : fieldMap he u hu x ≠ 0 := frameCoord_ne_zero he (hu.2.1 x)

omit [T2Space N] [CompactSpace N] in
/-- The cochain of a field is a cocycle. -/
theorem singularCoboundary_cochain_fieldMap :
    singularCoboundary ℤ N ℤ 2 (cochain (fieldMap he u hu)) = 0 :=
  singularCoboundary_cochain_eq_zero _ (fieldMap_ne_zero he hu)

/-- **Homologous fields have one class.** -/
theorem capChain_sub_mem_of_homologous [ConnectedSpace N]
    (h : SmoothEulerStructure.Homologous (𝓡 3) u u') {μ : singularChain N 3}
    (hμ : singularChainBoundary N 3 μ = 0) :
    capChain 1 2 3 (cochain (fieldMap he u hu)) μ - capChain 1 2 3 (cochain (fieldMap he u' hu'))
      μ ∈
      LinearMap.range (singularChainBoundary N 2) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty N)
  obtain ⟨F, hFc, hF0, hFend⟩ := h x
  rw [PreconnectedSpace.connectedComponent_eq_univ, ← Set.compl_eq_univ_sdiff] at hFc hF0 hFend
  obtain ⟨ψ, hψ, hxψ⟩ : ∃ ψ : EuclideanSpace ℝ (Fin 3) → N,
      Topology.IsOpenEmbedding ψ ∧ x ∈ range ψ := by
    set φ := chartAt (EuclideanSpace ℝ (Fin 3)) x
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 φ.open_target _
      (φ.map_source (mem_chart_source _ x))
    set T := (OpenPartialHomeomorph.univBall (φ x) r).trans φ.symm
    have hT : T.source = univ := eq_univ_of_forall fun v => ⟨by simp, hsub
      ((OpenPartialHomeomorph.univBall_target (φ x) hr).subset
        ((OpenPartialHomeomorph.univBall (φ x) r).map_source (by simp)))⟩
    refine ⟨T, T.isOpenEmbedding hT, 0, ?_⟩
    show φ.symm (OpenPartialHomeomorph.univBall (φ x) r 0) = x
    rw [OpenPartialHomeomorph.univBall_apply_zero]
    exact φ.left_inv (mem_chart_source _ x)
  refine capChain_sub_mem_of_homotopy_off_point hψ hxψ (fieldMap_ne_zero he hu)
    (fieldMap_ne_zero he hu') (F := fun p => frameCoord he p.2 (F p.1 p.2)) ?_
    (fun p hp => frameCoord_ne_zero he (hF0 p.1 hp.1 p.2 hp.2).1) (fun y hy => ?_)
    (fun y hy => ?_) hμ
  · exact (continuous_frameCoord_totalSpace he).comp_continuousOn
      (f := fun p : ℝ × N => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡 3) N)) hFc
  · exact congrArg (frameCoord he y) (hFend y hy).1
  · exact congrArg (frameCoord he y) (hFend y hy).2

include he in
/-- **Fields with one class are homologous.** -/
theorem mk_eq_mk_of_capChain_sub_mem [ConnectedSpace N] {o : Manifold.Orientation (𝓡 3) N}
    {μ : singularChain N 3} (hμ : IsFundamentalCycle o μ)
    (h : capChain 1 2 3 (cochain (fieldMap he u hu)) μ -
      capChain 1 2 3 (cochain (fieldMap he u' hu')) μ ∈
        LinearMap.range (singularChainBoundary N 2)) :
    SmoothEulerStructure.mk u hu = SmoothEulerStructure.mk u' hu' := by
  set G := fieldMap he u hu
  set G' := fieldMap he u' hu'
  obtain ⟨H₁, H₂, ⟨g, hsp⟩, h₁, h₂, hH, hlift, -, -⟩ := exists_liftingSplitting o
  -- the cochains differ by a coboundary
  have hα : cochain G - cochain G' ∈ singularCocyclesB ℤ N ℤ 2 := mem_singularCocycles_iff.2 <| by
    rw [map_sub, singularCoboundary_cochain_fieldMap, singularCoboundary_cochain_fieldMap, sub_self]
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1
    (hμ.mem_singularCoboundaries_of_capChain_eq_boundary (p := 1) (q := 0) rfl hα
      (by
        obtain ⟨a, ha⟩ := h
        exact ⟨a, by rw [ha, capChain_sub_left]⟩))
  -- unit lifts and the differences of their turns
  have hex : ∀ (n : C(N, ℝ × ℂ)), (∀ x, n x ≠ 0) → ∀ H ∈ ({H₁, H₂} : Set (Set N)),
      ∃ s : N → ℂ × ℂ, IsLift n s H ∧
        ∀ x ∈ H, Complex.normSq (s x).1 + Complex.normSq (s x).2 = 1 := fun n h0 H hH => by
    obtain ⟨s, hs, hl⟩ := hlift n n.continuous h0 H hH
    exact exists_unit_lift h0 hs hl
  obtain ⟨s₁, hs₁, n₁⟩ := hex G (fieldMap_ne_zero he hu) H₁ (Or.inl rfl)
  obtain ⟨s₂, hs₂, n₂⟩ := hex G (fieldMap_ne_zero he hu) H₂ (Or.inr rfl)
  obtain ⟨t₁, ht₁, m₁⟩ := hex G' (fieldMap_ne_zero he hu') H₁ (Or.inl rfl)
  obtain ⟨t₂, ht₂, m₂⟩ := hex G' (fieldMap_ne_zero he hu') H₂ (Or.inr rfl)
  have hclosed : ∀ {H : Set N} {s t : N → ℂ × ℂ}, IsLift G s H → IsLift G' t H →
      ∀ σ, (∀ x, toMap σ x ∈ H) →
        singularCoboundary ℤ N ℤ 1 (liftCochain G s - liftCochain G' t - η) σ = 0 := by
    intro H s t hs ht σ hσ
    rw [map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, singularCoboundary_liftCochain hs hσ,
      singularCoboundary_liftCochain ht hσ, hη, Pi.sub_apply, sub_self]
  have := hsp.isOfType_inter.pathConnectedSpace
  have := hsp.isOfType_inter.locallyPathConnectedSpace
  obtain ⟨x₀⟩ := (inferInstance : Nonempty ↥(H₁ ∩ H₂))
  obtain ⟨f₁, -⟩ := hsp.exists_homeomorph_fst
  obtain ⟨f₂, -⟩ := hsp.exists_homeomorph_snd
  obtain ⟨b₁, hb₁⟩ := exists_circleMap_of_cocycle_on inter_subset_left f₁ (hclosed hs₁ ht₁) x₀
  obtain ⟨b₂, hb₂⟩ := exists_circleMap_of_cocycle_on inter_subset_right f₂ (hclosed hs₂ ht₂) x₀
  have hA₁ := inter_subset_left (t := H₂) (s := H₁)
  have hA₂ := inter_subset_right (t := H₂) (s := H₁)
  obtain ⟨c, hc⟩ := exists_factor_circleMap (hs₁.mono hA₁) (hs₂.mono hA₂)
    (fun x hx => n₁ x hx.1) (fun x hx => n₂ x hx.2)
  obtain ⟨c', hc'⟩ := exists_factor_circleMap (ht₁.mono hA₁) (ht₂.mono hA₂)
    (fun x hx => m₁ x hx.1) (fun x hx => m₂ x hx.2)
  -- the transition classes
  have hrel : cls c - cls c' = pullback (ContinuousMap.inclusion hA₂) (cls b₂) -
      pullback (ContinuousMap.inclusion hA₁) (cls b₁) :=
    eq_of_loopPairing_loopAb (x := x₀) fun γ => by
      rw [map_sub, map_sub, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, ← hb₁ γ, ← hb₂ γ,
        ← liftCochain_sub_ofPath (hs₁.mono hA₁) (hs₂.mono hA₂) hc γ,
        ← liftCochain_sub_ofPath (ht₁.mono hA₁) (ht₂.mono hA₂) hc' γ]
      simp only [Pi.sub_apply]
      ring
  have tr : ∀ {w : ∀ x : N, TangentSpace (𝓡 3) x}
      (hw : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) w) {x : N} {p : ℂ × ℂ},
      IsSpinor (fieldMap he w hw x) p ∧ p ≠ 0 →
        IsSpinor (coordPair (direction he w x)) p ∧ p ≠ 0 := by
    intro w hw x p hp
    obtain ⟨r, hr, e⟩ := coordPair_direction he x (hw.2.1 x)
    refine ⟨e ▸ SeibergWitten.isSpinor_of_smul (inv_pos.2 hr) ?_, hp.2⟩
    rw [inv_smul_smul₀ hr.ne']
    exact hp.1
  refine mk_eq_mk_of_cls_sub_mem he hu hu' h₁ h₂ hH hs₁.continuousOn hs₂.continuousOn
    ht₁.continuousOn ht₂.continuousOn (fun x hx => tr hu (hs₁.lifts x hx).2)
    (fun x hx => tr hu (hs₂.lifts x hx).2) (fun x hx => tr hu' (ht₁.lifts x hx).2)
    (fun x hx => tr hu' (ht₂.lifts x hx).2) hc hc' ?_
  rw [hrel, sub_eq_add_neg, add_comm]
  exact Submodule.add_mem_sup (neg_mem ⟨cls b₁, rfl⟩) ⟨cls b₂, rfl⟩

end FurtherProofs.RationalSurgery.SpinorCocycle
