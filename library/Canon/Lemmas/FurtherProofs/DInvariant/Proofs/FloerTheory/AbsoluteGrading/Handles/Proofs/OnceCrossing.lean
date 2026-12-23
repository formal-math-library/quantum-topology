import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.ArcMove
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.FloerAnalysis.SURG.PositiveJacobian
import Canon.Lemmas.FloerAnalysis.Stab.ModelStabilisation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Handles.Proofs.DiscExtension
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SmallFacts.Proofs.MeetsOnce
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.CutSystem.Action.Proofs.Transitive

/-!
# Stabilisation maps from circles that cross once

Let a map carry a surface less a disc into the surface of the next genus, off two circles that
cross once.  Some map of the surface less a point of the disc onto the complement of the two
circles preserves orientation and is the given one outside the disc: the model of a stabilisation
has such a map, a diffeomorphism matches the two pairs of circles, and the difference extends over
the disc.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.isPointedSystem_diagram_lower`: the lower
  circles of a diagram with one basepoint form a system.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_sum_map_of_crossOnce`: the map. -/

open Set Function Metric Topology FloerAnalysis HeegaardFloer

open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- The lower circles of a diagram with one basepoint form a system. -/
theorem isPointedSystem_diagram_lower {E : PointedDiagram} (hk : E.k = 1) (m : Fin E.k) :
    IsPointedSystem (E.w m) E.lower where
  isOfType := by
    have := E.d_add_one
    rw [hk, Nat.succ_inj] at this
    rw [this]
    exact E.isOfType
  isSmoothEmbedding := E.lower_isSmoothEmbedding
  disjoint := E.lower_disjoint
  notMem i hi := E.w_notMem m (Or.inl (mem_iUnion.2 ⟨i, hi⟩))
  isConnected_compl := by
    have : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
    have hw : E.w m ∈ (⋃ i, range (E.lower i))ᶜ := fun h => E.w_notMem m (Or.inl h)
    exact Manifold3.isConnected_of_forall_mem_connectedComponentIn hw fun x hx => by
      obtain ⟨m', hm', -⟩ := E.lower_component x hx
      rwa [Subsingleton.elim m' m] at hm'

/-- Two vectors with nonzero area span the plane. -/
theorem span_pair_eq_top {v w : ℂ} (h : (conj v * w).im ≠ 0) :
    Submodule.span ℝ ({v, w} : Set ℂ) = ⊤ := by
  refine eq_top_iff.2 fun z _ => Submodule.mem_span_pair.2
    ⟨(conj z * w).im / (conj v * w).im, (conj v * z).im / (conj v * w).im, ?_⟩
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h] <;> ring

/-- Circles that cross once transversally, read over the real plane, meet once. -/
theorem exists_meetsOnce {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] (d : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) {a c : Circle → S}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {x₀ : S}
    (hone : range a ∩ range c = {x₀})
    (htr : ∀ s t, a s = c t → (conj (velocity a s) * velocity c t).im ≠ 0) :
    ∃ x y : Canon.SimpleClosedCurve (𝓡 2) F, x.MeetsOnce y ∧ x.range = d '' range a ∧
      y.range = d '' range c := by
  have := SmoothEmbedding.isManifold_real S
  have hemb : ∀ {k : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ k →
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (d ∘ k) := fun {k} hk => by
    obtain ⟨h₁, h₂, h₃⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hk
    refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨d.contMDiff.comp h₁, d.injective.comp h₂, fun x => ?_⟩
    rw [mfderiv_comp x (d.contMDiff.mdifferentiable (by simp) _)
      (h₁.mdifferentiable (by simp) _), ← d.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (d.mfderivToContinuousLinearEquiv (by simp) (k x)).injective.comp (h₃ x)
  have hvel : ∀ {k : Circle → S} (hk : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ k) (t : ℝ),
      (Canon.SimpleClosedCurve.ofCircle (d ∘ k) (hemb hk)).velocity t =
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) d (k (Circle.exp (2 * π * t))) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))
          ((2 * π) • velocity k (Circle.exp (2 * π * t))) := by
    intro k hk t
    set s := Circle.exp (2 * π * t)
    have hin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => 2 * π * (u - t)) t
        (ContinuousLinearMap.toSpanSingleton ℝ (2 * π)) := by
      have := ((hasDerivAt_id' t).sub_const t).const_mul (2 * π)
      rw [mul_one] at this
      exact this.hasFDerivAt.hasMFDerivAt
    have hk0 := MOV.mdifferentiableAt_angle hk.contMDiff s 0
    have hfun : (fun u => (d ∘ k) (Circle.exp (2 * π * u))) =
        d ∘ ((fun θ => k (s * Circle.exp θ)) ∘ fun u => 2 * π * (u - t)) := funext fun u => by
      simp only [s, Function.comp_apply]
      rw [← Circle.exp_add]
      ring_nf
    have h0 : 2 * π * (t - t) = 0 := by ring
    have hk1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => k (s * Circle.exp θ))
        (2 * π * (t - t)) := MOV.mdifferentiableAt_angle hk.contMDiff s _
    show mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun u => (d ∘ k) (Circle.exp (2 * π * u))) t (1 : ℝ) = _
    rw [hfun, MOV.velocity_eq_mfderiv hk0]
    refine (mfderiv_comp_apply t (d.contMDiff.mdifferentiable (by simp) _)
      (hk1.comp t hin.mdifferentiableAt) _).trans ?_
    refine (congrArg _ ((mfderiv_comp_apply t hk1 hin.mdifferentiableAt _).trans
      (congrArg _ (DFunLike.congr_fun hin.mfderiv _)))).trans ?_
    have hD : ∀ (θ : ℝ) (p : S), θ = 0 → p = k s →
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) d p : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))
          ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => k (s * Circle.exp θ)) θ : ℝ →L[ℝ] ℂ) (2 * π)) =
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) d (k s) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))
          ((2 * π) • (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => k (s * Circle.exp θ)) 0
            : ℝ →L[ℝ] ℂ) 1) := by
      rintro _ _ rfl rfl
      have key : ∀ (L : ℝ →L[ℝ] ℂ) (r : ℝ), L r = r • L 1 := fun L r => by
        rw [← L.map_smul, smul_eq_mul, mul_one]
      exact congrArg _ (key _ _)
    have hone' : (ContinuousLinearMap.toSpanSingleton ℝ (2 * π)) (1 : ℝ) = 2 * π := by simp
    refine Eq.trans ?_ (hD _ _ h0
      (show k (s * Circle.exp (2 * π * (t - t))) = k s by rw [h0, Circle.exp_zero, mul_one]))
    exact congrArg (fun x : ℝ => (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) d _ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))
      ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => k (s * Circle.exp θ)) (2 * π * (t - t)) : ℝ →L[ℝ] ℂ) x))
      hone'
  refine ⟨.ofCircle (d ∘ a) (hemb ha), .ofCircle (d ∘ c) (hemb hc), ⟨fun s t hst => ?_, ?_⟩,
    ?_, ?_⟩
  · have hp : a (Circle.exp (2 * π * s)) = c (Circle.exp (2 * π * t)) := d.injective hst
    rw [hvel ha, hvel hc, ← hp]
    set L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) d (a (Circle.exp (2 * π * s)))
    have hL : Surjective L := (d.mfderivToContinuousLinearEquiv (by simp) _).surjective
    set v := (2 * π) • velocity a (Circle.exp (2 * π * s))
    set w := (2 * π) • velocity c (Circle.exp (2 * π * t))
    have hvw : (conj v * w).im ≠ 0 := by
      have hne := htr _ _ hp
      simp only [v, w, Complex.real_smul, map_mul, Complex.conj_ofReal]
      rw [show ((2 * π : ℝ) : ℂ) * conj (velocity a (Circle.exp (2 * π * s))) *
          (((2 * π : ℝ) : ℂ) * velocity c (Circle.exp (2 * π * t))) =
          (((2 * π) ^ 2 : ℝ) : ℂ) * (conj (velocity a (Circle.exp (2 * π * s))) *
            velocity c (Circle.exp (2 * π * t))) by push_cast; ring, Complex.im_ofReal_mul]
      exact mul_ne_zero (by positivity) hne
    show Submodule.span ℝ ({L v, L w} : Set (EuclideanSpace ℝ (Fin 2))) = ⊤
    rw [← image_pair, ← ContinuousLinearMap.coe_coe L, ← Submodule.map_span, span_pair_eq_top hvw,
      Submodule.map_top]
    exact LinearMap.range_eq_top.2 hL
  · rw [Canon.SimpleClosedCurve.range_ofCircle, Canon.SimpleClosedCurve.range_ofCircle,
      range_comp, range_comp, ← image_inter (f := ⇑d) d.injective, hone,
        image_singleton, ncard_singleton]
  all_goals rw [Canon.SimpleClosedCurve.range_ofCircle, range_comp]

/-- A positive diffeomorphism of a connected surface carries one pair of smooth circles meeting
once to another: a product of twists matches the second circles, a product that keeps these then
matches the first ones. -/
theorem exists_preserves_carry_pair {F : Type} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F]
    (o : Manifold.Orientation (𝓡 2) F) {x y x₀ y₀ : Canon.SimpleClosedCurve (𝓡 2) F}
    (h : x.MeetsOnce y) (h₀ : x₀.MeetsOnce y₀) :
    ∃ φ : F ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F, o.Preserves o φ ∧ φ '' x.range = x₀.range ∧
      φ '' y.range = y₀.range := by
  have hsys : ∀ u v : Canon.SimpleClosedCurve (𝓡 2) F, u.MeetsOnce v →
      Canon.IsCutSystem fun _ : Fin 1 => v := by
    intro u v huv
    refine ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, ?_⟩
    rw [iUnion_const, compl_eq_univ_sdiff]
    refine ⟨?_, Canon.isPreconnected_diff_of_odd o.toOther isOpen_univ isPreconnected_univ
      (subset_univ _) (subset_univ _) huv.1.symm (by rw [inter_comm, huv.2]; exact odd_one)⟩
    obtain ⟨c, hc⟩ := ncard_eq_one.1 huv.2
    by_contra hv
    have heq : ∀ t, u t = c := fun t => hc.subset ⟨mem_range_self t,
      by_contra fun ht => hv ⟨u t, mem_univ _, ht⟩⟩
    obtain ⟨n, hn⟩ := u.injective_mod 0 (1 / 2) ((heq _).trans (heq _).symm)
    have : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * n : ℝ) = 1)
    omega
  obtain ⟨_, hT, hTy⟩ :=
    Canon.exists_isTwistGenerated_image_eq o.toOther (hsys _ _ h₀) (hsys _ _ h)
  obtain ⟨s, rfl, -⟩ := Surface.CutSystem.exists_diffeomorph_eq_of_isTwistGenerated o hT
  obtain ⟨u, hu, k, hk, hky, hkx⟩ := Canon.CarriedKeeping.of_meetsOnce o.toOther isOpen_univ
    (subset_univ _) (subset_univ _) (subset_univ _)
    (FurtherProofs.DInvariant.SmallFacts.meetsOnce_of_image h s (x.range_mapDiffeomorph s)
        (hTy 0).symm) h₀
  obtain ⟨φ, hφ, hφo⟩ := Surface.CutSystem.exists_diffeomorph_eq_of_isTwistGenerated o
    ((Canon.IsTwistGenerated.of_isotopy hk.isCompactlyIsotopicToId).comp
      ((Canon.TwistWord.isTwistGenerated_toDiffeomorph u).comp hT))
  exact ⟨φ, hφo, by rw [hφ, image_comp, image_comp, ← x.range_mapDiffeomorph s, hkx],
    by rw [hφ, image_comp, image_comp, hTy 0, (Canon.toDiffeomorph_keeps hu).2, hky]⟩

/-- **The map of the connected sum.**  A positive map of the surface less a disc that avoids two
circles crossing once agrees outside the disc with one of the surface less a point of the disc
onto the complement of the circles. -/
theorem exists_sum_map_of_crossOnce {E E' : PointedDiagram} (hk : E.k = 1) (hk' : E'.k = 1)
    (hd : E'.d = E.d + 1) {e : OpenPartialHomeomorph ℂ E.Surface} (he : e.source = univ)
    (hes : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e)
    (hes' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target)
    (hw : ∀ m, E.w m ∉ e '' closedBall 0 1)
    (hoff : ∀ i, Disjoint (range (E.lower i)) (e '' closedBall 0 1))
    {f : OpenPartialHomeomorph E.Surface E'.Surface} (hsrc : (e '' ball 0 1)ᶜ ⊆ f.source)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source)
    (hf' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target)
    (hfo : IsOrientationPreservingOn f f.source) {a c : Circle → E'.Surface}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {x₀ : E'.Surface}
    (hone : range a ∩ range c = {x₀})
    (htr : ∀ s t, a s = c t → (conj (velocity a s) * velocity c t).im ≠ 0)
    (havoid : Disjoint (range a ∪ range c) (f '' (e '' ball 0 1)ᶜ)) :
    ∃ p ∈ e '' ball 0 1, ∃ g : OpenPartialHomeomorph E.Surface E'.Surface,
      g.source = {p}ᶜ ∧ g.target = (range a ∪ range c)ᶜ ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g g.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g.symm g.target ∧
      IsOrientationPreservingOn g g.source ∧ EqOn g f (e '' ball 0 1)ᶜ := by
  have := SmoothEmbedding.isManifold_real E.Surface
  have := SmoothEmbedding.isManifold_real E'.Surface
  let z : Fin E.k := ⟨0, by omega⟩
  let z' : Fin E'.k := ⟨0, by omega⟩
  -- the model
  have hC : IsClosed (Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper) :=
    (isClosed_iUnion_of_finite fun i => (E.isClosed_circles i).1).union
      (isClosed_iUnion_of_finite fun i => (E.isClosed_circles i).2)
  have : (𝓝[≠] E.w z).NeBot := Filter.neBot_iff.2 fun h =>
    not_isOpen_singleton (chartAt ℂ (E.w z) (E.w z)) <| image_singleton ▸
      (chartAt ℂ (E.w z)).isOpen_image_of_subset_source
        ((isOpen_singleton_iff_punctured_nhds _).2 h)
        (singleton_subset_iff.2 (mem_chart_source _ _))
  obtain ⟨p₀, hp₀, hp₀w⟩ := ((infinite_of_mem_nhds (E.w z)
    (hC.isOpen_compl.mem_nhds (E.w_notMem z))).sdiff (finite_range E.w)).nonempty
  obtain ⟨co, -, hct, hcO⟩ := Stab.exists_coordinates
    (hC.union (finite_range E.w).isClosed).isOpen_compl (fun h => h.elim hp₀ hp₀w)
  have hdis : Disjoint (co.coord 0).source
      (Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper ∪ range E.w) :=
    disjoint_left.2 fun x hx h => hcO hx h
  obtain ⟨M, hMd, hMk, F, A, B, cr, hcr, hFs, hFt, hF, hF', hFo⟩ :
      ∃ M : PointedDiagram, M.d = E.d + 1 ∧ M.k = E.k ∧
        ∃ (F : OpenPartialHomeomorph E.Surface M.Surface) (A B : Fin M.d) (cr : M.Surface),
          range (M.lower A) ∩ range (M.upper B) = {cr} ∧ F.source = {co.point 0}ᶜ ∧
          F.target = (range (M.lower A) ∪ range (M.upper B))ᶜ ∧
          ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F F.source ∧
          ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F.symm F.target ∧
          IsOrientationPreservingOn F F.source := by
    obtain ⟨F, ⟨A, B, cr, -, hcr, hFs, hFt, hF, hF', hFo, -, -⟩, -⟩ :=
      Stab.exists_isStabilisationMap_modelDiagram E co hct hdis
    exact ⟨Stab.modelDiagram E co hct hdis, rfl, rfl, F, A, B, cr, hcr, hFs, hFt, hF, hF', hFo⟩
  have := SmoothEmbedding.isManifold_real M.Surface
  have hsys := isPointedSystem_diagram_lower (hMk.trans hk) ⟨0, by omega⟩
  let σ : Fin E'.d ≃ Fin M.d := finCongr (hd.trans hMd.symm)
  have hsys' : IsPointedSystem (E'.w z') fun i => E'.lower (σ.symm i) := by
    have h := isPointedSystem_diagram_lower hk' z'
    exact
      { isOfType := by rw [show M.d = E'.d from hMd.trans hd.symm]; exact h.isOfType
        isSmoothEmbedding := fun i => h.isSmoothEmbedding _
        disjoint := fun i j hij => h.disjoint (σ.symm.injective.ne hij)
        notMem := fun i => h.notMem _
        isConnected_compl := by
          rw [σ.symm.surjective.iUnion_comp fun i => range (E'.lower i)]
          exact h.isConnected_compl }
  obtain ⟨ψ, hψ, -, -⟩ := hsys.exists_transport hsys'
  -- the two pairs are matched
  obtain ⟨T, oS, o, d, -, hdo, hoS, _, -⟩ :=
    exists_planeModel E'.Surface (isPointedSystem_diagram_lower hk' z').isOfType
  have : ConnectedSpace T.carrier := inferInstance
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_meetsOnce (ψ.trans d) (M.lower_isSmoothEmbedding A)
    (M.upper_isSmoothEmbedding B) hcr (M.transverse A B)
  obtain ⟨x', y', hxy', hx', hy'⟩ := exists_meetsOnce d ha hc hone htr
  obtain ⟨φ, hφ, hφx, hφy⟩ := exists_preserves_carry_pair o hxy hxy'
  set n := (d.trans φ).trans d.symm
  have hno : oS.Preserves oS n := fun x =>
    Manifold.Orientation.PreservesAt.comp (f := ⇑φ ∘ ⇑d) (hdo.diffeomorph_symm _)
      (Manifold.Orientation.PreservesAt.comp (hφ (d x)) (hdo x)
        (φ.mdifferentiable (by simp) _) (d.mdifferentiable (by simp) _))
      (d.symm.mdifferentiable (by simp) _) ((d.trans φ).mdifferentiable (by simp) _)
  set m := ψ.trans n
  have hmo : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) m x : ℂ →L[ℝ] ℂ).det := fun x => by
    rw [show ⇑m = n ∘ ψ from rfl,
      det_mfderiv_comp (n.mdifferentiable (by simp) _) (ψ.mdifferentiable (by simp) _)]
    exact mul_pos (FloerAnalysis.Surgery.det_mfderiv_pos_of_preserves hoS hoS (hno (ψ x))) (hψ x)
  have hkey : ∀ {X : Set M.Surface} {K : Canon.SimpleClosedCurve (𝓡 2) T.carrier}
      {K' : Canon.SimpleClosedCurve (𝓡 2) T.carrier} {Y : Set E'.Surface},
      K.range = (ψ.trans d) '' X → φ '' K.range = K'.range → K'.range = d '' Y → m '' X = Y := by
    intro X K K' Y h1 h2 h3
    show (⇑d.symm ∘ ⇑φ ∘ (⇑d ∘ ⇑ψ)) '' X = Y
    rw [image_comp, image_comp, show (⇑d ∘ ⇑ψ) '' X = K.range from h1.symm, h2, h3,
      ← image_comp]
    simp
  have hma := hkey hx hφx hx'
  have hmc := hkey hy hφy hy'
  -- a connected sum onto the complement of the given circles
  set g₀ := F.trans m.toHomeomorph.toOpenPartialHomeomorph
  have hg₀s : g₀.source = {co.point 0}ᶜ := by simp [g₀, hFs]
  have hg₀t : g₀.target = (range a ∪ range c)ᶜ := by
    show m.toHomeomorph.toOpenPartialHomeomorph.target ∩
      m.toHomeomorph.toOpenPartialHomeomorph.symm ⁻¹' F.target = _
    rw [hFt]
    show univ ∩ m.symm ⁻¹' (range (M.lower A) ∪ range (M.upper B))ᶜ = _
    rw [univ_inter, preimage_compl, ← hma, ← hmc, ← image_union,
      show (m : M.Surface → E'.Surface) '' (range (M.lower A) ∪ range (M.upper B)) =
        m.symm ⁻¹' (range (M.lower A) ∪ range (M.upper B)) from
        m.toHomeomorph.image_eq_preimage_symm _]
  have hg₀ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g₀ g₀.source :=
    m.contMDiff.comp_contMDiffOn (hF.mono inter_subset_left)
  have hg₀' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g₀.symm g₀.target :=
    hF'.comp m.symm.contMDiff.contMDiffOn fun y hy => hy.2
  have hg₀o : IsOrientationPreservingOn g₀ g₀.source := fun x hx => by
    show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑m ∘ ⇑F) x : ℂ →L[ℝ] ℂ).det
    rw [det_mfderiv_comp (m.mdifferentiable (by simp) _)
      ((hF.contMDiffAt (F.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp))]
    exact mul_pos (hmo _) (hFo x hx.1)
  -- the difference on the outside of the disc, extended
  set j := f.trans g₀.symm
  have hjs : (e '' ball 0 1)ᶜ ⊆ j.source := fun x hx => ⟨hsrc hx, by
    show f x ∈ g₀.target
    rw [hg₀t]
    exact fun h => disjoint_left.1 havoid h ⟨x, hx, rfl⟩⟩
  have hjo : IsOrientationPreservingOn j j.source := fun x hx => by
    show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑g₀.symm ∘ ⇑f) x : ℂ →L[ℝ] ℂ).det
    have hfx : f x ∈ g₀.target := hx.2
    rw [det_mfderiv_comp
      ((hg₀'.contMDiffAt (g₀.open_target.mem_nhds hfx)).mdifferentiableAt (by simp))
      ((hf.contMDiffAt (f.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp))]
    refine mul_pos ?_ (hfo x hx.1)
    have hy := g₀.map_target hfx
    have := det_mfderiv_pos_of_leftInverse (g := g₀.symm) (f := g₀) (x := g₀.symm (f x))
      (by
        rw [g₀.right_inv hfx]
        exact (hg₀'.contMDiffAt (g₀.open_target.mem_nhds hfx)).mdifferentiableAt (by simp))
      ((hg₀.contMDiffAt (g₀.open_source.mem_nhds hy)).mdifferentiableAt (by simp))
      (Filter.eventually_of_mem (g₀.open_source.mem_nhds hy) fun u hu => g₀.left_inv hu)
      (hg₀o _ hy)
    rwa [g₀.right_inv hfx] at this
  obtain ⟨n', hn'o, hn'e⟩ :=
    (isPointedSystem_diagram_lower hk z).exists_extension
      (isPointedSystem_diagram_lower hk z).isOfType he hes hes' hjs
      (hg₀'.comp (hf.mono inter_subset_left) fun x hx => hx.2)
      (hf'.comp (hg₀.mono fun y hy => hy.1) fun y hy => hy.2) hjo (hw z) hoff
  set p := n'.symm (co.point 0)
  have hnp : n' p = co.point 0 := n'.apply_symm_apply _
  have hpb : p ∈ e '' ball 0 1 := by
    by_contra hp
    have := j.map_source (hjs hp)
    rw [← hn'e hp, hnp] at this
    have h0 : co.point 0 ∈ g₀.source := this.1
    rw [hg₀s] at h0
    exact h0 rfl
  refine ⟨p, hpb, n'.toHomeomorph.toOpenPartialHomeomorph.trans g₀, ?_, ?_, ?_, ?_, ?_,
    fun x hx => ?_⟩
  · ext x
    simp only [OpenPartialHomeomorph.trans_source, hg₀s]
    exact ⟨fun h hxp => h.2 (show n' x = _ from (congrArg n' hxp).trans hnp),
      fun h => ⟨mem_univ _, fun hx => h (n'.injective (hx.trans hnp.symm))⟩⟩
  · simp [hg₀t]
  · exact hg₀.comp n'.contMDiff.contMDiffOn fun x hx => hx.2
  · exact n'.symm.contMDiff.comp_contMDiffOn (hg₀'.mono inter_subset_left)
  · intro x hx
    show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑g₀ ∘ ⇑n') x : ℂ →L[ℝ] ℂ).det
    have hx2 : n' x ∈ g₀.source := hx.2
    rw [det_mfderiv_comp (g := ⇑g₀) (f := ⇑n') (x := x)
      ((hg₀.contMDiffAt (g₀.open_source.mem_nhds hx2)).mdifferentiableAt (by simp))
      (n'.mdifferentiable (by simp) x)]
    exact mul_pos (hg₀o _ hx2) (hn'o x (mem_univ x))
  · show g₀ (n' x) = f x
    rw [hn'e hx]
    exact g₀.right_inv (hjs hx).2

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
