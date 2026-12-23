/-
Tubes off a pair of spheres in a manifold of odd form: goodness and degree.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.Reparam
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Parity

/-!
# Odd form

When the manifold with a pair of spheres has odd form, the spin structures of the two surgeries
differ on the meridian of the first sphere: surgery on the circle of that sphere is not a sum with
`S² × S²`, so the circle is not good in the first, while the second structure extends over the
sphere.  So a circle off both cores changes goodness exactly when its degree is odd.

## Main results

* `HandleCalculus.Wall.IsSpherePair.isGood_iff`: good on both sides exactly for even degree.
-/

open Set Function Filter Topology Module Canon
open Manifold.CircleSurgery (circleVector norm_circleVector)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {Z Z' M : ClosedFour}

/-- A rotation of space carries any unit vector to any other. -/
private theorem exists_rotation {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      0 < LinearMap.det (A.toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∧ A a = b := by
  suffices ∃ c : EuclideanSpace ℝ (Fin 3), c ≠ 0 ∧ (ℝ ∙ c).reflection a = b by
    obtain ⟨c, hc, hcb⟩ := this
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    refine ⟨(ℝ ∙ c).reflection, lt_of_lt_of_eq ?_ (Submodule.det_reflection (ℝ ∙ c)).symm, hcb⟩
    rw [Submodule.finrank_orthogonal_span_singleton (n := 2) hc]
    norm_num
  by_cases hab : a + b = 0
  · obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (ℝ ∙ a)ᗮ) fun h => by
      have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ a)
      rw [h, finrank_bot, finrank_span_singleton (norm_ne_zero_iff.1 (ha ▸ one_ne_zero)),
        finrank_euclideanSpace_fin] at h2
      omega
    refine ⟨c, hc0, ?_⟩
    rw [Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg,
      eq_neg_of_add_eq_zero_right hab]
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hc ⊢
    rwa [real_inner_comm]
  · refine ⟨a + b, hab, ?_⟩
    have h : inner ℝ (a + b) a / ‖a + b‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [div_eq_iff (pow_ne_zero _ (norm_ne_zero_iff.2 hab)), norm_add_sq_real, inner_add_left,
        real_inner_self_eq_norm_sq, ha, hb, real_inner_comm a b]
      ring
    rw [Submodule.reflection_singleton_apply, RCLike.ofReal_real_eq_id, id, h, two_smul]
    module

/-- **Good on both sides exactly for even degree.**  Off both cores of a pair of spheres in a
manifold of odd form, circle tubes which correspond in the two surgeries are good simultaneously
exactly when the degree of the map to the circle on the circle is even. -/
theorem IsSpherePair.isGood_iff {F F' : SphereModel → M.carrier}
    (hp : IsSpherePair Z Z' M F F') (hfin : (sphereCore F ∩ sphereCore F').Finite)
    (hodd : ¬ HasEvenForm M)
    {T : CircleModel → Z.carrier} {h : Z.carrier → M.carrier} (e : IsExchange Z M T F h)
    {T' : CircleModel → Z'.carrier} {h' : Z'.carrier → M.carrier} (e' : IsExchange Z' M T' F' h')
    {f : M.carrier → Circle} (hf : ContinuousOn f (sphereCore F ∪ sphereCore F')ᶜ)
    (hf1 : ∀ (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (r : ℝ), 0 < r →
      (∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ r → F (s, v) ∉ sphereCore F') →
      Circle.winding (fun z => f (F (s, planeVector z))) 0 r = 1)
    {U : CircleModel → M.carrier} (hU : IsCircleTube M U)
    (hUW : ∀ θ, U (0, θ) ∈ (sphereCore F ∪ sphereCore F')ᶜ)
    {V : CircleModel → Z.carrier} (hV : IsCircleTube Z V) (hVU : h ∘ V = U)
    (hVT : ∀ θ, V (0, θ) ∉ circleCore T)
    {V' : CircleModel → Z'.carrier} (hV' : IsCircleTube Z' V') (hVU' : h' ∘ V' = U)
    (hVT' : ∀ θ, V' (0, θ) ∉ circleCore T') :
    hV.IsGood ↔ (hV'.IsGood ↔ Even (Circle.degree (⟨fun θ => f (U (0, θ)), hf.comp_continuous
      (hU.isLocalDiffeomorph.contMDiff.continuous.comp (Continuous.prodMk_right 0)) hUW⟩ :
        C(Circle, Circle)))) := by
  have := hp.left.1
  have := hp.right.1
  obtain ⟨u, hu⟩ := isSpinOn_univ_of_hasEvenForm hp.left.2
  obtain ⟨w, hw⟩ := isSpinOn_univ_of_hasEvenForm hp.right.2
  let W : Set M.carrier := (sphereCore F ∪ sphereCore F')ᶜ
  have hW : IsOpen W :=
    (e.sphereTube.isClosed_core.union e'.sphereTube.isClosed_core).isOpen_compl
  have hF'o := e'.sphereTube.isClosed_core.isOpen_compl
  have hWF' : W ⊆ (sphereCore F')ᶜ := compl_subset_compl.2 subset_union_right
  obtain ⟨u₁, hu₁, huU⟩ :=
    e.exists_isTurnOdd_push hu hW (compl_subset_compl.2 subset_union_left)
  obtain ⟨v₀, hv₀, hvU⟩ := e'.exists_isTurnOdd_off hw hF'o subset_rfl
  obtain ⟨s, r, hr, hd⟩ := e.sphereTube.exists_meridian_avoiding e'.sphereTube.isClosed_core hfin
  let μ := e.sphereTube.meridian s hr hd
  have hμ : Surjective (singularHomologyMap 1 μ) := hp.surjective_map_meridian hfin e e' s hr hd
  let g : C(↥W, Circle) :=
    ⟨fun y => f y.1, hf.comp_continuous continuous_subtype_val fun y => y.2⟩
  -- the map winds once on every small meridian over the point
  have hwind : ∀ (ρ : ℝ) (hρ : 0 < ρ) (hρr : ρ ≤ r) (c : C(Circle, Circle)),
      (∀ θ, c θ = f (F (s, ρ • circleVector θ))) → Circle.degree c = 1 := by
    intro ρ hρ hρr c hc
    have hs : MapsTo (fun z => F (s, planeVector z)) (Metric.sphere (0 : ℂ) ρ) W := fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      rintro (hc | hc)
      · have hv0 : planeVector z = 0 := e.sphereTube.mem_core_iff.1 hc
        exact hρ.ne' (by rw [← hz, ← planeVector.norm_map, hv0, norm_zero])
      · exact hd _ (by rw [planeVector.norm_map, hz]; exact hρr) hc
    rw [← hf1 s ρ hρ fun v hv => hd v (hv.trans hρr),
      Circle.winding_eq_degree hρ.le (g := fun z => f (F (s, planeVector z)))
      (hf.comp (e.sphereTube.isOpenEmbedding.continuous.comp
        (continuous_const.prodMk planeVector.continuous)).continuousOn hs)]
    refine congrArg Circle.degree (ContinuousMap.ext fun θ => ?_)
    show c θ = f (F (s, planeVector (0 + ρ * θ)))
    rw [hc, zero_add, ← Complex.real_smul, map_smul]
    rfl
  have hgμ : Circle.degree (g.comp μ) = 1 := hwind r hr le_rfl _ fun θ => rfl
  obtain ⟨k, hk⟩ := hu₁.exists_eq_add_degree hW (hv₀.restrictHom hWF') hμ (g := g)
    (by rw [hgμ]; exact odd_one)
  -- the tube turned so that the fibre over the point of the parallel is thin
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let s₀ := Schoenflies.sphereRetraction 2 parallelPoint
  obtain ⟨A, hA, hAs⟩ := exists_rotation (mem_sphere_zero_iff_norm.1 s₀.2)
    (mem_sphere_zero_iff_norm.1 s.2)
  let R := LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
  have e₂ := (e.symmetry A R (Diffeomorph.refl (𝓡 1) Circle ∞) (fun θ => rfl)
    (e.sphereTube.symmetry A R (Or.inl ⟨hA, by simp [R]⟩))).thin hr
  set T₂ := thinCircle r fun p => T (A p.1, Diffeomorph.refl (𝓡 1) Circle ∞ p.2)
  set F₂ := thinSphere r (F ∘ tubeSymmetry A R)
  have hfib : ∀ v, F₂ (s₀, v) = F (s, squash r v) := fun v => by
    show F (Manifold.sphereEquiv A s₀, squash r v) = _
    rw [show Manifold.sphereEquiv A s₀ = s from Subtype.ext hAs]
  have hoff : ∀ v, F₂ (s₀, v) ∈ (sphereCore F')ᶜ := fun v => by
    rw [hfib]
    exact hd _ (norm_squash_lt hr v).le
  -- the frames along the parallel, in both manifolds
  have hT₂ := e₂.circleTube
  let γ₀ := hT₂.parallelLoop
  have hdh : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) 1 h (circleCore T₂)ᶜ := fun z hz =>
    (((e₂.isLocalDiffeomorphAt z hz).contMDiffAt).of_le (by simp)).contMDiffWithinAt
  let γ₁ := (pushOn h hT₂.isClosed_core.isOpen_compl hdh e₂.preservesAt
    (mapsTo_univ h (circleCore T₂)ᶜ)).comp γ₀
  have hfoot : ∀ θ, ((γ₁ θ).1.1 0).proj = F (s, squash r (circleVector θ)) := fun θ => by
    show h (T₂ (parallelPoint, θ)) = _
    rw [e₂.map_tube _ parallelPoint_ne_zero, norm_parallelPoint, one_smul, hfib]
  have hW₁ : ∀ θ, (γ₁ θ).1 ∈ framesOn M.orientation W := fun θ => by
    show ((γ₁ θ).1.1 0).proj ∈ W
    rw [hfoot]
    rintro (hc | hc)
    · have h0 : squash r (circleVector θ) = 0 := e.sphereTube.mem_core_iff.1 hc
      simpa [(squash_eq_zero_iff hr).1 h0] using norm_circleVector θ
    · exact hd _ (norm_squash_lt hr _).le hc
  let γW : C(Circle, ↥(framesOn M.orientation W)) :=
    ⟨fun θ => ⟨(γ₁ θ).1, hW₁ θ⟩, (continuous_subtype_val.comp γ₁.continuous).subtype_mk _⟩
  let γZ : C(Circle, ↥(framesOn Z.orientation univ)) :=
    ⟨fun θ => ⟨(γ₀ θ).1, trivial⟩, (continuous_subtype_val.comp γ₀.continuous).subtype_mk _⟩
  have hcore : circleCore T ⊆ circleCore T₂ := by
    rintro z ⟨⟨a, θ⟩, rfl : a = 0, rfl⟩
    exact ⟨((0 : EuclideanSpace ℝ (Fin 3)), θ), rfl, by simp [T₂, thinCircle, squash_zero]⟩
  have hu0 : u₁ (closedCurveClass γW) = 0 := by
    rw [huU γW γZ fun θ i => ⟨fun hc => parallelPoint_ne_zero (hT₂.mem_core_iff.1 (by
        rw [show ((γZ θ).1.1 i).proj = T₂ (parallelPoint, θ) from rfl] at hc
        exact hcore hc)), rfl⟩,
      hT₂.closedCurveClass_parallelLoop fun θ => rfl]
    have hne : u (closedCurveClass (hT₂.frameLoop (B := univ) fun _ => mem_univ _)) ≠ 1 := by
      intro h1
      obtain ⟨ε, W₀, G₀, k₀, hε, hW₀, e₀⟩ :=
        IsCircleTube.IsGood.exists_exchange hp.left.2 (hT := hT₂) ⟨u, hu, h1⟩
      have := simplyConnectedSpace_sphereProductSum hW₀
      exact hodd ((hp.left.2.sphereProductSum hW₀).equiv (e₀.equiv_target (e₂.thin hε)))
    generalize u (closedCurveClass (hT₂.frameLoop (B := univ) fun _ => mem_univ _)) = a at hne ⊢
    revert a
    decide
  have hv1 : Canon.restrictHom (preimage_mono hWF') v₀ (closedCurveClass γW) = 1 := by
    rw [restrictHom_closedCurveClass]
    exact e₂.apply_parallel hF'o hoff hv₀ _ fun θ i => rfl
  have hk1 : k = 1 := by
    have h1 := hk γW
    rw [hu0, hv1, zero_add, hwind (r / √(1 + 1 ^ 2)) (by positivity)
      (div_le_self hr.le (Real.one_le_sqrt.2 (by norm_num))) _ fun θ => ?_, Int.cast_one,
      mul_one] at h1
    · exact h1.symm
    show f ((γ₁ θ).1.1 0).proj = _
    rw [hfoot, squash, norm_circleVector]
  -- read the two sides
  have huV : u₁ (closedCurveClass (hU.frameLoop hUW)) =
      u (closedCurveClass (hV.frameLoop (B := univ) fun _ => mem_univ _)) := huU _ _ fun θ i =>
    ⟨hVT θ, by
      subst hVU
      exact tangentMap_comp_at ((coreLoop θ).1.1 i)
        ((e.isLocalDiffeomorphAt _ (hVT θ)).contMDiffAt.mdifferentiableAt (by simp))
        (hV.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))⟩
  have hvV : Canon.restrictHom (preimage_mono hWF') v₀ (closedCurveClass (hU.frameLoop hUW)) =
      w (closedCurveClass (hV'.frameLoop (B := univ) fun _ => mem_univ _)) := by
    rw [restrictHom_closedCurveClass]
    exact hvU hU hV' (fun θ => hWF' (hUW θ)) hVU' hVT'
  have heq := hk (hU.frameLoop hUW)
  rw [hk1, one_mul, huV, hvV] at heq
  rw [← ZMod.intCast_eq_zero_iff_even]
  have hV1 : hV.IsGood ↔ u (closedCurveClass (hV.frameLoop (B := univ) fun _ => mem_univ _)) = 1 :=
    ⟨fun hg => hg.apply_eq_one hu, fun h1 => ⟨u, hu, h1⟩⟩
  have hV1' : hV'.IsGood ↔
      w (closedCurveClass (hV'.frameLoop (B := univ) fun _ => mem_univ _)) = 1 :=
    ⟨fun hg => hg.apply_eq_one hw, fun h1 => ⟨w, hw, h1⟩⟩
  rw [hV1, hV1']
  rw [heq]
  generalize u (closedCurveClass (hV.frameLoop (B := univ) fun _ => mem_univ _)) = a
  generalize hb : (Circle.degree (g.comp ((footOn M.orientation W).comp (hU.frameLoop hUW))) :
    ZMod 2) = b
  rw [show ((Circle.degree (⟨fun θ => f (U (0, θ)), hf.comp_continuous
      (hU.isLocalDiffeomorph.contMDiff.continuous.comp (Continuous.prodMk_right 0)) hUW⟩ :
        C(Circle, Circle))) : ZMod 2) = b from hb]
  clear hb
  revert a b
  decide

end HandleCalculus.Wall
