/-
The bridge number as the least number of local maxima of a linear function on a knot given as a
map of the circle.
-/
import Canon.Lemmas.Analysis.FiniteLocalMaxima
import Canon.Lemmas.Knot.BridgeNumberInvariance
import Canon.Lemmas.Knot.BridgeNumberValues
import Canon.Lemmas.Knot.ParametrizedBridge
import Canon.Lemmas.Knot.Perturbation
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The bridge number by local maxima of linear functions

`Knot.bridgeNumber` is the least number of maxima of the height on a Morse knot of the isotopy
class.  This file proves that the Morse condition and the choice of the height may be dropped:
the bridge number is the least number of local maxima of `ℓ ∘ k` over the maps `k` of the circle
in the isotopy class and the linear functions `ℓ ≠ 0` on `ℝ³`, where a count may be infinite.

## Main statements

* `Knot.bridgeNumber_toLink_le_encard`: a nonzero linear function has at least bridge number
  many local maxima on every map of the circle.  A function with finitely many local maxima is
  perturbed, by `FiniteLocalMaxima.exists_perturbation`, to one with non-degenerate critical
  points and the same local maxima.
* `Knot.exists_encard_eq_bridgeNumber`: the bridge number is attained.
* `Knot.iInf_encard_isLocalMax_eq_bridgeNumber`: the resulting formula.
-/

open scoped Manifold ContDiff

namespace Knot

/-- A function on the circle has a local maximum at `e^{it}` exactly when its pull-back to the
line has one at `t`. -/
theorem isLocalMax_circle_exp_iff {F : Circle → ℝ} {t : ℝ} :
    IsLocalMax F (Circle.exp t) ↔ IsLocalMax (fun s => F (Circle.exp s)) t := by
  unfold IsLocalMax IsMaxFilter
  rw [← isLocalHomeomorph_circleExp.map_nhds_eq t, Filter.eventually_map]

/-- The map `t ↦ e^{it}` is injective on `[0, 2π)`. -/
theorem injOn_circle_exp : Set.InjOn Circle.exp (Set.Ico 0 (2 * Real.pi)) := by
  intro s hs t ht h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have h2 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h1
      nlinarith [hs.1, hs.2, ht.1, ht.2, Real.pi_pos]
    · have h2 : (1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_of_lt h1
      nlinarith [hs.1, hs.2, ht.1, ht.2, Real.pi_pos]
  rw [hm, hm0]
  simp

/-- **A linear function of norm one has at least bridge number many local maxima on a knot.**
If the local maxima are finitely many, the knot is moved in the direction of the function so
that the critical points become non-degenerate while the local maxima stay the same. -/
theorem bridgeNumber_toLink_le_encard_inner (k : ParametrizedKnot)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    (bridgeNumber k.toLink : ℕ∞) ≤
      {z : Circle | IsLocalMax (fun w => inner ℝ v (k w)) z}.encard := by
  by_cases hfinS : {z : Circle | IsLocalMax (fun w => inner ℝ v (k w)) z}.Finite
  swap
  · rw [Set.Infinite.encard_eq hfinS]
    exact le_top
  have hmem : ∀ t, IsLocalMax (fun s => inner ℝ v (k (Circle.exp s))) t ↔
      Circle.exp t ∈ {z : Circle | IsLocalMax (fun w => inner ℝ v (k w)) z} :=
    fun t => (isLocalMax_circle_exp_iff (F := fun w => inner ℝ v (k w))).symm
  have hsmooth : ContDiff ℝ ∞ fun s => inner ℝ v (k (Circle.exp s)) :=
    contDiff_const.inner ℝ k.contDiff'
  have hper : Function.Periodic (fun s => inner ℝ v (k (Circle.exp s))) (2 * Real.pi) :=
    fun t => by
      show inner ℝ v (k (Circle.exp (t + 2 * Real.pi))) = inner ℝ v (k (Circle.exp t))
      rw [Circle.periodic_exp t]
  have hfin : {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
      IsLocalMax (fun s => inner ℝ v (k (Circle.exp s))) t}.Finite :=
    Set.Finite.of_finite_image
      (hfinS.subset (by rintro _ ⟨t, ht, rfl⟩; exact (hmem t).1 ht.2))
      (injOn_circle_exp.mono fun t ht => ht.1)
  obtain ⟨φ, hφ, hφper, hφc⟩ := FiniteLocalMaxima.exists_perturbation hsmooth hper hfin
  obtain ⟨ε, hε, hpert⟩ := k.toLink.exists_pos_forall_isotopic_add
  obtain ⟨t₀, -, hM₀⟩ := NondegenerateCritical.exists_forall_le_of_periodic
    (h := fun t => |φ t|) (continuous_abs.comp hφ.continuous) Real.two_pi_pos
    (fun t => by simp only [hφper t]) 0
  obtain ⟨t₁, -, hM₁⟩ := NondegenerateCritical.exists_forall_le_of_periodic
    (h := fun t => |deriv φ t|) (continuous_abs.comp (hφ.continuous_deriv (by simp)))
    Real.two_pi_pos (fun t => by simp only [NondegenerateCritical.periodic_deriv hφper t]) 0
  have hden : 0 < |φ t₀| + |deriv φ t₁| + 1 := by positivity
  obtain ⟨c, hc, hcden⟩ : ∃ c : ℝ, 0 < c ∧ c * (|φ t₀| + |deriv φ t₁| + 1) = ε :=
    ⟨ε / (|φ t₀| + |deriv φ t₁| + 1), div_pos hε hden, div_mul_cancel₀ _ hden.ne'⟩
  have hc0 : ∀ t, c * |φ t| ≤ ε := fun t =>
    (mul_le_mul_of_nonneg_left (by linarith [hM₀ t, abs_nonneg (deriv φ t₁)]) hc.le).trans_eq
      hcden
  have hc1 : ∀ t, c * |deriv φ t| ≤ ε := fun t =>
    (mul_le_mul_of_nonneg_left (by linarith [hM₁ t, abs_nonneg (φ t₀)]) hc.le).trans_eq hcden
  obtain ⟨K', hK', hiso⟩ := hpert (fun _ t => (c * φ t) • v)
    (fun _ => (contDiff_const.mul hφ).smul contDiff_const)
    (fun _ t => by
      show (c * φ (t + 2 * Real.pi)) • v = (c * φ t) • v
      rw [hφper t])
    (fun _ t => by
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
      exact hc0 t)
    (fun _ t => by
      have hd : HasDerivAt (fun t => (c * φ t) • v) ((c * deriv φ t) • v) t :=
        ((hφ.differentiable (by simp) t).hasDerivAt.const_mul c).smul_const v
      rw [hd.deriv, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
      exact hc1 t)
  have hg : (fun s => inner ℝ v (K' 0 s)) =
      fun s => inner ℝ v (k (Circle.exp s)) + c * φ s := by
    funext s
    rw [hK', inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hv,
      ParametrizedKnot.toLink_apply]
    ring
  have himg : {p | ∃ t, K' 0 t = p ∧ IsLocalMax (fun s => inner ℝ v (K' 0 s)) t} =
      K'.toParametrizedKnot '' {z : Circle | IsLocalMax (fun w => inner ℝ v (k w)) z} := by
    rw [hg]
    ext p
    constructor
    · rintro ⟨t, rfl, ht⟩
      exact ⟨Circle.exp t, (hmem t).1 (((hφc c hc).2 t).1 ht), K'.toParametrizedKnot_exp t⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact ⟨t, (K'.toParametrizedKnot_exp t).symm, ((hφc c hc).2 t).2 ((hmem t).2 hz)⟩
  have hn : {p | ∃ t, K' 0 t = p ∧ IsLocalMax (fun s => inner ℝ v (K' 0 s)) t}.encard =
      (hfinS.toFinset.card : ℕ∞) := by
    rw [himg, ← hfinS.encard_eq_coe_toFinset_card]
    exact K'.toParametrizedKnot.injective'.encard_image _
  rw [bridgeNumber_eq_sInf_direction k.toLink v hv, hfinS.encard_eq_coe_toFinset_card]
  refine Nat.cast_le.2 (Nat.sInf_le ⟨K', hiso, ?_, hn⟩)
  rw [hg]
  exact (hφc c hc).1

/-- **A nonzero linear function has at least bridge number many local maxima on a knot.** -/
theorem bridgeNumber_toLink_le_encard (k : ParametrizedKnot)
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} (hℓ : ℓ ≠ 0) :
    (bridgeNumber k.toLink : ℕ∞) ≤ {z : Circle | IsLocalMax (fun w => ℓ (k w)) z}.encard := by
  obtain ⟨u, hℓu⟩ : ∃ u : EuclideanSpace ℝ (Fin 3), ∀ x, ℓ x = inner ℝ u x :=
    ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
      (LinearMap.toContinuousLinearMap ℓ), fun x => by
      rw [InnerProductSpace.toDual_symm_apply]
      rfl⟩
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hℓ (LinearMap.ext fun x => by rw [hℓu, inner_zero_left]; rfl)
  have hpos : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hv : ‖(‖u‖⁻¹ • u)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  have hset : {z : Circle | IsLocalMax (fun w => ℓ (k w)) z} =
      {z : Circle | IsLocalMax (fun w => inner ℝ (‖u‖⁻¹ • u) (k w)) z} := by
    ext z
    have e : ∀ w, ℓ (k w) = ‖u‖ * inner ℝ (‖u‖⁻¹ • u) (k w) := fun w => by
      rw [hℓu, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    show IsLocalMax (fun w => ℓ (k w)) z ↔ IsLocalMax (fun w => inner ℝ (‖u‖⁻¹ • u) (k w)) z
    unfold IsLocalMax IsMaxFilter
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun w => ?_)
    beta_reduce
    rw [e w, e z]
    exact mul_le_mul_iff_of_pos_left hpos
  rw [hset]
  exact bridgeNumber_toLink_le_encard_inner k hv

/-- **The bridge number is attained.**  Every knot is isotopic to the periodic curve of a map of
the circle on which some nonzero linear function, the height, has only non-degenerate critical
points and exactly bridge number many local maxima. -/
theorem exists_encard_eq_bridgeNumber
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ k : ParametrizedKnot, K.IsotopicB k.toLink ∧ ∃ ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧
      (∀ t, deriv (fun s => ℓ (k (Circle.exp s))) t = 0 →
        deriv (deriv fun s => ℓ (k (Circle.exp s))) t ≠ 0) ∧
      {z : Circle | IsLocalMax (fun w => ℓ (k w)) z}.encard = bridgeNumber K := by
  obtain ⟨K', hiso, hM, hcard⟩ := exists_isMorse_encard_eq_bridgeNumber K
  have hheight : (fun s => (EuclideanSpace.proj (2 : Fin 3)).toLinearMap
      (K'.toParametrizedKnot (Circle.exp s))) = K'.height 0 :=
    funext fun s => by
      rw [Link.toParametrizedKnot_exp]
      rfl
  refine ⟨K'.toParametrizedKnot, by rwa [Link.toParametrizedKnot_toLink],
    (EuclideanSpace.proj (2 : Fin 3)).toLinearMap, fun h0 => ?_, ?_, ?_⟩
  · have h1 := congrArg
      (fun f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ => f (EuclideanSpace.single 2 1)) h0
    simp at h1
  · rw [hheight]
    exact hM 0
  · rw [← hcard]
    have himg : heightMaxima K' = K'.toParametrizedKnot '' {z : Circle | IsLocalMax
        (fun w => (EuclideanSpace.proj (2 : Fin 3)).toLinearMap (K'.toParametrizedKnot w)) z} := by
      ext p
      constructor
      · rintro ⟨t, rfl, ht⟩
        refine ⟨Circle.exp t, ?_, K'.toParametrizedKnot_exp t⟩
        rw [Set.mem_ofPred_eq, isLocalMax_circle_exp_iff, hheight]
        exact ht
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨t, rfl⟩ := Circle.exp_surjective z
        rw [Set.mem_ofPred_eq, isLocalMax_circle_exp_iff, hheight] at hz
        exact ⟨t, (K'.toParametrizedKnot_exp t).symm, hz⟩
    rw [himg]
    exact (K'.toParametrizedKnot.injective'.encard_image _).symm

/-- **The bridge number by local maxima of linear functions.**  The bridge number of the
periodic curve of a map `k` of the circle is the least number of local maxima of `ℓ ∘ k'`, over
the maps `k'` of the circle of the knot type of `k` and the linear functions `ℓ ≠ 0`. -/
theorem iInf_encard_isLocalMax_eq_bridgeNumber (k : ParametrizedKnot) :
    (⨅ (k' : ParametrizedKnot) (_ : KnotType.mk k' = KnotType.mk k)
      (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (_ : ℓ ≠ 0),
      {z : Circle | IsLocalMax (fun w => ℓ (k' w)) z}.encard) =
      (bridgeNumber k.toLink : ℕ∞) := by
  apply le_antisymm
  · obtain ⟨k', hiso, ℓ, hℓ, -, hcard⟩ := exists_encard_eq_bridgeNumber k.toLink
    have hmk : KnotType.mk k' = KnotType.mk k :=
      KnotType.mk_eq_mk_iff.2 (ParametrizedKnot.toLink_isotopicB_iff.1 hiso.symm)
    exact (iInf₂_le_of_le k' hmk (iInf₂_le ℓ hℓ)).trans hcard.le
  · refine le_iInf₂ fun k' hk' => le_iInf₂ fun ℓ hℓ => ?_
    have hiso : k'.toLink.IsotopicB k.toLink :=
      ParametrizedKnot.toLink_isotopicB_iff.2 (KnotType.mk_eq_mk_iff.1 hk')
    rw [← bridgeNumber_eq_of_isotopic hiso]
    exact bridgeNumber_toLink_le_encard k' hℓ

/-- **The bridge number by local maxima of Morse functions.**  In the formula
`Knot.iInf_encard_isLocalMax_eq_bridgeNumber` the maps `k'` and the linear functions `ℓ` may be
restricted to those for which `ℓ ∘ k'` has only non-degenerate critical points. -/
theorem iInf_encard_isLocalMax_morse_eq_bridgeNumber (k : ParametrizedKnot) :
    (⨅ (k' : ParametrizedKnot) (_ : KnotType.mk k' = KnotType.mk k)
      (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (_ : ℓ ≠ 0)
      (_ : ∀ t, deriv (fun s => ℓ (k' (Circle.exp s))) t = 0 →
        deriv (deriv fun s => ℓ (k' (Circle.exp s))) t ≠ 0),
      {z : Circle | IsLocalMax (fun w => ℓ (k' w)) z}.encard) =
      (bridgeNumber k.toLink : ℕ∞) := by
  apply le_antisymm
  · obtain ⟨k', hiso, ℓ, hℓ, hM, hcard⟩ := exists_encard_eq_bridgeNumber k.toLink
    have hmk : KnotType.mk k' = KnotType.mk k :=
      KnotType.mk_eq_mk_iff.2 (ParametrizedKnot.toLink_isotopicB_iff.1 hiso.symm)
    exact (iInf₂_le_of_le k' hmk (iInf₂_le_of_le ℓ hℓ (iInf_le _ hM))).trans hcard.le
  · rw [← iInf_encard_isLocalMax_eq_bridgeNumber k]
    exact iInf₂_mono fun k' _ => iInf₂_mono fun ℓ _ => le_iInf fun _ => le_rfl

/-- The map `t ↦ e^{it}` takes infinitely many values: the circle is infinite. -/
theorem infinite_univ_circle : (Set.univ : Set Circle).Infinite :=
  ((Set.Ico_infinite Real.two_pi_pos).image injOn_circle_exp).mono (Set.subset_univ _)

/-- A constant function on the circle has infinitely many local maxima. -/
theorem encard_isLocalMax_const (c : ℝ) :
    {z : Circle | IsLocalMax (fun _ : Circle => c) z}.encard = ⊤ := by
  have h : {z : Circle | IsLocalMax (fun _ : Circle => c) z} = Set.univ :=
    Set.eq_univ_of_forall fun z => Filter.Eventually.of_forall fun _ => le_rfl
  rw [h, Set.encard_eq_top_iff]
  exact infinite_univ_circle

/-- For the type of the plane circle the least number of local maxima is `1`. -/
theorem iInf_encard_isLocalMax_unknot :
    (⨅ (k : ParametrizedKnot) (_ : KnotType.mk k = KnotType.unknot)
      (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (_ : ℓ ≠ 0),
      {z : Circle | IsLocalMax (fun w => ℓ (k w)) z}.encard) = 1 := by
  have h := iInf_encard_isLocalMax_eq_bridgeNumber ParametrizedKnot.standardCircle
  rw [← toParametrizedKnot_unknot, Link.toParametrizedKnot_toLink, bridgeNumber_unknot,
    toParametrizedKnot_unknot] at h
  exact h

/-- For the type of the trefoil the least number of local maxima is `2`. -/
theorem iInf_encard_isLocalMax_trefoil :
    (⨅ (k : ParametrizedKnot) (_ : KnotType.mk k = KnotType.mk ParametrizedKnot.trefoil)
      (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (_ : ℓ ≠ 0),
      {z : Circle | IsLocalMax (fun w => ℓ (k w)) z}.encard) = 2 := by
  have h := iInf_encard_isLocalMax_eq_bridgeNumber ParametrizedKnot.trefoil
  rw [← toParametrizedKnot_leftTrefoil, Link.toParametrizedKnot_toLink, bridgeNumber_leftTrefoil,
    toParametrizedKnot_leftTrefoil] at h
  exact h

/-- A knot given as a map of the circle is continuous on the circle. -/
theorem continuous_parametrizedKnot (k : ParametrizedKnot) : Continuous k :=
  (isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
    Circle.exp_surjective).continuous_iff.2 k.contDiff'.continuous

/-- A continuous function on the circle has at least two local extrema: a greatest and a least
value at two points, or infinitely many when it is constant. -/
theorem two_le_encard_isLocalMax_or_isLocalMin {F : Circle → ℝ} (hF : Continuous F) :
    2 ≤ {z : Circle | IsLocalMax F z ∨ IsLocalMin F z}.encard := by
  obtain ⟨z₁, -, h₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF.continuousOn
  obtain ⟨z₂, -, h₂⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hF.continuousOn
  have hmax : ∀ w, F w ≤ F z₁ := fun w => isMaxOn_iff.1 h₁ w (Set.mem_univ w)
  have hmin : ∀ w, F z₂ ≤ F w := fun w => isMinOn_iff.1 h₂ w (Set.mem_univ w)
  by_cases h : z₁ = z₂
  · have hconst : ∀ z, F z = F z₁ := fun z => le_antisymm (hmax z) (h ▸ hmin z)
    have huniv : {z : Circle | IsLocalMax F z ∨ IsLocalMin F z} = Set.univ :=
      Set.eq_univ_of_forall fun z =>
        Or.inl (Filter.Eventually.of_forall fun w => by rw [hconst w, hconst z])
    rw [huniv, Set.encard_eq_top_iff.2 infinite_univ_circle]
    exact le_top
  · have hsub : {z₁, z₂} ⊆ {z : Circle | IsLocalMax F z ∨ IsLocalMin F z} := by
      rintro z (rfl | rfl)
      · exact Or.inl (Filter.Eventually.of_forall hmax)
      · exact Or.inr (Filter.Eventually.of_forall hmin)
    rw [← Set.encard_pair h]
    exact Set.encard_le_encard hsub

/-- The angles at which a linear function on a knot has a local maximum are infinitely many:
they are counted with the period. -/
theorem encard_isLocalMax_angle (k : ParametrizedKnot) (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) :
    {t : ℝ | IsLocalMax (fun s => ℓ (k (Circle.exp s))) t}.encard = ⊤ := by
  have hc : Continuous fun s : ℝ => ℓ (k (Circle.exp s)) :=
    (LinearMap.continuous_of_finiteDimensional ℓ).comp k.contDiff'.continuous
  have hp : Function.Periodic (fun s : ℝ => ℓ (k (Circle.exp s))) (2 * Real.pi) := fun t => by
    show ℓ (k (Circle.exp (t + 2 * Real.pi))) = ℓ (k (Circle.exp t))
    rw [Circle.periodic_exp t]
  obtain ⟨t₀, -, hmax⟩ := NondegenerateCritical.exists_forall_le_of_periodic hc
    Real.two_pi_pos hp 0
  rw [Set.encard_eq_top_iff]
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℤ => t₀ + n * (2 * Real.pi))
    (fun m n hmn => ?_) fun n => Filter.Eventually.of_forall fun s => ?_
  · have h1 : (m : ℝ) * (2 * Real.pi) = n * (2 * Real.pi) := add_left_cancel hmn
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' h1
  · show ℓ (k (Circle.exp s)) ≤ ℓ (k (Circle.exp (t₀ + n * (2 * Real.pi))))
    have h2 : ℓ (k (Circle.exp (t₀ + n * (2 * Real.pi)))) = ℓ (k (Circle.exp t₀)) :=
      hp.int_mul n t₀
    rw [h2]
    exact hmax s

end Knot
