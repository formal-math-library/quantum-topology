/-
The theory with a class of four points is homogeneous.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.DeligneMumfordLaws
import Canon.Lemmas.FurtherTheory.UnitalCohFT.FourPointTheory
import Canon.Lemmas.Supplements.UnitalCohFT.PushForward

/-!
# The theory with a class of four points is homogeneous

If the last point carries the hyperplane class, the push-forward of the class of four points by
forgetting it is the integral of the product of the other vectors, each without its part of degree
at least two.  So the theory is homogeneous, with the hyperplane class as the value of the Euler
field.

## Main results

* `exists_pointClass`: the class of a point of `M̄(0, 4)`.
* `isPushforward_fourPointClass`: the push-forward.
* `exists_isHomogeneous_root`: a homogeneous theory in which the push-forward is not zero.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon
open Finset

noncomputable section

namespace FurtherTheory.CohFT

open ProjectiveSpaceRing

variable {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford) {g n : ℕ}

include hM in
/-- Push-forward by forgetting the last point commutes with forgetting another. -/
theorem isPushforward_forgetAt (h : 2 < 2 * g + n) (h' : 2 < 2 * g + (n + 1)) (i : Fin (n + 1))
    {α : ComplexCohomology (M.space g (n + 1))} {β : ComplexCohomology (M.space g n)}
    (hβ : IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β) :
    IsPushforward (M.forget h') (M.integral g (n + 2)) (M.integral g (n + 1))
      (ComplexCohomology.pullback (forgetAt M h' i.castSucc) α)
      (ComplexCohomology.pullback (forgetAt M h i) β) := by
  let c := (Fin.cycleIcc i (Fin.last n))⁻¹
  have h1 := IsPushforward.pullback_of_inverse (relabel_comp_inv c)
    (integral_pullback_relabel hM h' c)
    (IsPushforward.comp_of_integral_eq (integral_pullback_relabel hM (n := n + 2) (by omega)
      (extendPerm c)) ((forgetFacts_of_isDeligneMumford hM).baseChange g n h h' α β hβ))
  rw [forget_comp_relabel_extendPerm hM h', ← ContinuousMap.comp_assoc, relabel_comp_inv,
    ContinuousMap.id_comp, singularCohomologyRingMap_map, singularCohomologyRingMap_map,
    forgetPenultimate, ContinuousMap.comp_assoc, relabel_hom_comp,
    swap_mul_extendPerm_cycleIcc_inv] at h1
  exact h1

include hM in
/-- **The push-forward of the class with the hyperplane class at the last point.** -/
theorem isPushforward_fourPointClass {p : ComplexCohomology (M.space 0 4)}
    (hp : M.integral 0 4 p = 1) (h : 2 < 2 * 0 + n) (v : Fin n → ProjectiveSpaceRing 3 0) :
    IsPushforward (M.forget h) (M.integral 0 (n + 1)) (M.integral 0 n)
      (fourPointClass M (coeff 3 0) (coeff 3 1) p (n + 1) (Fin.snoc v (root 3 0)))
      (integral 3 0 (∏ i, truncation (v i)) • 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases (show 2 ≤ n by omega).eq_or_lt with rfl | hn
    · have := subsingleton_space_zero_three hM
      obtain ⟨pt⟩ := nonempty_space_zero_three hM
      intro γ
      have h3 : integral 3 0 (∏ i, truncation (v i)) = ∏ i, coeff 3 1 (v i) := by
        rw [integral_prod_truncation, coeff_prod_three]
      rw [eq_valueAt_smul_one pt γ, fourPointClass_four, h3, Fin.prod_univ_castSucc (n := 3)]
      have h1 := coeff_root_pow (n := 3) (k := 1) (by norm_num) 1
      rw [pow_one, if_pos rfl] at h1
      simp only [Fin.snoc_castSucc, Fin.snoc_last, h1, map_smul, map_one, smul_mul_smul_comm,
        mul_one, hp, (integralFacts_of_isDeligneMumford hM).integral_one]
    · have h' : 2 < 2 * 0 + n := by omega
      have hc : ((n + 1 : ℕ) : ℂ) - 3 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega))
      have key : IsPushforward (M.forget h) (M.integral 0 (n + 2)) (M.integral 0 (n + 1))
          ((((n + 1 : ℕ) : ℂ) - 3) • fourPointClass M (coeff 3 0) (coeff 3 1) p (n + 2)
            (Fin.snoc v (root 3 0)))
          ((((n + 1 : ℕ) : ℂ) - 3) • integral 3 0 (∏ i, truncation (v i)) • 1) := by
        have h0 := coeff_root_pow (n := 3) (k := 0) (by norm_num) 1
        rw [pow_one, if_neg zero_ne_one] at h0
        rw [smul_fourPointClass _ _ _ h, Fin.sum_univ_castSucc, Fin.snoc_last, h0, zero_smul,
          add_zero, smul_smul, integral_prod_truncation, sub_three_mul_coeff_prod, sum_smul]
        refine StableMappingClass.IsPushforward.sum fun i _ => ?_
        have e := StableMappingClass.IsPushforward.smul (coeff 3 0 (v i))
          (isPushforward_forgetAt hM h' h i (ih h' (i.removeNth v)))
        rw [map_smul, map_one, integral_prod_truncation, smul_smul] at e
        rw [Fin.snoc_castSucc, show i.castSucc.removeNth (Fin.snoc (α := fun _ =>
          ProjectiveSpaceRing 3 0) v (root 3 0)) = Fin.snoc (i.removeNth v) (root 3 0) from
            funext fun k => by refine Fin.lastCases ?_ (fun k => ?_) k <;> simp [Fin.removeNth]]
        exact e
      have := StableMappingClass.IsPushforward.smul (((n + 1 : ℕ) : ℂ) - 3)⁻¹ key
      rwa [smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, one_smul] at this

/-- The class has the degree of the class of a point. -/
theorem halfDegree_fourPointClass {p : ComplexCohomology (M.space 0 4)}
    (hp : ComplexCohomology.halfDegree _ p = p) {A : Type} [CommRing A] [Algebra ℂ A]
    {u f : A →ₗ[ℂ] ℂ} (v : Fin n → A) :
    ComplexCohomology.halfDegree _ (fourPointClass M u f p n v) = fourPointClass M u f p n v := by
  induction n with
  | zero => simp [fourPointClass_of_lt]
  | succ n ih =>
    rcases lt_trichotomy n 3 with hn | rfl | hn
    · simp [fourPointClass_of_lt _ _ _ (show n + 1 < 4 by omega)]
    · rw [fourPointClass_four, map_smul, hp]
    · have hn' : 2 < 2 * 0 + n := by omega
      have hc : (n : ℂ) - 3 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hn.ne')
      refine smul_right_injective _ hc ?_
      show ((n : ℂ) - 3) • _ = ((n : ℂ) - 3) • _
      rw [← map_smul, smul_fourPointClass _ _ _ hn', map_sum]
      exact sum_congr rfl fun j _ => by rw [map_smul, halfDegree_pullback, ih]

include hM in
/-- The push-forward of a number is zero. -/
theorem isPushforward_smul_one (h : 2 < 2 * g + n) (c : ℂ) :
    IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) (c • 1) 0 := fun γ => by
  rw [zero_mul, map_zero, smul_mul_assoc, one_mul, map_smul, integral_pullback_forget hM,
    smul_zero]

include hM in
/-- **The class of a point of `M(0, 4)`**, the mean of the cotangent classes. -/
theorem exists_pointClass : ∃ p : ComplexCohomology (M.space 0 4),
    (∀ σ : Equiv.Perm (Fin 4), ComplexCohomology.pullback (M.relabel (g := 0) σ).hom p = p) ∧
    (∀ e : Fin 2 ⊕ Fin 2 ≃ Fin 4,
      ComplexCohomology.pullback (labelGlue M (Nat.add_zero 0) e) p = 0) ∧
    M.integral 0 4 p = 1 ∧ ComplexCohomology.halfDegree _ p = p := by
  have hr := (psiGluingFacts_of_isDeligneMumford hM).relabel 0 4 (by norm_num)
  have hi : ∀ i : Fin 4, M.integral 0 4 (M.psiClass i) = 1 := fun i => by
    have h := hr (Equiv.swap 0 i) 0
    rw [Equiv.symm_swap, Equiv.swap_apply_left] at h
    rw [← h, integral_pullback_relabel hM (by norm_num), hM.integral_psiClass_zero_four]
  refine ⟨(4 : ℂ)⁻¹ • ∑ i, M.psiClass i, fun σ => ?_, fun e => ?_, ?_, ?_⟩
  · rw [map_smul, map_sum, sum_congr rfl fun i _ => hr σ i, Equiv.sum_comp σ.symm M.psiClass]
  · have := subsingleton_space_zero_three hM
    have := subsingleton_singularCohomology_of_subsingleton (R := ℂ) (A := ℂ)
      (X := M.space 0 (2 + 1) × M.space 0 (2 + 1)) two_ne_zero
    rw [map_smul, map_sum, sum_eq_zero fun i _ => ?_, smul_zero]
    obtain ⟨a, ha⟩ := IsPureDegree.pullback (labelGlue M (Nat.add_zero 0) e)
      (⟨_, rfl⟩ : IsPureDegree 2 (M.psiClass (g := 0) i))
    rw [ha, Subsingleton.elim a 0, map_zero]
  · rw [map_smul, map_sum, sum_congr rfl fun i _ => hi i]
    simp
  · rw [map_smul, map_sum]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [psiClass, ComplexCohomology.halfDegree, ComplexCohomology.of, DirectSum.toModule_lof]
    simp [ComplexCohomology.of]

variable {F : UnitalCohFT M (ProjectiveSpaceRing 3 0)}
  (hη : ∀ a b, F.pairing a b = integral 3 0 (a * b)) {p : ComplexCohomology (M.space 0 4)}
  (hp : ∀ σ : Equiv.Perm (Fin 4), ComplexCohomology.pullback (M.relabel (g := 0) σ).hom p = p)
  (hp0 : ∀ e : Fin 2 ⊕ Fin 2 ≃ Fin 4,
    ComplexCohomology.pullback (labelGlue M (Nat.add_zero 0) e) p = 0)
  {χ : ProjectiveSpaceRing 3 0} (hχ : coeff 3 0 χ = 0) (hχ' : coeff 3 1 χ = 0)
  (h1 : F.unit = 1) (hF : ∀ {g n : ℕ}, 2 < 2 * g + n →
    ∀ v : Fin n → ProjectiveSpaceRing 3 0, F.omega g n v = integral 3 0 (χ ^ g * ∏ i, v i) • 1)

/-- **The theory with a class of four points is homogeneous** for the Euler field with the
hyperplane class as its value. -/
theorem isHomogeneous_fourPointTheory (hp1 : M.integral 0 4 p = 1)
    (hp2 : ComplexCohomology.halfDegree _ p = p) :
    (fourPointTheory hM hη hp hp0 hχ hχ' h1 hF).IsHomogeneous (truncation - 1) (-1) (root 3 0) := by
  refine Supplements.isHomogeneous_iff_isPushforward.2 fun g n h v => ?_
  have hz := isPushforward_smul_one hM h (integral 3 0 (χ ^ g * ∏ i,
    Fin.snoc (α := fun _ => ProjectiveSpaceRing 3 0) v (root 3 0) i))
  rw [← hF (by omega)] at hz
  rcases g with - | g
  · have key := StableMappingClass.IsPushforward.add hz (isPushforward_fourPointClass hM hp1 h v)
    have ho : ∀ w, (fourPointTheory hM hη hp hp0 hχ hχ' h1 hF).omega 0 n w =
        integral 3 0 (∏ i, w i) • 1 + fourPointClass M (coeff 3 0) (coeff 3 1) p n w := fun w => by
      rw [← one_mul (∏ i, w i), ← pow_zero χ, ← hF h]
      rfl
    have hw : ∀ i, fourPointClass M (coeff 3 0) (coeff 3 1) p n
        (Function.update v i ((truncation - 1) (v i))) = 0 := fun i =>
      fourPointClass_eq_zero (i := i)
        ((congrArg _ (Function.update_self ..)).trans (coeff_truncation_sub _).1)
        ((congrArg _ (Function.update_self ..)).trans (coeff_truncation_sub _).2)
    convert key using 1
    · rfl
    · rw [ho v, sum_congr rfl fun i _ => (ho _).trans (congrArg _ (hw i)), map_add,
        halfDegree_smul_one, halfDegree_fourPointClass hp2, prod_truncation, map_add, map_sum,
        zero_add, zero_add, add_smul, sum_smul]
      simp only [add_zero]
      rw [Nat.cast_zero, zero_sub, neg_mul_neg, one_mul, one_smul]
      rw [add_right_comm, add_sub_cancel_right]
      rfl
  · have ho : ∀ w, (fourPointTheory hM hη hp hp0 hχ hχ' h1 hF).omega (g + 1) n w =
        integral 3 0 (χ ^ (g + 1) * ∏ i, w i) • 1 := fun w => (add_zero _).trans (hF h w)
    have hw : ∀ i, integral 3 0 (χ ^ (g + 1) *
        ∏ j, Function.update v i ((truncation - 1) (v i)) j) •
          (1 : ComplexCohomology (M.space (g + 1) n)) = 0 := fun i => by
      have h0 : χ * (truncation - 1) (v i) = 0 :=
        mul_eq_zero_of_coeff hχ hχ' (coeff_truncation_sub _).1 (coeff_truncation_sub _).2
      have h2 : χ ^ (g + 1) * ∏ j, Function.update v i ((truncation - 1) (v i)) j = 0 := by
        rw [prod_update_of_mem (mem_univ i)]
        linear_combination χ ^ g * (∏ j ∈ univ \ {i}, v j) * h0
      rw [h2, LinearMap.map_zero, zero_smul]
    have hg : (((g + 1 : ℕ) : ℂ) - 1) • integral 3 0 (χ ^ (g + 1) * ∏ i, v i) = 0 := by
      rcases g with - | g
      · simp
      · have h0 : χ ^ (g + 1 + 1) * ∏ i, v i = 0 := by
          linear_combination χ ^ g * (∏ i, v i) * mul_eq_zero_of_coeff hχ hχ' hχ hχ'
        rw [h0, map_zero, smul_zero]
    convert hz using 1
    · exact add_zero _
    · rw [ho v, sum_eq_zero fun i _ => (ho _).trans (hw i), halfDegree_smul_one, add_zero,
        sub_zero, mul_neg_one, neg_smul, ← smul_assoc, hg, zero_smul, neg_zero]

include hM hη h1 hF in
/-- **A homogeneous theory with a non-zero value of the Euler field**: on the cohomology of
projective three-space, with the hyperplane class `x` as the value, `x³` of integral one and a class
of four points with value one at `x`. -/
theorem exists_isHomogeneous_root {r : ℕ} (b : Module.Basis (Fin r) ℂ (ProjectiveSpaceRing 3 0))
    (hb : χ = ∑ i, b i * F.pairing.dualBasis F.pairing_nondegenerate b i) :
    ∃ (F' : UnitalCohFT M (ProjectiveSpaceRing 3 0)) (μ : Module.End ℂ (ProjectiveSpaceRing 3 0)),
      F'.IsHomogeneous μ (-1) (root 3 0) ∧ μ (root 3 0) = 0 ∧
      M.integral 0 3 (F'.omega 0 3 fun _ => root 3 0) = 1 ∧
      M.integral 0 4 (F'.omega 0 4 fun _ => root 3 0) = 1 := by
  obtain ⟨p, hp, hp0, hp1, hp2⟩ := exists_pointClass hM
  have hχ := coeff_eulerClass hη b
  rw [← hb] at hχ
  refine ⟨fourPointTheory hM hη hp hp0 hχ.1 hχ.2 h1 hF, truncation - 1,
    isHomogeneous_fourPointTheory hM hη hp hp0 hχ.1 hχ.2 h1 hF hp1 hp2,
    sub_eq_zero.2 truncation_root, ?_, ?_⟩
  · refine (congrArg _ ((add_zero _).trans (hF (by norm_num) _))).trans ?_
    rw [map_smul, (integralFacts_of_isDeligneMumford hM).integral_one, pow_zero, one_mul,
      prod_const, card_univ, Fintype.card_fin, integral_root_pow (by norm_num), if_pos rfl,
      one_smul]
  · show M.integral 0 4 (F.omega 0 4 (fun _ => root 3 0) +
      fourPointClass M (coeff 3 0) (coeff 3 1) p 4 fun _ => root 3 0) = 1
    have hx := coeff_root_pow (n := 3) (k := 1) (by norm_num) 1
    rw [pow_one, if_pos rfl] at hx
    rw [hF (by norm_num), fourPointClass_four, pow_zero, one_mul, prod_const, prod_const,
      card_univ, Fintype.card_fin, integral_root_pow (by norm_num), if_neg (by norm_num),
      zero_smul, zero_add, hx, one_pow, one_smul, hp1]

end FurtherTheory.CohFT
