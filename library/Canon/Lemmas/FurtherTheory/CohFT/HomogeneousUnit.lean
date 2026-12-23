/-
The weights of the unit and of the pairing in a homogeneous theory.
-/
import Canon.AlgebraicGeometry.Moduli.UnitalCohFT
import Canon.Lemmas.Supplements.UnitalCohFT.PushForward
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Assembly
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Multiplicity.PsiScalar
import Canon.Lemmas.StableMappingClass.Recon.Bridge.ForgetData

/-!
# The unit and the pairing of a homogeneous cohomological field theory

On the Deligne–Mumford spaces the equations of homogeneity at `(g, n)` and at `(g, n + 1)`, the
new vector being the flat unit, differ by `Ω_{g,n+1}(v, μ 1)` alone, as pushing forward by
forgetting one point commutes with forgetting another.  So `μ 1 = 0`, and then the equation at
three points is the invariance of `η` of weight `δ`.

## Main results

* `FurtherTheory.CohFT.operator_unit_eq_zero`: `μ 1 = 0`.
* `FurtherTheory.CohFT.pairing_operator_add`: `η(μ x, y) + η(x, μ y) = δ η(x, y)`.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli
  StableMappingClass.Recon

noncomputable section

namespace FurtherTheory.CohFT

/-- Half the degree commutes with pullback. -/
theorem halfDegree_pullback {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (a : ComplexCohomology Y) :
    ComplexCohomology.halfDegree X (ComplexCohomology.pullback f a) =
      ComplexCohomology.pullback f (ComplexCohomology.halfDegree Y a) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | of k a =>
    rw [ComplexCohomology.pullback, singularCohomologyRingMap_of, ← DirectSum.lof_eq_of ℂ,
      ← DirectSum.lof_eq_of ℂ, ComplexCohomology.halfDegree, ComplexCohomology.halfDegree,
      DirectSum.toModule_lof, DirectSum.toModule_lof, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul]
    exact congrArg (((k : ℂ) / 2) • ·) (singularCohomologyRingMap_of ℂ f k a).symm

/-- Half the degree kills a multiple of the unit. -/
theorem halfDegree_smul_one {X : Type 1} [TopologicalSpace X] (c : ℂ) :
    ComplexCohomology.halfDegree X (c • (1 : ComplexCohomology X)) = 0 := by
  have h : ComplexCohomology.halfDegree X (ComplexCohomology.of 0 GradedMonoid.GOne.one) = 0 := by
    rw [ComplexCohomology.halfDegree, ComplexCohomology.of, DirectSum.toModule_lof]
    simp
  rw [map_smul]
  exact (congrArg (c • ·) h).trans (smul_zero c)

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : UnitalCohFT M V} {μ : Module.End ℂ V} {δ : ℂ} {r : V}

/-- The equation of homogeneity for a given push-forward. -/
theorem homogeneity_apply (hF : F.IsHomogeneous μ δ r) {g n : ℕ} (h : 2 < 2 * g + n)
    (v : Fin n → V) {β : ComplexCohomology (M.space g n)}
    (hβ : IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (F.omega g (n + 1) (Fin.snoc v r)) β) :
    ComplexCohomology.halfDegree (M.space g n) (F.omega g n v) + β =
      (((g : ℂ) - 1) * δ) • F.omega g n v +
        ∑ i, F.omega g n (Function.update v i (μ (v i))) :=
  (Supplements.isHomogeneous_iff_forall F μ δ r).1 hF g n h v β hβ

/-- The class with the unit and one more vector at the last two points. -/
theorem omega_snoc_unit_snoc (F : UnitalCohFT M V) {g n : ℕ} (h : 2 < 2 * g + (n + 1))
    (v : Fin n → V) (x : V) :
    F.omega g (n + 2) (Fin.snoc (Fin.snoc v F.unit) x) =
      ComplexCohomology.pullback (forgetPenultimate M h) (F.omega g (n + 1) (Fin.snoc v x)) := by
  rw [forgetPenultimate, ← singularCohomologyRingMap_map, ← F.omega_forget h,
    F.omega_relabel (by omega)]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · simp
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne] <;>
        simp [Fin.ext_iff] <;> omega

/-- **The unit direction.**  In a homogeneous theory on Deligne–Mumford data the classes vanish
when the image of the unit is at the last point. -/
theorem omega_snoc_operator_unit (hM : M.IsDeligneMumford) (hF : F.IsHomogeneous μ δ r) {g n : ℕ}
    (h : 2 < 2 * g + n) (v : Fin n → V) :
    F.omega g (n + 1) (Fin.snoc v (μ F.unit)) = 0 := by
  have h' : 2 < 2 * g + (n + 1) := by omega
  have hβ := Supplements.isHomogeneous_iff_isPushforward.1 hF g n h v
  have he := homogeneity_apply hF h v hβ
  have he' := homogeneity_apply hF h' (Fin.snoc v F.unit) (by
    rw [omega_snoc_unit_snoc F h']
    exact (forgetFacts_of_isDeligneMumford hM).baseChange g n h h' _ _ hβ)
  have hu : ∀ i : Fin n,
      F.omega g (n + 1) (Function.update (Fin.snoc v F.unit) i.castSucc (μ (v i))) =
        ComplexCohomology.pullback (M.forget h) (F.omega g n (Function.update v i (μ (v i)))) :=
    fun i => by rw [← Fin.snoc_update, F.omega_forget h]
  rw [F.omega_forget h, halfDegree_pullback, Fin.sum_univ_castSucc, Fin.snoc_last,
    Fin.update_snoc_last] at he'
  simp only [Fin.snoc_castSucc, hu] at he'
  rw [← map_add, he, map_add, map_smul, map_sum, ← add_assoc] at he'
  exact left_eq_add.1 he'

/-- **The unit has weight zero**: `μ 1 = 0`. -/
theorem operator_unit_eq_zero (hM : M.IsDeligneMumford) (hF : F.IsHomogeneous μ δ r) :
    μ F.unit = 0 := by
  obtain ⟨pt⟩ := nonempty_space_zero_three hM
  obtain ⟨p⟩ := nonempty_space M pt 0 1
  refine F.pairing_nondegenerate.2 _ fun y => ?_
  have h3 : 2 < 2 * 0 + 3 := by omega
  have h := omega_snoc_operator_unit hM hF (g := 0) h3 ![y, F.unit, F.unit]
  have e : (Fin.snoc ![y, F.unit, F.unit] (μ F.unit) : Fin 4 → V) =
      Fin.snoc ![y, μ F.unit, F.unit] F.unit ∘ ⇑(Equiv.swap (1 : Fin 4) 3) := by
    funext j
    fin_cases j <;> simp [Fin.snoc, Equiv.swap_apply_def]
    rfl
  rw [e, ← F.omega_relabel (by omega), F.omega_forget h3, F.omega_three, map_smul, map_one,
    map_smul, map_one] at h
  have h1 := congrArg (ComplexCohomology.valueAt p) h
  rw [map_smul, valueAt_unit, map_zero, smul_eq_mul, mul_one] at h1
  exact h1

/-- **The pairing has weight `δ`**: `η(μ x, y) + η(x, μ y) = δ η(x, y)`. -/
theorem pairing_operator_add (hM : M.IsDeligneMumford) (hF : F.IsHomogeneous μ δ r) (x y : V) :
    F.pairing (μ x) y + F.pairing x (μ y) = δ * F.pairing x y := by
  have hsub := subsingleton_space_zero_three hM
  obtain ⟨pt⟩ := nonempty_space_zero_three hM
  have h3 : 2 < 2 * 0 + 3 := by omega
  have he := homogeneity_apply hF h3 ![x, y, F.unit] (β := 0) fun γ => by
    have e : (Fin.snoc ![x, y, F.unit] r : Fin 4 → V) =
        Fin.snoc ![x, y, r] F.unit ∘ ⇑(Equiv.swap (2 : Fin 4) 3) := by
      funext j
      fin_cases j <;> simp [Fin.snoc, Equiv.swap_apply_def]
      rfl
    rw [zero_mul, map_zero, e, ← F.omega_relabel (by omega), F.omega_forget h3,
      eq_valueAt_smul_one pt γ, eq_valueAt_smul_one pt (F.omega 0 3 ![x, y, r]), map_smul,
      map_smul, map_smul, map_one, map_one, smul_mul_assoc, one_mul, map_smul, map_smul]
    have h0 : M.integral 0 4 1 = 0 :=
      (integralFacts_of_isDeligneMumford hM).integral_of 0 4 (by omega) 0
        GradedMonoid.GOne.one (by norm_num)
    simp [h0]
  have hz : F.omega 0 3 (Function.update ![x, y, F.unit] 2 0) = 0 :=
    (F.omega 0 3).map_coord_zero 2 (Function.update_self _ _ _)
  have e0 : Function.update ![x, y, F.unit] 0 (μ x) = ![μ x, y, F.unit] := by
    funext j; fin_cases j <;> simp
  have e1 : Function.update ![x, y, F.unit] 1 (μ y) = ![x, μ y, F.unit] := by
    funext j; fin_cases j <;> simp
  rw [F.omega_three, halfDegree_smul_one, Fin.sum_univ_three] at he
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    operator_unit_eq_zero hM hF, hz, e0, e1, F.omega_three] at he
  have h1 := congrArg (ComplexCohomology.valueAt pt) he
  simp only [map_add, map_zero, map_smul, valueAt_unit, smul_eq_mul, mul_one, Nat.cast_zero,
    add_zero] at h1
  linear_combination -h1

end FurtherTheory.CohFT
