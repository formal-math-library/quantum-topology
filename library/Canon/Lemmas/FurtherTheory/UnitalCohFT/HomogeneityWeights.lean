/-
The weights of the basic objects of a homogeneous cohomological field theory.
-/
import Canon.AlgebraicGeometry.Moduli.UnitalCohFT
import Canon.Lemmas.AlgebraicGeometry.Moduli.SemisimpleTheory
import Canon.Lemmas.FurtherTheory.CohFT.HomogeneousUnit
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Values
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Multiplicity.PsiScalar
import Canon.Lemmas.StableMappingClass.Recon.Givental.PsiIntegral

/-!
# Weights in a homogeneous theory

Over the Deligne–Mumford spaces the equation of homogeneity on `M(0, 3)`, with the weights of
the unit and of the pairing, gives that of the product: it is zero up to the push-forward of the
four-point class with the Euler field's value inserted.

## Main results

* `pairing_mul_defect`: the product has weight `0` up to its derivative along the Euler field.
* `apply_mul`, `apply_eulerClass`: a derivation, with the Euler class of weight `δ`, when the
  Euler field's value is a multiple of the unit.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli
open StableMappingClass.Recon

noncomputable section

namespace FurtherTheory.CohFT

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : UnitalCohFT M V}

/-- A number times the unit has degree zero. -/
theorem isPureDegree_smul_one {X : Type 1} [TopologicalSpace X] (c : ℂ) :
    IsPureDegree 0 (c • (1 : ComplexCohomology X)) := by
  obtain ⟨a, ha⟩ := isPureDegree_one (X := X)
  exact ⟨c • a, by rw [ha, map_smul]⟩

/-- Numbers are read at a point. -/
theorem smul_one_injective {X : Type 1} [TopologicalSpace X] [Nonempty X] {a b : ℂ}
    (h : a • (1 : ComplexCohomology X) = b • 1) : a = b := by
  obtain ⟨x⟩ := ‹Nonempty X›
  simpa [valueAt_unit] using congrArg (ComplexCohomology.valueAt x) h

/-- The three-point classes are the numbers `η(u · w, x)`. -/
theorem omega_three_eq (hM : M.IsDeligneMumford) (F : UnitalCohFT M V) (u w x : V) :
    F.omega 0 3 ![u, w, x] = F.pairing (F.mul u w) x • 1 := by
  have H := intersectionFacts_of_isDeligneMumford hM
  have hp := H.pathConnectedSpace_zero_three
  have := H.subsingleton_zero_three
  rw [F.pairing_mul_eq, UnitalCohFT.threePoint, dif_pos hp, LinearMap.compMultilinearMap_apply]
  exact eq_valueAt_smul_one hp.nonempty.some _

/-- The three-point numbers do not depend on the order. -/
theorem omega_three_perm (hM : M.IsDeligneMumford) (F : UnitalCohFT M V) (v : Fin 3 → V)
    (σ : Equiv.Perm (Fin 3)) : F.omega 0 3 (v ∘ σ) = F.omega 0 3 v := by
  have hv : v = ![v 0, v 1, v 2] := funext fun i => by fin_cases i <;> rfl
  rw [← F.omega_relabel (by norm_num) σ v, hv, omega_three_eq hM, map_smul, map_one]

/-- The unit is a unit. -/
theorem mul_unit (hM : M.IsDeligneMumford) (F : UnitalCohFT M V) (u : V) :
    F.mul u F.unit = u := by
  have H := intersectionFacts_of_isDeligneMumford hM
  have hp := H.pathConnectedSpace_zero_three
  have : Nonempty (M.space 0 3) := hp.nonempty
  refine (F.pairing.toDual F.pairing_nondegenerate).injective (LinearMap.ext fun x => ?_)
  refine smul_one_injective (X := M.space 0 3) ?_
  show F.pairing (F.mul u F.unit) x • (1 : ComplexCohomology (M.space 0 3)) = F.pairing u x • 1
  rw [← omega_three_eq hM, ← F.omega_three, ← omega_three_perm hM F ![u, x, F.unit]
    (Equiv.swap 1 2)]
  congr 1
  funext i; fin_cases i <;> rfl

/-- The product is symmetric. -/
theorem mul_comm' (hM : M.IsDeligneMumford) (F : UnitalCohFT M V) (u w : V) :
    F.mul u w = F.mul w u := by
  have H := intersectionFacts_of_isDeligneMumford hM
  have : Nonempty (M.space 0 3) := H.pathConnectedSpace_zero_three.nonempty
  refine (F.pairing.toDual F.pairing_nondegenerate).injective (LinearMap.ext fun x => ?_)
  refine smul_one_injective (X := M.space 0 3) ?_
  show F.pairing (F.mul u w) x • (1 : ComplexCohomology (M.space 0 3)) =
    F.pairing (F.mul w u) x • 1
  rw [← omega_three_eq hM, ← omega_three_eq hM, ← omega_three_perm hM F ![w, u, x]
    (Equiv.swap 0 1)]
  congr 1
  funext i; fin_cases i <;> rfl

/-- A unit in the last of four places. -/
theorem omega_four_unit (hM : M.IsDeligneMumford) (F : UnitalCohFT M V) (u w x : V) :
    F.omega 0 4 ![u, w, x, F.unit] = F.pairing (F.mul u w) x • 1 := by
  have e : ![u, w, x, F.unit] = Fin.snoc (α := fun _ => V) ![u, w, x] F.unit :=
    funext fun i => by fin_cases i <;> rfl
  rw [e, F.omega_forget (by norm_num : 2 < 2 * 0 + 3), omega_three_eq hM, map_smul, map_one]

variable {μ : Module.End ℂ V} {δ : ℂ} {r : V}

/-- **The product has weight zero up to its derivative along the Euler field**, the push-forward
of the classes with that field's value inserted. -/
theorem pairing_mul_defect (hM : M.IsDeligneMumford) (hF : F.IsHomogeneous μ δ r) (u w x : V)
    {β : ComplexCohomology (M.space 0 3)}
    (hβ : IsPushforward (M.forget (by norm_num : 2 < 2 * 0 + 3)) (M.integral 0 4)
      (M.integral 0 3) (F.omega 0 4 ![u, w, x, r]) β) :
    β = F.pairing (F.mul (μ u) w + F.mul u (μ w) - μ (F.mul u w)) x • 1 := by
  have e : Fin.snoc (α := fun _ => V) ![u, w, x] r = ![u, w, x, r] :=
    funext fun i => by fin_cases i <;> rfl
  have he := homogeneity_apply hF (g := 0) (by norm_num) ![u, w, x] (by rw [e]; exact hβ)
  have e0 : Function.update ![u, w, x] 0 (μ u) = ![μ u, w, x] :=
    funext fun i => by fin_cases i <;> simp
  have e1 : Function.update ![u, w, x] 1 (μ w) = ![u, μ w, x] :=
    funext fun i => by fin_cases i <;> simp
  have e2 : Function.update ![u, w, x] 2 (μ x) = ![u, w, μ x] :=
    funext fun i => by fin_cases i <;> simp
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, e0, e1, e2] at he
  rw [omega_three_eq hM, omega_three_eq hM, omega_three_eq hM, omega_three_eq hM,
    halfDegree_smul_one, zero_add, smul_smul, ← add_smul, ← add_smul, ← add_smul] at he
  rw [he]
  congr 1
  have hη := pairing_operator_add hM hF (F.mul u w) x
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
  push_cast
  linear_combination hη

/-- The push-forward of four points with a multiple of the unit inserted is zero. -/
theorem isPushforward_zero_smul_unit (hM : M.IsDeligneMumford) (F : UnitalCohFT M V) (c : ℂ)
    {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V) :
    IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (F.omega g (n + 1) (Fin.snoc v (c • F.unit))) 0 := by
  have e : F.omega g (n + 1) (Fin.snoc v (c • F.unit)) =
      ComplexCohomology.pullback (M.forget h) (c • F.omega g n v) := by
    rw [map_smul, ← F.omega_forget h v, ← Fin.update_snoc_last (x := F.unit),
      MultilinearMap.map_update_smul, Fin.update_snoc_last]
  intro γ
  rw [e, ← map_mul, integral_pullback_forget hM h, zero_mul, map_zero]

/-- **The product has weight zero** when the Euler field's value is a multiple of the unit. -/
theorem apply_mul (hM : M.IsDeligneMumford) {c : ℂ} (hF : F.IsHomogeneous μ δ (c • F.unit))
    (u w : V) : μ (F.mul u w) = F.mul (μ u) w + F.mul u (μ w) := by
  have : Nonempty (M.space 0 3) :=
    (intersectionFacts_of_isDeligneMumford hM).pathConnectedSpace_zero_three.nonempty
  refine (F.pairing.toDual F.pairing_nondegenerate).injective (LinearMap.ext fun x => ?_)
  show F.pairing (μ (F.mul u w)) x = F.pairing (F.mul (μ u) w + F.mul u (μ w)) x
  have e : Fin.snoc (α := fun _ => V) ![u, w, x] (c • F.unit) = ![u, w, x, c • F.unit] :=
    funext fun i => by fin_cases i <;> rfl
  have h0 := pairing_mul_defect hM hF u w x (β := 0) (by
    rw [← e]; exact isPushforward_zero_smul_unit hM F c _ _)
  have h1 := smul_one_injective ((zero_smul ℂ _).trans h0)
  rw [map_sub, LinearMap.sub_apply] at h1
  linear_combination h1

/-- Multiplication by a vector. -/
def mulRight (F : UnitalCohFT M V) (x : V) : Module.End ℂ V :=
  (F.pairing.toDual F.pairing_nondegenerate).symm.toLinearMap.comp
    ({ toFun := fun v => F.threePoint.toLinearMap ![v, x, 0] (Fin.last 2)
       map_add' := fun a b => LinearMap.ext fun y => by
         have e : ∀ a, Function.update ![a, x, (0 : V)] (Fin.last 2) y =
             Function.update ![0, x, y] 0 a := fun a => by
           funext i; fin_cases i <;> simp [Function.update]
         simp only [MultilinearMap.toLinearMap_apply, LinearMap.add_apply, e,
           MultilinearMap.map_update_add]
       map_smul' := fun c a => LinearMap.ext fun y => by
         have e : ∀ a, Function.update ![a, x, (0 : V)] (Fin.last 2) y =
             Function.update ![0, x, y] 0 a := fun a => by
           funext i; fin_cases i <;> simp [Function.update]
         simp only [MultilinearMap.toLinearMap_apply, LinearMap.smul_apply, e,
           MultilinearMap.map_update_smul]
         rfl } : V →ₗ[ℂ] Module.Dual ℂ V)

/-- It is the product. -/
theorem mulRight_apply (F : UnitalCohFT M V) (x v : V) : mulRight F x v = F.mul v x := rfl

/-- The number `η(u · w, x)` is symmetric. -/
theorem pairing_mul_right_comm (hM : M.IsDeligneMumford) (F : UnitalCohFT M V) (u w x : V) :
    F.pairing (F.mul u w) x = F.pairing (F.mul u x) w := by
  have : Nonempty (M.space 0 3) :=
    (intersectionFacts_of_isDeligneMumford hM).pathConnectedSpace_zero_three.nonempty
  refine smul_one_injective (X := M.space 0 3) ?_
  rw [← omega_three_eq hM, ← omega_three_eq hM, ← omega_three_perm hM F ![u, w, x]
    (Equiv.swap 1 2)]
  congr 1
  funext i; fin_cases i <;> rfl

/-- The Euler class pairs with a vector to the trace of the multiplication by it. -/
theorem pairing_eulerClass (hM : M.IsDeligneMumford) (F : UnitalCohFT M V) {m : ℕ}
    (b : Module.Basis (Fin m) ℂ V) (y : V) :
    F.pairing (∑ i, F.mul (b i) (F.pairing.dualBasis F.pairing_nondegenerate b i)) y =
      LinearMap.trace ℂ V (mulRight F y) := by
  rw [map_sum, LinearMap.sum_apply, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, mulRight_apply]
  have hd : ∀ z, b.repr z i =
      F.pairing z (F.pairing.dualBasis F.pairing_nondegenerate b i) := fun z => by
    conv_rhs => rw [← b.sum_repr z]
    rw [map_sum, LinearMap.sum_apply, Fintype.sum_eq_single i]
    · rw [map_smul, LinearMap.smul_apply, F.pairing_isSymm.eq,
        LinearMap.BilinForm.apply_dualBasis_left, if_pos rfl, smul_eq_mul, mul_one]
    · intro j hj
      rw [map_smul, LinearMap.smul_apply, F.pairing_isSymm.eq,
        LinearMap.BilinForm.apply_dualBasis_left, if_neg hj, smul_zero]
  rw [hd, pairing_mul_right_comm hM]

/-- **The Euler class has weight `δ`**, as multiplication by `μ x` is the commutator of `μ` with
multiplication by `x` and so has trace zero. -/
theorem apply_eulerClass (hM : M.IsDeligneMumford) {c : ℂ}
    (hF : F.IsHomogeneous μ δ (c • F.unit)) {m : ℕ} (b : Module.Basis (Fin m) ℂ V) :
    μ (∑ i, F.mul (b i) (F.pairing.dualBasis F.pairing_nondegenerate b i)) =
      δ • ∑ i, F.mul (b i) (F.pairing.dualBasis F.pairing_nondegenerate b i) := by
  have : Nonempty (M.space 0 3) :=
    (intersectionFacts_of_isDeligneMumford hM).pathConnectedSpace_zero_three.nonempty
  set α := ∑ i, F.mul (b i) (F.pairing.dualBasis F.pairing_nondegenerate b i) with hα
  have hcomm : ∀ x, mulRight F (μ x) = μ * mulRight F x - mulRight F x * μ := fun x =>
    LinearMap.ext fun v => by
      simp only [LinearMap.sub_apply, Module.End.mul_apply, mulRight_apply, apply_mul hM hF v x]
      abel
  have hz : ∀ x, F.pairing α (μ x) = 0 := fun x => by
    rw [hα, pairing_eulerClass hM, hcomm, map_sub, LinearMap.trace_mul_comm, sub_self]
  refine (F.pairing.toDual F.pairing_nondegenerate).injective (LinearMap.ext fun x => ?_)
  show F.pairing (μ α) x = F.pairing (δ • α) x
  have h := pairing_operator_add hM hF α x
  rw [hz, add_zero] at h
  rw [h, map_smul, LinearMap.smul_apply, smul_eq_mul]

end FurtherTheory.CohFT

end
