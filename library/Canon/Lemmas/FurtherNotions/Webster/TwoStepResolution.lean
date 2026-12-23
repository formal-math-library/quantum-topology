import Canon.Lemmas.FloerLinks.Webster.Moves.ResolutionFunctors
import Canon.Lemmas.KTheory.IdemK0
import Canon.Lemmas.KhovanovStudies.WebsterCapValue.Heredity
import Canon.Lemmas.KhovanovStudies.WebsterDiagramExamples.FundamentalUnknotResolution
import Mathlib.RingTheory.Flat.Basic

/-!
# The resolution of a simple bimodule over a two-step algebra

Let `A` be the ground field and `B` a two-step algebra, with the idempotents `e` and `f` and the
arrows `a` and `b`. A module over `A ⊗ B` spanned by an element that `e` fixes and `a` kills is
resolved by the left ideals of `1 ⊗ e`, `1 ⊗ f`, `1 ⊗ e`, with right multiplications with
`1 ⊗ b` and `1 ⊗ a` as differentials.

## Main definitions

* `FurtherNotions.Webster.leftIdeal`: the graded left ideal of an idempotent.
* `FurtherNotions.Webster.twoStepComplex`: the complex.
-/

universe u

open CategoryTheory MulOpposite
open scoped TensorProduct

noncomputable section

namespace FurtherNotions.Webster

open KhovanovStudies.WebsterCapValue (TwoStep)

section Transport

variable {k A B : Type u} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- A two-step algebra carried along an isomorphism. -/
abbrev mapTwoStep (T : TwoStep k A) (θ : A ≃ₐ[k] B) : TwoStep k B where
  e := θ T.e
  f := θ T.f
  a := θ T.a
  b := θ T.b
  add_eq_one := by rw [← map_add, T.add_eq_one, map_one]
  e_e := by rw [← map_mul, T.e_e]
  e_f := by rw [← map_mul, T.e_f, map_zero]
  f_e := by rw [← map_mul, T.f_e, map_zero]
  a_e := by rw [← map_mul, T.a_e]
  f_a := by rw [← map_mul, T.f_a]
  b_f := by rw [← map_mul, T.b_f]
  e_b := by rw [← map_mul, T.e_b]
  b_a := by rw [← map_mul, T.b_a, map_zero]
  spans x := by
    obtain ⟨α, β, γ, δ, ε, h⟩ := T.spans (θ.symm x)
    refine ⟨α, β, γ, δ, ε, ?_⟩
    rw [← θ.apply_symm_apply x, h]
    simp only [map_add, map_smul, map_mul]
  indep α β h := T.indep α β (θ.injective (by
    simpa only [map_add, map_smul, map_mul, map_zero] using h))

/-- The tensor product with the ground field, as an algebra isomorphism `b ↦ 1 ⊗ b`. -/
def scalarTensorEquiv (hA : Function.Bijective (algebraMap k A)) : B ≃ₐ[k] A ⊗[k] B :=
  AlgEquiv.ofBijective Algebra.TensorProduct.includeRight
    ⟨Algebra.TensorProduct.includeRight_injective hA.1, fun z => by
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, map_zero _⟩
      | tmul a b =>
        obtain ⟨r, rfl⟩ := hA.2 a
        exact ⟨r • b, by
          rw [Algebra.TensorProduct.includeRight_apply, Algebra.algebraMap_eq_smul_one,
            TensorProduct.smul_tmul]⟩
      | add y z hy hz =>
        obtain ⟨b, rfl⟩ := hy
        obtain ⟨c, rfl⟩ := hz
        exact ⟨b + c, map_add _ b c⟩⟩

end Transport

section Ideal

variable {k A : Type u} [Field k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [GradedAlgebra 𝒜] {f g : A} (hf : f ∈ 𝒜 0) (hg : g ∈ 𝒜 0) (a b : ℤ)

/-- The left ideal of an element `f` of degree `0`, its elements fixed by `f` from the right, with
`f` in degree `a`. -/
def leftIdeal : GradedModuleCatB 𝒜 :=
  IdemModule.gradedModule 𝒜 (fun _ : Unit => a) (Matrix.of fun _ _ : Unit => f)
    (IdemModule.isHomog_single 𝒜 hf a)

/-- An element of the left ideal, as one of the algebra. -/
def idealVal : leftIdeal hf a →ₗ[A] A where
  toFun x := (show IdemModule.carrier (Matrix.of fun _ _ : Unit => f) from x).1 ()
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- It is fixed by `f` from the right. -/
theorem idealVal_mul (x : leftIdeal hf a) : idealVal hf a x * f = idealVal hf a x :=
  (Fintype.sum_unique (ι := Unit) fun u =>
    (show IdemModule.carrier (Matrix.of fun _ _ : Unit => f) from x).1 u * f).symm.trans
    (congrFun (IdemModule.mem_carrier.1
      (show IdemModule.carrier (Matrix.of fun _ _ : Unit => f) from x).2) ())

/-- It determines the element. -/
theorem idealVal_injective : Function.Injective (idealVal hf a) :=
  fun _ _ h => Subtype.ext (funext fun _ => h)

/-- Every element fixed by `f` from the right lies in the left ideal. -/
def idealElem (x : A) (hx : x * f = x) : leftIdeal hf a :=
  show IdemModule.carrier (Matrix.of fun _ _ : Unit => f) from
    ⟨fun _ => x, IdemModule.mem_carrier.2 (funext fun _ =>
      (Fintype.sum_unique (ι := Unit) fun _ => x * f).trans hx)⟩

/-- It is that element. -/
theorem idealVal_idealElem (x : A) (hx : x * f = x) : idealVal hf a (idealElem hf a x hx) = x :=
  rfl

/-- The degrees are those of the algebra, shifted. -/
theorem mem_deg_leftIdeal {n : ℤ} {x : leftIdeal hf a} :
    x ∈ (leftIdeal hf a).deg n ↔ idealVal hf a x ∈ 𝒜 (n - a) :=
  ⟨fun h => h (), fun h _ => h⟩

/-- Right multiplication with an element of the degree by which the generators differ. -/
def idealMul {r : A} (hr : r * g = r) (hrdeg : r ∈ 𝒜 (a - b)) : leftIdeal hf a ⟶ leftIdeal hg b :=
  GradedModuleCatB.ofLinearMap
    { toFun := fun x => idealElem hg b (idealVal hf a x * r) (by rw [mul_assoc, hr])
      map_add' := fun x y => idealVal_injective hg b (add_mul (idealVal hf a x) (idealVal hf a y) r)
      map_smul' := fun c x => idealVal_injective hg b (mul_assoc c (idealVal hf a x) r) }
    fun n x hx => (mem_deg_leftIdeal hg b).2 (by
      have h := SetLike.mul_mem_graded ((mem_deg_leftIdeal hf a).1 hx) hrdeg
      rwa [sub_add_sub_cancel] at h)

/-- Its value. -/
theorem idealVal_idealMul {r : A} (hr : r * g = r) (hrdeg : r ∈ 𝒜 (a - b)) (x : leftIdeal hf a) :
    idealVal hg b ((idealMul hf hg a b hr hrdeg).1 x) = idealVal hf a x * r :=
  rfl

end Ideal

section Complex

variable {k A : Type u} [Field k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [GradedAlgebra 𝒜] (T : TwoStep k A)

/-- The idempotents of the complex. -/
def stepIdem : ℤ → A
  | .ofNat 0 => T.e
  | .ofNat 1 => T.f
  | .ofNat 2 => T.e
  | _ => 0

/-- The degrees of the generators. -/
def stepDeg (d : ℤ) : ℤ → ℤ
  | .ofNat 1 => d
  | .ofNat 2 => d + d
  | _ => 0

/-- The arrows of the differentials. -/
def stepArrow : ℤ → A
  | .ofNat 0 => T.a
  | .ofNat 1 => T.b
  | _ => 0

omit [GradedAlgebra 𝒜] in
/-- The idempotents have degree `0`. -/
theorem stepIdem_mem (he : T.e ∈ 𝒜 0) (hf : T.f ∈ 𝒜 0) : ∀ q, stepIdem T q ∈ 𝒜 0
  | .ofNat 0 => he
  | .ofNat 1 => hf
  | .ofNat 2 => he
  | .ofNat (_ + 3) => zero_mem _
  | .negSucc _ => zero_mem _

/-- They are idempotents. -/
theorem stepIdem_mul_self : ∀ q, stepIdem T q * stepIdem T q = stepIdem T q
  | .ofNat 0 => T.e_e
  | .ofNat 1 => T.f_f
  | .ofNat 2 => T.e_e
  | .ofNat (_ + 3) => zero_mul _
  | .negSucc _ => zero_mul _

/-- The idempotents fix the arrows from the right. -/
theorem stepArrow_mul : ∀ q, stepArrow T q * stepIdem T q = stepArrow T q
  | .ofNat 0 => T.a_e
  | .ofNat 1 => T.b_f
  | .ofNat (_ + 2) => zero_mul _
  | .negSucc _ => zero_mul _

omit [GradedAlgebra 𝒜] in
/-- The degrees of the arrows are the differences of those of the generators. -/
theorem stepArrow_mem {d : ℤ} (ha : T.a ∈ 𝒜 d) (hb : T.b ∈ 𝒜 d) :
    ∀ q, stepArrow T q ∈ 𝒜 (stepDeg d (q + 1) - stepDeg d q)
  | .ofNat 0 => by
    show T.a ∈ 𝒜 (d - 0)
    rwa [sub_zero]
  | .ofNat 1 => by
    show T.b ∈ 𝒜 (d + d - d)
    rwa [add_sub_cancel_right]
  | .ofNat (_ + 2) => zero_mem _
  | .negSucc _ => zero_mem _

/-- Two arrows in a row give zero. -/
theorem stepArrow_mul_stepArrow : ∀ q, stepArrow T (q + 1) * stepArrow T q = 0
  | .ofNat 0 => T.b_a
  | .ofNat 1 => zero_mul _
  | .ofNat (_ + 2) => zero_mul _
  | .negSucc _ => mul_zero _

variable (he : T.e ∈ 𝒜 0) (hf : T.f ∈ 𝒜 0) {d : ℤ} (ha : T.a ∈ 𝒜 d) (hb : T.b ∈ 𝒜 d)

/-- The terms of the complex. -/
abbrev stepX (q : ℤ) : GradedModuleCatB 𝒜 :=
  leftIdeal (stepIdem_mem T he hf q) (stepDeg d q)

/-- The differentials of the complex. -/
abbrev stepD (q : ℤ) : stepX (d := d) T he hf (q + 1) ⟶
    stepX (d := d) T he hf q :=
  idealMul _ _ _ _ (stepArrow_mul T q) (stepArrow_mem T ha hb q)

/-- The complex `A e → A f → A e` of right multiplications with `b` and with `a`, in the degrees
`2`, `1`, `0`. -/
def twoStepComplex : ChainComplex (GradedModuleCatB 𝒜) ℤ :=
  ChainComplex.of (stepX (d := d) T he hf) (stepD T he hf ha hb) fun q =>
    GradedModuleCatB.hom_ext_apply fun x => idealVal_injective _ _ (by
      refine (mul_assoc (idealVal _ _ x) (stepArrow T (q + 1)) (stepArrow T q)).trans ?_
      rw [stepArrow_mul_stepArrow, mul_zero]
      rfl)

/-- An element of a term, as one of the algebra. -/
def stepVal (q : ℤ) : (twoStepComplex T he hf ha hb).X q →ₗ[A] A :=
  idealVal (stepIdem_mem T he hf q) (stepDeg d q)

/-- It is fixed by the idempotent of the term from the right. -/
theorem stepVal_mul (q : ℤ) (x : (twoStepComplex T he hf ha hb).X q) :
    stepVal T he hf ha hb q x * stepIdem T q = stepVal T he hf ha hb q x :=
  idealVal_mul (stepIdem_mem T he hf q) (stepDeg d q) x

/-- It determines the element. -/
theorem stepVal_injective (q : ℤ) : Function.Injective (stepVal T he hf ha hb q) :=
  idealVal_injective (stepIdem_mem T he hf q) (stepDeg d q)

/-- Every element fixed by the idempotent from the right is one of the term. -/
def stepElem (q : ℤ) (x : A) (hx : x * stepIdem T q = x) : (twoStepComplex T he hf ha hb).X q :=
  idealElem (stepIdem_mem T he hf q) (stepDeg d q) x hx

/-- It is that element. -/
theorem stepVal_stepElem (q : ℤ) (x : A) (hx : x * stepIdem T q = x) :
    stepVal T he hf ha hb q (stepElem T he hf ha hb q x hx) = x :=
  rfl

/-- The differentials are right multiplications with the arrows. -/
theorem stepVal_d (q : ℤ) (x : (twoStepComplex T he hf ha hb).X (q + 1)) :
    stepVal T he hf ha hb q (((twoStepComplex T he hf ha hb).d (q + 1) q).1 x) =
      stepVal T he hf ha hb (q + 1) x * stepArrow T q := by
  have h : (twoStepComplex T he hf ha hb).d (q + 1) q = stepD T he hf ha hb q :=
    ChainComplex.of_d (stepX (d := d) T he hf) (stepD T he hf ha hb) q
  rw [h]
  rfl

/-- The terms outside the degrees `0`, `1`, `2` are zero. -/
theorem subsingleton_twoStepComplex_X {q : ℤ} (hq : q < 0 ∨ 2 < q) :
    Subsingleton ((twoStepComplex T he hf ha hb).X q) := by
  have h0 : stepIdem T q = 0 := by
    match q, hq with
    | .ofNat (_ + 3), _ => rfl
    | .negSucc _, _ => rfl
    | .ofNat 0, h => exact absurd h (by decide)
    | .ofNat 1, h => exact absurd h (by decide)
    | .ofNat 2, h => exact absurd h (by decide)
  refine ⟨fun x y => stepVal_injective T he hf ha hb q ?_⟩
  rw [← stepVal_mul, ← stepVal_mul _ _ _ _ _ _ y, h0, mul_zero, mul_zero]

/-- The complex is exact in the degrees `1` and `2`. -/
theorem exists_twoStepComplex_d_eq {i j l : ℤ} (hj : 1 ≤ j) (hij : j + 1 = i) (hjl : l + 1 = j)
    (x : (twoStepComplex T he hf ha hb).X j) (hx : ((twoStepComplex T he hf ha hb).d j l).1 x = 0) :
    ∃ y, ((twoStepComplex T he hf ha hb).d i j).1 y = x := by
  subst hij hjl
  have hv : stepVal T he hf ha hb (l + 1) x * stepArrow T l = 0 := by
    rw [← stepVal_d, hx, map_zero]
  have hm := stepVal_mul T he hf ha hb (l + 1) x
  by_cases h2 : 2 < l + 1
  · have := subsingleton_twoStepComplex_X T he hf ha hb (Or.inr h2)
    exact ⟨0, Subsingleton.elim _ _⟩
  obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
  · have ha0 : T.a ≠ 0 := fun h => by
      simpa using (T.indep 0 1 (by rw [h, zero_mul, smul_zero, zero_smul, add_zero])).2
    obtain ⟨γ, δ, ε, hy⟩ := KhovanovStudies.WebsterDiagram.exists_eq_of_mul_f T hm
    replace hv : stepVal T he hf ha hb (0 + 1) x * T.a = 0 := hv
    have hδ : δ = 0 := by
      rw [hy] at hv
      simp only [add_mul, smul_mul_assoc, T.b_a, T.f_a, mul_assoc, mul_zero, smul_zero, zero_add,
        add_zero] at hv
      exact (smul_eq_zero.1 hv).resolve_right ha0
    refine ⟨stepElem T he hf ha hb (0 + 1 + 1) (γ • T.e + ε • T.a) ?_,
      stepVal_injective T he hf ha hb (0 + 1) ((stepVal_d T he hf ha hb (0 + 1) _).trans ?_)⟩
    · show (γ • T.e + ε • T.a) * T.e = _
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, T.e_e, T.a_e]
    · show (γ • T.e + ε • T.a) * T.b = _
      rw [hy, hδ, zero_smul, add_zero, add_mul, smul_mul_assoc, smul_mul_assoc, T.e_b]
  · obtain ⟨α, β, hy⟩ := KhovanovStudies.WebsterDiagram.exists_eq_of_mul_e T hm
    replace hv : stepVal T he hf ha hb (1 + 1) x * T.b = 0 := hv
    rw [hy, add_mul, smul_mul_assoc, smul_mul_assoc, T.e_b] at hv
    obtain ⟨hα, hβ⟩ := T.indep α β hv
    have hx0 : x = 0 := stepVal_injective T he hf ha hb (1 + 1) (by
      rw [hy, hα, hβ, zero_smul, zero_smul, add_zero, map_zero])
    exact ⟨0, by rw [hx0, map_zero]⟩

section Augmentation

variable {N : GradedModuleCatB 𝒜} {p : N} (hp : p ∈ N.deg 0)

/-- The augmentation to a module, at an element of degree `0`. -/
def stepAug : (twoStepComplex T he hf ha hb).X 0 ⟶ N :=
  GradedModuleCatB.ofLinearMap
    ((LinearMap.toSpanSingleton A N p).comp (stepVal T he hf ha hb 0)) fun n x hx => by
      have h := N.smul_mem ((mem_deg_leftIdeal (stepIdem_mem T he hf 0) (stepDeg d 0)).1 hx) hp
      rwa [show n - stepDeg d 0 + 0 = n from (add_zero _).trans (sub_zero n)] at h

/-- If `a` kills the element, the augmentation kills the boundaries. -/
theorem stepAug_d (hap : T.a • p = 0) (x : (twoStepComplex T he hf ha hb).X 1) :
    (stepAug T he hf ha hb hp).1 (((twoStepComplex T he hf ha hb).d 1 0).1 x) = 0 := by
  show stepVal T he hf ha hb 0 (((twoStepComplex T he hf ha hb).d 1 0).1 x) • p = 0
  rw [show stepVal T he hf ha hb 0 (((twoStepComplex T he hf ha hb).d 1 0).1 x) =
    stepVal T he hf ha hb 1 x * T.a from stepVal_d T he hf ha hb 0 x, mul_smul, hap, smul_zero]

/-- If the element is fixed by `e` and spans the module, the augmentation is onto. -/
theorem surjective_stepAug (hep : T.e • p = p) (hspan : ∀ y : N, ∃ z : A, z • p = y) :
    Function.Surjective (stepAug T he hf ha hb hp).1 := fun y => by
  obtain ⟨z, rfl⟩ := hspan y
  refine ⟨stepElem T he hf ha hb 0 (z * T.e) (by
    show z * T.e * T.e = z * T.e
    rw [mul_assoc, T.e_e]), ?_⟩
  show (z * T.e) • p = z • p
  rw [mul_smul, hep]

/-- What the augmentation kills is a boundary. -/
theorem exists_d_eq_of_stepAug (hep : T.e • p = p) (hap : T.a • p = 0) (hp0 : p ≠ 0)
    (x : (twoStepComplex T he hf ha hb).X 0) (hx : (stepAug T he hf ha hb hp).1 x = 0) :
    ∃ y, ((twoStepComplex T he hf ha hb).d 1 0).1 y = x := by
  obtain ⟨α, β, hy⟩ := KhovanovStudies.WebsterDiagram.exists_eq_of_mul_e T
    (stepVal_mul T he hf ha hb 0 x)
  replace hx : stepVal T he hf ha hb 0 x • p = 0 := hx
  have hα : α = 0 := by
    by_contra hα
    rw [hy, add_smul, ← smul_one_mul β T.a, mul_smul, hap, smul_zero, add_zero,
      ← smul_one_mul α T.e, mul_smul, hep] at hx
    refine hp0 ?_
    have h : ((α⁻¹ • (1 : A)) * (α • (1 : A))) • p = 0 := by rw [mul_smul, hx, smul_zero]
    rwa [smul_one_mul, smul_smul, inv_mul_cancel₀ hα, one_smul, one_smul] at h
  refine ⟨stepElem T he hf ha hb 1 (β • T.f) (by
    show β • T.f * T.f = β • T.f
    rw [smul_mul_assoc, T.f_f]),
    stepVal_injective T he hf ha hb 0 ((stepVal_d T he hf ha hb 0 _).trans ?_)⟩
  show β • T.f * T.a = _
  rw [hy, hα, zero_smul, zero_add, smul_mul_assoc, T.f_a]

end Augmentation

end Complex

section RightModules

variable {k B : Type u} [Field k] [Ring B] [Algebra k B] (T : TwoStep k B)
  {Y : Type u} [AddCommGroup Y] [Module Bᵐᵒᵖ Y] {n : ℕ} {m : Fin n → Y}
  {c : Fin n → (Y →ₗ[Bᵐᵒᵖ] Bᵐᵒᵖ)} (hc : ∀ y, ∑ i, c i y • m i = y)

omit [Algebra k B] in
/-- The coordinates of a multiple. -/
theorem unop_coord_smul (c : Y →ₗ[Bᵐᵒᵖ] Bᵐᵒᵖ) (b : B) (y : Y) :
    unop (c (op b • y)) = unop (c y) * b := by
  rw [map_smul, smul_eq_mul, MulOpposite.unop_mul, unop_op]

include T hc

/-- Right multiplication with `b` is injective on the part at `e` of a projective module. -/
theorem eq_zero_of_smul_b {y : Y} (hy : op T.e • y = y) (h : op T.b • y = 0) : y = 0 := by
  rw [← hc y]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : unop (c i y) * T.e = unop (c i y) := by rw [← unop_coord_smul, hy]
  have h2 : unop (c i y) * T.b = 0 := by rw [← unop_coord_smul, h, map_zero, unop_zero]
  obtain ⟨α, β, hαβ⟩ := KhovanovStudies.WebsterDiagram.exists_eq_of_mul_e T h1
  rw [hαβ, add_mul, smul_mul_assoc, smul_mul_assoc, T.e_b] at h2
  obtain ⟨hα, hβ⟩ := T.indep α β h2
  rw [hα, hβ, zero_smul, zero_smul, add_zero] at hαβ
  rw [← op_unop (c i y), hαβ, op_zero, zero_smul]

/-- An element at `f` of a projective module killed by `a` is a multiple by `b`. -/
theorem exists_smul_b_eq {y : Y} (hy : op T.f • y = y) (h : op T.a • y = 0) :
    ∃ z, op T.e • z = z ∧ op T.b • z = y := by
  have ha0 : T.a ≠ 0 := fun h => by
    simpa using (T.indep 0 1 (by rw [h, zero_mul, smul_zero, zero_smul, add_zero])).2
  have key : ∀ i, ∃ z : B, z * T.e = z ∧ z * T.b = unop (c i y) := fun i => by
    have h1 : unop (c i y) * T.f = unop (c i y) := by rw [← unop_coord_smul, hy]
    have h2 : unop (c i y) * T.a = 0 := by rw [← unop_coord_smul, h, map_zero, unop_zero]
    obtain ⟨γ, δ, ε, hy'⟩ := KhovanovStudies.WebsterDiagram.exists_eq_of_mul_f T h1
    have hδ : δ = 0 := by
      rw [hy'] at h2
      simp only [add_mul, smul_mul_assoc, T.b_a, T.f_a, mul_assoc, mul_zero, smul_zero, zero_add,
        add_zero] at h2
      exact (smul_eq_zero.1 h2).resolve_right ha0
    refine ⟨γ • T.e + ε • T.a, ?_, ?_⟩
    · rw [add_mul, smul_mul_assoc, smul_mul_assoc, T.e_e, T.a_e]
    · rw [hy', hδ, zero_smul, add_zero, add_mul, smul_mul_assoc, smul_mul_assoc, T.e_b]
  choose z hz hz' using key
  refine ⟨∑ i, op (z i) • m i, ?_, ?_⟩
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_smul, ← MulOpposite.op_mul, hz]
  · rw [Finset.smul_sum, ← hc y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_smul, ← MulOpposite.op_mul, hz', op_unop]

/-- An element at `e` of a projective module whose coordinates kill `v`, spanning the simple module
at `e`, is a multiple by `a`. -/
theorem exists_smul_a_eq {V : Type*} [AddCommGroup V] [Module B V] {v : V} (hv0 : v ≠ 0)
    (hev : T.e • v = v) (hav : T.a • v = 0) {y : Y} (hy : op T.e • y = y)
    (h : ∀ i, unop (c i y) • v = 0) : ∃ z, op T.f • z = z ∧ op T.a • z = y := by
  have key : ∀ i, ∃ z : B, z * T.f = z ∧ z * T.a = unop (c i y) := fun i => by
    have h1 : unop (c i y) * T.e = unop (c i y) := by rw [← unop_coord_smul, hy]
    obtain ⟨α, β, hαβ⟩ := KhovanovStudies.WebsterDiagram.exists_eq_of_mul_e T h1
    have hα : α = 0 := by
      by_contra hα
      have h2 := h i
      rw [hαβ, add_smul, ← smul_one_mul β T.a, mul_smul, hav, smul_zero, add_zero,
        ← smul_one_mul α T.e, mul_smul, hev] at h2
      refine hv0 ?_
      have h3 : ((α⁻¹ • (1 : B)) * (α • (1 : B))) • v = 0 := by rw [mul_smul, h2, smul_zero]
      rwa [smul_one_mul, smul_smul, inv_mul_cancel₀ hα, one_smul, one_smul] at h3
    exact ⟨β • T.f, by rw [smul_mul_assoc, T.f_f], by
      rw [hαβ, hα, zero_smul, zero_add, smul_mul_assoc, T.f_a]⟩
  choose z hz hz' using key
  refine ⟨∑ i, op (z i) • m i, ?_, ?_⟩
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_smul, ← MulOpposite.op_mul, hz]
  · rw [Finset.smul_sum, ← hc y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_smul, ← MulOpposite.op_mul, hz', op_unop]

end RightModules

end FurtherNotions.Webster
