/-
Products of functions on a universal family of odd lines are wedge products of forms.
-/
import Canon.Lemmas.Supergeometry.UniversalOddPathForms
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise
import Mathlib.Algebra.Order.Antidiag.Prod

/-!
# The functions on a universal family are the algebra of forms

A universal family of odd lines identifies the functions on its base with the forms of all degrees
as vector spaces.  The identification is one of algebras: a product of functions has the wedge
product of the forms.

## Main results

* `FurtherNotions.Superfamily.wedgeAt_diffWedgeAt`: `dg₁ ∧ ⋯ ∧ dg_p` wedged with `dh₁ ∧ ⋯ ∧ dh_q`.
* `FurtherNotions.Superfamily.forms_mul`: the forms of a product.
-/

open Manifold Supermanifold
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace FurtherNotions.Superfamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

variable (I) in
/-- The value of `dg₁ ∧ ⋯ ∧ dg_p` at a point, on vectors of the model space. -/
def diffWedgeAt {p : ℕ} (g : Fin p → C^∞⟮I, X; ℝ⟯) (x : X) : E [⋀^Fin p]→L[ℝ] ℝ :=
  diffWedge I g x

variable (I) in
/-- The differential of a function at a point, on vectors of the model space. -/
def differentialAt (f : C^∞⟮I, X; ℝ⟯) (x : X) : E →L[ℝ] ℝ :=
  mvfderiv I f x

/-- The value of `dg₁ ∧ ⋯ ∧ dg_p` is a signed sum over the permutations of the vectors. -/
theorem diffWedgeAt_apply {p : ℕ} (g : Fin p → C^∞⟮I, X; ℝ⟯) (x : X) (v : Fin p → E) :
    diffWedgeAt I g x v =
      (1 : ℝ) • WedgeAlgebra.altSum (fun u => ∏ i, differentialAt I (g i) x (u i)) v := by
  refine (diffWedge_apply g x v).trans ?_
  rw [← Matrix.det_transpose, Matrix.det_apply, one_smul]
  exact Finset.sum_congr rfl fun σ _ => by
    rw [Units.smul_def, zsmul_eq_mul]
    rfl

/-- The wedge product of `dg₁ ∧ ⋯ ∧ dg_p` and `dh₁ ∧ ⋯ ∧ dh_q`. -/
theorem wedgeAt_diffWedgeAt {p q : ℕ} (g : Fin p → C^∞⟮I, X; ℝ⟯) (h : Fin q → C^∞⟮I, X; ℝ⟯)
    (x : X) :
    wedgeAt (diffWedgeAt I g x) (diffWedgeAt I h x) = diffWedgeAt I (Fin.append g h) x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [WedgeAlgebra.wedgeAt_eq_altSum (diffWedgeAt_apply g x) (diffWedgeAt_apply h x),
    diffWedgeAt_apply, one_mul]
  congr 2
  funext u
  rw [Fin.prod_univ_add]
  simp

/-- The product of two monomials. -/
theorem monomial_mul_monomial {S : Supermanifold.{u}} (P : OddPath I X S) {p q : ℕ}
    (f f' : C^∞⟮I, X; ℝ⟯) (g : Fin p → C^∞⟮I, X; ℝ⟯) (h : Fin q → C^∞⟮I, X; ℝ⟯) :
    P.monomial f g * P.monomial f' h = P.monomial (f * f') (Fin.append g h) := by
  have hc := (S.functions ⊤).even_comm _ (List.ofFn fun i => (P.onGlobal (g i)).coeff).prod
    (P.parity_onGlobal f').1
  have hf : (P.onGlobal (f * f')).const = (P.onGlobal f).const * (P.onGlobal f').const := by
    rw [← P.constGlobal_apply, map_mul, P.constGlobal_apply, P.constGlobal_apply]
  have hl : (List.ofFn fun i => (P.onGlobal (Fin.append g h i)).coeff) =
      (List.ofFn fun i => (P.onGlobal (g i)).coeff) ++
        List.ofFn fun i => (P.onGlobal (h i)).coeff := by
    rw [← List.ofFn_fin_append]
    congr 1
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [OddPath.monomial, OddPath.monomial, OddPath.monomial, hf, hl, List.prod_append, mul_assoc,
    ← mul_assoc _ (P.onGlobal f').const, ← hc, mul_assoc, ← mul_assoc]

/-- The part of degree `n` of the wedge product of two sums of alternating forms of all degrees,
on `n` vectors. -/
def productValue {n : ℕ} (v : Fin n → E) :
    (∀ q : ℕ, E [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] (∀ q : ℕ, E [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun η θ => ∑ k : Finset.antidiagonal n,
      wedgeAt (η k.1.1) (θ k.1.2) (v ∘ Fin.cast (Finset.mem_antidiagonal.1 k.2)))
    (fun η η' θ => by simp [WedgeAlgebra.wedgeAt_add_left, Finset.sum_add_distrib])
    (fun c η θ => by simp [WedgeAlgebra.wedgeAt_smul_left, Finset.mul_sum])
    (fun η θ θ' => by simp [WedgeAlgebra.wedgeAt_add_right, Finset.sum_add_distrib])
    (fun c η θ => by simp [WedgeAlgebra.wedgeAt_smul_right, Finset.mul_sum])

/-- Two homogeneous forms have their wedge product in the sum of the degrees only. -/
theorem productValue_single {n p q : ℕ} (v : Fin n → E) (a : E [⋀^Fin p]→L[ℝ] ℝ)
    (b : E [⋀^Fin q]→L[ℝ] ℝ) :
    productValue v (Pi.single p a) (Pi.single q b) =
      (Pi.single (p + q) (wedgeAt a b) : ∀ q : ℕ, E [⋀^Fin q]→L[ℝ] ℝ) n v := by
  have h0 : ∀ k : Finset.antidiagonal n, k.1 ≠ (p, q) →
      wedgeAt ((Pi.single p a : ∀ q : ℕ, E [⋀^Fin q]→L[ℝ] ℝ) k.1.1)
        ((Pi.single q b : ∀ q : ℕ, E [⋀^Fin q]→L[ℝ] ℝ) k.1.2)
        (v ∘ Fin.cast (Finset.mem_antidiagonal.1 k.2)) = 0 := by
    intro k hk
    by_cases h1 : k.1.1 = p
    · have h2 : k.1.2 ≠ q := fun h2 => hk (Prod.ext h1 h2)
      rw [Pi.single_eq_of_ne h2, ← zero_smul ℝ (0 : E [⋀^Fin k.1.2]→L[ℝ] ℝ),
        WedgeAlgebra.wedgeAt_smul_right, zero_smul]
      rfl
    · rw [Pi.single_eq_of_ne h1, ← zero_smul ℝ (0 : E [⋀^Fin k.1.1]→L[ℝ] ℝ),
        WedgeAlgebra.wedgeAt_smul_left, zero_smul]
      rfl
  by_cases hn : n = p + q
  · subst hn
    refine (Fintype.sum_eq_single ⟨(p, q), Finset.mem_antidiagonal.2 rfl⟩ fun k hk =>
      h0 k fun h => hk (Subtype.ext h)).trans ?_
    simp only [Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne hn]
    exact Fintype.sum_eq_zero _ fun k => h0 k fun h => hn (by
      have := Finset.mem_antidiagonal.1 k.2
      rw [h] at this
      exact this.symm)

variable (U : UniversalOddPath I X)

/-- The values at a point of the forms of a function. -/
def formsAt (x : X) : U.base.functions ⊤ →ₗ[ℝ] (∀ q : ℕ, E [⋀^Fin q]→L[ℝ] ℝ) where
  toFun a q := (U.forms a).1 q x
  map_add' a b := by rw [map_add]; rfl
  map_smul' c a := by rw [map_smul]; rfl

/-- The values at a point of the forms of a monomial. -/
theorem formsAt_monomial (x : X) {p : ℕ} (f : C^∞⟮I, X; ℝ⟯) (g : Fin p → C^∞⟮I, X; ℝ⟯) :
    formsAt U x (U.eval.monomial f g) =
      Pi.single p (f x • diffWedgeAt I g x) := by
  funext q
  refine (congrFun (congrFun (U.forms_monomial f g) q) x).trans ?_
  by_cases hq : q = p
  · subst hq
    rw [Pi.single_eq_same, Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne hq, Pi.single_eq_of_ne hq]
    rfl

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X]

/-- The forms of a product, at a point. -/
theorem formsAt_mul (a b : U.base.functions ⊤) (x : X) {n : ℕ} (v : Fin n → E) :
    formsAt U x (a * b) n v = productValue v (formsAt U x a) (formsAt U x b) := by
  obtain ⟨χ, hχ, ⟨R⟩⟩ := U.exists_eq_sum_monomial a x
  obtain ⟨ψ, hψ, ⟨Q⟩⟩ := U.exists_eq_sum_monomial b x
  have hval : ∀ (c : U.base.functions ⊤) (f : C^∞⟮I, X; ℝ⟯), ⇑f =ᶠ[𝓝 x] 1 →
      formsAt U x ((U.eval.onGlobal f).const * c) = formsAt U x c := fun c f hf => by
    funext q
    refine (U.forms_const_mul f c q x).trans ?_
    rw [hf.eq_of_nhds, Pi.one_apply, one_smul]
    rfl
  have hcomm := (U.base.functions ⊤).even_comm _ a (U.eval.parity_onGlobal ψ).1
  have hab : (U.eval.onGlobal χ).const * ((U.eval.onGlobal ψ).const * (a * b)) =
      ((U.eval.onGlobal χ).const * a) * ((U.eval.onGlobal ψ).const * b) := by
    rw [← mul_assoc _ a b, hcomm, mul_assoc, mul_assoc]
  let L : U.base.functions ⊤ →ₗ[ℝ] U.base.functions ⊤ →ₗ[ℝ] ℝ :=
    (LinearMap.mul ℝ (U.base.functions ⊤)).compr₂
      ((ContinuousAlternatingMap.apply ℝ E ℝ v).toLinearMap ∘ₗ LinearMap.proj n ∘ₗ formsAt U x)
  let M : U.base.functions ⊤ →ₗ[ℝ] U.base.functions ⊤ →ₗ[ℝ] ℝ :=
    (productValue v).compl₁₂ (formsAt U x) (formsAt U x)
  have hLM : ∀ {p q : ℕ} (f f' : C^∞⟮I, X; ℝ⟯) (g : Fin p → C^∞⟮I, X; ℝ⟯)
      (h : Fin q → C^∞⟮I, X; ℝ⟯),
      L (U.eval.monomial f g) (U.eval.monomial f' h) =
        M (U.eval.monomial f g) (U.eval.monomial f' h) := fun {p q} f f' g h => by
    show formsAt U x (U.eval.monomial f g * U.eval.monomial f' h) n v =
      productValue v (formsAt U x _) (formsAt U x _)
    rw [monomial_mul_monomial, formsAt_monomial, formsAt_monomial, formsAt_monomial,
      productValue_single, WedgeAlgebra.wedgeAt_smul_left, WedgeAlgebra.wedgeAt_smul_right,
      smul_smul, wedgeAt_diffWedgeAt]
    rfl
  have h : L ((U.eval.onGlobal χ).const * a) ((U.eval.onGlobal ψ).const * b) =
      M ((U.eval.onGlobal χ).const * a) ((U.eval.onGlobal ψ).const * b) := by
    rw [R.eq_sum, Q.eq_sum]
    simp only [map_sum, LinearMap.sum_apply, hLM]
  have hL : formsAt U x ((U.eval.onGlobal χ).const * a * ((U.eval.onGlobal ψ).const * b)) n v =
      productValue v (formsAt U x ((U.eval.onGlobal χ).const * a))
        (formsAt U x ((U.eval.onGlobal ψ).const * b)) := h
  rwa [← hab, hval _ χ hχ, hval _ ψ hψ, hval _ χ hχ, hval _ ψ hψ] at hL

/-- **The forms of a product of functions are the wedge product of their forms.** -/
theorem forms_mul (a b : U.base.functions ⊤) (n : ℕ) (x : X) (v : Fin n → TangentSpace I x) :
    (U.forms (a * b)).1 n x v = ∑ k : Finset.antidiagonal n,
      wedgeForms ((U.forms a).1 k.1.1) ((U.forms b).1 k.1.2) x
        (v ∘ Fin.cast (Finset.mem_antidiagonal.1 k.2)) :=
  formsAt_mul U a b x v

end FurtherNotions.Superfamily
