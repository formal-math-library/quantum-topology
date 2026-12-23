import Canon.RepresentationTheory.Categorification.KLR.Diagram
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Two colours that do not interact, with a scalar `t = 2`

The root datum of `SL₂ × SL₂` on its weight lattice `ℤ²` and the parameter polynomials
`Q₁₂ = Q₂₁ = 2` over `ℚ`, so that both scalars `tᵢⱼ` for `i ≠ j` are `2`.
-/

noncomputable section

open Module

namespace KLR.TwoColours

/-- The Cartan matrix of type `A₁ × A₁`. -/
def cartan : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 2]

/-- The root datum of `SL₂ × SL₂` on the fundamental weights. -/
def rootDatum : cartan.RootDatum (Fin 2 → ℤ) (Dual ℤ (Fin 2 → ℤ)) where
  isGeneralizedCartan := ⟨by simp [cartan, Fin.forall_fin_two],
    by simp [cartan, Fin.forall_fin_two], by simp [cartan, Fin.forall_fin_two]⟩
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := LinearMap.id
  isPerfPair := inferInstance
  simpleRoot := fun j i => cartan i j
  simpleCoroot := fun i => LinearMap.proj i
  injective_simpleRoot := fun a b h => by
    have h0 := congrFun h 0
    fin_cases a <;> fin_cases b <;> simp_all [cartan]
  injective_simpleCoroot := fun a b h => by
    have h0 := LinearMap.congr_fun h (Pi.single a 1)
    fin_cases a <;> fin_cases b <;> simp at h0 ⊢
  pairing_simpleCoroot_simpleRoot := fun _ _ => rfl

/-- The form `⟨x, y⟩ = (x₁ y₁ + x₂ y₂) / 2`, in which the two simple roots are orthogonal. -/
def form : rootDatum.SymmetrizedForm where
  form := LinearMap.mk₂ ℤ (fun x y : Fin 2 → ℤ => ((x 0 * y 0 + x 1 * y 1 : ℤ) : ℚ) / 2)
    (fun _ _ _ => by simp only [Pi.add_apply]; push_cast; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]; push_cast; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; push_cast; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]; push_cast; ring)
  symm := fun _ _ => by simp only [LinearMap.mk₂_apply]; push_cast; ring
  form_simpleRoot := fun i μ => by fin_cases i <;> simp [rootDatum, cartan]
  exists_form_simpleRoot_self := fun i =>
    ⟨1, one_pos, by fin_cases i <;> simp [rootDatum, cartan]⟩

/-- The parameters `Qᵢⱼ = 2` for `i ≠ j`. -/
def parameters : KLR.QParameters form ℚ where
  Q i j := if i = j then 0 else MvPolynomial.C 2
  Q_self i := if_pos rfl
  Q_swap i j := by fin_cases i <;> fin_cases j <;> simp
  isHomogeneous i j m hm := by
    rw [MvPolynomial.mem_support_iff] at hm
    fin_cases i <;> fin_cases j <;>
      simp [MvPolynomial.coeff_C, form, rootDatum, cartan] at hm ⊢ <;> simp [← hm]
  isUnit_leading i j hij := by
    fin_cases i <;> fin_cases j <;> simp [cartan, MvPolynomial.coeff_C] at hij ⊢

/-- The scalars between the two colours are `2`. -/
theorem parameters_t : parameters.t 0 1 = 2 ∧ parameters.t 1 0 = 2 := by
  constructor <;> simp [KLR.QParameters.t, parameters]

end KLR.TwoColours
