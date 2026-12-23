/-
The homology classes of a chain of curves and their twists: two symplectic bases.
-/
import Canon.Lemmas.Surface.ChainTransvection
import Canon.Published2.HumphriesHomology
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The classes of a chain of curves in homology

`Surface.Chain.vector` and the official `Published2.HumphriesHomology.curveClass` are the homology
classes of Humphries' curves on a surface of genus `g`, in the coordinates of two different bases.
In the first basis the curves round the holes are basis vectors, in the second one the even curves
of the chain.  The change of basis carries the classes to the classes, the intersection form to
minus the intersection form, and the twists to the twists.

## Main definitions

* `Published2.Links.ChainHomology.chainEquiv`: the change of basis.

## Main results

* `Published2.Links.ChainHomology.chainEquiv_vector`: the classes of the curves agree.
* `Published2.Links.ChainHomology.intersectionForm_chainEquiv`: the forms agree up to the sign.
* `Published2.Links.ChainHomology.chainEquiv_twist`, `Published2.Links.ChainHomology.twist_eq`: the
  twists agree.
-/

open Matrix Published2.HumphriesHomology
open Surface.Chain (round across form vector)

namespace Published2.Links.ChainHomology

variable (g : ℕ)

/-- The matrix of the differences of consecutive basis vectors. -/
private def stepMatrix : Matrix (Fin g) (Fin g) ℤ :=
  of fun j k => (if j = k then 1 else 0) - if (j : ℕ) + 1 = k then 1 else 0

private theorem det_stepMatrix : (stepMatrix g).det = 1 := by
  rw [det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun i _ => by simp [stepMatrix]
  · intro j k hjk
    have h : (k : ℕ) < j := hjk
    simp [stepMatrix, Fin.ext_iff, show (j : ℕ) ≠ k by omega, show (j : ℕ) + 1 ≠ k by omega]

private theorem isUnit_det : IsUnit (stepMatrix g).det := by simp [det_stepMatrix]

/-- The change of basis from the classes round the holes and across them to the official basis. -/
noncomputable def chainEquiv : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] (Fin g ⊕ Fin g → ℤ) where
  toFun v := Sum.elim (stepMatrix g *ᵥ (v ∘ .inl)) (-((stepMatrix g)ᵀ⁻¹ *ᵥ (v ∘ .inr)))
  invFun v := Sum.elim ((stepMatrix g)⁻¹ *ᵥ (v ∘ .inl)) (-((stepMatrix g)ᵀ *ᵥ (v ∘ .inr)))
  map_add' v w := by
    ext (j | j)
    · simp [Pi.add_comp, mulVec_add]
    · simp [Pi.add_comp, mulVec_add, add_comm]
  map_smul' c v := by
    ext (j | j)
    · exact congrFun (mulVec_smul (stepMatrix g) c (v ∘ .inl)) j
    · refine (congrArg Neg.neg (congrFun (mulVec_smul (stepMatrix g)ᵀ⁻¹ c (v ∘ .inr)) j)).trans ?_
      exact (mul_neg c _).symm
  left_inv v := by
    have h := isUnit_det g
    ext (j | j)
    · simp [mulVec_mulVec, nonsing_inv_mul _ h]
    · simp [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_transpose _ h)]
  right_inv v := by
    have h := isUnit_det g
    ext (j | j)
    · simp [mulVec_mulVec, mul_nonsing_inv _ h]
    · simp [mulVec_neg, mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_transpose _ h)]

variable {g}

/-- The classes round the holes in the official basis. -/
private theorem chainEquiv_round {k : ℕ} (hk : k < g) : chainEquiv g (round ℤ g k) =
    Sum.elim (fun j : Fin g => (if (j : ℕ) = k then 1 else 0) - if (j : ℕ) + 1 = k then 1 else 0)
      0 := by
  have h : round ℤ g k ∘ Sum.inl = Pi.single (⟨k, hk⟩ : Fin g) 1 := by
    ext j
    simp [round, Pi.single_apply, Fin.ext_iff]
  ext (j | j)
  · change (stepMatrix g *ᵥ (round ℤ g k ∘ Sum.inl)) j = _
    rw [h, mulVec_single_one]
    simp [stepMatrix, Fin.ext_iff]
  · change (-((stepMatrix g)ᵀ⁻¹ *ᵥ (round ℤ g k ∘ Sum.inr))) j = _
    rw [show round ℤ g k ∘ Sum.inr = 0 from rfl, mulVec_zero]
    simp

/-- The differences of the classes across consecutive holes in the official basis. -/
private theorem chainEquiv_across {k : ℕ} (hk : k < g) :
    chainEquiv g (across ℤ g (k + 1) - across ℤ g k) =
      Sum.elim (0 : Fin g → ℤ) fun j : Fin g => if (j : ℕ) = k then 1 else 0 := by
  rw [← LinearEquiv.eq_symm_apply]
  have h : (Sum.elim 0 fun j : Fin g => if (j : ℕ) = k then 1 else 0 : Fin g ⊕ Fin g → ℤ) ∘
      Sum.inr = Pi.single (⟨k, hk⟩ : Fin g) 1 := by
    ext j
    simp [Pi.single_apply, Fin.ext_iff]
  ext (j | j)
  · change _ = ((stepMatrix g)⁻¹ *ᵥ 0) j
    rw [mulVec_zero]
    simp [across]
  · change _ = (-((stepMatrix g)ᵀ *ᵥ (_ ∘ Sum.inr))) j
    rw [h, mulVec_single_one]
    simp [stepMatrix, across, Fin.ext_iff, eq_comm]

/-- **The classes of the curves agree.** The change of basis carries the class of the `i`-th curve
in the first basis to its official class, for the labels `0, …, 2 g` of a surface of genus `g ≥ 2`,
and for the labels `1, …, 2 g` in every genus. -/
theorem chainEquiv_vector {i : ℕ} (hi : i ≤ 2 * g) (h0 : i ≠ 0 ∨ 2 ≤ g) :
    chainEquiv g (vector ℤ g i) = curveClass g i := by
  rcases i with _ | i
  · rw [vector, map_add, chainEquiv_round (by omega), chainEquiv_round (by omega)]
    ext (j | j) <;> simp [curveClass]
  · obtain ⟨k, rfl | rfl⟩ := i.even_or_odd'
    · rw [Surface.Chain.vector_odd, chainEquiv_round (by omega)]
      have h : (2 * k + 1) / 2 = k := by omega
      ext (j | j) <;> simp [curveClass, h]
    · rw [Surface.Chain.vector_even, chainEquiv_across (by omega)]
      have h : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h' : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
      ext (j | j) <;> simp [curveClass, h, h']

/-- The official intersection form in coordinates. -/
private theorem intersectionForm_eq (x y : Fin g ⊕ Fin g → ℤ) :
    intersectionForm g x y = (x ∘ .inl) ⬝ᵥ (y ∘ .inr) - (x ∘ .inr) ⬝ᵥ (y ∘ .inl) := by
  simp [intersectionForm, toBilin'_apply', J, dotProduct, mulVec, one_apply]
  ring

/-- The official intersection form is alternating. -/
theorem isAlt_intersectionForm (g : ℕ) : (intersectionForm g).IsAlt := fun x => by
  rw [intersectionForm_eq, dotProduct_comm, sub_self]

/-- **The forms agree up to the sign.** The change of basis carries the form for which a class round
a hole pairs to `1` with the class across it to minus the official intersection form. -/
theorem intersectionForm_chainEquiv (v w : Fin g ⊕ Fin g → ℤ) :
    intersectionForm g (chainEquiv g v) (chainEquiv g w) = -form ℤ g v w := by
  have key : ∀ x y : Fin g → ℤ,
      (stepMatrix g *ᵥ x) ⬝ᵥ ((stepMatrix g)ᵀ⁻¹ *ᵥ y) = x ⬝ᵥ y := fun x y => by
    rw [dotProduct_mulVec, ← transpose_nonsing_inv, vecMul_transpose, mulVec_mulVec,
      nonsing_inv_mul _ (isUnit_det g), one_mulVec]
  rw [intersectionForm_eq]
  change (stepMatrix g *ᵥ (v ∘ .inl)) ⬝ᵥ (-((stepMatrix g)ᵀ⁻¹ *ᵥ (w ∘ .inr))) -
    (-((stepMatrix g)ᵀ⁻¹ *ᵥ (v ∘ .inr))) ⬝ᵥ (stepMatrix g *ᵥ (w ∘ .inl)) = _
  rw [dotProduct_neg, neg_dotProduct, key, dotProduct_comm ((stepMatrix g)ᵀ⁻¹ *ᵥ _), key,
    Surface.Chain.form_apply, Finset.sum_sub_distrib]
  simp only [dotProduct, Function.comp_apply, mul_comm (w (Sum.inl _))]
  ring

/-- **The twists agree.** The change of basis carries the twist along the `i`-th curve to the
official action on homology of the Dehn twist about this curve. -/
theorem chainEquiv_twist {i : ℕ} (hi : i ≤ 2 * g) (h0 : i ≠ 0 ∨ 2 ≤ g) (v : Fin g ⊕ Fin g → ℤ) :
    chainEquiv g (Surface.Chain.twist ℤ g i v) =
      twist (isAlt_intersectionForm g) (curveClass g i) (chainEquiv g v) := by
  change _ = chainEquiv g v + intersectionForm g (chainEquiv g v) (curveClass g i) • curveClass g i
  rw [← chainEquiv_vector hi h0, intersectionForm_chainEquiv, Surface.Chain.form_isAlt.neg_eq,
    Surface.Chain.twist_apply, map_add, map_smul]

/-- Over every ring of coefficients, the twist along the `i`-th curve in the first basis is the
official Dehn twist about its class for minus the form of this basis. -/
theorem twist_eq {R : Type*} [CommRing R] (g i : ℕ) :
    Surface.Chain.twist R g i =
      twist (ω := -form R g) (fun v => neg_eq_zero.2 (Surface.Chain.form_isAlt v))
        (vector R g i) := by
  ext v : 1
  change _ = v + (-form R g v (vector R g i)) • vector R g i
  rw [Surface.Chain.form_isAlt.neg_eq, Surface.Chain.twist_apply]

end Published2.Links.ChainHomology
