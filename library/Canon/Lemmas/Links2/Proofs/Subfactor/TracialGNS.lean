/-
Tracial states with bounded left multiplications and their Hilbert spaces agree.
-/
import Canon.Other.Proofs.Lemmas.Subfactor.TracialGNS
import Canon.Published2.GNS
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The Hilbert space of a tracial state

A bounded tracial state `Canon.BoundedTracialState A` of the proofs is the same as an official
tracial state `Published2.TracialState A`: the proofs also ask that the functional is hermitian,
which follows from its positivity.  The two pre-inner products are equal, and the two Hilbert spaces
are isometric, by the isometry that keeps the vectors of the elements of `A` and both actions of
`A`.

## Main results

* `Published2.Links.TracialGNS.stateEquiv`: the tracial states.
* `Published2.Links.TracialGNS.inner_preCore`: the pre-inner products on `A`.
* `Published2.Links.TracialGNS.spaceEquiv`, `spaceEquiv_vec`: the Hilbert spaces and the vectors.
* `Published2.Links.TracialGNS.spaceEquiv_lmul`, `spaceEquiv_rmul`: the left and the right action.
-/

noncomputable section

open scoped ComplexOrder InnerProductSpace

namespace Published2.Links.TracialGNS

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- **The tracial states with bounded left multiplications** of the proofs are the official ones, as
functionals on `A`. -/
def stateEquiv : Canon.BoundedTracialState A ≃ TracialState A where
  toFun φ :=
    { toLinearMap := φ.toLinearMap
      nonneg := φ.nonneg
      bounded := fun a => (φ.bounded a).imp fun C hC b => by
        have h := hC b
        have h₁ := (Complex.nonneg_iff.1 (φ.nonneg (a * b))).2
        have h₂ := (Complex.nonneg_iff.1 (φ.nonneg b)).2
        exact Complex.le_def.2 ⟨by simpa using h, by rw [← h₁]; simp [← h₂]⟩
      map_one := φ.map_one'
      map_mul_comm := φ.tracial }
  invFun τ :=
    { toLinearMap := τ.toLinearMap
      map_one' := τ.map_one
      tracial := τ.map_mul_comm
      map_star := fun a => by simpa using (τ.conj_apply a 1).symm
      nonneg := τ.nonneg
      bounded := fun a => (τ.bounded a).imp fun C hC b => by
        simpa using (Complex.le_def.1 (hC b)).1 }
  left_inv _ := rfl
  right_inv _ := rfl

variable (φ : Canon.BoundedTracialState A)

@[simp]
theorem stateEquiv_apply (a : A) : stateEquiv φ a = φ.toLinearMap a := rfl

/-- **The pre-inner products** on the algebra are equal. -/
theorem inner_preCore (a b : A) :
    φ.preCore.inner (φ.toPre a) (φ.toPre b) = (stateEquiv φ).preInner.inner a b :=
  rfl

/-- **The Hilbert space of a tracial state** in the proofs is the official one. -/
def spaceEquiv : φ.Space ≃ₗᵢ[ℂ] (stateEquiv φ).L2 :=
  (LinearEquiv.refl ℂ A).extendOfIsometry φ.vec (stateEquiv φ).toL2 φ.denseRange_vec
    (stateEquiv φ).denseRange_toL2 fun a => by
      rw [LinearEquiv.refl_apply, norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
        AdmissibleFunctional.inner_toL2, φ.inner_vec]
      rfl

/-- **The vector of an element** of the algebra is the official one. -/
@[simp]
theorem spaceEquiv_vec (a : A) : spaceEquiv φ (φ.vec a) = (stateEquiv φ).toL2 a :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ a

/-- **The left action** of the algebra is the official one. -/
theorem spaceEquiv_lmul (a : A) (ξ : φ.Space) :
    spaceEquiv φ (φ.lmul a ξ) = (stateEquiv φ).leftMul a (spaceEquiv φ ξ) := by
  refine φ.denseRange_vec.induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop)) fun b => ?_
  rw [φ.lmul_vec, spaceEquiv_vec, spaceEquiv_vec, AdmissibleFunctional.leftMul_toL2]

/-- **The right action** of the algebra is the official one. -/
theorem spaceEquiv_rmul (a : A) (ξ : φ.Space) :
    spaceEquiv φ (φ.rmul a ξ) = ((stateEquiv φ).rightMul a).unop (spaceEquiv φ ξ) := by
  refine φ.denseRange_vec.induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop)) fun b => ?_
  rw [φ.rmul_vec, spaceEquiv_vec, spaceEquiv_vec, TracialState.rightMul_toL2]

end Published2.Links.TracialGNS

end
