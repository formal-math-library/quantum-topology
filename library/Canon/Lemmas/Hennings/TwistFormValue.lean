/-
The number given by the full twist forms of a factorizable ribbon Hopf algebra on a presentation
is the Hennings value of the presentation.
-/
import Canon.Hennings.BottomTangle
import Canon.Hopf.Clasp
import Canon.Hopf.Integral
import Canon.Lemmas.Hennings.BottomTangle
import Canon.Lemmas.Hopf.TwistForm

/-!
# The full twist forms of a factorizable ribbon Hopf algebra and the Hennings value

The clasp form of a finite-dimensional factorizable ribbon Hopf algebra is the inverse of the
contraction with the clasp element, and its values at `v` and `v⁻¹` are the left integral
translated by `v⁻¹` and `v` and normalised.  With these forms the number attached to a bottom
tangle with zero linking matrix and signs is the Hennings value of the same presentation, factor
by factor.

* `Hennings.exists_claspForm_twistFormInvariant_eq_surgeryValue`: the clasp form exists, is
  unique and ad-invariant, gives full twist forms, and on every bottom tangle with zero linking
  matrix and framings `±1` the number given by these forms is the Hennings value.
-/

open TensorProduct

namespace Hennings

/-- For a finite-dimensional factorizable ribbon Hopf algebra with a non-zero left integral `λ`:
`λ(v)` and `λ(v⁻¹)` are not zero, contraction with the clasp element is bijective, there is
exactly one clasp form `L`, it is ad-invariant, `L(v, ·)` and `L(v⁻¹, ·)` are full twist forms
and every pair of full twist forms is this pair, and for every sliced word `w` with zero linking
matrix and all signs `ε` the number `(T_ε₁ ⊗ ⋯ ⊗ T_εₙ)(J_T)` is the Hennings value of `w` with
the framings `ε`.

The clasp form is the inverse of `f ↦ (f ⊗ id)(c)`, bijective by
`Hopf.IsFactorizable.bijective_lid_rTensor_claspElement`; `Hopf.IsRibbonElement.exists_claspForm`
identifies `L(v, ·)` and `L(v⁻¹, ·)` with `λ(v⁻¹)⁻¹ λ(v⁻¹ ·)` and `λ(v)⁻¹ λ(v ·)`; the two
values are then equal by `Hennings.piTensorForm_ite_normalised` and
`Hennings.surgeryValue_of_linkingMatrix_eq_zero`, the linking matrix of the framed link
being diagonal. -/
theorem exists_claspForm_twistFormInvariant_eq_surgeryValue
    (k : Type*) [Field k] (A : Type*) [Ring A] [HopfAlgebra k A] [Module.Finite k A]
    (R : A ⊗[k] A) (v : A) (hv : Hopf.IsRibbonElement k R v) (hR : Hopf.IsFactorizable k R)
    (lam : A →ₗ[k] k) (hlam : Hopf.IsLeftIntegralOn k lam) (hlam0 : lam ≠ 0) :
    lam v ≠ 0 ∧ lam (Ring.inverse v) ≠ 0 ∧
      Function.Bijective (fun f : Module.Dual k A =>
        TensorProduct.lid k A (f.rTensor A (Hopf.claspElement k R))) ∧
      ∃ L : A →ₗ[k] A →ₗ[k] k,
        (∀ L' : A →ₗ[k] A →ₗ[k] k, Hopf.IsClaspForm k R L' ↔ L' = L) ∧
        Hopf.IsAdInvariant₂ k L ∧
        Hopf.IsFullTwistForms k R v (L v) (L (Ring.inverse v)) ∧
        (∀ Tp Tm : A →ₗ[k] k, Hopf.IsFullTwistForms k R v Tp Tm →
          Tp = L v ∧ Tm = L (Ring.inverse v)) ∧
        ∀ (n : ℕ) (w : List (List Diagram.Elementary)) (ε : Fin n → ℤˣ),
          Diagram.Sliced.bottomLinkingMatrix w n = 0 →
          Hopf.twistFormInvariant k R v (L v) (L (Ring.inverse v)) w ε =
            surgeryValue k R v lam w (fun i => (ε i : ℤ)) := by
  obtain ⟨hv0, hu0, hbij, L, hL, hLad, hLtw, hLp, hLm, hLv, hLu⟩ :=
    hv.exists_claspForm hR hlam hlam0
  refine ⟨hv0, hu0, hbij, L, hL, hLad, hLtw,
    fun Tp Tm hT => ⟨(hLp Tp).mp hT.apply_pos, (hLm Tm).mp hT.apply_neg⟩, ?_⟩
  intro n w ε hw
  have hpos : Fintype.card {i // 0 < ((ε i : ℤˣ) : ℤ)} = Fintype.card {i // ε i = 1} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  have hneg : Fintype.card {i // ((ε i : ℤˣ) : ℤ) < 0} = Fintype.card {i // ¬ ε i = 1} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  have hz : (fun i => zpowInverse v (-((ε i : ℤˣ) : ℤ))) =
      fun i => if ε i = 1 then Ring.inverse v else v :=
    funext fun i => zpowInverse_neg_units v (ε i)
  rw [Hopf.twistFormInvariant_eq, hLv, hLu, piTensorForm_ite_normalised,
    surgeryValue_of_linkingMatrix_eq_zero R v lam hw, hpos, hneg, hz,
    Ring.inverse_eq_inv, Ring.inverse_eq_inv, inv_pow, inv_pow]

end Hennings
