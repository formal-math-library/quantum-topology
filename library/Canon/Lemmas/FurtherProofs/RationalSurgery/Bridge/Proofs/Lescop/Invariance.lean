/-
Invariance of Lescop's formula under isotopy and Fenn–Rourke moves.
-/
import Canon.Lemmas.Lescop.FormulaSum
import Canon.Lemmas.FurtherProofs.RationalSurgery.Lescop.BlowDownInertia
import Canon.Lescop.Invariant

/-!
# Invariance of Lescop's formula

Given that every link of the sphere has exactly one coefficient `ζ` and that reversing components
keeps it, the value of the formula exists, is unique and is kept by isotopy of framed links,
which may renumber and reverse components.  Given also the identity of the surgery sums under a
blow-down, `(-1)^(b₋) F` is kept by Fenn–Rourke moves, hence along a chain of them.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Diagram

namespace FurtherProofs.RationalSurgery.Lescop

open _root_.Lescop

variable {m n : ℕ}

/-- The sphere of dimension three. -/
@[reducible] private def S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- **`(-1)^(b₋) F` under a blow-down**, from the identity of the surgery sums. -/
theorem ofFormulaValue_eq_of_blowDown {L : Knot.IntFramedLink (𝓡 3) S3 m}
    {L' : Knot.IntFramedLink (𝓡 3) S3 n} {k : Fin m} {f : Fin n ↪ Fin m}
    (hf : Set.range f = {k}ᶜ) (hε : L.framing k = 1 ∨ L.framing k = -1)
    (hM : ∀ a b, L'.toLink.linkingMatrix L'.framing a b =
      L.toLink.linkingMatrix L.framing (f a) (f b) - L.framing k *
        L.toLink.linkingMatrix L.framing (f a) k * L.toLink.linkingMatrix L.framing k (f b))
    {ζ : Finset (Fin m) → ℚ} {ζ' : Finset (Fin n) → ℚ}
    (hh : formulaSum (L.toLink.linkingMatrix L.framing) ζ +
          ((L'.toLink.linkingMatrix L'.framing).det : ℚ) / 8 =
        L.framing k * formulaSum (L'.toLink.linkingMatrix L'.framing) ζ') :
    IsLescopInvariant.ofFormulaValue L (formulaSum (L.toLink.linkingMatrix L.framing) ζ +
        ((L.toLink.linkingMatrix L.framing).det : ℚ) *
          (((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature : ℚ) / 8) =
      IsLescopInvariant.ofFormulaValue L' (formulaSum (L'.toLink.linkingMatrix L'.framing) ζ' +
        ((L'.toLink.linkingMatrix L'.framing).det : ℚ) *
          (((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).signature : ℚ) / 8) := by
  have hs := Knot.Link.linkingMatrix_isSymm L.toLink L.framing
  have hs' := Knot.Link.linkingMatrix_isSymm L'.toLink L'.framing
  have hkk := Knot.Link.linkingMatrix_apply_self L.toLink L.framing k
  unfold IsLescopInvariant.ofFormulaValue
  rw [neg_one_pow_negInertia_of_blowDown hs hs' hf hε hkk hM,
    signature_of_blowDown hs hs' hf hε hkk hM, det_of_blowDown hs hf hε hkk hM]
  rcases hε with e | e <;> rw [e] at hh ⊢ <;>
    simp only [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_neg] at hh ⊢
  · linear_combination
      ((-1 : ℚ) ^ ((L'.toLink.linkingMatrix L'.framing).map
        (Int.cast : ℤ → ℝ)).negInertia) * hh
  · linear_combination
      (-(-1 : ℚ) ^ ((L'.toLink.linkingMatrix L'.framing).map
        (Int.cast : ℤ → ℝ)).negInertia) * hh

end FurtherProofs.RationalSurgery.Lescop
