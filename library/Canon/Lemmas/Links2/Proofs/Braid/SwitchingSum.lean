/-
Switching sums of singular braid words and the extension by the Vassiliev skein relation.
-/
import Canon.Lemmas.Links2.Proofs.Braid.SingularWord
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.SwitchingSum

/-!
# Switching sums are values of the skein extension

The switching sum of a function on braids at a singular braid word is the alternating sum of its
values over all ways to make the double points crossings.  It is the value, at the singular braid of
the word, of the extension of the function by the Vassiliev skein relation.

## Main result

* `Published2.Links.Braid.switchingSum_eq_skeinExtension`.
-/

noncomputable section

namespace Published2.Links.Braid

open _root_.Braid (SingularBraidMonoid skeinExtension)
open _root_.Braid.SingularBraidMonoid (ofBraid)

/-- **Switching sums are values of the skein extension.**  For every function `r` on the braid group
with values in an abelian group, every braid `b` and every singular braid word `u`, the switching
sum of `r` at `u` after `b` is the value of the extension of `r` by the Vassiliev skein relation at
the product of `b` and the singular braid of `u`. -/
theorem switchingSum_eq_skeinExtension {m : ℕ} {A : Type*} [AddCommGroup A]
    (r : Canon.BraidGroup m → A) (u : Canon.SingularWord m) (b : _root_.Braid.BraidGroup m) :
    Canon.SingularWord.switchingSum r u (Bridge.Braid.groupEquiv m b) =
      skeinExtension (fun c => r (Bridge.Braid.groupEquiv m c))
        (ofBraid m b * singularBraid u) := by
  induction u generalizing b with
  | nil => simp [Canon.SingularWord.switchingSum, _root_.Braid.skeinExtension_ofBraid]
  | cons l u ih =>
    have hσ : ∀ c : _root_.Braid.BraidGroup m,
        Canon.SingularWord.switchingSum r u
            (Bridge.Braid.groupEquiv m b * Bridge.Braid.groupEquiv m c) =
          skeinExtension (fun c => r (Bridge.Braid.groupEquiv m c))
            (ofBraid m b * ofBraid m c * singularBraid u) := fun c => by
      rw [← map_mul, ih, map_mul]
    have hi := Bridge.Braid.groupEquiv_σ (n := m)
    obtain ⟨i, _ | _ | _⟩ := l
    · rw [singularBraid_cons, singularLetter, ← mul_assoc, _root_.Braid.skeinExtension_mul_τ_mul,
        ← hσ, ← hσ, map_inv, hi]
      rfl
    · rw [singularBraid_cons, singularLetter, ← mul_assoc, ← hσ, map_inv, hi]
      rfl
    · rw [singularBraid_cons, singularLetter, ← mul_assoc, ← hσ, hi]
      rfl

end Published2.Links.Braid
