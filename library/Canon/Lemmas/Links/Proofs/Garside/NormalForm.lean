import Canon.Lemmas.Garside.NormalForm
import Canon.Published.Garside.Monoid

/-!
# Normal forms and padded normal lists

A list in a monoid is in normal form with respect to an element `Δ` when each of its entries is
the greatest common left divisor of `Δ` and the product of the entries from it on. This can be
said of all entries at once, or by recursion on the list. The two agree.

* `Published.Links.NormalForm.isPadded_iff_isNormalForm`: a list is padded exactly when it is in
  normal form.
-/

namespace Published.Links.NormalForm

variable {M : Type*} [Monoid M]

/-- In a Garside monoid a list is padded for a Garside element if and only if it is in normal
form. -/
theorem isPadded_iff_isNormalForm (hM : Published3.IsGarsideMonoid M) {Δ : M}
    (hΔ : Published3.IsGarsideElement Δ) {l : List M} :
    Garside.Perm.IsPadded Δ l ↔ Published.Garside.IsNormalForm Δ l := by
  induction l with
  | nil => exact ⟨fun _ => ⟨hM, hΔ, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, fun _ => trivial⟩
  | cons x l ih =>
    refine ⟨fun h => ⟨hM, hΔ, fun i hi => ?_⟩, fun h => ⟨?_, ih.2 ⟨hM, hΔ, fun i hi => ?_⟩⟩⟩
    · cases i with
      | zero => exact ⟨h.1.2.1, h.1.1, fun y hyΔ hy => h.1.2.2 y hy hyΔ⟩
      | succ i => exact (ih.1 h.2).isGreatest i (Nat.lt_of_succ_lt_succ hi)
    · obtain ⟨hΔ, hl, h⟩ := h.isGreatest 0 (Nat.succ_pos _)
      exact ⟨hl, hΔ, fun y hy hyΔ => h y hyΔ hy⟩
    · exact h.isGreatest (i + 1) (Nat.succ_lt_succ hi)

end Published.Links.NormalForm
