/-
The symmetrization map onto a circle averages over the cyclic orders of the legs.
-/
import Canon.Jacobi.CircleSymmetrization
import Canon.Jacobi.LabelSymmetrization
import Canon.Jacobi.SymmetrizationAt
import Canon.Lemmas.Jacobi.PBW.Section
import Mathlib.Data.List.Cycle

/-!
# Averages over cyclic orders

The legs that are placed on an oriented circle have only a cyclic order there.  The symmetrization
map `Jacobi.symmetrizationAt` averages over all linear orders of these legs.  A cyclic order of `n`
legs can be cut into a linear order in `n` ways, or in one way if `n = 0`, so the average over the
linear orders is the average over the cyclic ones.

## Main definitions and results

* `Jacobi.TangleDiagram.cyclicOrders D s`: the cyclic orders of the legs of `D` at `s`, that is, the
  cycles through these legs and no others (`Jacobi.TangleDiagram.mem_cyclicOrders`).
* `Jacobi.symmetrizationAt_of_eq_cyclic_average`: the symmetrization map onto a circle sends a
  diagram to the average, over these cyclic orders, of the diagram with the legs on the circle in
  that order.
* `Jacobi.circleSymmetrization_of_eq_cyclic_average` and
  `Jacobi.labelSymmetrization_of_eq_cyclic_average`: the same for the maps `χ_y` onto a circle.
-/

namespace List

variable {α : Type*} [DecidableEq α]

/-- A function of lists that does not change under rotations, summed over all orders of the
entries of a list without repetitions: the cyclic orders count equally often. -/
theorem Nodup.sum_map_permutations {M : Type*} [AddCommMonoid M] {L : List α} (hL : L.Nodup)
    {f : List α → M} (hf : ∀ l l', l.Perm L → l ~r l' → f l = f l') {r : Cycle α → List α}
    (hr : ∀ c, (r c : Cycle α) = c) :
    (L.permutations.map f).sum =
      max L.length 1 • ∑ c ∈ L.permutations.toFinset.image ((↑) : List α → Cycle α), f (r c) := by
  have hp : L.permutations.Nodup := nodup_permutations L hL
  rw [← List.sum_toFinset _ hp, Finset.smul_sum]
  refine (Finset.sum_fiberwise_of_maps_to (fun l hl => Finset.mem_image_of_mem _ hl) f).symm.trans
    (Finset.sum_congr rfl fun c hc => ?_)
  obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.1 hc
  rw [List.mem_toFinset, mem_permutations] at hl₀
  have hrot : r l₀ ~r l₀ := Cycle.coe_eq_coe.1 (hr l₀)
  -- the linear orders that give this cyclic order are its rotations
  have hset : (L.permutations.toFinset.filter fun l : List α => (l : Cycle α) = l₀) =
      l₀.cyclicPermutations.toFinset := by
    ext l
    rw [Finset.mem_filter, List.mem_toFinset, List.mem_toFinset, mem_permutations,
      Cycle.coe_eq_coe, mem_cyclicPermutations_iff]
    exact ⟨fun h => h.2, fun h => ⟨h.perm.trans hl₀, h⟩⟩
  have hcard : l₀.cyclicPermutations.toFinset.card = max L.length 1 := by
    rw [List.toFinset_card_of_nodup (hl₀.nodup_iff.2 hL).cyclicPermutations, ← hl₀.length_eq]
    cases l₀ with
    | nil => rfl
    | cons x l => rw [length_cyclicPermutations_cons, length_cons, max_eq_left (by omega)]
  rw [hset, Finset.sum_congr rfl fun l hl => ?_, Finset.sum_const, hcard]
  have hl : l ~r l₀ := mem_cyclicPermutations_iff.1 (List.mem_toFinset.1 hl)
  exact hf l _ (hl.perm.trans hl₀) (hl.trans hrot.symm)

end List

namespace Jacobi

variable {S : Type}

/-- The cyclic orders of the legs of the diagram `D` at the site `s`. -/
def TangleDiagram.cyclicOrders (D : TangleDiagram S) (s : S) : Finset (Cycle D.L) :=
  (D.legs s).permutations.toFinset.image (↑)

/-- They are the cycles without repetitions that pass through the legs at `s` and no others. -/
theorem TangleDiagram.mem_cyclicOrders {D : TangleDiagram S} {s : S} {c : Cycle D.L} :
    c ∈ D.cyclicOrders s ↔ c.Nodup ∧ ∀ x, x ∈ c ↔ x ∈ D.legs s := by
  rw [cyclicOrders, Finset.mem_image]
  constructor
  · rintro ⟨l, hl, rfl⟩
    rw [List.mem_toFinset, List.mem_permutations] at hl
    exact ⟨Cycle.nodup_coe_iff.2 (hl.nodup_iff.2 (D.legs_nodup s)), fun x => hl.mem_iff⟩
  · induction c using Quotient.inductionOn' with
    | h l =>
      rintro ⟨hl, h⟩
      refine ⟨l, List.mem_toFinset.2 (List.mem_permutations.2 ?_), rfl⟩
      exact (List.perm_ext_iff_of_nodup (Cycle.nodup_coe_iff.1 hl) (D.legs_nodup s)).2 h

variable [DecidableEq S] {k : Type*} [Field k] [CharZero k] {s : S} {κ κ' : S → SiteKind}

/-- **The symmetrization map averages over cyclic orders.**  When the legs at `s` are placed on an
oriented circle, the class of a diagram goes to the average, over the cyclic orders of these legs,
of the class of the diagram with the legs on the circle in that order.  Each cyclic order `c` is
cut at some leg into a list `r c`; the result does not depend on the cuts. -/
theorem symmetrizationAt_of_eq_cyclic_average
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) (hs' : κ' s = SiteKind.circle)
    (hκ : ∀ t, t ≠ s → κ' t = κ t) (D : TangleDiagram S) {r : Cycle D.L → List D.L}
    (hr : ∀ c, (r c : Cycle D.L) = c) :
    symmetrizationAt k s κ κ' (Or.inr ⟨hs, hs'⟩) hκ (TangleSpace.of k κ D) =
      ((D.cyclicOrders s).card : k)⁻¹ •
        ∑ c ∈ D.cyclicOrders s, TangleSpace.of k κ' (D.setLegs s (r c)) := by
  have hf : ∀ l l' : List D.L, l.Perm (D.legs s) → l ~r l' →
      TangleSpace.of k κ' (D.setLegs s l) = TangleSpace.of k κ' (D.setLegs s l') := by
    intro l l' hl h
    have hl' : l'.Perm (D.legs s) := h.perm.symm.trans hl
    have hself : (D.setLegs s l).legs s = l := TangleDiagram.setLegs_legs_self D hl
    have hiso : TangleDiagram.Iso κ' (D.setLegs s l) ((D.setLegs s l).setLegs s l') :=
      TangleDiagram.Iso.setLegs_of_isRotated _ hs' (by rw [hself]; exact h.perm.symm)
        (by rw [hself]; exact h.symm)
    rw [TangleSpace.setLegs_setLegs D hl hl'] at hiso
    exact (TangleSpace.of_iso hiso).symm
  have hsum := (D.legs_nodup s).sum_map_permutations hf hr
  have hcount := (D.legs_nodup s).sum_map_permutations (M := k) (f := fun _ => 1)
    (fun _ _ _ _ => rfl) hr
  rw [List.map_const', List.sum_replicate, List.length_permutations, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at hcount
  refine (TangleSpace.lift_of _ _ _ _ _ _ D).trans ?_
  have hN : ((max (D.legs s).length 1 : ℕ) : k) ≠ 0 := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.one_pos (le_max_right _ _)).ne'
  rw [hsum, ← Nat.cast_smul_eq_nsmul k, smul_smul, TangleDiagram.numLegs, hcount, mul_inv,
    mul_right_comm, inv_mul_cancel₀ hN, one_mul]
  rfl

/-- The map `χ_y` onto a circle component sends a diagram to the average over the cyclic orders of
its legs of the colour `y`. -/
theorem circleSymmetrization_of_eq_cyclic_average (hs : κ s = SiteKind.circledAsterisk)
    (hs' : κ' s = SiteKind.circle) (hκ : ∀ t, t ≠ s → κ' t = κ t) (D : TangleDiagram S)
    {r : Cycle D.L → List D.L} (hr : ∀ c, (r c : Cycle D.L) = c) :
    circleSymmetrization k s κ κ' hs hs' hκ (TangleSpace.of k κ D) =
      ((D.cyclicOrders s).card : k)⁻¹ •
        ∑ c ∈ D.cyclicOrders s, TangleSpace.of k κ' (D.setLegs s (r c)) :=
  symmetrizationAt_of_eq_cyclic_average (Or.inr hs) hs' hκ D hr

/-- The symmetrization with respect to a label sends a mixed diagram to the average over the cyclic
orders of its legs with this label. -/
theorem labelSymmetrization_of_eq_cyclic_average (hs : κ s = SiteKind.circledAsterisk)
    (D : TangleDiagram S) {r : Cycle D.L → List D.L} (hr : ∀ c, (r c : Cycle D.L) = c) :
    labelSymmetrization k κ s hs (TangleSpace.of k κ D) =
      ((D.cyclicOrders s).card : k)⁻¹ • ∑ c ∈ D.cyclicOrders s,
        TangleSpace.of k (Function.update κ s SiteKind.circle) (D.setLegs s (r c)) :=
  symmetrizationAt_of_eq_cyclic_average (Or.inr hs) (Function.update_self s SiteKind.circle κ)
    (fun _ ht => Function.update_of_ne ht SiteKind.circle κ) D hr

end Jacobi
