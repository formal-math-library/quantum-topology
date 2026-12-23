import Canon.Lemmas.Braid.Dehornoy.HandleReduction
import Canon.Published.Dehornoy.PropertyA

/-!
# Property A and the relations of handle reduction

Handle reduction works with the images in a group `G` of generators `s j` of a monoid `M`, under a
homomorphism `ι` from `M` to `G`. Its condition `HandleReduction.Acyclic s ι` is Property A,
`Published.Dehornoy.HasPropertyA`, of these images. Its relation `HandleReduction.Below s ι i` on
`M` says that the image of the larger element is the product of the image of the smaller one and
the value of a `σ_i`-positive word, `Braid.IsSigmaPositiveWord`. When `G` is the braid group and the
images are the Artin generators, the relations of all indices together are the Dehornoy ordering
`Braid.BraidGroup.DehornoyLT` of the images. Every family in a group arises in this way, from the
identity of the group.

## Main results

* `Published.Links.PropertyA.acyclic_iff`: the two forms of Property A agree.
* `Published.Links.PropertyA.below_iff`: the relation of one index in terms of positive words.
* `Published.Links.PropertyA.exists_below_iff`: the relations together are the Dehornoy ordering.
-/

namespace Published.Links.PropertyA

variable {n : ℕ}

/-- The words of `HandleReduction` with letters of index at least `i` in which the index `i` occurs,
and only positively, are the words that satisfy `Braid.IsSigmaPositiveWord`. -/
theorem isSigmaPositiveWord_iff (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    (HandleReduction.IsWord i w ∧ HandleReduction.NoNeg i w ∧ ∃ l ∈ w, l.1.val = i) ↔
      Braid.IsSigmaPositiveWord i w := by
  constructor
  · rintro ⟨hw, hn, ⟨j, b⟩, hl, hj⟩
    obtain rfl : j = i := Fin.ext hj
    obtain rfl : b = true := hn _ hl rfl
    exact ⟨hl, fun h => Bool.false_ne_true (hn _ h rfl), hw⟩
  · rintro ⟨hi, hn, hw⟩
    refine ⟨hw, ?_, _, hi, rfl⟩
    rintro ⟨j, b⟩ hl hj
    obtain rfl : j = i := Fin.ext hj
    cases b
    · exact absurd hl hn
    · rfl

variable {G : Type*} [Group G]

/-- The value `HandleReduction.val` of a word is its image under the homomorphism from the free
group. -/
theorem val_eq_lift (s : Fin (n - 1) → G) (w : List (Fin (n - 1) × Bool)) :
    HandleReduction.val s w = FreeGroup.lift s (FreeGroup.mk w) :=
  FreeGroup.lift_mk.symm

variable {M : Type*} [Monoid M] (s : Fin (n - 1) → M) (ι : M →* G)

/-- **The two forms of Property A agree**: `HandleReduction.Acyclic` holds for the family `s` and
the homomorphism `ι` exactly when the family of the images `ι (s j)` satisfies
`Published.Dehornoy.HasPropertyA`. -/
theorem acyclic_iff :
    HandleReduction.Acyclic s ι ↔ Published.Dehornoy.HasPropertyA fun j => ι (s j) := by
  constructor
  · intro h i w hw
    rw [← val_eq_lift]
    obtain ⟨h₁, h₂, h₃⟩ := (isSigmaPositiveWord_iff i w).2 hw
    exact h i w h₁ h₂ h₃
  · rintro h _ w h₁ h₂ ⟨l, hl, rfl⟩
    rw [val_eq_lift]
    exact h l.1 w ((isSigmaPositiveWord_iff l.1 w).1 ⟨h₁, h₂, l, hl, rfl⟩)

/-- **The relation of handle reduction for one index**: `HandleReduction.Below` holds between `c`
and `c'` for the index `i` exactly when `i` is the index of a generator and the image of `c'` is the
product of the image of `c` and the value of a `σ_i`-positive word, `Braid.IsSigmaPositiveWord`, in
the images of the generators. -/
theorem below_iff (i : ℕ) (c c' : M) :
    HandleReduction.Below s ι i c c' ↔
      ∃ (h : i < n - 1) (w : List (Fin (n - 1) × Bool)), Braid.IsSigmaPositiveWord ⟨i, h⟩ w ∧
        ι c' = ι c * FreeGroup.lift (fun j => ι (s j)) (FreeGroup.mk w) := by
  constructor
  · rintro ⟨w, h₁, h₂, ⟨l, hl, rfl⟩, h⟩
    exact ⟨l.1.2, w, (isSigmaPositiveWord_iff l.1 w).1 ⟨h₁, h₂, l, hl, rfl⟩, by
      rw [h, val_eq_lift]⟩
  · rintro ⟨hi, w, hw, h⟩
    obtain ⟨h₁, h₂, h₃⟩ := (isSigmaPositiveWord_iff _ w).2 hw
    exact ⟨w, h₁, h₂, h₃, by rw [h, val_eq_lift]⟩

/-- **The relations of handle reduction make up the Dehornoy ordering**: let the generators `s j` of
the monoid be sent to the Artin generators of the braid group. Then `HandleReduction.Below` holds
between `c` and `c'` for some index exactly when the image of `c` is smaller than the image of `c'`
in the ordering `Braid.BraidGroup.DehornoyLT`. -/
theorem exists_below_iff (ι : M →* Braid.BraidGroup n) (hs : ∀ j, ι (s j) = Braid.BraidGroup.σ j)
    (c c' : M) :
    (∃ i, HandleReduction.Below s ι i c c') ↔ (ι c).DehornoyLT (ι c') := by
  simp only [below_iff, hs]
  constructor
  · rintro ⟨i, hi, w, hw, h⟩
    exact ⟨⟨i, hi⟩, w, hw, by rw [h, inv_mul_cancel_left, FreeGroup.lift_mk]⟩
  · rintro ⟨i, w, hw, h⟩
    exact ⟨i, i.2, w, hw, by rw [FreeGroup.lift_mk, h, mul_inv_cancel_left]⟩

end Published.Links.PropertyA
