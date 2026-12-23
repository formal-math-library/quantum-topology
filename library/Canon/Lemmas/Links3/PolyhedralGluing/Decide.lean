import Canon.Lemmas.Links3.PolyhedralGluing.Passes

/-!
# Deciding the order of places on the boundary of a face

For the surfaces in a gluing of finitely many given polyhedra the condition that two arcs of a face
do not meet is checked by going once along the boundary of the face.

* `Published3.PolyhedralGluing.PassesIn`: the place `z` is met before `y` within `n` steps from `x`.
* `Published3.PolyhedralGluing.passes_iff_passesIn`: the number of places suffices for `n`.
-/

namespace Published3.PolyhedralGluing

variable {D : Type*} [Finite D] (G : PolyhedralGluing D)

/-- Going along the boundary of the face from the place `x` one meets the place `z` within `n` steps
and before the place `y`. -/
def PassesIn (count : D → ℕ) (y z : Place count) : ℕ → Place count → Prop
  | 0, _ => False
  | n + 1, x => G.nextPlace count x ≠ y ∧
      (G.nextPlace count x = z ∨ PassesIn count y z n (G.nextPlace count x))

instance PassesIn.decidable [DecidableEq D] (count : D → ℕ) (y z : Place count) :
    ∀ n x, Decidable (G.PassesIn count y z n x)
  | 0, _ => inferInstanceAs (Decidable False)
  | n + 1, x =>
    have := PassesIn.decidable count y z n (G.nextPlace count x)
    inferInstanceAs (Decidable (G.nextPlace count x ≠ y ∧
      (G.nextPlace count x = z ∨ G.PassesIn count y z n (G.nextPlace count x))))

variable {count : D → ℕ}

/-- The recursion for `PassesIn` solved. -/
theorem passesIn_iff {y z : Place count} {n : ℕ} : ∀ {x : Place count}, G.PassesIn count y z n x ↔
    ∃ k < n, (G.nextPlace count)^[k + 1] x = z ∧ ∀ j ≤ k, (G.nextPlace count)^[j + 1] x ≠ y := by
  induction n with
  | zero => intro x; simp [PassesIn]
  | succ n ih =>
    intro x
    rw [PassesIn, ih]
    constructor
    · rintro ⟨h0, h | ⟨k, hk, h, h1⟩⟩
      · exact ⟨0, n.succ_pos, h, fun j hj => by rw [Nat.le_zero.1 hj]; exact h0⟩
      · refine ⟨k + 1, Nat.succ_lt_succ hk, h, fun j hj => ?_⟩
        obtain _ | j := j
        · exact h0
        · exact h1 j (Nat.le_of_succ_le_succ hj)
    · rintro ⟨k, hk, h, h1⟩
      refine ⟨h1 0 k.zero_le, ?_⟩
      obtain _ | k := k
      · exact Or.inl h
      · exact Or.inr ⟨k, Nat.lt_of_succ_lt_succ hk, h, fun j hj => h1 (j + 1) (Nat.succ_le_succ hj)⟩

/-- A place that is passed on the way is passed within as many steps as there are places. -/
theorem passes_iff_passesIn {n : ℕ} (hn : Nat.card (Place count) ≤ n) {x y z : Place count} :
    G.Passes count x y z ↔ x ≠ y ∧ G.PassesIn count y z n x := by
  classical
  rw [passesIn_iff]
  constructor
  · rintro ⟨k, hk, h, h1⟩
    have hex : ∃ k, (G.nextPlace count)^[k + 1] x = z := ⟨k - 1, by rw [Nat.sub_add_cancel hk, h]⟩
    have hspec := Nat.find_spec hex
    have hmin := fun j hj => Nat.find_min hex (m := j) hj
    have hle : Nat.find hex ≤ k - 1 := Nat.find_le (by rw [Nat.sub_add_cancel hk, h])
    set m := Nat.find hex
    refine ⟨h1 0 k.zero_le, m, ?_, hspec, fun j hj => h1 _ (by omega)⟩
    by_contra! hc
    have hinj : Function.Injective fun i : Fin (m + 1) => (G.nextPlace count)^[i + 1] x := by
      have key : ∀ i j, i < j → j ≤ m →
          (G.nextPlace count)^[i + 1] x ≠ (G.nextPlace count)^[j + 1] x := by
        intro i j hij hj he
        refine hmin (m - (j - i)) (by omega) ?_
        rw [← hspec, show m - (j - i) + 1 = m - j + (i + 1) by omega,
          show m + 1 = m - j + (j + 1) by omega, Function.iterate_add_apply, he,
          ← Function.iterate_add_apply]
      intro i j he
      by_contra hij
      obtain h2 | h2 := Nat.lt_or_gt_of_ne (fun h3 => hij (Fin.ext h3))
      · exact key i j h2 (by omega) he
      · exact key j i h2 (by omega) he.symm
    have := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  · rintro ⟨h0, k, -, h, h1⟩
    refine ⟨k + 1, k.succ_pos, h, fun j hj => ?_⟩
    obtain _ | j := j
    · exact h0
    · exact h1 j (by omega)

end Published3.PolyhedralGluing
