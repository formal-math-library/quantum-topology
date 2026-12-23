import Canon.Published3.PolyhedralGluing.Basic

/-!
# The boundaries of the faces in a gluing of polyhedra

* `Published3.PolyhedralGluing.glue_ne_of_sameCycle`: all sides of a glued face are glued.
* `Published3.PolyhedralGluing.nextPlace_injective`: going on by one place is injective.
* `Published3.PolyhedralGluing.passes_or_passes`: a place is passed on the way from one of two other
  places to the other, or on the way back.
* `Published3.PolyhedralGluing.passes_iff`: for small examples the cyclic order can be decided.
-/

namespace Published3.PolyhedralGluing

variable {D : Type*} [Finite D] (G : PolyhedralGluing D) {count : D → ℕ}

omit [Finite D] in
/-- Two places are equal when their sides and their numbers are. -/
theorem Place.ext_val {x y : Place count} (h₁ : x.1 = y.1) (h₂ : x.2.1 = y.2.1) : x = y := by
  obtain ⟨d, i⟩ := x
  obtain ⟨e, j⟩ := y
  subst h₁
  exact congrArg (Sigma.mk d) (Fin.ext h₂)

omit [Finite D] in
/-- Two crossings are equal when their sides and their numbers are. -/
theorem Crossing.ext_val {p q : Crossing count} (h₁ : p.1 = q.1) (h₂ : p.2.1 = q.2.1) : p = q := by
  obtain ⟨d, i⟩ := p
  obtain ⟨e, j⟩ := q
  subst h₁
  exact congrArg (Sigma.mk d) (Fin.ext h₂)

omit [Finite D] in
/-- Different crossings are different places. -/
theorem Crossing.place_injective : Function.Injective (Crossing.place (count := count)) := by
  intro p q h
  have h1 : p.1 = q.1 := (congrArg Sigma.fst h :)
  have h2 : p.2.1 + 1 = q.2.1 + 1 := (congrArg (fun z : Place count => z.2.1) h :)
  exact Crossing.ext_val h1 (Nat.succ_injective h2)

omit [Finite D] in
/-- A crossing is not a vertex. -/
theorem Crossing.place_ne (p : Crossing count) (d : D) : p.place ≠ ⟨d, 0⟩ := fun h => by
  have h1 : p.2.1 + 1 = 0 := (congrArg (fun x : Place count => x.2.1) h :)
  exact Nat.succ_ne_zero _ h1

/-- The next side of a glued face is glued. -/
theorem glue_next_ne {d : D} (h : G.glue d ≠ d) : G.glue (G.next d) ≠ G.next d := by
  intro h1
  have h2 := G.next_glue_next d h
  rw [h1] at h2
  exact G.not_sameCycle_glue d h ⟨2, by rw [← h2]; rfl⟩

/-- All sides of a glued face are glued. -/
theorem glue_ne_of_sameCycle {d e : D} (h : G.next.SameCycle d e) (hd : G.glue d ≠ d) :
    G.glue e ≠ e := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => exact hd
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact G.glue_next_ne (ih ⟨n, by simp⟩)

/-- The sides to which two sides of a face are glued follow each other in the opposite order. -/
theorem next_glue {d : D} (h : G.glue d ≠ d) : G.next (G.glue d) = G.glue (G.next.symm d) := by
  have h1 : G.glue (G.next.symm d) ≠ G.next.symm d :=
    G.glue_ne_of_sameCycle ⟨-1, by simp⟩ h
  simpa using G.next_glue_next _ h1

/-- The next place on the same side. -/
theorem nextPlace_of_lt {x : Place count} (h : x.2.1 < count x.1) :
    G.nextPlace count x = ⟨x.1, ⟨x.2.1 + 1, Nat.succ_lt_succ h⟩⟩ :=
  dif_pos h

/-- The place after the last one of a side. -/
theorem nextPlace_of_eq {x : Place count} (h : x.2.1 = count x.1) :
    G.nextPlace count x = ⟨G.next x.1, 0⟩ :=
  dif_neg h.not_lt

/-- Different places are followed by different places. -/
theorem nextPlace_injective : Function.Injective (G.nextPlace count) := by
  intro x y h
  obtain hx | hx := (Nat.lt_succ_iff.1 x.2.2).lt_or_eq <;>
    obtain hy | hy := (Nat.lt_succ_iff.1 y.2.2).lt_or_eq
  · rw [nextPlace_of_lt G hx, nextPlace_of_lt G hy] at h
    have h1 : x.1 = y.1 := (congrArg Sigma.fst h :)
    have h2 : x.2.1 + 1 = y.2.1 + 1 := (congrArg (fun z : Place count => z.2.1) h :)
    exact Place.ext_val h1 (Nat.succ_injective h2)
  · rw [nextPlace_of_lt G hx, nextPlace_of_eq G hy] at h
    exact absurd (congrArg (fun z : Place count => z.2.1) h :) (Nat.succ_ne_zero _)
  · rw [nextPlace_of_eq G hx, nextPlace_of_lt G hy] at h
    exact absurd (congrArg (fun z : Place count => z.2.1) h :) (Nat.succ_ne_zero _).symm
  · rw [nextPlace_of_eq G hx, nextPlace_of_eq G hy] at h
    have h1 : x.1 = y.1 := G.next.injective (congrArg Sigma.fst h :)
    exact Place.ext_val h1 (by rw [hx, hy, h1])

/-- Of two other places on the boundary of a face, `z` is passed on the way from `x` to `y` or on
the way from `y` to `x`. -/
theorem passes_or_passes {x y z : Place count} {k : ℕ} (hk : (G.nextPlace count)^[k] x = z)
    (hx : z ≠ x) (hy : z ≠ y) (hxy : y ≠ x) : G.Passes count x y z ∨ G.Passes count y x z := by
  classical
  have h : ∃ k, (G.nextPlace count)^[k] x = z := ⟨k, hk⟩
  have hmin := fun j hj => Nat.find_min h (m := j) hj
  have hspec := Nat.find_spec h
  set m := Nat.find h
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => hx (by rw [← hspec, h0]; rfl)
  by_cases hj : ∀ j ≤ m, (G.nextPlace count)^[j] x ≠ y
  · exact Or.inl ⟨m, hm, hspec, hj⟩
  · push Not at hj
    obtain ⟨j, hjm, rfl⟩ := hj
    have hj0 : j ≠ m := fun h0 => hy (by rw [h0, hspec])
    refine Or.inr ⟨m - j, by omega, ?_, fun i hi h1 => ?_⟩
    · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hjm, hspec]
    · rw [← Function.iterate_add_apply] at h1
      have hj1 : j ≠ 0 := fun h0 => hxy (by rw [h0]; rfl)
      have h2 : (G.nextPlace count)^[m - (i + j)] x = z := by
        rw [← hspec]
        conv_rhs => rw [← Nat.sub_add_cancel (show i + j ≤ m by omega), Function.iterate_add_apply,
          h1]
      exact hmin _ (by omega) h2

/-- The place `z` is passed on the way from `x` to `y` within fewer than `N` steps. In a concrete
gluing this can be decided. -/
def PassesWithin (N : ℕ) (count : D → ℕ) (x y z : Place count) : Prop :=
  ∃ k < N, 0 < k ∧ (G.nextPlace count)^[k] x = z ∧ ∀ j < k + 1, (G.nextPlace count)^[j] x ≠ y

instance [DecidableEq D] (N : ℕ) (count : D → ℕ) (x y z : Place count) :
    Decidable (G.PassesWithin N count x y z) :=
  inferInstanceAs (Decidable (∃ k < N, _))

/-- When `y` is reached from `x` within fewer than `N` steps, so are the places on the way. -/
theorem passes_iff {N : ℕ} {x y z : Place count} (h : ∃ j < N, (G.nextPlace count)^[j] x = y) :
    G.Passes count x y z ↔ G.PassesWithin N count x y z := by
  constructor
  · rintro ⟨k, hk, h1, h2⟩
    obtain ⟨j, hj, h3⟩ := h
    exact ⟨k, (Nat.lt_of_not_le fun h => h2 j h h3).trans hj, hk, h1,
      fun j hj => h2 j (Nat.le_of_lt_succ hj)⟩
  · rintro ⟨k, -, hk, h1, h2⟩
    exact ⟨k, hk, h1, fun j hj => h2 j (Nat.lt_succ_of_le hj)⟩

end Published3.PolyhedralGluing
