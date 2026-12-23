/-
Lemmas only: closed sets of lattice squares bound sets of cubes modulo two.
-/
import Canon.Lemmas.FloerLinks.Detection.LayerBlocks
import Canon.Lemmas.Grid.CubicalTiles.Cube
import Canon.Lemmas.Grid.CubicalTiles.Curve
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Int.Interval

/-!
# Closed sets of squares bound cubes

A finite set of squares with evenly many at every edge separates a finite set of cubes from the
others: the cubes from which a ray along the first axis crosses the set oddly often.

## Main results

* `FloerLinks.Detection.exists_cubes_of_even_edges`
-/

open Grid.Cubical Finset

namespace FloerLinks.Detection

/-- The squares of a set crossed by the ray along the first axis from the cube, modulo two. -/
def rayParity (Q : Finset Square) (c : Vertex) : ZMod 2 :=
  ((Q.filter fun s => s.plane = .yz ∧ s.base.y = c.y ∧ s.base.z = c.z ∧ c.x < s.base.x).card :
    ZMod 2)

/-- One if the square is in the set. -/
def squareParity (Q : Finset Square) (s : Square) : ZMod 2 := if s ∈ Q then 1 else 0

variable {Q : Finset Square}

/-- One step down along the first axis passes one square. -/
theorem rayParity_pred (c : Vertex) :
    rayParity Q ⟨c.x - 1, c.y, c.z⟩ = rayParity Q c + squareParity Q ⟨c, .yz⟩ := by
  classical
  unfold rayParity squareParity
  have e : (Q.filter fun s => s.plane = .yz ∧ s.base.y = c.y ∧ s.base.z = c.z ∧ c.x - 1 < s.base.x)
      = (Q.filter fun s => s.plane = .yz ∧ s.base.y = c.y ∧ s.base.z = c.z ∧ c.x < s.base.x) ∪
        Q.filter fun s => s = ⟨c, .yz⟩ := by
    ext ⟨⟨x, y, z⟩, p⟩
    obtain ⟨a, b, d⟩ := c
    simp only [mem_union, mem_filter, Square.mk.injEq, Vertex.mk.injEq]
    constructor
    · rintro ⟨h, rfl, rfl, rfl, hx⟩
      rcases (show a < x ∨ x = a by omega) with hx | rfl
      exacts [.inl ⟨h, rfl, rfl, rfl, hx⟩, .inr ⟨h, ⟨rfl, rfl, rfl⟩, rfl⟩]
    · rintro (⟨h, rfl, rfl, rfl, hx⟩ | ⟨h, ⟨rfl, rfl, rfl⟩, rfl⟩) <;>
        exact ⟨h, rfl, rfl, rfl, by omega⟩
  rw [e, card_union_of_disjoint (disjoint_filter.2 fun s _ hs he => by
      subst he
      exact lt_irrefl _ hs.2.2.2), Nat.cast_add, filter_eq']
  split_ifs <;> simp

/-- The four squares at an edge along the third axis. -/
theorem boundary_ne_zero_along_z (x y z : ℤ) (s : Square) :
    s.boundary ⟨x, y, z⟩ ⟨x, y, z + 1⟩ ≠ 0 ↔ s = ⟨⟨x - 1, y, z⟩, .xz⟩ ∨
      s = ⟨⟨x, y, z⟩, .xz⟩ ∨ s = ⟨⟨x, y - 1, z⟩, .yz⟩ ∨ s = ⟨⟨x, y, z⟩, .yz⟩ := by
  refine ⟨fun h => ?_, ?_⟩
  · have d := (Square.side_of_boundary_ne_zero _ h).2
    obtain ⟨⟨a, b, c⟩, p⟩ := s
    cases p <;> simp only [Square.top] at d <;>
      simp only [Square.mk.injEq, Vertex.mk.injEq, reduceCtorEq, and_true, and_false, false_or,
        or_false] <;> omega
  · rintro (rfl | rfl | rfl | rfl) <;>
      simp [Square.boundary, Square.top, Square.middle₁, Square.middle₂, edgeChain] <;>
      split_ifs <;> omega

/-- The four squares at an edge along the second axis. -/
theorem boundary_ne_zero_along_y (x y z : ℤ) (s : Square) :
    s.boundary ⟨x, y, z⟩ ⟨x, y + 1, z⟩ ≠ 0 ↔ s = ⟨⟨x - 1, y, z⟩, .xy⟩ ∨
      s = ⟨⟨x, y, z⟩, .xy⟩ ∨ s = ⟨⟨x, y, z - 1⟩, .yz⟩ ∨ s = ⟨⟨x, y, z⟩, .yz⟩ := by
  refine ⟨fun h => ?_, ?_⟩
  · have d := (Square.side_of_boundary_ne_zero _ h).2
    obtain ⟨⟨a, b, c⟩, p⟩ := s
    cases p <;> simp only [Square.top] at d <;>
      simp only [Square.mk.injEq, Vertex.mk.injEq, reduceCtorEq, and_true, and_false, false_or,
        or_false] <;> omega
  · rintro (rfl | rfl | rfl | rfl) <;>
      simp [Square.boundary, Square.top, Square.middle₁, Square.middle₂, edgeChain] <;>
      split_ifs <;> omega

/-- **A closed set of squares bounds cubes.**  If every edge has evenly many squares of the set,
some finite set of cubes has just these squares between it and the other cubes. -/
theorem exists_cubes_of_even_edges
    (h : ∀ u v, Even (Q.filter fun s => s.boundary u v ≠ 0).card) :
    ∃ C : Finset Vertex, ∀ s : Square, (s ∈ Q ↔ ¬(s.cubeOn true ∈ C ↔ s.cubeOn false ∈ C)) := by
  classical
  set q := squareParity Q with hq
  have two_zero : (2 : ZMod 2) = 0 := CharTwo.two_eq_zero
  -- the edges along the third axis and along the second
  have hedge : ∀ (u v : Vertex) (a b c d : Square), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (∀ s : Square, s.boundary u v ≠ 0 ↔ s = a ∨ s = b ∨ s = c ∨ s = d) →
      q a + q b + q c + q d = 0 := fun u v a b c d hab hac had hbc hbd hcd he => by
    have h' := (ZMod.natCast_eq_zero_iff_even).2 (h u v)
    rw [card_filter, Nat.cast_sum, sum_congr rfl fun s _ => apply_ite _ _ _ _] at h'
    have hset : ∀ s, s ∈ ({a, b, c, d} : Finset Square) ↔ s.boundary u v ≠ 0 := fun s => by
      simp [he s]
    calc q a + q b + q c + q d = ∑ s ∈ ({a, b, c, d} : Finset Square), q s := by
          simp [sum_insert, hab, hac, had, hbc, hbd, hcd, add_assoc]
      _ = ∑ s ∈ ({a, b, c, d} : Finset Square) ∩ Q, (1 : ZMod 2) := by
          rw [hq]
          unfold squareParity
          rw [sum_ite_mem]
      _ = 0 := by
          rw [inter_comm, ← filter_mem_eq_inter, sum_filter]
          simp only [hset]
          simpa using h'
  have hz : ∀ x y z, q ⟨⟨x - 1, y, z⟩, .xz⟩ + q ⟨⟨x, y, z⟩, .xz⟩ + q ⟨⟨x, y - 1, z⟩, .yz⟩ +
      q ⟨⟨x, y, z⟩, .yz⟩ = 0 := fun x y z =>
    hedge _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (boundary_ne_zero_along_z x y z)
  have hy : ∀ x y z, q ⟨⟨x - 1, y, z⟩, .xy⟩ + q ⟨⟨x, y, z⟩, .xy⟩ + q ⟨⟨x, y, z - 1⟩, .yz⟩ +
      q ⟨⟨x, y, z⟩, .yz⟩ = 0 := fun x y z =>
    hedge _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (boundary_ne_zero_along_y x y z)
  -- a bound on the set
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ s ∈ Q, |s.base.x| < M ∧ |s.base.y| < M ∧ |s.base.z| < M :=
    ⟨∑ s ∈ Q, (|s.base.x| + |s.base.y| + |s.base.z|) + 1, fun s hs => by
      have := single_le_sum (f := fun s : Square => |s.base.x| + |s.base.y| + |s.base.z|)
        (fun s _ => by positivity) hs
      have := abs_nonneg s.base.x
      have := abs_nonneg s.base.y
      have := abs_nonneg s.base.z
      omega⟩
  have hout : ∀ (x y z : ℤ) (p : Plane), M ≤ |x| ∨ M ≤ |y| ∨ M ≤ |z| →
      q ⟨⟨x, y, z⟩, p⟩ = 0 := fun x y z p hx =>
    if_neg fun hs => by have := hM _ hs; dsimp only at this; omega
  have hR : ∀ (x y z : ℤ), M ≤ x ∨ M ≤ |y| ∨ M ≤ |z| → rayParity Q ⟨x, y, z⟩ = 0 :=
      fun x y z hx => by
    unfold rayParity
    rw [filter_false_of_mem fun s hs hh => ?_, card_empty, Nat.cast_zero]
    obtain ⟨h₁, h₂, h₃⟩ := hM s hs
    obtain ⟨-, hy, hz, hlt⟩ := hh
    dsimp only at hy hz hlt
    have := le_abs_self s.base.x
    rw [hy] at h₂
    rw [hz] at h₃
    omega
  have hpred : ∀ x y z : ℤ,
      rayParity Q ⟨x - 1, y, z⟩ = rayParity Q ⟨x, y, z⟩ + q ⟨⟨x, y, z⟩, .yz⟩ :=
    fun x y z => rayParity_pred ⟨x, y, z⟩
  have step : ∀ {x : ℤ} {A : ℤ → ZMod 2}, (∀ x, M ≤ x → A x = 0) →
      (∀ x, A (x - 1) = A x) → A x = 0 := fun {x A} hbig hstep => by
    suffices key : ∀ (n : ℕ) x, M ≤ x + n → A x = 0 from key (M - x).toNat x (by omega)
    intro n
    induction n with
    | zero => exact fun x hx => hbig x (by simpa using hx)
    | succ n ih =>
      intro x hx
      rw [← add_sub_cancel_right x 1, hstep]
      exact ih _ (by push_cast at hx ⊢; omega)
  have hxz : ∀ x y z, rayParity Q ⟨x, y - 1, z⟩ + rayParity Q ⟨x, y, z⟩ + q ⟨⟨x, y, z⟩, .xz⟩ = 0 :=
    fun x y z => step (A := fun x => rayParity Q ⟨x, y - 1, z⟩ + rayParity Q ⟨x, y, z⟩ +
      q ⟨⟨x, y, z⟩, .xz⟩) (fun x hx => by
        simp only [hR _ _ _ (.inl hx), hout _ _ _ _ (.inl (hx.trans (le_abs_self x))), add_zero])
      fun x => by
        simp only [hpred]
        linear_combination (hz x y z) + two_zero * (-(q ⟨⟨x, y, z⟩, .xz⟩))
  have hxy : ∀ x y z, rayParity Q ⟨x, y, z - 1⟩ + rayParity Q ⟨x, y, z⟩ + q ⟨⟨x, y, z⟩, .xy⟩ = 0 :=
    fun x y z => step (A := fun x => rayParity Q ⟨x, y, z - 1⟩ + rayParity Q ⟨x, y, z⟩ +
      q ⟨⟨x, y, z⟩, .xy⟩) (fun x hx => by
        simp only [hR _ _ _ (.inl hx), hout _ _ _ _ (.inl (hx.trans (le_abs_self x))), add_zero])
      fun x => by
        simp only [hpred]
        linear_combination (hy x y z) + two_zero * (-(q ⟨⟨x, y, z⟩, .xy⟩))
  -- no ray from far below crosses oddly
  have hlow : ∀ x y z : ℤ, x ≤ -M - 1 → rayParity Q ⟨x, y, z⟩ = 0 := fun x y z hx =>
    step (x := y) (A := fun y => rayParity Q ⟨x, y, z⟩) (fun y hy => hR _ _ _ (.inr (.inl (hy.trans
      (le_abs_self y))))) fun y => by
      have := hxz x y z
      rw [hout _ _ _ _ (.inl (by have := neg_le_abs x; omega)), add_zero] at this
      exact CharTwo.add_eq_zero.1 this
  set B : Finset Vertex := (Finset.Icc (-M - 1) M ×ˢ (Finset.Icc (-M) M ×ˢ
    Finset.Icc (-M) M)).image (fun t => ⟨t.1, t.2.1, t.2.2⟩) with hB
  refine ⟨B.filter fun c => rayParity Q c = 1, ?_⟩
  have hC : ∀ c : Vertex, c ∈ B.filter (fun c => rayParity Q c = 1) ↔
      rayParity Q c = 1 := fun c => by
    simp only [hB, mem_filter, mem_image, mem_product, mem_Icc, Prod.exists, and_iff_right_iff_imp]
    intro hc
    obtain ⟨x, y, z⟩ := c
    refine ⟨x, y, z, ?_, rfl⟩
    have h₁ : ¬(M ≤ x ∨ M ≤ |y| ∨ M ≤ |z|) := fun hh => by simp [hR x y z hh] at hc
    have h₂ : ¬x ≤ -M - 1 := fun hh => by simp [hlow x y z hh] at hc
    have := le_abs_self y
    have := neg_le_abs y
    have := le_abs_self z
    have := neg_le_abs z
    omega
  have two : ∀ a b c : ZMod 2, a + b + c = 0 → (c = 1 ↔ ¬(b = 1 ↔ a = 1)) := by decide
  rintro ⟨⟨x, y, z⟩, p⟩
  rw [hC, hC, show ((⟨⟨x, y, z⟩, p⟩ : Square) ∈ Q ↔ q ⟨⟨x, y, z⟩, p⟩ = 1) by
    simp [hq, squareParity]]
  cases p
  · simpa [Square.cubeOn, Plane.normal] using two _ _ _ (hxy x y z)
  · simpa [Square.cubeOn, Plane.normal] using two _ _ _ (hxz x y z)
  · refine (two (rayParity Q ⟨x - 1, y, z⟩) (rayParity Q ⟨x, y, z⟩) _ ?_).trans
      (by simp [Square.cubeOn, Plane.normal])
    rw [hpred]
    linear_combination two_zero * (rayParity Q ⟨x, y, z⟩ + q ⟨⟨x, y, z⟩, .yz⟩)

end FloerLinks.Detection
