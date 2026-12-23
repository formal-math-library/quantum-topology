/-
Lemmas only: pushing a tongue by one square.
-/
import Canon.Lemmas.FloerLinks.Detection.Tongue.Sampled
import Canon.Lemmas.Grid.CubicalTiles.Flip

/-!
# Pushes of tongues

A *push* (`FloerLinks.Detection.IsPush`) takes a square that runs along the curve on one edge
and has its other two vertices off it.  The square is taken with the opposite sign, it moves to
level `0`, or from level `0` to level `1`, and the curve runs round it.  On the three new edges
every other square must have the sign that is new for the square, so that it runs along the new
curve.  A *tongue path* (`FloerLinks.Detection.IsTonguePath`) is a list of pushes; sampled
chains start one, since in them every square on the curve runs along it.
-/

open Grid.Cubical

namespace FloerLinks.Detection

variable {ι : Type*}

/-- A curve and signed squares with levels. -/
structure TongueState (ι : Type*) where
  /-- The vertices of the curve. -/
  S : Finset Vertex
  /-- The successor along the curve. -/
  next : Equiv.Perm Vertex
  /-- The signs of the squares. -/
  τ : ι → ℤˣ
  /-- The levels of the squares. -/
  lev : ι → ℕ

variable (sq : ι → Square)

/-- The square `t` is pushed from the edge after `u` onto `p` and `q`. -/
structure IsPush (a : TongueState ι) (t : ι) (u p q : Vertex) (b : TongueState ι) : Prop where
  /-- The edge is on the curve. -/
  mem : u ∈ a.S
  /-- The first new vertex is off the curve. -/
  notMem_fst : p ∉ a.S
  /-- The second new vertex is off the curve. -/
  notMem_snd : q ∉ a.S
  /-- The new vertices are different. -/
  ne : p ≠ q
  /-- The square runs along the curve, from `u` on to `q` and back through `p`. -/
  circle : ∀ x y, edgeSign sq a.τ t x y =
    edgeChain u (a.next u) x y + edgeChain (a.next u) q x y + edgeChain q p x y +
      edgeChain p u x y
  /-- On the new edges every other square runs against the square. -/
  against : ∀ r x y, r ≠ t → edgeSign sq a.τ r x y ≠ 0 →
    (x = u ∧ y = p) ∨ (x = p ∧ y = q) ∨ (x = q ∧ y = a.next u) →
      edgeSign sq a.τ r x y = -edgeSign sq a.τ t x y
  /-- The square is free at its new vertex of even level. -/
  free : ∀ w, w = p ∨ w = q → w.level % 2 = 0 → IsFreeAt sq a.τ t w
  /-- A square of a higher level reaches vertices off the first level. -/
  fresh : a.lev t ≠ 0 → ∀ r, a.lev r = 0 →
    p ∉ squareVertices (sq r) ∧ q ∉ squareVertices (sq r)
  /-- A square of level `0` leaves at an edge with one square of level `1`. -/
  slit : a.lev t = 0 → ∃! r, a.lev r = 1 ∧ edgeSign sq a.τ r u (a.next u) ≠ 0
  /-- The new curve. -/
  curve_eq : b.S = insert p (insert q a.S) ∧
    ∃ h, b.next = flipNext a.S a.next h u p q
  /-- The sign of the square is reversed. -/
  sign_eq : b.τ t = -a.τ t ∧ ∀ r, r ≠ t → b.τ r = a.τ r
  /-- The square changes to level `0`, or from level `0` to level `1`. -/
  lev_eq : b.lev t = (if a.lev t = 0 then 1 else 0) ∧ ∀ r, r ≠ t → b.lev r = a.lev r

/-- The squares of a list are pushed one after the other. -/
inductive IsTonguePath : TongueState ι → List ι → TongueState ι → Prop
  /-- Nothing is pushed. -/
  | nil (a) : IsTonguePath a [] a
  /-- One push and then the others. -/
  | cons {a b c t u p q l} : IsPush sq a t u p q b → IsTonguePath b l c →
      IsTonguePath a (t :: l) c

/-- All squares on the curve run along it. -/
def RunsAlong (a : TongueState ι) : Prop :=
  ∀ t u v, curveChain a.S a.next u v ≠ 0 → edgeSign sq a.τ t u v ≠ 0 →
    edgeSign sq a.τ t u v = curveChain a.S a.next u v

/-- In a sampled chain the squares on the curve run along it. -/
theorem IsSampledChain.runsAlong [Fintype ι] {lo hi : Vertex} {a : TongueState ι}
    {sq : ι → Square} (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev) : RunsAlong sq a := by
  intro t u v hc ht
  obtain ⟨t₀, t₁, -, -, h₀, h₁, hall⟩ := h.knot u v hc
  rcases hall t ht with rfl | rfl
  exacts [h₀, h₁]

end FloerLinks.Detection
