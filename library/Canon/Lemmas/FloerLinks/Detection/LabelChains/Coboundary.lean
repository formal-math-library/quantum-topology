/-
Coboundaries of functions on lattice cubes as balanced chains of squares.
-/
import Canon.Lemmas.Grid.CubicalTiles.NegativeSide

/-!
# Chains of squares separating cubes

A function on the cubes of the lattice gives every square its change along the normal of the
oriented square.  Round an edge the four squares separate the four cubes in turn, so this chain
has boundary zero, which makes chains of squares between labels of cubes balanced.  For the
indicator of a set of cubes the change is the sign of a square that has its negative side outside.

## Main results

* `FloerLinks.Detection.sum_boundary_axis`: a chain at an edge in terms of four squares.
* `FloerLinks.Detection.sum_coboundary_mul_boundary_eq_zero`: coboundaries are balanced.
* `FloerLinks.Detection.coboundary_indicator_eq`: the change of an indicator.
-/

open Grid.Cubical

namespace FloerLinks.Detection

/-- Both ways round an edge a square gives opposite values. -/
theorem boundary_swap (s : Square) (u v : Vertex) : s.boundary v u = -s.boundary u v := by
  simp only [Square.boundary, edgeChain, and_comm]
  ring

/-- An edge with a value of the chain of another edge is that edge, one way or the other. -/
theorem eq_or_eq_of_edgeChain_ne_zero {a b u v : Vertex} (h : edgeChain a b u v ≠ 0) :
    (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  by_contra hn
  push Not at hn
  exact h (by simp [edgeChain, show ¬(u = a ∧ v = b) from fun e => hn.1 e.1 e.2,
    show ¬(u = b ∧ v = a) from fun e => hn.2 e.1 e.2])

/-- The boundary of a square lives on lattice edges. -/
theorem adjacent_of_boundary_ne_zero {s : Square} {u v : Vertex} (h : s.boundary u v ≠ 0) :
    Adjacent u v := by
  by_contra hn
  apply h
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  have key : ∀ a b : Vertex, Adjacent a b → edgeChain a b u v = 0 := fun a b hab => by
    have h₁ : ¬ (u = a ∧ v = b) := fun ⟨e₁, e₂⟩ => hn (e₁ ▸ e₂ ▸ hab)
    have h₂ : ¬ (u = b ∧ v = a) := fun ⟨e₁, e₂⟩ => hn (e₁ ▸ e₂ ▸ hab.symm)
    simp [edgeChain, h₁, h₂]
  unfold Square.boundary
  rw [key, key, key, key] <;> try simp
  all_goals
    cases p <;> simp [Square.top, Square.middle₁, Square.middle₂, Adjacent]

/-- The translation of a vertex against the normal of a plane. -/
def backStep (p : Plane) (a : Vertex) : Vertex :=
  ⟨a.x - p.normal.x, a.y - p.normal.y, a.z - p.normal.z⟩

/-- The two planes through the normal of a plane. -/
def sidePlane : Plane → Bool → Plane
  | .xy, false => .xz
  | .xy, true => .yz
  | .xz, false => .yz
  | .xz, true => .xy
  | .yz, false => .xy
  | .yz, true => .xz

/-- The four squares at the edge from `a` along the normal of the plane `p`: in either side plane
the one that starts at `a` and the one a step behind along the normal of the other. -/
def edgeSquare (p : Plane) (a : Vertex) (q behind : Bool) : Square :=
  ⟨if behind then backStep (sidePlane p !q) a else a, sidePlane p q⟩

/-- Only the four squares at an edge have boundary on it. -/
theorem exists_edgeSquare {p : Plane} {a : Vertex} {s : Square}
    (h : s.boundary a (p.normal.translate a) ≠ 0) : ∃ q b, edgeSquare p a q b = s := by
  obtain ⟨⟨x, y, z⟩, r⟩ := s
  obtain ⟨i, j, k⟩ := a
  have hex : ∃ c d : Vertex, edgeChain c d ⟨i, j, k⟩ (p.normal.translate ⟨i, j, k⟩) ≠ 0 ∧
      ((c, d) = ((⟨⟨x, y, z⟩, r⟩ : Square).base, (⟨⟨x, y, z⟩, r⟩ : Square).middle₁) ∨
        (c, d) = ((⟨⟨x, y, z⟩, r⟩ : Square).middle₁, (⟨⟨x, y, z⟩, r⟩ : Square).top) ∨
        (c, d) = ((⟨⟨x, y, z⟩, r⟩ : Square).top, (⟨⟨x, y, z⟩, r⟩ : Square).middle₂) ∨
        (c, d) = ((⟨⟨x, y, z⟩, r⟩ : Square).middle₂, (⟨⟨x, y, z⟩, r⟩ : Square).base)) := by
    by_contra hn
    push Not at hn
    apply h
    unfold Square.boundary
    rw [not_imp_comm.1 (hn _ _) (by simp), not_imp_comm.1 (hn _ _) (by simp),
      not_imp_comm.1 (hn _ _) (by simp), not_imp_comm.1 (hn _ _) (by simp)]
    simp
  obtain ⟨c, d, hcd, hor⟩ := hex
  rcases eq_or_eq_of_edgeChain_ne_zero hcd with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
    rcases hor with hor | hor | hor | hor <;>
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hor <;>
        cases p <;> cases r <;>
          simp only [Square.top, Square.middle₁, Square.middle₂, Vertex.translate, Plane.normal,
            Vertex.mk.injEq] at e₁ e₂ <;>
          simp [edgeSquare, sidePlane, backStep, Plane.normal, Bool.exists_bool] <;>
          omega

/-- The four squares at an edge are different. -/
theorem edgeSquare_injective {p : Plane} {a : Vertex} :
    Function.Injective fun i : Bool × Bool => edgeSquare p a i.1 i.2 := by
  obtain ⟨i, j, k⟩ := a
  rintro ⟨q, b⟩ ⟨q', b'⟩ h
  cases p <;> cases q <;> cases b <;> cases q' <;> cases b' <;>
    simp [edgeSquare, sidePlane, backStep, Plane.normal] at h ⊢ <;> omega

/-- The cubes round the edge from `a` along the normal of `p`, stepping back along the normals of
the side planes. -/
def edgeCube (p : Plane) (a : Vertex) (i j : Bool) : Vertex :=
  (if i then backStep (sidePlane p true) else id)
    ((if j then backStep (sidePlane p false) else id) a)

/-- The cubes on the two sides of the squares at an edge. -/
theorem cubeOn_edgeSquare (p : Plane) (a : Vertex) (q b up : Bool) :
    (edgeSquare p a q b).cubeOn up =
      if q then edgeCube p a (!up) b else edgeCube p a b (!up) := by
  obtain ⟨i, j, k⟩ := a
  cases p <;> cases q <;> cases b <;> cases up <;>
    simp [edgeSquare, edgeCube, sidePlane, backStep, Plane.normal, Square.cubeOn]

/-- The boundary of the four squares at an edge, times the component of their normals: one pair
turns each way. -/
theorem orientation_mul_boundary_edgeSquare (p : Plane) (a : Vertex) (q b : Bool) :
    (edgeSquare p a q b).plane.orientation *
        (edgeSquare p a q b).boundary a (p.normal.translate a) =
      if q = b then 1 else -1 := by
  obtain ⟨i, j, k⟩ := a
  cases p <;> cases q <;> cases b <;>
    simp [edgeSquare, sidePlane, backStep, Plane.normal, Plane.orientation, Square.boundary,
      edgeChain, Square.top, Square.middle₁, Square.middle₂, Vertex.translate] <;>
    omega

/-- A chain at an edge in terms of the four squares there. -/
theorem sum_boundary_axis {F : Finset Square} (z : Square → ℤ) (p : Plane) (a : Vertex)
    (hF : ∀ s, z s * s.boundary a (p.normal.translate a) ≠ 0 → s ∈ F) :
    ∑ s ∈ F, z s * s.boundary a (p.normal.translate a) =
      ∑ i : Bool × Bool, z (edgeSquare p a i.1 i.2) *
        (edgeSquare p a i.1 i.2).boundary a (p.normal.translate a) := by
  classical
  set E := (Finset.univ : Finset (Bool × Bool)).image fun i => edgeSquare p a i.1 i.2
  rw [← Finset.sum_image (f := fun s => z s * s.boundary a (p.normal.translate a))
    edgeSquare_injective.injOn]
  have h₁ : ∀ s, s ∉ E → z s * s.boundary a (p.normal.translate a) = 0 := fun s hs => by
    by_contra h
    obtain ⟨q, b, rfl⟩ := exists_edgeSquare (fun e => h (by rw [e, mul_zero]))
    exact hs (Finset.mem_image.2 ⟨(q, b), Finset.mem_univ _, rfl⟩)
  exact (Finset.sum_subset (Finset.subset_union_left (s₂ := E)) fun s _ hs =>
      by_contra fun h => hs (hF s h)).trans
    (Finset.sum_subset (Finset.subset_union_right (s₁ := F)) fun s _ hs => h₁ s hs).symm

/-- The change of a function on the cubes along the normal of an oriented square. -/
def coboundary (φ : Vertex → ℤ) (s : Square) : ℤ :=
  s.plane.orientation * (φ (s.cubeOn true) - φ (s.cubeOn false))

/-- An edge of the lattice runs along one of the axes, one way or the other. -/
theorem exists_axis_of_adjacent {u v : Vertex} (h : Adjacent u v) :
    ∃ p : Plane, v = p.normal.translate u ∨ u = p.normal.translate v := by
  obtain ⟨i, j, k⟩ := u
  obtain ⟨i', j', k'⟩ := v
  unfold Adjacent at h
  by_cases hz : k = k'
  · by_cases hy : j = j'
    · exact ⟨.yz, by simp [Plane.normal, Vertex.translate] at h ⊢; omega⟩
    · exact ⟨.xz, by simp [Plane.normal, Vertex.translate] at h ⊢; omega⟩
  · exact ⟨.xy, by simp [Plane.normal, Vertex.translate] at h ⊢; omega⟩

/-- **Coboundaries are balanced**: round every edge the changes of a function on the cubes
cancel. -/
theorem sum_coboundary_mul_boundary_eq_zero {F : Finset Square} (φ : Vertex → ℤ) (u v : Vertex)
    (hF : ∀ s, coboundary φ s * s.boundary u v ≠ 0 → s ∈ F) :
    ∑ s ∈ F, coboundary φ s * s.boundary u v = 0 := by
  by_cases hadj : Adjacent u v
  swap
  · refine Finset.sum_eq_zero fun s _ => ?_
    by_contra h
    exact hadj (adjacent_of_boundary_ne_zero fun e => h (by rw [e, mul_zero]))
  have key : ∀ (p : Plane) (a : Vertex),
      (∀ s, coboundary φ s * s.boundary a (p.normal.translate a) ≠ 0 → s ∈ F) →
        ∑ s ∈ F, coboundary φ s * s.boundary a (p.normal.translate a) = 0 := fun p a hF => by
    rw [sum_boundary_axis _ p a hF]
    have e : ∀ q b, coboundary φ (edgeSquare p a q b) *
        (edgeSquare p a q b).boundary a (p.normal.translate a) =
          (if q = b then 1 else -1) * (φ ((edgeSquare p a q b).cubeOn true) -
            φ ((edgeSquare p a q b).cubeOn false)) := fun q b => by
      rw [← orientation_mul_boundary_edgeSquare p a q b, coboundary]
      ring
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, cubeOn_edgeSquare]
    simp
    ring
  obtain ⟨p, rfl | rfl⟩ := exists_axis_of_adjacent hadj
  · exact key p u hF
  · simp only [boundary_swap _ v (p.normal.translate v), mul_neg, Finset.sum_neg_distrib,
      neg_eq_zero]
    exact key p v fun s hs => hF s (by rwa [boundary_swap, mul_neg, neg_ne_zero])

/-- The change of the indicator of the side away from the negative cube of a square is its
sign. -/
theorem coboundary_indicator_eq {s : Square} {τ₀ : ℤˣ} {A : Vertex → Bool}
    (hn : A (s.cubeOn (s.negSide τ₀)) = false) (hp : A (s.cubeOn !(s.negSide τ₀)) = true) :
    coboundary (fun c => if A c then 1 else 0) s = τ₀ := by
  have ho : s.plane.orientation = 1 ∨ s.plane.orientation = -1 := by
    cases s.plane <;> simp [Plane.orientation]
  rcases Int.units_eq_one_or τ₀ with rfl | rfl <;> rcases ho with e | e <;>
    simp [Square.negSide, coboundary, e] at hn hp ⊢ <;> simp [hn, hp]

end FloerLinks.Detection
