/-
Lemmas only: pushing an edge of a lattice link across a square keeps the class of the link.
-/
import Canon.Lemmas.Grid.CubicalKnot.Fold
import Canon.Lemmas.Knot.PolygonChain.Class

/-!
# Pushing an edge of a lattice link across a square

A lattice link is given by a list of vertices for every component and is drawn with the vertex
`(x, y, z)` at the point `(y, x, z)`.  An edge `a b` of it is *pushed across* a square `a c d b`
whose vertices `c` and `d` are off the link: the edge is replaced by the three other sides.  The
square meets the link in this edge only, so two triangle moves do the same to the polygonal link,
and the class of the nearby smooth links is kept.  A finger along a strip of squares is a series
of such pushes.

## Main definitions and results

* `Grid.Cubical.latticeLink`, `Grid.Cubical.IsLatticeLink`: lattice links and their polygons.
* `Grid.Cubical.IsLatticeLink.embedded`: the polygonal link of a lattice link is embedded.
* `Grid.Cubical.IsSquarePush`: one push.
* `Grid.Cubical.IsLatticeLink.isRoundedBy_iff_of_reflTransGen`: pushes keep the class.
-/

open PolyLink

open scoped Manifold

namespace Grid.Cubical

/-- The six steps of the lattice. -/
def unitSteps : List (ℤ × ℤ × ℤ) :=
  [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]

/-- Two pairs of steps with the same sum go back or swap two orthogonal steps. -/
theorem unitSteps_square : (unitSteps.all fun u => unitSteps.all fun w => unitSteps.all fun v =>
    unitSteps.all fun v' => decide (u + v = w + v' → u ≠ w → u + v = 0 ∨
      (v = w ∧ (u.1 = 0 ∨ w.1 = 0) ∧ (u.2.1 = 0 ∨ w.2.1 = 0) ∧ (u.2.2 = 0 ∨ w.2.2 = 0)))) =
        true := by
  decide +kernel

/-- Neighbours differ by a step. -/
theorem Adjacent.mem_unitSteps {p q : Vertex} (h : Adjacent p q) :
    (q.x - p.x, q.y - p.y, q.z - p.z) ∈ unitSteps := by
  unfold Adjacent at h
  simp only [unitSteps, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  rcases (show (p.x - q.x).natAbs = 1 ∧ (p.y - q.y).natAbs = 0 ∧ (p.z - q.z).natAbs = 0 ∨
      (p.x - q.x).natAbs = 0 ∧ (p.y - q.y).natAbs = 1 ∧ (p.z - q.z).natAbs = 0 ∨
      (p.x - q.x).natAbs = 0 ∧ (p.y - q.y).natAbs = 0 ∧ (p.z - q.z).natAbs = 1 by omega) with
    ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · rcases Int.natAbs_eq_iff.1 h₁ with e | e <;>
      simp [show q.y - p.y = 0 by omega, show q.z - p.z = 0 by omega] <;> omega
  · rcases Int.natAbs_eq_iff.1 h₂ with e | e <;>
      simp [show q.x - p.x = 0 by omega, show q.z - p.z = 0 by omega] <;> omega
  · rcases Int.natAbs_eq_iff.1 h₃ with e | e <;>
      simp [show q.x - p.x = 0 by omega, show q.y - p.y = 0 by omega] <;> omega

/-- The square `a c d b`: its vertices are neighbours in turn and are different. -/
structure IsSquareCycle (a b c d : Vertex) : Prop where
  /-- `a` and `b` are neighbours. -/
  ab : Adjacent a b
  /-- `a` and `c` are neighbours. -/
  ac : Adjacent a c
  /-- `c` and `d` are neighbours. -/
  cd : Adjacent c d
  /-- `d` and `b` are neighbours. -/
  db : Adjacent d b
  /-- `a` is not `d`. -/
  ad : a ≠ d
  /-- `c` is not `b`. -/
  cb : c ≠ b

/-- In a square of the lattice opposite sides are parallel and adjacent ones orthogonal. -/
theorem IsSquareCycle.coords {a b c d : Vertex} (h : IsSquareCycle a b c d) :
    (d.x = b.x + c.x - a.x ∧ d.y = b.y + c.y - a.y ∧ d.z = b.z + c.z - a.z) ∧
      (b.x = a.x ∨ c.x = a.x) ∧ (b.y = a.y ∨ c.y = a.y) ∧ (b.z = a.z ∨ c.z = a.z) := by
  have key := unitSteps_square
  simp only [List.all_eq_true, decide_eq_true_eq] at key
  have h' := key _ h.ab.mem_unitSteps _ h.ac.mem_unitSteps _ h.db.symm.mem_unitSteps _
    h.cd.mem_unitSteps (by simp) fun e => h.cb (by
      simp only [Prod.mk.injEq] at e
      exact Vertex.ext (by omega) (by omega) (by omega))
  simp only [Prod.mk_add_mk, Prod.mk.injEq, Prod.mk_eq_zero] at h'
  rcases h' with ⟨h₁, h₂, h₃⟩ | ⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩
  · exact absurd (Vertex.ext (by omega) (by omega) (by omega)) h.ad
  · omega

/-- The drawing in coordinates. -/
theorem latticePoint_apply (v : Vertex) :
    latticePoint v 0 = v.y ∧ latticePoint v 1 = v.x ∧ latticePoint v 2 = v.z := by
  simp [latticePoint]

/-- Different vertices are drawn at different points. -/
theorem latticePoint_injective : Function.Injective latticePoint := by
  intro v w h
  obtain ⟨v₀, v₁, v₂⟩ := latticePoint_apply v
  obtain ⟨w₀, w₁, w₂⟩ := latticePoint_apply w
  rw [h] at v₀ v₁ v₂
  have e₀ : (v.y : ℝ) = w.y := v₀.symm.trans w₀
  have e₁ : (v.x : ℝ) = w.x := v₁.symm.trans w₁
  have e₂ : (v.z : ℝ) = w.z := v₂.symm.trans w₂
  exact Vertex.ext (by exact_mod_cast e₁) (by exact_mod_cast e₀) (by exact_mod_cast e₂)

/-- A point lies in the box spanned by two vertices. -/
def InSpan (m m' : Vertex) (x : R3) : Prop :=
  ∀ k, x k ∈ Set.uIcc (latticePoint m k) (latticePoint m' k)

/-- A vertex lies in the box of two vertices when all its coordinates lie between theirs. -/
theorem InSpan.coords {m m' v : Vertex} (h : InSpan m m' (latticePoint v)) :
    (m.x ≤ v.x ∧ v.x ≤ m'.x ∨ m'.x ≤ v.x ∧ v.x ≤ m.x) ∧
      (m.y ≤ v.y ∧ v.y ≤ m'.y ∨ m'.y ≤ v.y ∧ v.y ≤ m.y) ∧
      (m.z ≤ v.z ∧ v.z ≤ m'.z ∨ m'.z ≤ v.z ∧ v.z ≤ m.z) := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  simp only [(latticePoint_apply _).1, (latticePoint_apply _).2.1, (latticePoint_apply _).2.2,
    Set.mem_uIcc] at h₀ h₁ h₂
  exact_mod_cast And.intro h₁ (And.intro h₀ h₂)

/-- The box of an edge contains no other vertex. -/
theorem InSpan.eq_or_eq_of_adjacent {p q v : Vertex} (hpq : Adjacent p q)
    (h : InSpan p q (latticePoint v)) : v = p ∨ v = q := by
  obtain ⟨h₁, h₂, h₃⟩ := h.coords
  have := hpq.mem_unitSteps
  simp only [unitSteps, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
  simp only [Vertex.ext_iff]
  rcases this with e | e | e | e | e | e <;> omega

/-- Neighbours differ by one along one axis. -/
theorem Adjacent.along_axis {p q : Vertex} (h : Adjacent p q) :
    ((q.x = p.x + 1 ∨ q.x = p.x - 1) ∧ q.y = p.y ∧ q.z = p.z) ∨
      ((q.y = p.y + 1 ∨ q.y = p.y - 1) ∧ q.x = p.x ∧ q.z = p.z) ∨
      ((q.z = p.z + 1 ∨ q.z = p.z - 1) ∧ q.x = p.x ∧ q.y = p.y) := by
  have := h.mem_unitSteps
  simp only [unitSteps, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
  rcases this with e | e | e | e | e | e
  exacts [Or.inl ⟨Or.inl (by omega), by omega, by omega⟩,
    Or.inl ⟨Or.inr (by omega), by omega, by omega⟩,
    Or.inr (Or.inl ⟨Or.inl (by omega), by omega, by omega⟩),
    Or.inr (Or.inl ⟨Or.inr (by omega), by omega, by omega⟩),
    Or.inr (Or.inr ⟨Or.inl (by omega), by omega, by omega⟩),
    Or.inr (Or.inr ⟨Or.inr (by omega), by omega, by omega⟩)]

/-- The box of a square contains its four vertices only. -/
theorem IsSquareCycle.eq_of_inSpan {a b c d v : Vertex} (hs : IsSquareCycle a b c d)
    (h : InSpan a d (latticePoint v)) : v = a ∨ v = b ∨ v = c ∨ v = d := by
  obtain ⟨h₁, h₂, h₃⟩ := h.coords
  obtain ⟨⟨e₁, e₂, e₃⟩, o₁, o₂, o₃⟩ := hs.coords
  have hv : (v.x = a.x ∨ v.x = d.x) ∧ (v.y = a.y ∨ v.y = d.y) ∧ (v.z = a.z ∨ v.z = d.z) := by
    rcases hs.ab.along_axis with ⟨k₀, k₁, k₂⟩ | ⟨k₀, k₁, k₂⟩ | ⟨k₀, k₁, k₂⟩ <;>
      rcases hs.ac.along_axis with ⟨l₀, l₁, l₂⟩ | ⟨l₀, l₁, l₂⟩ | ⟨l₀, l₁, l₂⟩ <;>
      refine ⟨?_, ?_, ?_⟩ <;> omega
  simp only [Vertex.ext_iff]
  rcases hs.ab.along_axis with ⟨-, k₁, k₂⟩ | ⟨-, k₁, k₂⟩ | ⟨-, k₁, k₂⟩ <;>
    rcases hs.ac.along_axis with ⟨-, l₁, l₂⟩ | ⟨-, l₁, l₂⟩ | ⟨-, l₁, l₂⟩ <;>
    rcases hv with ⟨m₁ | m₁, m₂ | m₂, m₃ | m₃⟩ <;>
    first
      | exact Or.inl ⟨by omega, by omega, by omega⟩
      | exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))

/-- The box of two vertices is convex. -/
theorem inSpan_convex {m m' : Vertex} {x y : R3} (hx : InSpan m m' x) (hy : InSpan m m' y)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) : InSpan m m' (s • x + t • y) :=
  fun k => by simpa using convex_uIcc _ _ (hx k) (hy k) hs ht hst

/-- Both vertices span their box. -/
theorem inSpan_left (m m' : Vertex) : InSpan m m' (latticePoint m) := fun _ => Set.left_mem_uIcc

/-- Both vertices span their box. -/
theorem inSpan_right (m m' : Vertex) : InSpan m m' (latticePoint m') := fun _ => Set.right_mem_uIcc

/-- An integer box that contains a point between two successive integers contains both. -/
theorem mem_uIcc_of_openSegment {a b m m' : ℤ} (hab : (a - b).natAbs ≤ 1) {t : ℝ} (h₀ : 0 < t)
    (h₁ : t < 1) (h : (1 - t) * a + t * b ∈ Set.uIcc (m : ℝ) m') :
    (a : ℝ) ∈ Set.uIcc (m : ℝ) m' ∧ (b : ℝ) ∈ Set.uIcc (m : ℝ) m' := by
  have key : ∀ l : ℤ, ((l : ℝ) ≤ (1 - t) * a + t * b → l ≤ a ∧ l ≤ b) ∧
      ((1 - t) * a + t * b ≤ l → a ≤ l ∧ b ≤ l) := by
    intro l
    rcases (show b = a ∨ b = a + 1 ∨ b = a - 1 by omega) with rfl | rfl | rfl
    · constructor <;> intro hl
      · have : (l : ℝ) ≤ (b : ℝ) := by linear_combination hl
        exact ⟨Int.cast_le.1 this, Int.cast_le.1 this⟩
      · have : (b : ℝ) ≤ (l : ℝ) := by linear_combination hl
        exact ⟨Int.cast_le.1 this, Int.cast_le.1 this⟩
    all_goals
      push_cast
      constructor <;> intro hl
    · have : (l : ℝ) < ((a + 1 : ℤ) : ℝ) := by push_cast; nlinarith
      have := Int.cast_lt.1 this
      omega
    · have : ((a : ℤ) : ℝ) < l := by nlinarith
      have := Int.cast_lt.1 this
      omega
    · have : (l : ℝ) < (a : ℝ) := by nlinarith
      have := Int.cast_lt.1 this
      omega
    · have : ((a - 1 : ℤ) : ℝ) < l := by push_cast; nlinarith
      have := Int.cast_lt.1 this
      omega
  simp only [Set.mem_uIcc] at h ⊢
  norm_cast
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact ⟨Or.inl ⟨((key m).1 h).1, ((key m').2 h').1⟩, Or.inl ⟨((key m).1 h).2, ((key m').2 h').2⟩⟩
  · exact ⟨Or.inr ⟨((key m').1 h).1, ((key m).2 h').1⟩, Or.inr ⟨((key m').1 h).2, ((key m).2 h').2⟩⟩

/-- An edge that meets a box has an end there, or is in it with both. -/
theorem eq_or_inSpan_of_mem_segment {p q m m' : Vertex} (hpq : Adjacent p q) {x : R3}
    (hx : x ∈ segment ℝ (latticePoint p) (latticePoint q)) (hm : InSpan m m' x) :
    x = latticePoint p ∨ x = latticePoint q ∨
      (InSpan m m' (latticePoint p) ∧ InSpan m m' (latticePoint q)) := by
  rw [segment_eq_image] at hx
  obtain ⟨t, ⟨h₀, h₁⟩, rfl⟩ := hx
  rcases h₀.eq_or_lt with rfl | h₀
  · simp
  rcases h₁.eq_or_lt with rfl | h₁
  · simp
  unfold Adjacent at hpq
  refine Or.inr (Or.inr (forall_and.1 fun k => ?_))
  obtain ⟨p₀, p₁, p₂⟩ := latticePoint_apply p
  obtain ⟨q₀, q₁, q₂⟩ := latticePoint_apply q
  obtain ⟨m₀, m₁, m₂⟩ := latticePoint_apply m
  obtain ⟨n₀, n₁, n₂⟩ := latticePoint_apply m'
  have hk := hm k
  fin_cases k <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, p₀, p₁, p₂, q₀, q₁, q₂, m₀, m₁, m₂, n₀, n₁, n₂] at hk ⊢ <;>
    exact mem_uIcc_of_openSegment (by omega) h₀ h₁ hk

/-- A point of a segment from a vertex is in the box of the ends. -/
theorem inSpan_of_mem_segment {p q : Vertex} {x : R3}
    (hx : x ∈ segment ℝ (latticePoint p) (latticePoint q)) : InSpan p q x := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  exact inSpan_convex (inSpan_left _ _) (inSpan_right _ _) hs ht hst

/-- The coordinates along two adjacent sides of a square are unique. -/
theorem IsSquareCycle.coeff_eq {a b c d : Vertex} (hs : IsSquareCycle a b c d) {s t s' t' : ℝ}
    (h : s • (latticePoint b - latticePoint a) + t • (latticePoint c - latticePoint a) =
      s' • (latticePoint b - latticePoint a) + t' • (latticePoint c - latticePoint a)) :
    s = s' ∧ t = t' := by
  obtain ⟨-, o₁, o₂, o₃⟩ := hs.coords
  have hk : ∀ k, (s - s') * (latticePoint b k - latticePoint a k) +
      (t - t') * (latticePoint c k - latticePoint a k) = 0 := fun k => by
    have := congrArg (fun v : R3 => v k) h
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at this
    linarith
  have h₀ := hk 0
  have h₁ := hk 1
  have h₂ := hk 2
  simp only [(latticePoint_apply _).1, (latticePoint_apply _).2.1,
    (latticePoint_apply _).2.2] at h₀ h₁ h₂
  have key : ∀ {u v : ℤ}, v = 0 → u ≠ 0 → ∀ {p q : ℝ}, p * u + q * v = 0 → p = 0 := by
    intro u v hv hu p q e
    subst hv
    simpa [hu] using e
  have hb := hs.ab
  have hc := hs.ac
  unfold Adjacent at hb hc
  refine ⟨?_, ?_⟩ <;> rw [← sub_eq_zero]
  · rcases (show b.x ≠ a.x ∨ b.y ≠ a.y ∨ b.z ≠ a.z by omega) with e | e | e
    · exact key (v := c.x - a.x) (u := b.x - a.x) (by omega) (by omega) (by push_cast; exact h₁)
    · exact key (v := c.y - a.y) (u := b.y - a.y) (by omega) (by omega) (by push_cast; exact h₀)
    · exact key (v := c.z - a.z) (u := b.z - a.z) (by omega) (by omega) (by push_cast; exact h₂)
  · rcases (show c.x ≠ a.x ∨ c.y ≠ a.y ∨ c.z ≠ a.z by omega) with e | e | e
    · exact key (v := b.x - a.x) (u := c.x - a.x) (q := s - s') (by omega) (by omega)
        (by push_cast; linarith)
    · exact key (v := b.y - a.y) (u := c.y - a.y) (q := s - s') (by omega) (by omega)
        (by push_cast; linarith)
    · exact key (v := b.z - a.z) (u := c.z - a.z) (q := s - s') (by omega) (by omega)
        (by push_cast; linarith)

/-- The fourth vertex of a square. -/
theorem IsSquareCycle.latticePoint_eq {a b c d : Vertex} (hs : IsSquareCycle a b c d) :
    latticePoint d = latticePoint a + ((1 : ℝ) • (latticePoint b - latticePoint a) +
      (1 : ℝ) • (latticePoint c - latticePoint a)) := by
  obtain ⟨⟨e₁, e₂, e₃⟩, -⟩ := hs.coords
  ext k
  fin_cases k <;> simp [latticePoint, e₁, e₂, e₃] <;> ring

variable {n : ℕ}

/-- The polygonal link through lists of lattice vertices. -/
noncomputable def latticeLink (P : Fin n → List Vertex) : PolyLink n :=
  fun i => (P i).map latticePoint

/-- Lists of lattice vertices are a link: cycles of neighbours, at least three long, that do not
repeat a vertex and share none. -/
structure IsLatticeLink (P : Fin n → List Vertex) : Prop where
  /-- Every component has at least three vertices. -/
  three_le : ∀ i, 3 ≤ (P i).length
  /-- No component repeats a vertex. -/
  nodup : ∀ i, (P i).Nodup
  /-- Two components share no vertex. -/
  disjoint : ∀ i j, i ≠ j → ∀ v ∈ P i, v ∉ P j
  /-- Successive vertices are neighbours, also the last and the first. -/
  adjacent : ∀ i, ∀ e ∈ (P i).zip ((P i).rotate 1), Adjacent e.1 e.2

/-- The edges of the drawn component are the drawn edges. -/
theorem edgeList_map_latticePoint (l : List Vertex) :
    edgeList (l.map latticePoint) =
      (l.zip (l.rotate 1)).map (Prod.map latticePoint latticePoint) := by
  rw [edgeList, ← List.map_rotate, List.zip_map]

/-- Pairs of successive vertices do not depend on the first vertex. -/
theorem mem_zip_rotate_of_isRotated {l l' : List Vertex} (h : l ~r l') {e : Vertex × Vertex} :
    e ∈ l.zip (l.rotate 1) ↔ e ∈ l'.zip (l'.rotate 1) := by
  have hinj := latticePoint_injective.prodMap latticePoint_injective
  rw [← List.mem_map_of_injective hinj, ← List.mem_map_of_injective hinj (l := l'.zip _),
    ← edgeList_map_latticePoint, ← edgeList_map_latticePoint]
  exact mem_edgeList_of_isRotated (h.map latticePoint)

/-- An edge of the drawn link is a drawn pair of successive vertices. -/
theorem exists_of_mem_edges_latticeLink {P : Fin n → List Vertex} {e : R3 × R3}
    (he : e ∈ (latticeLink P).edges) :
    ∃ i, ∃ f ∈ (P i).zip ((P i).rotate 1), e = (latticePoint f.1, latticePoint f.2) := by
  obtain ⟨i, hi⟩ := he
  rw [latticeLink, edgeList_map_latticePoint, List.mem_map] at hi
  obtain ⟨f, hf, rfl⟩ := hi
  exact ⟨i, f, hf, rfl⟩

/-- Successive vertices of a list are in the list. -/
theorem mem_of_mem_zip_rotate {l : List Vertex} {e : Vertex × Vertex} (h : e ∈ l.zip (l.rotate 1)) :
    e.1 ∈ l ∧ e.2 ∈ l :=
  ⟨(List.of_mem_zip h).1, List.mem_rotate.1 (List.of_mem_zip h).2⟩

/-- A lattice link has no edge that occurs in both directions. -/
theorem IsLatticeLink.swap_notMem {P : Fin n → List Vertex} (h : IsLatticeLink P) {i j : Fin n}
    {p q : Vertex} (hi : (p, q) ∈ (P i).zip ((P i).rotate 1)) :
    (q, p) ∉ (P j).zip ((P j).rotate 1) := by
  intro hj
  obtain rfl : i = j := by
    by_contra hij
    exact h.disjoint i j hij p (mem_of_mem_zip_rotate hi).1 (mem_of_mem_zip_rotate hj).2
  obtain ⟨r, hr, er⟩ := List.mem_iff_getElem.1 hi
  obtain ⟨r', hr', er'⟩ := List.mem_iff_getElem.1 hj
  simp only [List.getElem_zip, List.getElem_rotate, Prod.mk.injEq] at er er'
  have e₁ := (h.nodup i).getElem_inj_iff.1 (er.1.trans er'.2.symm)
  have e₂ := (h.nodup i).getElem_inj_iff.1 (er'.1.trans er.2.symm)
  have h3 := h.three_le i
  simp only [List.length_zip, List.length_rotate, min_self] at hr hr'
  rcases (show r + 1 = (P i).length ∨ r + 1 < (P i).length by omega) with hl | hl
  · rw [hl, Nat.mod_self] at e₂
    subst e₂
    rw [Nat.mod_eq_of_lt (by omega)] at e₁
    omega
  · rw [Nat.mod_eq_of_lt hl] at e₂
    subst e₂
    rcases (show r + 1 + 1 = (P i).length ∨ r + 1 + 1 < (P i).length by omega) with hl' | hl'
    · rw [hl', Nat.mod_self] at e₁
      omega
    · rw [Nat.mod_eq_of_lt hl'] at e₁
      omega

/-- **A lattice link is drawn as an embedded polygonal link.** -/
theorem IsLatticeLink.embedded {P : Fin n → List Vertex} (h : IsLatticeLink P) :
    (latticeLink P).Embedded where
  three_le i := by simpa [latticeLink] using h.three_le i
  nodup i := (h.nodup i).map latticePoint_injective
  disjoint i j hij v hv hv' := by
    simp only [latticeLink, List.mem_map] at hv hv'
    obtain ⟨a, ha, rfl⟩ := hv
    obtain ⟨b, hb, e⟩ := hv'
    exact h.disjoint i j hij a ha (latticePoint_injective e ▸ hb)
  inter e he e' he' hne x hx hx' := by
    have key : ∀ {i j} {f g : Vertex × Vertex}, f ∈ (P i).zip ((P i).rotate 1) →
        g ∈ (P j).zip ((P j).rotate 1) → f ≠ g →
        x ∈ segment ℝ (latticePoint f.1) (latticePoint f.2) →
        x ∈ segment ℝ (latticePoint g.1) (latticePoint g.2) →
        x = latticePoint f.1 ∨ x = latticePoint f.2 := by
      rintro i j ⟨p, q⟩ ⟨p', q'⟩ hf hg hfg hxf hxg
      rcases eq_or_inSpan_of_mem_segment (h.adjacent i _ hf) hxf (inSpan_of_mem_segment hxg) with
        hp | hp | ⟨hp, hq⟩
      · exact Or.inl hp
      · exact Or.inr hp
      have hadj := h.adjacent j _ hg
      dsimp only at hp hq hadj hxf hxg ⊢
      have hne : p ≠ q := by
        rintro rfl
        have := h.adjacent i _ hf
        simp [Adjacent] at this
      rcases hp.eq_or_eq_of_adjacent hadj with rfl | rfl <;>
        rcases hq.eq_or_eq_of_adjacent hadj with rfl | rfl
      · exact absurd rfl hne
      · obtain rfl : i = j := by
          by_contra hij
          exact h.disjoint i j hij _ (mem_of_mem_zip_rotate hf).1 (mem_of_mem_zip_rotate hg).1
        exact absurd rfl hfg
      · exact absurd hg (h.swap_notMem hf)
      · exact absurd rfl hne
    obtain ⟨i, f, hf, rfl⟩ := exists_of_mem_edges_latticeLink he
    obtain ⟨j, g, hg, rfl⟩ := exists_of_mem_edges_latticeLink he'
    have hfg : f ≠ g := fun e => hne (by rw [e])
    exact ⟨key hf hg hfg hx hx', key hg hf hfg.symm hx' hx⟩

/-- The edge of two successive vertices is pushed across a square whose other vertices are off
the link. -/
def IsSquarePush (P P' : Fin n → List Vertex) : Prop :=
  ∃ (i : Fin n) (a b c d : Vertex) (l : List Vertex), P i ~r (a :: b :: l) ∧
    IsSquareCycle a b c d ∧ (∀ j, c ∉ P j ∧ d ∉ P j) ∧
    P' = Function.update P i (a :: c :: d :: b :: l)

/-- A push gives a lattice link again. -/
theorem IsSquarePush.isLatticeLink {P P' : Fin n → List Vertex} (hp : IsSquarePush P P')
    (h : IsLatticeLink P) : IsLatticeLink P' := by
  obtain ⟨i, a, b, c, d, l, hrot, hs, hoff, rfl⟩ := hp
  have hcd : c ≠ d := by
    rintro rfl
    exact absurd hs.cd (by simp [Adjacent])
  have hmem : ∀ {v}, v ∈ a :: c :: d :: b :: l → v = c ∨ v = d ∨ v ∈ P i := fun {v} hv => by
    rw [hrot.mem_iff]
    simp only [List.mem_cons] at hv ⊢
    tauto
  have hnd := hrot.nodup_iff.1 (h.nodup i)
  have hoff' : c ∉ a :: b :: l ∧ d ∉ a :: b :: l :=
    ⟨fun e => (hoff i).1 (hrot.mem_iff.2 e), fun e => (hoff i).2 (hrot.mem_iff.2 e)⟩
  refine ⟨fun j => ?_, fun j => ?_, fun j k hjk v hj hk => ?_, fun j => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · simp
    · simpa [hj] using h.three_le j
  · rcases eq_or_ne j i with rfl | hj
    · simp only [List.nodup_cons, List.mem_cons, not_or] at hnd hoff'
      simp only [Function.update_self, List.nodup_cons, List.mem_cons, not_or]
      obtain ⟨⟨hab, hal⟩, hbl, hl⟩ := hnd
      obtain ⟨⟨hca, hcb, hcl⟩, hda, hdb, hdl⟩ := hoff'
      exact ⟨⟨Ne.symm hca, Ne.symm hda, hab, hal⟩, ⟨hcd, hcb, hcl⟩, ⟨hdb, hdl⟩, hbl, hl⟩
    · simpa [hj] using h.nodup j
  · rcases eq_or_ne j i with rfl | hji
    · simp only [Function.update_self, Function.update_of_ne hjk.symm] at hj hk
      rcases hmem hj with rfl | rfl | hv
      exacts [(hoff k).1 hk, (hoff k).2 hk, h.disjoint j k hjk v hv hk]
    rcases eq_or_ne k i with rfl | hki
    · simp only [Function.update_self, Function.update_of_ne hji] at hj hk
      rcases hmem hk with rfl | rfl | hv
      exacts [(hoff j).1 hj, (hoff j).2 hj, h.disjoint j k hjk v hj hv]
    simp only [Function.update_of_ne hji, Function.update_of_ne hki] at hj hk
    exact h.disjoint j k hjk v hj hk
  · rcases eq_or_ne j i with rfl | hj
    · have hold := fun e he => h.adjacent j e ((mem_zip_rotate_of_isRotated hrot).2 he)
      simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.zip_cons_cons,
        List.mem_cons] at hold
      simp only [Function.update_self, List.rotate_cons_succ, List.rotate_zero, List.cons_append,
        List.zip_cons_cons, List.mem_cons]
      rintro e (rfl | rfl | rfl | he)
      exacts [hs.ac, hs.cd, hs.db, hold e (Or.inr he)]
    · simpa [hj] using h.adjacent j

/-- **A push keeps the class.** -/
theorem IsSquarePush.isRoundedBy {P P' : Fin n → List Vertex} (hp : IsSquarePush P P')
    (h : IsLatticeLink P) {L : Knot.Link 𝓘(ℝ, R3) R3 n}
    (hL : Knot.IsRoundedBy (latticeLink P) L) : Knot.IsRoundedBy (latticeLink P') L := by
  obtain ⟨i, a, b, c, d, l, hrot, hs, hoff, rfl⟩ := hp
  set A := latticePoint a with hA
  set B := latticePoint b with hB
  set C := latticePoint c with hC
  set D := latticePoint d with hD
  have hDeq : D = A + ((1 : ℝ) • (B - A) + (1 : ℝ) • (C - A)) := hs.latticePoint_eq
  -- the square meets the link in the edge only
  have hsquare : ∀ x ∈ (latticeLink P).carrier, InSpan a d x → x ∈ segment ℝ A B := by
    rintro x ⟨e, he, hx⟩ hspan
    obtain ⟨j, f, hf, rfl⟩ := exists_of_mem_edges_latticeLink he
    have hend : ∀ v ∈ P j, InSpan a d (latticePoint v) → v = a ∨ v = b := fun v hv hv' => by
      rcases hs.eq_of_inSpan hv' with rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl, absurd hv (hoff j).1, absurd hv (hoff j).2]
    have hmem : ∀ v ∈ P j, InSpan a d (latticePoint v) → latticePoint v ∈ segment ℝ A B :=
      fun v hv hv' => by
        rcases hend v hv hv' with rfl | rfl
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    rcases eq_or_inSpan_of_mem_segment (h.adjacent j f hf) hx hspan with rfl | rfl | ⟨h₁, h₂⟩
    · exact hmem _ (mem_of_mem_zip_rotate hf).1 hspan
    · exact hmem _ (mem_of_mem_zip_rotate hf).2 hspan
    · exact (convex_segment A B).segment_subset (hmem _ (mem_of_mem_zip_rotate hf).1 h₁)
        (hmem _ (mem_of_mem_zip_rotate hf).2 h₂) hx
  have hcorner : InSpan a d A ∧ InSpan a d B ∧ InSpan a d C ∧ InSpan a d D := by
    obtain ⟨⟨e₁, e₂, e₃⟩, o₁, o₂, o₃⟩ := hs.coords
    refine ⟨inSpan_left _ _, fun k => ?_, fun k => ?_, inSpan_right _ _⟩ <;> fin_cases k <;>
      simp only [hB, hC, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, (latticePoint_apply _).1,
        (latticePoint_apply _).2.1, (latticePoint_apply _).2.2, Set.mem_uIcc] <;>
      norm_cast <;> omega
  have htri : ∀ {U V W : R3}, InSpan a d U → InSpan a d V → InSpan a d W →
      ∀ x ∈ triangle U V W, InSpan a d x := by
    rintro U V W hU hV hW x ⟨p, q, r, hp, hq, hr, hsum, rfl⟩ k
    have := convex_uIcc (𝕜 := ℝ) (latticePoint a k : ℝ) (latticePoint d k)
    simpa [Fin.sum_univ_three] using this.sum_mem (t := Finset.univ) (w := ![p, q, r])
      (z := ![U k, V k, W k]) (fun j _ => by fin_cases j <;> simpa) 
      (by simp [Fin.sum_univ_three, hsum])
      (fun j _ => by fin_cases j <;> simp [hU k, hV k, hW k])
  have hrot' : (latticeLink P i) ~r (A :: B :: l.map latticePoint) := hrot.map latticePoint
  set P₁ : PolyLink n :=
    Function.update (latticeLink P) i (A :: D :: B :: l.map latticePoint) with hP₁
  have hm₁ : Move (latticeLink P) P₁ := by
    refine ⟨i, A, B, D, _, hrot', rfl, Or.inr ⟨fun t e => ?_, fun x hx hx' =>
      hsquare x hx' (htri hcorner.1 hcorner.2.1 hcorner.2.2.2 x hx)⟩⟩
    rw [hDeq, add_right_inj] at e
    have := (hs.coeff_eq (s' := t) (t' := 0) (e.trans (by module))).2
    norm_num at this
  have hE₁ := hm₁.embedded h.embedded
  have hm₂ : Move P₁ (latticeLink (Function.update P i (a :: c :: d :: b :: l))) := by
    refine ⟨i, A, D, C, B :: l.map latticePoint, ?_, ?_, Or.inr ⟨fun t e => ?_, fun x hx hx' => ?_⟩⟩
    · rw [hP₁, Function.update_self]
    · rw [hP₁, Function.update_idem]
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [latticeLink, hA, hB, hC, hD]
      · simp [latticeLink, hj]
    · have := hs.coeff_eq (s := 0) (t := 1) (s' := t) (t' := t) ?_
      · linarith [this.1, this.2]
      rw [hDeq] at e
      rw [← sub_eq_zero] at e ⊢
      rw [← e]
      module
    · obtain ⟨p, q, r, hp, hq, hr, hsum, hxe⟩ := hx
      have hcoord : x - A = q • (B - A) + (q + r) • (C - A) := by
        obtain rfl : p = 1 - q - r := by linarith
        rw [hxe, hDeq]
        module
      rcases carrier_insert_subset h.embedded hrot' D hx' with hxP | hxP | hxP
      · obtain ⟨s, t, hs₀, ht₀, hst, hxs⟩ :=
          hsquare x hxP (htri hcorner.1 hcorner.2.2.2 hcorner.2.2.1 x
            ⟨p, q, r, hp, hq, hr, hsum, hxe⟩)
        obtain rfl : s = 1 - t := by linarith
        obtain ⟨e₁, e₂⟩ := hs.coeff_eq (s := q) (t := q + r) (s' := t) (t' := 0)
          (hcoord.symm.trans (by rw [← hxs]; module))
        have hr₀ : r = 0 := by linarith
        have hq₀ : q = 0 := by linarith
        refine ⟨1, 0, zero_le_one, le_rfl, add_zero 1, ?_⟩
        rw [hxe, hr₀, hq₀, show p = 1 by linarith]
        simp
      · exact hxP
      · obtain ⟨s, t, hs₀, ht₀, hst, hxs⟩ := hxP
        obtain rfl : s = 1 - t := by linarith
        obtain ⟨e₁, e₂⟩ := hs.coeff_eq (s := q) (t := q + r) (s' := 1) (t' := 1 - t)
          (hcoord.symm.trans (by rw [← hxs, hDeq]; module))
        refine ⟨0, 1, le_rfl, zero_le_one, zero_add 1, ?_⟩
        rw [hxe, e₁, show r = 0 by linarith, show p = 0 by linarith]
        simp
  exact (hL.move h.embedded hm₁).move hE₁ hm₂

/-- **Pushes keep the class, in both directions.** -/
theorem IsLatticeLink.isRoundedBy_iff_of_reflTransGen {P P' : Fin n → List Vertex}
    (h : IsLatticeLink P) (hpush : Relation.ReflTransGen IsSquarePush P P')
    {L : Knot.Link 𝓘(ℝ, R3) R3 n} :
    IsLatticeLink P' ∧
      (Knot.IsRoundedBy (latticeLink P) L ↔ Knot.IsRoundedBy (latticeLink P') L) := by
  induction hpush with
  | refl => exact ⟨h, Iff.rfl⟩
  | tail _ hp ih =>
    obtain ⟨hQ, hiff⟩ := ih
    refine ⟨hp.isLatticeLink hQ, hiff.trans ⟨fun hL => hp.isRoundedBy hQ hL, fun hL => ?_⟩⟩
    obtain ⟨L₀, hL₀⟩ := Knot.exists_isRoundedBy hQ.embedded
    exact hL₀.trans_isotopic
      ((hp.isRoundedBy hQ hL₀).isotopic hL (hp.isLatticeLink hQ).embedded)

end Grid.Cubical
