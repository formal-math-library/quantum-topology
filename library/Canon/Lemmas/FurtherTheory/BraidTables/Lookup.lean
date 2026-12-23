/-
The gluing of the complex of a closed braid in terms of tables that can be evaluated.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Triangulation

/-!
# Evaluating the complex of a closed braid

The gluing of the complex of a closed braid finds the edge of the diagram at an end by a search.
When the lengths of the edges and the edge that stops at each end are given as tables, the sides of
the faces and the edges that belong to the link can be evaluated.

## Main definitions

* `FurtherTheory.BraidTables.Lookup`: tables of the lengths of the edges and of the edges that stop
  at an end.
* `FurtherTheory.BraidTables.tetEquiv`: the numbering of the tetrahedra.
* `FurtherTheory.BraidTables.Lookup.toSide`, `isMarked`: the evaluated sides and link edges.

## Main results

* `FurtherTheory.BraidTables.Lookup.toSide_eq`: the evaluated sides are the sides.
* `FurtherTheory.BraidTables.Lookup.mem_linkSet_iff`: the points of the link are those of the
  evaluated link edges.
-/

open TuraevViro QuantumHyperbolic QuantumHyperbolic.BraidComplex

namespace FurtherTheory.BraidTables

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The number of a tetrahedron: first the corners, then the pairs of an edge and a side. -/
def tetNumber {w : List (Fin (n - 1) × Bool)} : Tet w → ℕ
  | .inl (c, b, v) => 4 * c.val + 2 * b.toNat + v.toNat
  | .inr ((c, i), s) => 4 * w.length + 4 * c.val + 2 * i.toNat + s.toNat

/-- The numbers are below eight times the length. -/
theorem tetNumber_lt {w : List (Fin (n - 1) × Bool)} (t : Tet w) :
    tetNumber t < 8 * w.length := by
  rcases t with ⟨c, b, v⟩ | ⟨⟨c, b⟩, v⟩ <;>
  · have := c.isLt
    have := b.toNat_le
    have := v.toNat_le
    simp only [tetNumber]
    omega

/-- Different tetrahedra have different numbers. -/
theorem tetNumber_injective {w : List (Fin (n - 1) × Bool)} :
    Function.Injective (tetNumber (w := w)) := by
  intro t t' h
  rcases t with ⟨c, b, v⟩ | ⟨⟨c, b⟩, v⟩ <;> rcases t' with ⟨c', b', v'⟩ | ⟨⟨c', b'⟩, v'⟩ <;>
    simp only [tetNumber] at h <;>
    have := c.isLt <;> have := c'.isLt <;> cases b <;> cases v <;> cases b' <;> cases v' <;>
    simp only [Bool.toNat_false, Bool.toNat_true] at h <;>
    first
      | omega
      | (obtain rfl : c = c' := Fin.ext (by omega); rfl)

/-- The numbering of the tetrahedra. -/
noncomputable def tetEquiv : Tet w ≃ Fin (8 * w.length) :=
  Equiv.ofBijective (fun t => ⟨tetNumber t, tetNumber_lt t⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h => tetNumber_injective (congrArg Fin.val h), by simp; ring⟩)

/-- Tables for a closed braid: the number of letters over which an edge of the diagram runs, and the
edge that stops at an end. -/
structure Lookup where
  /-- The length of an edge. -/
  length : Edge w → ℕ
  /-- The edge that stops at a crossing in the outer or inner slot. -/
  arriving : Fin w.length × Bool → Edge w

namespace Lookup

variable {w} (D : Lookup w)

/-- The last end of an edge. -/
def target (e : Edge w) : End w :=
  let c : Fin w.length := ⟨(e.1.val + D.length e) % w.length, Nat.mod_lt _ e.1.pos⟩
  (c, false, (w.get c).1.val != (w.get e.1).1.val + e.2.toNat)

/-- Whether an end is on the strand that passes over. -/
def isOver (h : End w) : Bool := (xor h.2.1 h.2.2) == (w.get h.1).2

/-- The number of the point of an end. -/
def endCode (h : End w) : ℕ := 2 + 2 * h.1.val + (isOver h).toNat

/-- Whether the point at the first end of an edge is the later one. -/
def reversed (e : Edge w) : Bool :=
  decide (endCode (D.target e) < endCode ((e.1, true, e.2) : End w))

/-- The edge at an end. -/
def edgeAt (h : End w) : Edge w := bif h.2.1 then (h.1, h.2.2) else D.arriving (h.1, h.2.2)

/-- Whether an edge is the one that is replaced by the path through the poles. -/
def isCut (e : Edge w) : Bool :=
  decide (w.length ≤ e.1.val + D.length e) && ((w.get e.1).1.val + e.2.toNat == 0)

/-- The sides of the faces. -/
def toSide : Face w × Bool → Tet w × Fin 4
  | (.atCrossing h, s) => (.inl (h.1, s, bif s then h.2.2 else h.2.1), bif isOver h then 0 else 1)
  | (.atPoles h i, false) =>
      (.inl (h.1, i == h.2.2, bif i == h.2.2 then h.2.2 else h.2.1), bif isOver h then 2 else 3)
  | (.atPoles h i, true) =>
      (.inr (D.edgeAt h, i), bif h.2.1 == D.reversed (D.edgeAt h) then 2 else 3)
  | (.atEdge e u, s) => (.inr (e, s), bif u then 1 else 0)

/-- The tables are right: each edge meets a crossing in its slot after its length and not before,
and the edges that stop at the ends stop there. -/
def IsCorrect : Prop :=
  (∀ e : Edge w, (0 < D.length e ∧
      (gen w ⟨(e.1.val + D.length e) % w.length, Nat.mod_lt _ e.1.pos⟩ = gen w e.1 + e.2.toNat ∨
        gen w ⟨(e.1.val + D.length e) % w.length, Nat.mod_lt _ e.1.pos⟩ + 1 =
          gen w e.1 + e.2.toNat)) ∧
      ∀ m < D.length e, ¬ (0 < m ∧
        (gen w ⟨(e.1.val + m) % w.length, Nat.mod_lt _ e.1.pos⟩ = gen w e.1 + e.2.toNat ∨
          gen w ⟨(e.1.val + m) % w.length, Nat.mod_lt _ e.1.pos⟩ + 1 = gen w e.1 + e.2.toNat))) ∧
    ∀ c : Fin w.length × Bool, D.target (D.arriving c) = (c.1, false, c.2)

instance : Decidable D.IsCorrect := by
  unfold IsCorrect gen
  infer_instance

variable {D}

/-- The length of an edge is the number of letters over which it runs. -/
theorem offset_eq (h : D.IsCorrect) (e : Edge w) : offset w e = D.length e :=
  (Nat.find_eq_iff _).2 (h.1 e)

/-- The last end of an edge. -/
theorem target_eq (h : D.IsCorrect) (e : Edge w) : BraidComplex.target w e = D.target e := by
  simp only [BraidComplex.target, target, offset_eq h, gen, slot, source]

/-- The edge at an end. -/
theorem edgeAt_eq (h : D.IsCorrect) (x : End w) : BraidComplex.edgeAt w x = D.edgeAt x := by
  obtain ⟨c, _ | _, i⟩ := x
  · rw [show ((c, false, i) : End w) = BraidComplex.target w (D.arriving (c, i)) from
      ((target_eq h _).trans (h.2 (c, i))).symm, edgeAt_target, target_eq h, h.2 (c, i)]
    rfl
  · rfl

/-- Whether the point at the first end of an edge is the later one. -/
theorem reversed_eq (h : D.IsCorrect) (e : Edge w) :
    BraidComplex.reversed w e = D.reversed e := by
  simp only [BraidComplex.reversed, reversed, target_eq h]
  rfl

/-- The edge that is replaced. -/
theorem isCut_eq (h : D.IsCorrect) (e : Edge w) : BraidComplex.isCut w e = D.isCut e := by
  simp only [BraidComplex.isCut, wraps, isCut, offset_eq h]
  rfl

/-- **The evaluated sides are the sides.** -/
theorem toSide_eq (h : D.IsCorrect) (x : Face w × Bool) : side w x = D.toSide x := by
  obtain ⟨f, s⟩ := x
  rcases f with y | ⟨y, i⟩ | ⟨e, u⟩
  · rfl
  · cases s
    · rfl
    · simp only [side, Equiv.coe_fn_mk, BraidComplex.toSide, toSide, edgeAt_eq h, reversed_eq h]
  · rfl

variable (D)

/-- Whether the edge of a tetrahedron given by a pair, in the order of `edgePair`, belongs to the
link. -/
def isMarked (t : Tet w) (p : Fin 3 × Bool) : Bool :=
  if p.1 = 0 then
    bif p.2 then
      match t with
      | .inl k => cornerStrip w k == 0
      | .inr (e, s) => slot w (source w e) + s.toNat == 0
    else
      match t with
      | .inl _ => false
      | .inr (e, _) => !D.isCut e
  else
    let l := (p.1 == 1) == p.2
    let h : End w := match t with
      | .inl k => cornerEnd w k l
      | .inr (e, _) => bif l == D.reversed e then source w e else D.target e
    bif p.2 == isOver h then D.isCut (D.edgeAt (h.1, p.2, !sgn w h.1))
    else D.isCut (D.edgeAt h) && (h.2.1 != isOver h)

variable {D}

/-- The outer face is in the strip `0`. -/
theorem isLinkLabel_regionAt (K : ℕ) (c : Fin w.length) :
    IsLinkLabel w (regionAt w K c) ↔ K = 0 := by
  by_cases h0 : K = 0
  · rw [regionAt, if_pos h0]
    exact ⟨fun _ => h0, fun _ => trivial⟩
  · refine ⟨fun h => ?_, fun h => absurd h h0⟩
    rw [regionAt, if_neg h0] at h
    by_cases hn : n ≤ K
    · rw [if_pos hn] at h
      exact h.elim
    · rw [if_neg hn] at h
      exact h.elim

/-- The edges from the poles that belong to the link. -/
theorem isLinkLabel_poleLabel (h : D.IsCorrect) (z : Bool) (x : End w) :
    IsLinkLabel w (poleLabel w z x) ↔
      (bif z == isOver x then D.isCut (D.edgeAt (x.1, z, !sgn w x.1))
        else D.isCut (D.edgeAt x) && (x.2.1 != isOver x)) = true := by
  rw [poleLabel, show BraidComplex.isOver w x = isOver x from rfl]
  cases z == isOver x
  · simp only [cond_false, IsLinkLabel, isCut_eq h, edgeAt_eq h, Bool.and_eq_true, bne_iff_ne]
    rfl
  · simp only [cond_true, IsLinkLabel, isCut_eq h, edgeAt_eq h]

/-- **The evaluated link edges are those of the link.** -/
theorem isLinkLabel_iff (h : D.IsCorrect) (t : Tet w) (p : Fin 3 × Bool) :
    IsLinkLabel w (pairLabel w t p) ↔ D.isMarked t p = true := by
  obtain ⟨k, z⟩ := p
  unfold pairLabel isMarked
  split_ifs with h0
  · cases z
    · rcases t with t | ⟨e, s⟩
      · simp [spanLabel, IsLinkLabel]
      · simp [spanLabel, IsLinkLabel, isCut_eq h]
    · rcases t with t | ⟨e, s⟩
      · simp only [cond_true, regionLabel, isLinkLabel_regionAt, beq_iff_eq]
      · simp only [cond_true, regionLabel, isLinkLabel_regionAt, beq_iff_eq]
  · rw [isLinkLabel_poleLabel h]
    rcases t with t | ⟨e, s⟩
    · rfl
    · simp only [endAt, reversed_eq h, target_eq h]

/-- The points of a segment are those with coordinates at its ends alone. -/
theorem mem_range_edgePath_iff {M : Type*} [TopologicalSpace M]
    (φ : GluedSpace (side w) (perm w) (fun _ _ => False) ≃ₜ M) (t : Tet w) {a b : Fin 4}
    (hab : a ≠ b) (p : M) :
    p ∈ Set.range (edgePath (tri w φ) (not_ideal w φ) t a b) ↔
      ∃ x : TuraevViro.truncatedTetrahedron fun _ => False,
        (∀ i ∉ ({a, b} : Finset (Fin 4)), (x : Fin 4 → ℝ) i = 0) ∧ φ (Quot.mk _ ⟨t, x⟩) = p := by
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨⟨_, (_ : stdSimplex ℝ (Fin 4)).2, fun _ => False.elim⟩, fun i hi => ?_, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [Pi.single_eq_of_ne hi.1, Pi.single_eq_of_ne hi.2]
  · rintro ⟨⟨x, ⟨hx, hsum⟩, _⟩, h0, rfl⟩
    have hs : x a + x b = 1 := by
      rw [← hsum, ← Finset.sum_subset (Finset.subset_univ {a, b}) fun i _ hi => h0 i hi,
        Finset.sum_pair hab]
    refine ⟨⟨x b, hx b, by linarith [hx a]⟩, congrArg φ (congrArg (Quot.mk _) ?_)⟩
    refine congrArg (Sigma.mk t) (Subtype.ext (funext fun i => ?_))
    by_cases ha : i = a
    · subst ha
      simp [Pi.single_eq_of_ne hab]
      linarith
    · by_cases hb : i = b
      · subst hb
        simp [Pi.single_eq_of_ne hab.symm]
      · simpa [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hb] using
          (h0 i (by simp [ha, hb])).symm

/-- **The points of the link** are those of the marked edges. -/
theorem mem_linkSet_iff (h : D.IsCorrect)
    (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k) {M : Type*} [TopologicalSpace M]
    (φ : GluedSpace (side w) (perm w) (fun _ _ => False) ≃ₜ M) (p : M) :
    p ∈ linkSet w φ ↔ ∃ (t : Tet w) (s : TetEdge), D.isMarked t (edgePair s) = true ∧
      ∃ x : TuraevViro.truncatedTetrahedron fun _ => False,
        (∀ i ∉ s.1, (x : Fin 4 → ℝ) i = 0) ∧ φ (Quot.mk _ ⟨t, x⟩) = p := by
  constructor
  · rintro ⟨t, a, b, hab, hE, hp⟩
    refine ⟨t, ⟨{a, b}, hab⟩,
      (isLinkLabel_iff h _ _).1 ((edge_mem_linkEdges_iff w φ hgen _ _).1 hE),
      (mem_range_edgePath_iff φ t (fun e => ?_) p).1 hp⟩
    subst e
    simp at hab
  · rintro ⟨t, ⟨s, hs⟩, hE, hx⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hs
    exact ⟨t, a, b, hs, (edge_mem_linkEdges_iff w φ hgen _ _).2 ((isLinkLabel_iff h _ _).2 hE),
      (mem_range_edgePath_iff φ t hab p).2 hx⟩

end Lookup

end FurtherTheory.BraidTables
