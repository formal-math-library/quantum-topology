/-
Lemmas only: spots for rim shifts in the refinement of a junction edge.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.RefinedWindows
import Canon.Lemmas.FloerLinks.Detection.Balance.RimSpot
import Canon.Lemmas.FloerLinks.Detection.Forest.RefinedPatch
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitSampled
import Canon.Lemmas.FloerLinks.Detection.Refinement.Sampled
import Canon.Lemmas.FloerLinks.Detection.Tongue.FinsetChain

/-!
# Rim spots of a refinement

At an edge off the curve with three squares the cubes round it have three colours, the smaller on
the negative side of every square: the empty slot is inside the double quarter.  Refined thirteen
times, the middle of the edge is a rim spot in the window of the edge, off the refined curve.

## Main results

* `FloerLinks.Detection.IsSampledChain.exists_rimSpot_refined`
-/

open Grid.Cubical Finset

namespace FloerLinks.Detection

open FloerLinks.Lattice (coordinate coarseCube IsSubsquare sideCube)

/-- The four squares at an edge, by the plane and the side. -/
def edgeSlots : List (Bool × Bool) := [(true, true), (true, false), (false, true), (false, false)]

/-- A value at each slot. -/
def slotValue (n : Bool × Bool × Bool × Bool) (x : Bool × Bool) : Bool :=
  if x.1 then (if x.2 then n.1 else n.2.1) else if x.2 then n.2.2.1 else n.2.2.2

/-- The choices at a rim with the slot `m` empty: the side, and the three colours. -/
abbrev RimChoice := Bool × Bool × Bool × Bool

/-- The colour of a quarter: `i` back across the first plane of the edge, `j` across the other. -/
def quarterColour (m : Bool × Bool) (K : RimChoice) (i j : Bool) : Fin 3 :=
  rimColour K.2.1 K.2.2.1 (0, (if (if m.1 then j else i) == !m.2 then 0 else -1),
    if (if m.1 then i else j) == !K.1 then 0 else -1)

/-- The colour on a side of a slot. -/
def slotColour (m : Bool × Bool) (K : RimChoice) (x : Bool × Bool) (u : Bool) : Fin 3 :=
  if x.1 then quarterColour m K (!u) x.2 else quarterColour m K x.2 (!u)

/-- The colours of the choice fit the empty slot, the upper slot and the negative sides. -/
def choiceWorks (m c : Bool × Bool) (n : Bool × Bool × Bool × Bool) (K : RimChoice) : Bool :=
  edgeSlots.all fun x =>
    ((slotColour m K x true != slotColour m K x false) == (x != m)) && (x == m ||
      (decide (slotColour m K x (slotValue n x) < slotColour m K x (!slotValue n x)) &&
        ((-(slotColour m K x true + slotColour m K x false) == if K.2.2.2 then 0 else 2) ==
          (x == c))))

/-- The two lower slots run against each other. -/
def lowerOppose (m c : Bool × Bool) (n : Bool × Bool × Bool × Bool) : Bool :=
  edgeSlots.all fun x => edgeSlots.all fun y => x == m || x == c || y == m || y == c || x == y ||
    ((slotValue n x == (x.1 == x.2)) != (slotValue n y == (y.1 == y.2)))

/-- The sixteen choices. -/
def rimChoices : List RimChoice :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].flatMap fun c =>
    [(a, b, c, false), (a, b, c, true)]

/-- **Every rim has colours.** -/
private theorem rim_table : ∀ m c : Bool × Bool, ∀ n : Bool × Bool × Bool × Bool,
    (m == c || !lowerOppose m c n || rimChoices.any (choiceWorks m c n)) = true := by
  decide +kernel

/-- The index of a cube round the edge: it lies back across the plane. -/
def backOf (a c : Vertex) (p : Plane) : Bool := decide (coordinate c p < coordinate a p)

/-- The spot with the given choices at a point of an edge. -/
def edgeSpot (P : Plane) (start : Vertex) (m : Bool × Bool) (K : RimChoice) : RimSpot where
  start := start
  doublePlane := sidePlane P !m.1
  singlePlane := sidePlane P m.1
  ne := (sidePlane_ne P m.1).2.symm
  offDouble := m.2
  offSingle := K.1
  low := K.2.1
  mixed := K.2.2.1
  bottomLow := K.2.2.2

/-- The spot runs along the edge. -/
private theorem axis_edgeSpot (P : Plane) (start : Vertex) (m : Bool × Bool) (K : RimChoice) :
    (edgeSpot P start m K).axis = P := by
  obtain ⟨q, b⟩ := m
  cases P <;> cases q <;> rfl

/-- The colours of the spot are those of the quarters. -/
private theorem colour_edgeSpot (P : Plane) (start : Vertex) (m : Bool × Bool) (K : RimChoice)
    (c : Vertex) : (edgeSpot P start m K).colour c =
      quarterColour m K (backOf start c (sidePlane P true))
        (backOf start c (sidePlane P false)) := by
  have key : ∀ (p : Plane) (b : Bool),
      (0 ≤ orientedCoord b (planeCoords p (relativeTo start c)).1) ↔ backOf start c p = !b := by
    intro p b
    cases b <;>
      simp only [backOf, Bool.not_true, Bool.not_false, decide_eq_true_eq,
        decide_eq_false_iff_not] <;>
      cases p <;> simp [orientedCoord, planeCoords, relativeTo, coordinate] <;> omega
  obtain ⟨q, b⟩ := m
  have h₁ := key (sidePlane P !q) b
  have h₂ := key (sidePlane P q) K.1
  simp only [RimSpot.colour, RimSpot.localCube, quarterColour, edgeSpot, rimColour, ← not_le]
  cases q <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ ⊢ <;>
    simp only [h₁, h₂] <;> split_ifs <;> simp_all <;> rfl

/-- Where the vertices of the moved cubes lie. -/
private theorem coordinate_of_mem_cubeVertices (P : Plane) (start : Vertex) (m : Bool × Bool)
    (K : RimChoice) {v : Vertex} (hv : v ∈ cubeVertices (edgeSpot P start m K).cubes) (p : Plane) :
    coordinate start p + (if p = P then 0 else -1) ≤ coordinate v p ∧
      coordinate v p ≤ coordinate start p + (if p = P then 2 else 1) := by
  obtain ⟨c, hc, hv⟩ := mem_biUnion.1 hv
  obtain ⟨⟨i, j, l⟩, -, rfl⟩ := mem_image.1 hv
  obtain ⟨q, b⟩ := m
  obtain ⟨u, K'⟩ := K
  obtain ⟨x, y, z⟩ := start
  simp only [RimSpot.cubes, mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl <;>
    simp only [RimSpot.cubeAt, axis_edgeSpot] <;>
    cases P <;> cases q <;> cases b <;> cases u <;> cases p <;>
    simp [edgeSpot, sidePlane, cubeCorner, coordinate, Plane.normal] <;> split_ifs <;> omega

/-- A cube at a square with a vertex `v` is next to `v`. -/
private theorem coordinate_cubeOn_bounds {s : Square} {v : Vertex} (hv : v ∈ squareVertices s) (up : Bool)
    (p : Plane) : coordinate v p - 1 ≤ coordinate (s.cubeOn up) p ∧
      coordinate (s.cubeOn up) p ≤ coordinate v p := by
  obtain ⟨⟨a, b, c⟩, pl⟩ := s
  simp only [mem_squareVertices] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> cases pl <;> cases p <;> cases up <;>
    simp [coordinate, Square.cubeOn, Square.top, Square.middle₁, Square.middle₂, Plane.normal]

/-- The coarse cube of a cube near the middle of a refined edge. -/
private theorem coarseCube_eq_edgeCube {P : Plane} {A a c : Vertex}
    (ha : ∀ p, p ≠ P → coordinate a p = 13 * coordinate A p)
    (hP : 13 * coordinate A P ≤ coordinate c P ∧ coordinate c P < 13 * coordinate A P + 13)
    (hside : ∀ p, p ≠ P → 13 * coordinate A p - 13 ≤ coordinate c p ∧
      coordinate c p < 13 * coordinate A p + 13) :
    coarseCube 13 c = edgeCube P A (backOf a c (sidePlane P true))
      (backOf a c (sidePlane P false)) := by
  cases hb₁ : backOf a c (sidePlane P true) <;>
    cases hb₂ : backOf a c (sidePlane P false) <;>
    simp only [backOf, decide_eq_true_eq, decide_eq_false_iff_not] at hb₁ hb₂ <;>
    rw [ha _ (sidePlane_ne P true).1] at hb₁ <;>
    rw [ha _ (sidePlane_ne P false).1] at hb₂ <;>
    have h₁ := hside _ (sidePlane_ne P true).1 <;>
    have h₂ := hside _ (sidePlane_ne P false).1 <;>
    obtain ⟨x, y, z⟩ := c <;> obtain ⟨X, Y, Z⟩ := A <;> cases P <;>
    simp [sidePlane, coordinate] at h₁ h₂ hb₁ hb₂ hP <;>
    simp [edgeCube, sidePlane, coarseCube, backStep, Plane.normal, Vertex.ext_iff] <;> omega

/-- A square between two of the cubes round an edge is one of the four at it. -/
private theorem exists_edgeSquare_of_cubeOn {P : Plane} {A : Vertex} {S : Square} {i j i' j' : Bool}
    (h₁ : S.cubeOn true = edgeCube P A i j) (h₂ : S.cubeOn false = edgeCube P A i' j') :
    ∃ q b, edgeSquare P A q b = S := by
  obtain ⟨⟨x, y, z⟩, p⟩ := S
  obtain ⟨a, b, c⟩ := A
  cases P <;> cases p <;> cases i <;> cases j <;> cases i' <;> cases j' <;>
    simp [Square.cubeOn, edgeCube, edgeSquare, sidePlane, backStep, Plane.normal,
      Vertex.ext_iff] at h₁ h₂ ⊢ <;> omega

/-- The cubes round an edge differ. -/
private theorem edgeCube_injective {P : Plane} {A : Vertex} {i j i' j' : Bool}
    (h : edgeCube P A i j = edgeCube P A i' j') : i = i' ∧ j = j' := by
  obtain ⟨a, b, c⟩ := A
  cases P <;> cases i <;> cases j <;> cases i' <;> cases j' <;>
    simp [edgeCube, sidePlane, backStep, Plane.normal] at h ⊢ <;> omega

/-- Four different slots are all slots. -/
private theorem eq_or_eq_of_four : ∀ u v w z : Bool × Bool, u ≠ v → u ≠ w → u ≠ z → v ≠ w → v ≠ z →
    w ≠ z → ∀ x, x = u ∨ x = v ∨ x = w ∨ x = z := fun u v w z huv huw huz hvw hvz hwz x => by
  have hcard : ({u, v, w, z} : Finset (Bool × Bool)).card = Fintype.card (Bool × Bool) := by
    simp [huv, huw, huz, hvw, hvz, hwz]
  simpa using (Finset.eq_univ_of_card _ hcard).ge (mem_univ x)

variable {ι : Type*} [Fintype ι] {lo hi : Vertex} {sq : ι → Square} {a : TongueState ι}

open Classical in
/-- **Colours at a junction edge.** -/
theorem IsSampledChain.exists_rimChoice (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev)
    (P : Plane) (A : Vertex) (hc : curveChain a.S a.next A (P.normal.translate A) = 0)
    (hcard : (univ.filter fun t => edgeSign sq a.τ t A (P.normal.translate A) ≠ 0).card = 3) :
    ∃ (empty : Bool × Bool) (K : RimChoice) (m m' : ℕ), max m 1 < m' ∧
      (∀ x : Bool × Bool, slotColour empty K x true ≠ slotColour empty K x false ↔
        ∃ t, sq t = edgeSquare P A x.1 x.2) ∧
      ∀ (x : Bool × Bool) t, sq t = edgeSquare P A x.1 x.2 →
        slotColour empty K x ((sq t).negSide (a.τ t)) <
            slotColour empty K x (!(sq t).negSide (a.τ t)) ∧
          a.lev t = if -(slotColour empty K x true + slotColour empty K x false) =
            (if K.2.2.2 then 0 else 2) then m' else m := by
  set F := univ.filter fun t => edgeSign sq a.τ t A (P.normal.translate A) ≠ 0 with hF
  obtain ⟨t, ht⟩ := card_pos.1 (hcard.symm ▸ (by decide : 0 < 3))
  obtain ⟨r, r', hlev, hr, hrr, hrest⟩ := h.edges _ _ t hc (mem_filter.1 ht).2
  have hr' : edgeSign sq a.τ r' A (P.normal.translate A) ≠ 0 := by
    rw [hrr]
    exact neg_ne_zero.2 hr
  obtain ⟨e, he, her, her'⟩ : ∃ e, edgeSign sq a.τ e A (P.normal.translate A) ≠ 0 ∧
      e ≠ r ∧ e ≠ r' := by
    by_contra hn
    push Not at hn
    have hle := card_le_card (s := F) (t := {r, r'}) fun e he => by
      simpa [or_iff_not_imp_left] using hn e (mem_filter.1 he).2
    have := hle.trans card_le_two
    omega
  obtain ⟨hlt, hall⟩ := hrest e he her her'
  choose! qb hqb using fun t (ht : edgeSign sq a.τ t A (P.normal.translate A) ≠ 0) =>
    (show ∃ x : Bool × Bool, edgeSquare P A x.1 x.2 = sq t by
      obtain ⟨q, b, hq⟩ := exists_edgeSquare (right_ne_zero_of_mul ht)
      exact ⟨(q, b), hq⟩)
  have hinj : ∀ t t', edgeSign sq a.τ t A (P.normal.translate A) ≠ 0 →
      edgeSign sq a.τ t' A (P.normal.translate A) ≠ 0 → qb t = qb t' → t = t' :=
    fun t t' h₁ h₂ hx => h.injective (by rw [← hqb t h₁, ← hqb t' h₂, hx])
  have hmem : ∀ (x : Bool × Bool) t, sq t = edgeSquare P A x.1 x.2 →
      (t = r ∨ t = r' ∨ t = e) ∧ qb t = x := fun x t hx => by
    have hne : edgeSign sq a.τ t A (P.normal.translate A) ≠ 0 :=
      mul_ne_zero (Units.ne_zero _) (by
        rw [hx, Lattice.boundary_edgeSquare]
        cases P <;> cases x.1 <;> cases x.2 <;> simp [sidePlane, Plane.orientation])
    refine ⟨hall t hne, edgeSquare_injective (p := P) (a := A) ?_⟩
    exact (hqb t hne).trans hx
  obtain ⟨empty, hne₁, hne₂, hne₃⟩ : ∃ x, x ≠ qb r ∧ x ≠ qb r' ∧ x ≠ qb e := by
    have key : ∀ u v w : Bool × Bool, ∃ x, x ≠ u ∧ x ≠ v ∧ x ≠ w := by decide
    exact key _ _ _
  set val : Bool × Bool → Bool := fun x =>
    if x = qb r then (sq r).negSide (a.τ r) else
      if x = qb r' then (sq r').negSide (a.τ r') else (sq e).negSide (a.τ e) with hval
  set n := (val (true, true), val (true, false), val (false, true), val (false, false)) with hn
  have hn' : ∀ x, slotValue n x = val x := fun x => by
    obtain ⟨q, b⟩ := x
    cases q <;> cases b <;> rfl
  have hrr' : r ≠ r' := fun hh => hr (by rw [← hh] at hrr; omega)
  have hvr : val (qb r) = (sq r).negSide (a.τ r) := if_pos rfl
  have hvr' : val (qb r') = (sq r').negSide (a.τ r') := by
    simp only [hval]
    rw [if_neg fun hh => hrr' (hinj _ _ hr' hr hh).symm]
    simp
  have hve : val (qb e) = (sq e).negSide (a.τ e) := by
    simp only [hval]
    rw [if_neg fun hh => her (hinj _ _ he hr hh), if_neg fun hh => her' (hinj _ _ he hr' hh)]
  -- the sign at the edge is whether the negative side is ahead
  have hsign : ∀ t, edgeSign sq a.τ t A (P.normal.translate A) ≠ 0 →
      edgeSign sq a.τ t A (P.normal.translate A) =
        if ((sq t).negSide (a.τ t) == ((qb t).1 == (qb t).2)) then -1 else 1 := fun t ht => by
    have e₁ := hqb t ht
    generalize qb t = x at e₁ ⊢
    rw [edgeSign, ← e₁, Lattice.boundary_edgeSquare]
    obtain ⟨q, b⟩ := x
    rcases Int.units_eq_one_or (a.τ t) with ε | ε <;> cases P <;> cases q <;> cases b <;>
      simp [ε, edgeSquare, Square.negSide, sidePlane, Plane.orientation]
  have hopp : lowerOppose empty (qb e) n = true := by
    have hxy : ((val (qb r) == ((qb r).1 == (qb r).2)) !=
        (val (qb r') == ((qb r').1 == (qb r').2))) = true := by
      rw [hvr, hvr', bne_iff_ne]
      intro hh
      have := hsign r' hr'
      rw [hrr, hsign r hr, hh] at this
      split_ifs at this
      all_goals omega
    have hfour : ∀ x, x = empty ∨ x = qb e ∨ x = qb r ∨ x = qb r' :=
      eq_or_eq_of_four _ _ _ _ hne₃ hne₁ hne₂ (fun hh => her (hinj _ _ he hr hh))
        (fun hh => her' (hinj _ _ he hr' hh)) fun hh => hrr' (hinj _ _ hr hr' hh)
    simp only [lowerOppose, List.all_eq_true]
    intro x _ y _
    simp only [hn']
    rcases hfour x with rfl | rfl | rfl | rfl <;> rcases hfour y with rfl | rfl | rfl | rfl <;>
      simp [bne_comm, hxy]
  have htable := rim_table empty (qb e) n
  rw [hopp, show (empty == qb e) = false from beq_eq_false_iff_ne.2 hne₃] at htable
  simp only [Bool.not_true, Bool.false_or] at htable
  obtain ⟨K, -, hK⟩ := List.any_eq_true.1 htable
  simp only [choiceWorks, List.all_eq_true] at hK
  have hK' : ∀ x : Bool × Bool,
      (slotColour empty K x true ≠ slotColour empty K x false ↔ x ≠ empty) ∧
      (x ≠ empty → slotColour empty K x (val x) < slotColour empty K x (!val x) ∧
        (-(slotColour empty K x true + slotColour empty K x false) =
          (if K.2.2.2 then 0 else 2) ↔ x = qb e)) := fun x => by
    have := hK x (by obtain ⟨q, b⟩ := x; cases q <;> cases b <;> simp [edgeSlots])
    rw [hn'] at this
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at this
    obtain ⟨h₁, h₂⟩ := this
    refine ⟨?_, fun hx => ?_⟩
    · rw [← bne_iff_ne, h₁, bne_iff_ne]
    · obtain ⟨h₃, h₄⟩ := h₂.resolve_left hx
      exact ⟨h₃, by rw [← beq_iff_eq, h₄, beq_iff_eq]⟩
  refine ⟨empty, K, a.lev r, a.lev e, hlt, fun x => (hK' x).1.trans ⟨fun hx => ?_, ?_⟩, ?_⟩
  · rcases (eq_or_eq_of_four _ _ _ _ hne₃ hne₁ hne₂ (fun hh => her (hinj _ _ he hr hh))
        (fun hh => her' (hinj _ _ he hr' hh)) (fun hh => hrr' (hinj _ _ hr hr' hh)) x).resolve_left
        hx with rfl | rfl | rfl
    exacts [⟨e, (hqb e he).symm⟩, ⟨r, (hqb r hr).symm⟩, ⟨r', (hqb r' hr').symm⟩]
  · rintro ⟨t, ht⟩ rfl
    obtain ⟨hh | hh | hh, hx⟩ := hmem _ t ht <;> subst hh
    exacts [hne₁ hx.symm, hne₂ hx.symm, hne₃ hx.symm]
  · intro x t ht
    obtain ⟨hh, rfl⟩ := hmem x t ht
    have hx : qb t ≠ empty := by
      rcases hh with rfl | rfl | rfl
      exacts [hne₁.symm, hne₂.symm, hne₃.symm]
    obtain ⟨h₁, h₂⟩ := (hK' _).2 hx
    have hval' : val (qb t) = (sq t).negSide (a.τ t) := by
      rcases hh with rfl | rfl | rfl <;> assumption
    rw [hval'] at h₁
    refine ⟨h₁, ?_⟩
    rcases hh with rfl | rfl | rfl
    · rw [if_neg fun hh => her (hinj _ _ he hr (h₂.1 hh).symm)]
    · rw [if_neg fun hh => her' (hinj _ _ he hr' (h₂.1 hh).symm)]
      exact hlev.symm
    · rw [if_pos (h₂.2 rfl)]

open Classical in
/-- **Rims have spots in the refinement**: at every junction edge, anywhere in its middle, there
is a spot inside the window of the edge and off the refined curve. -/
theorem IsSampledChain.exists_rimSpot_refined
    (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev) (e : Vertex × Plane)
    (hc : curveChain a.S a.next e.1 (e.2.normal.translate e.1) = 0)
    (hcard : (univ.filter fun t =>
      edgeSign sq a.τ t e.1 (e.2.normal.translate e.1) ≠ 0).card = 3)
    {x₀ : ℕ} (hx : 5 ≤ x₀ ∧ x₀ ≤ 7) :
    ∃ (F : RimSpot) (m m' : ℕ), max m 1 < m' ∧ F.axis = e.2 ∧
      F.start = edgePoint 13 e.1 (e.2.normal.translate e.1) x₀ ∧
      IsRimSpot (univ.image (refinedSquare 13 sq))
        (squareState (refinedSquare 13 sq) (refinedState 13 a h.curve)).τ
        (squareState (refinedSquare 13 sq) (refinedState 13 a h.curve)).lev F m m' ∧
      cubeVertices F.cubes ⊆ edgeWindow e ∧
      Disjoint (cubeVertices F.cubes) (refinedCurve 13 a.S a.next) ∧
      IsPiece 13 e.1 (e.2.normal.translate e.1)
        (edgePoint 13 e.1 (e.2.normal.translate e.1) (x₀ - 1)) F.start := by
  obtain ⟨A, P⟩ := e
  dsimp only at hc hcard ⊢
  obtain ⟨empty, K, m, m', hlt, hpres, htags⟩ := h.exists_rimChoice P A hc hcard
  set start := edgePoint 13 A (P.normal.translate A) x₀ with hstart
  have hcoord : ∀ p, coordinate start p = 13 * coordinate A p + if p = P then (x₀ : ℤ) else 0 := by
    intro p
    cases P <;> cases p <;>
      simp [hstart, edgePoint, coordinate, Plane.normal, Vertex.translate]
  have hbox : ∀ v ∈ cubeVertices (edgeSpot P start empty K).cubes, ∀ p,
      (if p = P then 13 * coordinate A p + 5 else 13 * coordinate A p - 1) ≤ coordinate v p ∧
        coordinate v p ≤ if p = P then 13 * coordinate A p + 9 else 13 * coordinate A p + 1 := by
    intro v hv p
    have := coordinate_of_mem_cubeVertices P start empty K hv p
    rw [hcoord] at this
    split_ifs at this ⊢ <;> omega
  refine ⟨edgeSpot P start empty K, m, m', hlt, axis_edgeSpot .., rfl, ?_, fun v hv => ?_, ?_, ?_⟩
  · -- the squares are those between the colours
    intro s ⟨v, hv, hvs⟩
    have hback : ∀ up, coarseCube 13 (s.cubeOn up) =
        edgeCube P A (backOf start (s.cubeOn up) (sidePlane P true))
          (backOf start (s.cubeOn up) (sidePlane P false)) := fun up => by
      refine coarseCube_eq_edgeCube (fun p hp => by rw [hcoord, if_neg hp, add_zero]) ?_
        fun p hp => ?_
      · have := coordinate_cubeOn_bounds hvs up P
        have := hbox v hv P
        simp only [if_true] at this
        omega
      · have := coordinate_cubeOn_bounds hvs up p
        have := hbox v hv p
        simp only [if_neg hp] at this
        omega
    simp only [colour_edgeSpot, squarePart]
    by_cases hco : ∃ S, IsSubsquare 13 S s
    swap
    · have heq := (Lattice.exists_isSubsquare_or_coarseCube_eq (M := 13) (by norm_num) s).resolve_left
        hco
      rw [hback, hback] at heq
      obtain ⟨e₁, e₂⟩ := edgeCube_injective heq
      have hnot : s ∉ univ.image (refinedSquare 13 sq) := fun hs => by
        obtain ⟨y, -, rfl⟩ := mem_image.1 hs
        exact hco ⟨_, isSubsquare_refinedSquare sq y⟩
      exact ⟨iff_of_false hnot (by simp [e₁, e₂]), fun hs => absurd hs hnot⟩
    obtain ⟨S, hS⟩ := hco
    have hcube := fun up => (hS.coarseCube_cubeOn (by norm_num) up).symm.trans (hback up)
    obtain ⟨q, b, hqb⟩ := exists_edgeSquare_of_cubeOn (hcube true) (hcube false)
    have hside : ∀ up, quarterColour empty K (backOf start (s.cubeOn up) (sidePlane P true))
        (backOf start (s.cubeOn up) (sidePlane P false)) = slotColour empty K (q, b) up :=
      fun up => by
      have e := hcube up
      rw [← hqb, cubeOn_edgeSquare] at e
      cases q
      · simp only [Bool.false_eq_true, if_false] at e
        obtain ⟨e₁, e₂⟩ := edgeCube_injective e
        simp [slotColour, e₁, e₂]
      · simp only [if_true] at e
        obtain ⟨e₁, e₂⟩ := edgeCube_injective e
        simp [slotColour, e₁, e₂]
    simp only [hside]
    have hmem : s ∈ univ.image (refinedSquare 13 sq) ↔ ∃ t, sq t = edgeSquare P A q b := by
      rw [mem_image]
      constructor
      · rintro ⟨y, -, rfl⟩
        exact ⟨y.1, (IsSubsquare.eq (by norm_num) hS (isSubsquare_refinedSquare sq y)).symm.trans
          hqb.symm⟩
      · rintro ⟨t, ht⟩
        obtain ⟨i, j, hij⟩ := exists_refinedSquare_eq (k := 13) (by norm_num) (sq := sq) (t := t)
          (s' := s)
          (by rw [ht, hqb]; exact hS)
        exact ⟨(t, i, j), mem_univ _, hij⟩
    refine ⟨hmem.trans (hpres (q, b)).symm, fun hs => ?_⟩
    obtain ⟨y, -, rfl⟩ := mem_image.1 hs
    have hinj := refinedSquare_injective (k := 13) (by norm_num) h.injective
    have hy : sq y.1 = edgeSquare P A q b :=
      ((IsSubsquare.eq (by norm_num) hS (isSubsquare_refinedSquare sq y)).symm.trans hqb.symm)
    obtain ⟨h₁, h₂⟩ := htags (q, b) y.1 hy
    simp only [squareState, refinedState, hinj.extend_apply, negSide_refinedSquare,
      RimSpot.partLevel, RimSpot.upperPart, edgeSpot]
    exact ⟨h₁, h₂⟩
  · refine mem_edgeWindow.2 fun p => ?_
    have := hbox v hv p
    simp only [windowLow, windowHigh]
    split_ifs at this ⊢ <;> omega
  · refine disjoint_left.2 fun v hv hvS => ?_
    obtain ⟨c, hcS, l, hl, rfl⟩ := mem_refinedCurve.1 hvS
    obtain ⟨Q, hQ⟩ := exists_axis_of_adjacent (h.curve.adjacent c hcS)
    have hb := fun p => hbox _ hv p
    have h₁ := hb .xy
    have h₂ := hb .xz
    have h₃ := hb .yz
    obtain ⟨a₁, a₂, a₃⟩ := A
    obtain ⟨c₁, c₂, c₃⟩ := c
    have hedge : curveChain a.S a.next ⟨c₁, c₂, c₃⟩ (a.next ⟨c₁, c₂, c₃⟩) ≠ 0 := by
      simp only [curveChain, hcS, true_and, if_true]
      rw [if_neg fun h' => h.curve.not_back _ hcS h'.2]
      norm_num
    rcases hQ with hQ | hQ
    · rw [hQ] at hedge h₁ h₂ h₃
      cases P <;> cases Q <;>
        simp [edgePoint, coordinate, Plane.normal, Vertex.translate] at h₁ h₂ h₃ <;>
        first
        | omega
        | (obtain ⟨rfl, rfl, rfl⟩ : c₁ = a₁ ∧ c₂ = a₂ ∧ c₃ = a₃ := by omega
           exact hedge hc)
    · generalize a.next ⟨c₁, c₂, c₃⟩ = d at hQ hedge h₁ h₂ h₃
      obtain ⟨d₁, d₂, d₃⟩ := d
      rw [hQ] at hedge h₁ h₂ h₃
      cases P <;> cases Q <;>
        simp [edgePoint, coordinate, Plane.normal, Vertex.translate] at h₁ h₂ h₃ <;>
        first
        | omega
        | (obtain ⟨rfl, rfl, rfl⟩ : d₁ = a₁ ∧ d₂ = a₂ ∧ d₃ = a₃ := by omega
           exact hedge (by rw [curveChain_swap, hc, neg_zero]))
  · refine ⟨?_, x₀ - 1, by omega, rfl, ?_⟩
    · cases P <;> simp [Adjacent, Plane.normal, Vertex.translate]
    · show start = _
      rw [hstart, Nat.sub_add_cancel (by omega)]

/-- **The windows have room**: all cubes at the window of an edge of the chain are in the box. -/
theorem IsSampledChain.isBoxCube_edgeWindow (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev)
    {e : Vertex × Plane} {t : ι} (ht : edgeSign sq a.τ t e.1 (e.2.normal.translate e.1) ≠ 0)
    {v : Vertex} (hv : v ∈ edgeWindow e) (o : Lattice.Octant) :
    IsBoxCube (scaled 13 lo) (scaled 13 hi) (Lattice.octantCube v o) := by
  have hm := h.margin t e.1 (mem_squareVertices_of_boundary_ne_zero (right_ne_zero_of_mul ht))
  have h₀ := hm (false, false, false)
  have h₁ := hm (true, true, true)
  rw [mem_edgeWindow] at hv
  obtain ⟨⟨x, y, z⟩, P⟩ := e
  have hx := hv .yz
  have hy := hv .xz
  have hz := hv .xy
  obtain ⟨i, j, l⟩ := o
  cases P <;>
    simp [windowLow, windowHigh, coordinate] at hx hy hz <;>
    simp [IsBoxCube, Lattice.octantCube, scaled] at h₀ h₁ ⊢ <;>
    cases i <;> cases j <;> cases l <;> simp <;> omega

end FloerLinks.Detection
