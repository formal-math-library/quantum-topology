/-
A closed foam with two binding circles: two theta foams side by side.
-/
import Canon.LinkPoly.FoamEvaluation.Colouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleFoams

/-!
# Two theta foams

The disjoint union of two theta foams of thicknesses `1`, `1`, `2`, coloured by two pigments.
Each theta foam keeps its binding circle, so that a pair of pigments has two circles; the sign of
each circle is chosen by the pigment on its first thin disc.

* `GlFoam.Witness.twoTheta`: the foam.
* `GlFoam.Witness.twoThetaColour`: its colouring with given pigments on the two first discs.
* `GlFoam.Witness.twoThetaColour_positiveCircleCount`: its number of positive circles.
-/

namespace GlFoam.Witness

open Triangulation FiniteCheck

/-- The vertices of two theta foams, the second with `6` added to those of the first. -/
def twoThetaVertex (t : Fin 18) (k : Fin 3) : Fin 12 :=
  Fin.ofNat 12 ((thetaVertex (Fin.ofNat 9 t) k).val + 6 * (t.val / 9))

/-- The cyclic orders of two theta foams, each as in the single one. -/
def twoThetaNext (s : Fin 18 × Fin 3) : Fin 18 × Fin 3 :=
  (Fin.ofNat 18 ((thetaNext (Fin.ofNat 9 s.1, s.2)).1.val + 9 * (s.1.val / 9)), s.2)

/-- The successor of a dart around its end, in either theta foam. -/
def twoThetaSucc (d : (Fin 18 × Fin 3) × Bool) : (Fin 18 × Fin 3) × Bool :=
  dartOfIndex (dartIndex (thetaSucc ((Fin.ofNat 9 d.1.1, d.1.2), d.2)) + 54 * (d.1.1.val / 9))

/-- The first dart of the region of a dart, in either theta foam. -/
def twoThetaRegion (d : (Fin 18 × Fin 3) × Bool) : ℕ :=
  thetaRegion ((Fin.ofNat 9 d.1.1, d.1.2), d.2) + 54 * (d.1.1.val / 9)

/-- The disc of a triangle in its theta foam. -/
def twoThetaSheet (t : Fin 18) : Fin 3 := thetaSheet (Fin.ofNat 9 t)

set_option maxRecDepth 4000 in
/-- The regions are respected by the turns. -/
theorem twoThetaRegion_turns : ∀ a b, dartPoint twoThetaVertex a = dartPoint twoThetaVertex b →
    TurnsTo twoThetaVertex twoThetaNext (otherCorner a) b →
      twoThetaRegion a = twoThetaRegion b := by
  decide +kernel

set_option maxRecDepth 4000 in
/-- The successor is a turn. -/
theorem twoThetaSucc_turns : ∀ a,
    dartPoint twoThetaVertex (twoThetaSucc a) = dartPoint twoThetaVertex a ∧
      TurnsTo twoThetaVertex twoThetaNext (otherCorner a) (twoThetaSucc a) := by
  decide +kernel

set_option maxRecDepth 4000 in
/-- Each region is one orbit of the successor. -/
theorem twoThetaRegion_orbit : ∀ a b, dartPoint twoThetaVertex a = dartPoint twoThetaVertex b →
    twoThetaRegion a = twoThetaRegion b → ∃ j : Fin 8, twoThetaSucc^[j] a = b := by
  decide +kernel

/-- Euler's formula at every vertex of the two theta foams. -/
theorem twoTheta_euler : ∀ v,
    ((Finset.univ.filter fun d => dartPoint twoThetaVertex d = v).image twoThetaRegion).card +
      (Finset.univ.filter fun w => w ∈ neighbours twoThetaVertex v).card =
        (Finset.univ.filter fun t => ∃ k, twoThetaVertex t k = v).card + 2 := by
  decide +kernel

/-- The links of the two theta foams. -/
theorem twoTheta_links : ∀ v, InteriorCheck twoThetaVertex 8 v := by
  decide +kernel

/-- Two theta foams side by side. -/
def twoTheta : Foam (Fin 12) where
  numTriangles := 18
  vertex := twoThetaVertex
  prev := twoThetaNext
  vertex_injective := by decide +kernel
  triangle_injective := by decide +kernel
  sides_le := by decide +kernel
  regular_opposite := by decide +kernel
  prev_of_not_binding := by decide +kernel
  prev_of_binding := by decide +kernel
  exists_thick := by decide +kernel
  thickness := Quot.lift (fun t => thetaLabel 1 1 (twoThetaSheet t)) fun t t' h =>
    congrArg (thetaLabel 1 1) ((by decide +kernel :
      ∀ t t', RegularAdj twoThetaVertex t t' → twoThetaSheet t = twoThetaSheet t') t t' h)
  thickness_pos := by
    rintro ⟨t⟩
    exact (by decide +kernel : ∀ t, 0 < thetaLabel 1 1 (twoThetaSheet t)) t
  flow := by
    have key : ∀ s, IsThick twoThetaVertex twoThetaNext s →
        thetaLabel 1 1 (twoThetaSheet s.1) = thetaLabel 1 1 (twoThetaSheet (twoThetaNext s).1) +
          thetaLabel 1 1 (twoThetaSheet (twoThetaNext (twoThetaNext s)).1) := by
      decide +kernel
    exact key
  link v _ := Or.inl (interiorLink_of_check _ (twoTheta_links v))
  compatible v _ := isCompatibleAt_of_certificate _ _ twoThetaSucc twoThetaRegion 8
    twoThetaRegion_turns twoThetaSucc_turns twoThetaRegion_orbit v (twoTheta_euler v)

/-- The pigments of a triangle: the first thin disc of a theta foam has `i` in the first foam
and `j` in the second, the other thin disc the other pigment. -/
def twoThetaPigments (i j : Fin 2) (t : Fin 18) : Finset (Fin 2) :=
  if t.val < 9 then ![{i}, {i + 1}, Finset.univ] (twoThetaSheet t)
  else ![{j}, {j + 1}, Finset.univ] (twoThetaSheet t)

/-- The colouring with the pigments `i` and `j` on the first discs of the two theta foams. -/
def twoThetaColour (i j : Fin 2) : Colouring 2 twoTheta :=
  ⟨Quot.lift (twoThetaPigments i j) fun t t' h =>
      (by decide +kernel : ∀ i j t t', RegularAdj twoThetaVertex t t' →
        twoThetaPigments i j t = twoThetaPigments i j t') i j t t' h,
    by
      rintro ⟨t⟩
      exact (by decide +kernel : ∀ i j t,
        (twoThetaPigments i j t).card = thetaLabel 1 1 (twoThetaSheet t)) i j t,
    fun s hs => (by decide +kernel : ∀ i j s, IsThick twoThetaVertex twoThetaNext s →
      twoThetaPigments i j (twoThetaNext s).1 ∪
          twoThetaPigments i j (twoThetaNext (twoThetaNext s)).1 =
        twoThetaPigments i j s.1) i j s hs⟩

/-- Of the two circles of the two theta foams those are positive whose first disc
has the second pigment. -/
theorem twoThetaColour_positiveCircleCount (i j : Fin 2) :
    (twoThetaColour i j).positiveCircleCount 0 1 =
      (if i = 1 then 1 else 0) + (if j = 1 then 1 else 0) := by
  let c := twoThetaColour i j
  let B : Fin 12 → Fin 2 := fun v => Fin.ofNat 2 (v.val / 6)
  -- what the kernel finds out about the thick sides
  have facts : ∀ i j : Fin 2, ∀ s : Fin 18 × Fin 3, IsThick twoThetaVertex twoThetaNext s →
      ((0 ∈ twoThetaPigments i j (twoThetaNext s).1 ∧
          1 ∈ twoThetaPigments i j (twoThetaNext (twoThetaNext s)).1) ∨
        (1 ∈ twoThetaPigments i j (twoThetaNext s).1 ∧
          0 ∈ twoThetaPigments i j (twoThetaNext (twoThetaNext s)).1)) ∧
      B (head twoThetaVertex s) = B (tail twoThetaVertex s) ∧
      tail twoThetaVertex s ∈ ([0, 1, 2, 6, 7, 8] : List (Fin 12)) ∧
      (1 ∈ twoThetaPigments i j (twoThetaNext s).1 ∧
          0 ∈ twoThetaPigments i j (twoThetaNext (twoThetaNext s)).1 ↔
        (if B (tail twoThetaVertex s) = 0 then i else j) = 1) := by
    decide +kernel
  have side : ∀ s, IsThick twoThetaVertex twoThetaNext s → c.IsCircleSide 0 1 s :=
    fun s hs => ⟨hs, (facts i j s hs).1⟩
  have pos : ∀ s, c.IsCircleSide 0 1 s → (c.IsPositiveSide 0 1 s ↔
      (if B (tail twoThetaVertex s) = 0 then i else j) = 1) := fun s hs =>
    (facts i j s hs.1).2.2.2
  have adj : ∀ a b : Fin 12, (a, b) ∈ ([(0, 1), (1, 2), (6, 7), (7, 8)] : List (Fin 12 × Fin 12)) →
      (c.circleGraph 0 1).Adj a b := by
    intro a b hab
    obtain ⟨s, hs, he⟩ := (by decide +kernel : ∀ a b : Fin 12,
      (a, b) ∈ ([(0, 1), (1, 2), (6, 7), (7, 8)] : List (Fin 12 × Fin 12)) →
        ∃ s, IsThick twoThetaVertex twoThetaNext s ∧ edge twoThetaVertex s = s(a, b)) a b hab
    exact (SimpleGraph.fromEdgeSet_adj _).2
      ⟨⟨s, side s hs, he⟩, (by decide : ∀ a b : Fin 12,
        (a, b) ∈ ([(0, 1), (1, 2), (6, 7), (7, 8)] : List (Fin 12 × Fin 12)) → a ≠ b) a b hab⟩
  have sep : ∀ v w, (c.circleGraph 0 1).Reachable v w → B v = B w := by
    intro v w h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | @tail x y _ hxy ih =>
      obtain ⟨⟨s, hs, he⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hxy
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ih.trans (h1 ▸ h2 ▸ (facts i j s hs.1).2.1.symm)
      · exact ih.trans (h1 ▸ h2 ▸ (facts i j s hs.1).2.1)
  let base : Fin 2 → Fin 12 := ![0, 6]
  have comp : ∀ s, c.IsCircleSide 0 1 s →
      (c.circleGraph 0 1).connectedComponentMk (tail twoThetaVertex s) =
        (c.circleGraph 0 1).connectedComponentMk (base (B (tail twoThetaVertex s))) := by
    intro s hs
    have h01 := (adj 0 1 (by decide)).reachable
    have h67 := (adj 6 7 (by decide)).reachable
    have h := (facts i j s hs.1).2.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    refine SimpleGraph.ConnectedComponent.sound ?_
    rcases h with e | e | e | e | e | e <;> rw [e]
    · exact .refl _
    · exact h01.symm
    · exact ((adj 1 2 (by decide)).reachable.symm.trans h01.symm)
    · exact .refl _
    · exact h67.symm
    · exact ((adj 7 8 (by decide)).reachable.symm.trans h67.symm)
  have inj : Function.Injective fun b => (c.circleGraph 0 1).connectedComponentMk (base b) := by
    intro a b h
    exact (by decide : ∀ a b : Fin 2, B (base a) = B (base b) → a = b) a b
      (sep _ _ (SimpleGraph.ConnectedComponent.exact h))
  have hset : {C : (c.circleGraph 0 1).ConnectedComponent |
      (∃ s, c.IsCircleSide 0 1 s ∧
        (c.circleGraph 0 1).connectedComponentMk (tail twoThetaVertex s) = C) ∧
      ∀ s, c.IsCircleSide 0 1 s →
        (c.circleGraph 0 1).connectedComponentMk (tail twoThetaVertex s) = C →
          c.IsPositiveSide 0 1 s} =
      (fun b => (c.circleGraph 0 1).connectedComponentMk (base b)) ''
        {b | (if b = 0 then i else j) = 1} := by
    ext C
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hall⟩
      exact ⟨B (tail twoThetaVertex s), (pos s hs).1 (hall s hs rfl), (comp s hs).symm⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨s, hs, he⟩ := (by decide +kernel : ∀ b : Fin 2, ∃ s,
        IsThick twoThetaVertex twoThetaNext s ∧ B (tail twoThetaVertex s) = b) b
      refine ⟨⟨s, side s hs, (comp s (side s hs)).trans (by rw [he])⟩, fun u hu h => (pos u hu).2 ?_⟩
      have hbu : B (tail twoThetaVertex u) = b := inj ((comp u hu).symm.trans h)
      rw [hbu]
      exact hb
  rw [Colouring.positiveCircleCount]
  refine (congrArg Set.ncard hset).trans ?_
  rw [Set.ncard_image_of_injective _ inj, Set.ncard_eq_toFinset_card']
  exact (by decide : ∀ i j : Fin 2,
    {b : Fin 2 | (if b = 0 then i else j) = 1}.toFinset.card =
      (if i = 1 then 1 else 0) + (if j = 1 then 1 else 0)) i j

end GlFoam.Witness
