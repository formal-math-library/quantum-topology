/-
A connected graph clasper with one node split into leaves.
-/
import Canon.Lemmas.Clasper.LeafPartner
import Canon.Lemmas.Clasper.TreeSurgery.PlaceSystem
import Canon.Lemmas.FurtherTheory.HomologyCylinders.NodeSplit.SlotChart
import Canon.Lemmas.FurtherTheory.HomologyCylinders.NodeSplit.StarAtlas
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Splitting a node

By definition the framed link of a node is that of three leaves in the position of the Borromean
rings.  So a node `v` of a graph clasper may be replaced by three leaves without a change of the
framed link.  The edges from `v` to other nodes then belong to a clasper with one node fewer; the
other edges at `v`, which lead to leaves or form a loop, are left aside.

In a connected clasper with at least two nodes some node may be split in this way such that the new
clasper is connected.

## Main results

* `FurtherTheory.HomologyCylinders.exists_splitClasper`: the clasper with one node fewer.
-/

open Set Function Clasper Clasper.TreeSurgery
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.HomologyCylinders

variable {nl nd nn ne : ℕ} (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)

/-- The edges kept when the node `v` is split into leaves: those with an end at another node. -/
def IsKept (v : Fin nn) (e : Fin ne) : Prop :=
  ∀ k, (ends (.inr (.inr (v, k)))).1 = e → ∃ u j, u ≠ v ∧ (ends (.inr (.inr (u, j)))).1 = e

/-- The leaves after the split of the node `v`: those of the kept edges, and one for each slot of
`v` with a kept edge. -/
abbrev SplitLeaf (v : Fin nn) : Type :=
  {l : Fin nl // IsKept ends v (ends (.inl l)).1} ⊕
    {s : Fin 3 // IsKept ends v (ends (.inr (.inr (v, s)))).1}

/-- The place of the clasper which becomes the given one after the split. -/
def oldPlace (v : Fin nn) : SplitLeaf ends v ⊕ {u : Fin nn // u ≠ v} × Fin 3 →
    Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3
  | .inl (.inl l) => .inl l
  | .inl (.inr s) => .inr (.inr (v, s))
  | .inr (u, k) => .inr (.inr (u, k))

variable {ends} {v : Fin nn}

/-- The old place lies on a kept edge. -/
theorem isKept_oldPlace (x : SplitLeaf ends v ⊕ {u : Fin nn // u ≠ v} × Fin 3) :
    IsKept ends v (ends (oldPlace ends v x)).1 := by
  rcases x with (l | s) | ⟨u, k⟩
  · exact l.2
  · exact s.2
  · exact fun _ _ => ⟨u, k, u.2, rfl⟩

/-- Different places come from different places. -/
theorem oldPlace_injective : Injective (oldPlace ends v) := by
  rintro ((⟨l, hl⟩ | ⟨s, hs⟩) | ⟨⟨u, hu⟩, k⟩) ((⟨l', hl'⟩ | ⟨s', hs'⟩) | ⟨⟨u', hu'⟩, k'⟩) e <;>
    simp only [oldPlace, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at e
  · subst e; rfl
  · obtain rfl := e.2; rfl
  · exact absurd e.1.symm hu'
  · exact absurd e.1 hu
  · obtain ⟨rfl, rfl⟩ := e; rfl

/-- Every place of a kept edge is still there after the split. -/
theorem exists_oldPlace_eq [IsEmpty (Fin nd)] {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3}
    (hx : IsKept ends v (ends x).1) : ∃ y, oldPlace ends v y = x := by
  rcases x with l | d | ⟨u, k⟩
  · exact ⟨.inl (.inl ⟨l, hx⟩), rfl⟩
  · exact isEmptyElim d
  · by_cases hu : u = v
    · subst hu
      exact ⟨.inl (.inr ⟨k, hx⟩), rfl⟩
    · exact ⟨.inr (⟨u, hu⟩, k), rfl⟩

variable (ends v) in
/-- The incidences after the split. -/
def splitEnds [IsEmpty (Fin nd)] : SplitLeaf ends v ⊕ {u : Fin nn // u ≠ v} × Fin 3 ≃
    {e // IsKept ends v e} × Bool :=
  Equiv.ofBijective (fun x => (⟨(ends (oldPlace ends v x)).1, isKept_oldPlace x⟩,
    (ends (oldPlace ends v x)).2)) ⟨fun x y e => by
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
      exact oldPlace_injective (ends.injective (Prod.ext e.1 e.2)), fun ⟨⟨e, he⟩, b⟩ => by
      obtain ⟨x, hx⟩ := exists_oldPlace_eq (x := ends.symm (e, b)) (v := v)
        (by rwa [Equiv.apply_symm_apply])
      exact ⟨x, by simp [hx]⟩⟩

/-- The constituent which contains a leaf or node after the split. -/
def oldStar : SplitLeaf ends v ⊕ {u : Fin nn // u ≠ v} → Fin nl ⊕ Fin nd ⊕ Fin nn
  | .inl (.inl l) => .inl l
  | .inl (.inr _) => .inr (.inr v)
  | .inr u => .inr (.inr u)

/-- The star of a leaf or node after the split in the chart of the constituent which contains it. -/
def splitMove (σ : ℝ × ℂ → ℝ × ℂ) : SplitLeaf ends v ⊕ {u : Fin nn // u ≠ v} → ℝ × ℂ → ℝ × ℂ
  | .inl (.inl _) => id
  | .inl (.inr s) => slotRot s ∘ σ
  | .inr _ => id

/-- A chart of a leaf inside a node. -/
structure IsSlotChart (σ : ℝ × ℂ → ℝ × ℂ) : Prop where
  /-- The chart is smooth with positive Jacobian. -/
  smoothPosAt : ∀ p ∈ leafDomain, SmoothPosAt σ p
  /-- The chart takes values in the domain of a disk-leaf, seen from the slot. -/
  mem : ∀ p ∈ leafDomain, σ p ∈ diskLeafDomain
  /-- The chart fixes the box around the band and the solid torus. -/
  eq_self : ∀ q ∈ stdOverlap ∪ tubeRegion, σ q = q
  /-- The images at the three slots are disjoint. -/
  inj : ∀ j k, ∀ p ∈ leafDomain, ∀ q ∈ leafDomain,
    slotRot j (σ p) = slotRot k (σ q) → j = k ∧ p = q

variable {σ : ℝ × ℂ → ℝ × ℂ} (hσ : IsSlotChart σ)
include hσ

/-- The star after the split lies in the chart of the old constituent. -/
theorem IsSlotChart.splitMove_mem {c : SplitLeaf ends v ⊕ {u : Fin nn // u ≠ v}} {p : ℝ × ℂ}
    (hp : p ∈ starDomain c) : splitMove σ c p ∈ chartDomain (oldStar c) := by
  rcases c with (l | s) | u
  · exact hp
  · exact slotRot_mem_nodeDomain _ (hσ.mem p hp)
  · exact hp

omit hσ in
/-- The box around the band lies in the domain of a leaf. -/
theorem stdOverlap_subset_leafDomain : stdOverlap ⊆ leafDomain := by
  rintro q ⟨h1, h2, h3, h4⟩
  exact ⟨Or.inr ⟨h1, by linarith, h3, h4⟩, by linarith [Complex.re_le_norm q.2]⟩

/-- At a place the star looks as before, near the band and along the solid torus. -/
theorem IsSlotChart.splitMove_slotRot (x : SplitLeaf ends v ⊕ {u : Fin nn // u ≠ v} × Fin 3)
    {q : ℝ × ℂ} (hq : q ∈ stdOverlap ∪ tubeRegion) :
    splitMove σ (placeStar x) (slotRot (placeSlot x) q) =
      slotRot (endSlot (oldPlace ends v x)) q := by
  rcases x with (l | s) | ⟨u, k⟩
  · rfl
  · show slotRot s (σ (slotRot 0 q)) = slotRot s q
    rw [slotRot_zero, hσ.eq_self q hq]
  · rfl

omit hσ in
/-- The old place lies at the old constituent. -/
theorem endConstituent_oldPlace (x : SplitLeaf ends v ⊕ {u : Fin nn // u ≠ v} × Fin 3) :
    endConstituent (oldPlace ends v x) = oldStar (placeStar x) := by
  rcases x with (l | s) | ⟨u, k⟩ <;> rfl

/-- A point of a star in the box around a band lies at a place of that star. -/
theorem IsSlotChart.exists_place [IsEmpty (Fin nd)] {c : SplitLeaf ends v ⊕ {u : Fin nn // u ≠ v}}
    {p q : ℝ × ℂ} (hp : p ∈ starDomain c) {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3}
    (hx : endConstituent x = oldStar c) (hq : q ∈ stdOverlap)
    (e : splitMove σ c p = slotRot (endSlot x) q) :
    ∃ y, oldPlace ends v y = x ∧ placeStar y = c ∧ p = slotRot (placeSlot y) q := by
  rcases c with (l | s) | u
  · rcases x with l' | d | ⟨u, k⟩
    · obtain rfl : l' = l := Sum.inl_injective hx
      exact ⟨.inl (.inl l), rfl, rfl, e⟩
    · exact isEmptyElim d
    · exact absurd hx Sum.inr_ne_inl
  · rcases x with l' | d | ⟨u, k⟩
    · exact absurd hx Sum.inl_ne_inr
    · exact isEmptyElim d
    · obtain rfl : u = v := Sum.inr_injective (Sum.inr_injective hx)
      have hq' := stdOverlap_subset_leafDomain hq
      obtain ⟨rfl, rfl⟩ := hσ.inj s k p hp q hq' (by rw [hσ.eq_self q (.inl hq)]; exact e)
      exact ⟨.inl (.inr s), rfl, rfl, (slotRot_zero p).symm⟩
  · rcases x with l' | d | ⟨u', k⟩
    · exact absurd hx Sum.inl_ne_inr
    · exact isEmptyElim d
    · obtain rfl : u' = u := Sum.inr_injective (Sum.inr_injective hx)
      exact ⟨.inr (u, k), rfl, rfl, e⟩

/-- Different points of the stars after the split are different points of the constituents. -/
theorem IsSlotChart.eq_of_splitMove_eq {c c' : SplitLeaf ends v ⊕ {u : Fin nn // u ≠ v}}
    {p p' : ℝ × ℂ} (hp : p ∈ starDomain c) (hp' : p' ∈ starDomain c')
    (hc : (oldStar c : Fin nl ⊕ Fin nd ⊕ Fin nn) = oldStar c')
    (e : splitMove σ c p = splitMove σ c' p') : c = c' ∧ p = p' := by
  rcases c with (⟨l, hl⟩ | ⟨s, hs⟩) | ⟨u, hu⟩ <;>
    rcases c' with (⟨l', hl'⟩ | ⟨s', hs'⟩) | ⟨u', hu'⟩ <;>
    simp only [oldStar, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hc
  · subst hc; exact ⟨rfl, e⟩
  · obtain ⟨rfl, rfl⟩ := hσ.inj s s' p hp p' hp' e
    exact ⟨rfl, rfl⟩
  · exact absurd hc.symm hu'
  · exact absurd hc hu
  · subst hc; exact ⟨rfl, e⟩

/-- The stars after the split lie in the old charts with positive Jacobian. -/
theorem IsSlotChart.smoothPosAt_splitMove {c : SplitLeaf ends v ⊕ {u : Fin nn // u ≠ v}}
    {p : ℝ × ℂ} (hp : p ∈ starDomain c) : SmoothPosAt (splitMove σ c) p := by
  rcases c with (l | s) | u
  · exact smoothPosAt_id p
  · exact (smoothPosAt_slotRot _ _).comp (hσ.smoothPosAt p hp)
  · exact smoothPosAt_id p

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- **A node splits into leaves**: the charts after the split fit together along the kept edges. -/
theorem IsSlotChart.isStarAtlas [IsEmpty (Fin nd)]
    (hA : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (v : Fin nn) :
    IsStarAtlas o (splitEnds ends v) (fun e => twist e.1)
      fun c => χ (oldStar c) ∘ splitMove σ c := by
  have hopen := fun c : Fin nl ⊕ Fin nd ⊕ Fin nn => isOpen_chartDomain c
  have hχ : ∀ c p, p ∈ starDomain c →
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ (χ (oldStar c)) (splitMove σ c p) :=
    fun c p hp => (hA.1 (oldStar c)).contMDiffAt
      ((hopen (oldStar c)).mem_nhds (hσ.splitMove_mem (ends := ends) (v := v) hp))
  refine ⟨fun c p hp =>
      ((hχ c p hp).comp p (hσ.smoothPosAt_splitMove hp).contMDiffAt).contMDiffWithinAt,
    fun c p hp => ?_, fun c c' p p' hp hp' => ?_⟩
  · obtain ⟨h1, h2⟩ := hA.2.1 (oldStar c) _ (hσ.splitMove_mem hp)
    exact ⟨h1, h2.comp (hσ.smoothPosAt_splitMove hp).preservesAt
      ((hχ c p hp).mdifferentiableAt (by simp))
      ((hσ.smoothPosAt_splitMove hp).contMDiffAt.mdifferentiableAt (by simp))⟩
  · have hiff := hA.2.2.2.2.2.2.1 (oldStar c) (oldStar c') (splitMove σ c p) (splitMove σ c' p')
      (hσ.splitMove_mem hp) (hσ.splitMove_mem hp')
    refine hiff.trans ⟨?_, ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨x, y, hne, he, hx, hy, q, hq, e1, e2⟩)
      · exact .inl (hσ.eq_of_splitMove_eq hp hp' h1 h2)
      · obtain ⟨x, rfl, hxc, hxp⟩ := hσ.exists_place hp hx hq e1
        obtain ⟨y, rfl, hyc, hyp⟩ := hσ.exists_place hp' hy (stdOverlap_stdFlip_mem _ hq) e2
        exact .inr ⟨x, y, fun e => hne (congrArg _ e), Subtype.ext he, hxc, hyc, q, hq, hxp, hyp⟩
    · rintro (⟨rfl, rfl⟩ | ⟨x, y, hne, he, rfl, rfl, q, hq, rfl, rfl⟩)
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨_, _, fun e => hne (oldPlace_injective e), congrArg Subtype.val he,
          endConstituent_oldPlace x, endConstituent_oldPlace y, q, hq,
          hσ.splitMove_slotRot x (.inl hq),
          hσ.splitMove_slotRot y (.inl (stdOverlap_stdFlip_mem _ hq))⟩

/-! ### A node which may be split -/

omit hσ

variable (ends) in
/-- The graph of the nodes of a clasper: two different nodes are adjacent when an edge joins
them. -/
def nodeGraph : SimpleGraph (Fin nn) :=
  .fromRel fun u u' => ∃ k k', (ends (.inr (.inr (u, k)))).1 = (ends (.inr (.inr (u', k')))).1

/-- Every edge has an end at a node. -/
theorem exists_node_of_place [IsEmpty (Fin nd)] (hc : (incidenceGraph ends).Connected)
    (hn : 0 < nn) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    ∃ u k, (ends (.inr (.inr (u, k)))).1 = (ends x).1 := by
  rcases x with l | d | ⟨u, k⟩
  · have hd : nd = 0 := by
      rcases nd with _ | nd
      · rfl
      · exact isEmptyElim (0 : Fin (nd + 1))
    obtain ⟨u, k, h⟩ := exists_node_of_connected_incidenceGraph hc hd hn l
      (y := ends.symm ((ends (.inl l)).1, !(ends (.inl l)).2)) (by rw [Equiv.apply_symm_apply])
      fun e => by
        have := congrArg (fun x => (ends x).2) e
        simp at this
    exact ⟨u, k, by rw [← h, Equiv.apply_symm_apply]⟩
  · exact isEmptyElim d
  · exact ⟨u, k, rfl⟩

/-- The graph of the nodes of a connected clasper is connected. -/
theorem nodeGraph_connected [IsEmpty (Fin nd)] (hc : (incidenceGraph ends).Connected)
    (hn : 0 < nn) : (nodeGraph ends).Connected := by
  choose f k hf using fun l => exists_node_of_place hc hn (.inl l)
  let home : Fin nl ⊕ Fin nd ⊕ Fin nn → Fin nn := Sum.elim f (Sum.elim isEmptyElim id)
  have hhome : ∀ x, ∃ k, (ends (.inr (.inr (home (endConstituent x), k)))).1 = (ends x).1 := by
    rintro (l | d | ⟨u, k⟩)
    · exact ⟨_, hf l⟩
    · exact isEmptyElim d
    · exact ⟨k, rfl⟩
  have hstep : ∀ c c', (incidenceGraph ends).Adj c c' →
      (nodeGraph ends).Reachable (home c) (home c') := by
    rintro _ _ ⟨-, x, y, rfl, rfl, e⟩
    obtain ⟨j, hj⟩ := hhome x
    obtain ⟨k, hk⟩ := hhome y
    by_cases h : home (endConstituent x) = home (endConstituent y)
    · rw [h]
    · exact SimpleGraph.Adj.reachable ⟨h, .inl ⟨j, k, hj.trans (e.trans hk.symm)⟩⟩
  have : Nonempty (Fin nn) := ⟨⟨0, hn⟩⟩
  refine ⟨fun u u' => ?_⟩
  have h := hc.preconnected (.inr (.inr u)) (.inr (.inr u'))
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  have key : ∀ c, Relation.ReflTransGen (incidenceGraph ends).Adj (.inr (.inr u)) c →
      (nodeGraph ends).Reachable u (home c) := by
    intro c hr
    induction hr with
    | refl => exact .refl u
    | tail _ hadj ih => exact ih.trans (hstep _ _ hadj)
  exact key _ h

/-- **A node may be split** such that the rest of the clasper stays connected. -/
theorem exists_connected_split [IsEmpty (Fin nd)] (hc : (incidenceGraph ends).Connected)
    (hn : 2 ≤ nn) : ∃ (v : Fin nn) (c₀ : SplitLeaf ends v ⊕ {u : Fin nn // u ≠ v}), ∀ c,
      Relation.ReflTransGen (fun a b => ∃ x y, (splitEnds ends v x).1 = (splitEnds ends v y).1 ∧
        placeStar x = a ∧ placeStar y = b) c₀ c := by
  have : Nontrivial (Fin nn) := Fin.nontrivial_iff_two_le.2 hn
  have hΓ := nodeGraph_connected hc (by omega)
  obtain ⟨v, hv⟩ := hΓ.exists_connected_induce_compl_singleton_of_finite_nontrivial
  obtain ⟨u₀⟩ := hv.nonempty
  have hnode : ∀ u : {u : Fin nn // u ≠ v}, Relation.ReflTransGen (fun a b =>
      ∃ x y, (splitEnds ends v x).1 = (splitEnds ends v y).1 ∧ placeStar x = a ∧ placeStar y = b)
      (.inr u₀ : SplitLeaf ends v ⊕ {u : Fin nn // u ≠ v}) (.inr u) := by
    intro u
    refine ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (hv.preconnected u₀ u)).lift Sum.inr ?_
    rintro a b ⟨-, ⟨j, k, e⟩ | ⟨j, k, e⟩⟩
    · exact ⟨.inr (a, j), .inr (b, k), Subtype.ext e, rfl, rfl⟩
    · exact ⟨.inr (a, k), .inr (b, j), Subtype.ext e.symm, rfl, rfl⟩
  refine ⟨v, .inr u₀, ?_⟩
  rintro (a | u)
  · obtain ⟨u, k, hu, e⟩ : ∃ u k, u ≠ v ∧
        (ends (.inr (.inr (u, k)))).1 = (ends (oldPlace ends v (.inl a))).1 := by
      obtain ⟨u, k, e⟩ := exists_node_of_place hc (by omega) (oldPlace ends v (.inl a))
      by_cases hu : u = v
      · subst hu
        obtain ⟨u', j, hu', e'⟩ := isKept_oldPlace (.inl a) k e
        exact ⟨u', j, hu', e'⟩
      · exact ⟨u, k, hu, e⟩
    exact (hnode ⟨u, hu⟩).tail ⟨.inr (⟨u, hu⟩, k), .inl a, Subtype.ext e, rfl, rfl⟩
  · exact hnode u

/-! ### The clasper after the split -/

/-- The solid torus of a leaf lies in the domain of its star chart. -/
theorem tubeRegion_subset_leafDomain : tubeRegion ⊆ leafDomain := fun q hq => by
  refine ⟨endCylinder_subset_diskLeafDomain
    (innerCylinder_subset (tubeRegion_subset_innerCylinder hq)), ?_⟩
  have h := norm_sub_le q.2 1
  rw [norm_one] at h
  linarith [(tubeRegion_bounds hq).2.1]

include hσ in
/-- The solid tori of the edges which are not kept avoid the charts after the split. -/
theorem IsSlotChart.tube_ne [IsEmpty (Fin nd)]
    (hA : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hx : ¬ IsKept ends v (ends x).1) {q : ℝ × ℂ}
    (hq : q ∈ tubeRegion) {c : SplitLeaf ends v ⊕ {u : Fin nn // u ≠ v}} {p : ℝ × ℂ}
    (hp : p ∈ starDomain c) :
    χ (endConstituent x) (slotRot (endSlot x) q) ≠ χ (oldStar c) (splitMove σ c p) := by
  intro e
  have hxd : slotRot (endSlot x) q ∈ chartDomain (endConstituent x) := by
    have hq' := tubeRegion_subset_leafDomain hq
    rcases x with l | d | ⟨u, k⟩
    · show slotRot 0 q ∈ leafDomain
      rwa [slotRot_zero]
    · exact isEmptyElim d
    · exact slotRot_mem_nodeDomain k hq'.1
  rcases (hA.2.2.2.2.2.2.1 _ _ _ _ hxd (hσ.splitMove_mem hp)).1 e with
    ⟨h1, h2⟩ | ⟨x₁, y₁, -, he, hx₁, hy₁, r, hr, e1, e2⟩
  · obtain ⟨y, rfl⟩ : ∃ y, oldPlace ends v y = x := by
      rcases c with (l | s) | u
      · rcases x with l' | d | ⟨u, k⟩
        · obtain rfl : l' = l := Sum.inl_injective h1
          exact ⟨.inl (.inl l), rfl⟩
        · exact isEmptyElim d
        · exact absurd h1 Sum.inr_ne_inl
      · rcases x with l' | d | ⟨u, k⟩
        · exact absurd h1 Sum.inl_ne_inr
        · exact isEmptyElim d
        · obtain rfl : u = v := Sum.inr_injective (Sum.inr_injective h1)
          obtain ⟨rfl, -⟩ := hσ.inj k s q (tubeRegion_subset_leafDomain hq) p hp
            (by rw [hσ.eq_self q (.inr hq)]; exact h2)
          exact ⟨.inl (.inr s), rfl⟩
      · rcases x with l' | d | ⟨u', k⟩
        · exact absurd h1 Sum.inl_ne_inr
        · exact isEmptyElim d
        · obtain rfl : u' = u := Sum.inr_injective (Sum.inr_injective h1)
          exact ⟨.inr (u, k), rfl⟩
    exact hx (isKept_oldPlace y)
  · obtain ⟨y, rfl, -, -⟩ := hσ.exists_place hp hy₁ (stdOverlap_stdFlip_mem _ hr) e2
    have hs := PlaceSystem.slot_eq_of_endCylinder
      (innerCylinder_subset (tubeRegion_subset_innerCylinder hq)) hr e1
    rw [eq_of_endConstituent_eq_of_endSlot_eq hx₁.symm hs, he] at hx
    exact hx (isKept_oldPlace y)

/-- **One node fewer.**  A connected graph clasper with at least two nodes has a node which may be
split into leaves: the edges with an end at another node make up a connected clasper with one node
fewer and the same solid tori, away from those of the other edges. -/
theorem exists_splitClasper [IsEmpty (Fin nd)]
    (hA : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (hc : (incidenceGraph ends).Connected)
    (hn : 2 ≤ nn) {κ : Fin ne × Bool → ℝ × ℂ → M} (hκ : ∀ x t w, ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) :
    ∃ (v : Fin nn) (G : GraphClasper o (∅ : Set M)) (e : {e // IsKept ends v e} ≃ Fin G.numEdges)
      (U : Set M), IsConnected G.carrier ∧ G.numDiskLeaves = 0 ∧ G.numNodes + 1 = nn ∧
        G.IsSurgeryTube U (fun z => κ ((e.symm z.1).1, z.2)) ∧
        ∀ z : Fin ne × Bool, ¬ IsKept ends v z.1 → ∀ t w, ‖w‖ ≤ 1 → κ z (t, w) ∉ U := by
  obtain ⟨σ, h1, h2, h3, h4⟩ := exists_slotChart
  have hσ : IsSlotChart σ := ⟨fun p hp => (h1 p hp).1, fun p hp => (h1 p hp).2,
    fun q hq => hq.elim (h2 q) (h3 q), h4⟩
  obtain ⟨v, c₀, hv⟩ := exists_connected_split hc hn
  obtain ⟨G, e, hd, hnum, htube, hconn⟩ := (hσ.isStarAtlas hA v).exists_graphClasper
  refine ⟨v, G, e, _, hconn c₀ hv, hd, ?_, htube (fun z => κ (z.1.1, z.2)) fun x t w hw => ?_,
    fun z hz t w hw hU => ?_⟩
  · rw [hnum, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    simp
    omega
  · have hq := stdTube_mem_tubeRegion t (hw.trans (by norm_num : (1 : ℝ) ≤ 21 / 20))
    show κ (ends (oldPlace ends v x)) (t, w) = χ _ (splitMove σ _ _)
    rw [hκ _ t w hw, hσ.splitMove_slotRot x (.inr hq), endConstituent_oldPlace]
  · obtain ⟨c, p, hp, e⟩ := mem_iUnion.1 hU
    obtain ⟨x, rfl⟩ := ends.surjective z
    rw [hκ x t w hw] at e
    exact hσ.tube_ne hA hz (stdTube_mem_tubeRegion t (hw.trans (by norm_num))) hp e.symm

end FurtherTheory.HomologyCylinders

end
