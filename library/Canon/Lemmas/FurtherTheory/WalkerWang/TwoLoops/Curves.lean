/-
The curves of two plaquette loops on the graph of their nodes.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.TwoLoops.Points
import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits

/-!
# The curves of two loops on the graph of their nodes

With orders on the corners for which the passages of the two loops are disjoint at every shared
node, the chords of the two patches do not cross, so the two loops are plaquette curves on one
graph, and each follows the loop of its patch.

## Main definitions

* `FurtherTheory.WalkerWang.TwoLoops.curves`: the two loops on the graph.

## Main results

* `FurtherTheory.WalkerWang.TwoLoops.loop_curves`: each follows the loop of its patch.
-/

open CombinatorialMapB LatticeConjectures Function

-- the darts of the graph are nested pairs over a finite set of nodes
set_option synthInstance.maxSize 2000

namespace FurtherTheory.WalkerWang.TwoLoops

open HigherFusion.WalkerWang

variable {S : HalfSpaceLattice} {pl : Bool → Plaquette}
  {corner : loopNodes S pl → Fin 3 → Bool}

/-- The vertex of the graph at which a point of a patch is placed. -/
theorem place_dart (p : Σ ℓ, PatchPoint S pl ℓ) :
    (place S pl corner p).1 =
      (false, loopNode S pl p.1 p.2.1.2.1, visitSlot S (pl p.1) p.2.1.2.1 p.2.1.2.2) := by
  rw [place_fst, loopDart, (patchPoint_spec p.2).1]

/-- A point on the graph as a point on a side at its node. -/
noncomputable def spotOf (x : Point S pl) : Spot := (x.1.2.2, x.2.1, x.2.2.2)

/-- A point of a patch as a point on a side at the node, with no order. -/
noncomputable def patchSpot {ℓ : Bool} (x : PatchPoint S pl ℓ) : Spot :=
  (visitSlot S (pl ℓ) x.1.2.1 x.1.2.2, x.2.1, 0)

/-- The order bit of a point of a patch. -/
noncomputable def orderBit (corner : loopNodes S pl → Fin 3 → Bool) (p : Σ ℓ, PatchPoint S pl ℓ) :
    Fin 2 :=
  if xor p.1 (isFirst S pl corner (place S pl corner p).1 p.2.2.1) then 0 else 1

/-- The number of legs passed between points at one vertex of the first copy of the nodes. -/
theorem legsPassed_eq_spotLegs {x y : Point S pl} (hx : x.1.1 = false) (hy : y.1.1 = false)
    (h : x.1.2.1 = y.1.2.1) : legsPassed x y = spotLegs (spotOf x) (spotOf y) := by
  have h₁ : x.1 = y.1 ↔ x.1.2.2 = y.1.2.2 := by simp [Prod.ext_iff, hx, hy, h]
  have h₂ : (NodeGraph.map S (loopNodes S pl)).rot x.1 = y.1 ↔ x.1.2.2 + 1 = y.1.2.2 := by
    rw [show (NodeGraph.map S (loopNodes S pl)).rot x.1 = NodeGraph.rot _ x.1 from rfl,
      NodeGraph.rot_apply]
    simp [Prod.ext_iff, hx, hy, h]
  simp only [legsPassed, spotLegs, spotOf, h₁, h₂]
  congr

/-- The position of one point counted from another at one vertex of the first copy of the nodes. -/
theorem arcPosition_eq_spotArc {x y : Point S pl} (hx : x.1.1 = false) (hy : y.1.1 = false)
    (h : x.1.2.1 = y.1.2.1) : arcPosition x y = spotArc (spotOf x) (spotOf y) := by
  rw [arcPosition, legsPassed_eq_spotLegs hx hy h]
  rfl

/-- Points on a patch at one side of one vertex are one point. -/
theorem patchPoint_ext {ℓ : Bool} {x y : PatchPoint S pl ℓ} (hv : x.1.2.1 = y.1.2.1)
    (ht : x.2.2.1 = y.2.2.1) (hk : (patchSpot x).1 = (patchSpot y).1) (hc : x.2.1 = y.2.1) :
    x = y := by
  refine Patch.sidePoint_ext _ _ (Prod.ext ((patchPoint_spec x).1.trans (patchPoint_spec y).1.symm)
    (Prod.ext hv ?_)) hc ht
  simp only [patchSpot] at hk
  rw [hv] at hk
  exact visitSlot_injective S _ _ hk

/-- The number of legs passed between points at one vertex of a patch. -/
theorem legsPassed_patch {ℓ : Bool} {x y : PatchPoint S pl ℓ} (hv : x.1.2.1 = y.1.2.1) :
    legsPassed x y = spotLegs (patchSpot x) (patchSpot y) := by
  have hinj := visitSlot_injective S (pl ℓ) y.1.2.1
  have hx := (patchPoint_spec x).1
  have hy := (patchPoint_spec y).1
  have h₁ : x.1 = y.1 ↔ visitSlot S (pl ℓ) x.1.2.1 x.1.2.2 =
      visitSlot S (pl ℓ) y.1.2.1 y.1.2.2 := by
    simp [Prod.ext_iff, hx, hy, hv, hinj.eq_iff]
  have h₂ : (Patch.prism (visitOri S (pl ℓ))).rot x.1 = y.1 ↔
      visitSlot S (pl ℓ) x.1.2.1 x.1.2.2 + 1 = visitSlot S (pl ℓ) y.1.2.1 y.1.2.2 := by
    rw [← visitSlot_succSlot, hv, hinj.eq_iff]
    simp [Patch.prism, Patch.rot, Prod.ext_iff, hx, hy, hv]
  have hlx : (x.2.2.2 : ℕ) = 0 := by
    have := lt_of_lt_of_eq x.2.2.2.isLt (Patch.sidePoints_eq _ _ _ _ _)
    split_ifs at this <;> omega
  have hly : (y.2.2.2 : ℕ) = 0 := by
    have := lt_of_lt_of_eq y.2.2.2.isLt (Patch.sidePoints_eq _ _ _ _ _)
    split_ifs at this <;> omega
  simp only [legsPassed, spotLegs, patchSpot, h₁, h₂, hlx, hly]
  congr

/-- The position of one point counted from another at one vertex of a patch. -/
theorem arcPosition_patch {ℓ : Bool} {x y : PatchPoint S pl ℓ} (hv : x.1.2.1 = y.1.2.1) :
    arcPosition x y = spotArc (patchSpot x) (patchSpot y) := by
  have hly : (y.2.2.2 : ℕ) = 0 := by
    have := lt_of_lt_of_eq y.2.2.2.isLt (Patch.sidePoints_eq _ _ _ _ _)
    split_ifs at this <;> omega
  simp only [arcPosition, legsPassed_patch hv, spotArc, hly]
  rfl

/-- The spot of a placed point: the side of the point and its index there. -/
theorem spotOf_place (p : Σ ℓ, PatchPoint S pl ℓ) :
    spotOf (place S pl corner p) = (visitSlot S (pl p.1) p.2.1.2.1 p.2.1.2.2, p.2.2.1,
      ((place S pl corner p).2.2.2 : ℕ)) := by
  simp only [spotOf, place_dart, place_side]

/-- The index of a point is its order bit when both loops are on its side. -/
theorem index_eq_orderBit {ℓ : Bool} (x : PatchPoint S pl ℓ)
    (h : occupied S pl (!ℓ) (place S pl corner ⟨ℓ, x⟩).1 x.2.1 x.2.2.1 = true) :
    ((place S pl corner ⟨ℓ, x⟩).2.2.2 : ℕ) = orderBit corner ⟨ℓ, x⟩ := by
  rw [place_fst] at h
  rw [place_index, orderBit, place_fst, sideIndex, if_pos h]
  dsimp only
  split_ifs <;> rfl

/-- Two points at one vertex in one sheet on one side are one point, or both loops are there. -/
theorem eq_or_occupied {p q : Σ ℓ, PatchPoint S pl ℓ}
    (hv : loopNode S pl p.1 p.2.1.2.1 = loopNode S pl q.1 q.2.1.2.1)
    (ht : p.2.2.2.1 = q.2.2.2.1) (hk : (patchSpot p.2).1 = (patchSpot q.2).1)
    (hc : p.2.2.1 = q.2.2.1) :
    p = q ∨ (q.1 = !p.1 ∧
      occupied S pl (!p.1) (place S pl corner p).1 p.2.2.1 p.2.2.2.1 = true ∧
      occupied S pl (!q.1) (place S pl corner q).1 q.2.2.1 q.2.2.2.1 = true) := by
  obtain ⟨ℓ, x⟩ := p
  obtain ⟨ℓ', z⟩ := q
  by_cases hℓ : ℓ' = ℓ
  · subst hℓ
    exact Or.inl (congrArg (Sigma.mk _) (patchPoint_ext (loopNode_injective _ hv) ht hk hc))
  · obtain rfl : ℓ' = !ℓ := by cases ℓ <;> cases ℓ' <;> simp_all
    have hd : (place S pl corner ⟨ℓ, x⟩).1 = (place S pl corner ⟨!ℓ, z⟩).1 := by
      simp only [patchSpot] at hk
      simp only [place_dart, hv, hk]
    have hx := occupied_of_point x
    have hz := occupied_of_point z
    refine Or.inr ⟨rfl, ?_, ?_⟩
    · dsimp only at hc ht ⊢
      simpa only [hd, hc, ht, place_fst] using hz
    · dsimp only at hc ht ⊢
      rw [← hd, place_fst]
      simpa only [Bool.not_not, hc, ht] using hx

/-- The indices of points at one vertex in one sheet are in the order of their bits. -/
theorem sameOrder_orderBit {p q : Σ ℓ, PatchPoint S pl ℓ}
    (hv : loopNode S pl p.1 p.2.1.2.1 = loopNode S pl q.1 q.2.1.2.1)
    (ht : p.2.2.2.1 = q.2.2.2.1) :
    SameOrder (spotOf (place S pl corner p)) (spotOf (place S pl corner q))
      (orderBit corner p) (orderBit corner q) := by
  rw [spotOf_place, spotOf_place]
  intro hk hc
  rcases eq_or_occupied (corner := corner) hv ht hk hc with rfl | ⟨-, hp, hq⟩
  · simp
  · obtain ⟨ℓ, x⟩ := p
    obtain ⟨ℓ', z⟩ := q
    dsimp only
    rw [index_eq_orderBit x hp, index_eq_orderBit z hq]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- Points of one patch at one vertex in one sheet are on different sides. -/
theorem sameOrder_patch {ℓ : Bool} {x z : PatchPoint S pl ℓ} (hv : x.1.2.1 = z.1.2.1)
    (ht : x.2.2.1 = z.2.2.1) :
    SameOrder (spotOf (place S pl corner ⟨ℓ, x⟩)) (spotOf (place S pl corner ⟨ℓ, z⟩)) 0 0 := by
  rw [spotOf_place, spotOf_place]
  intro hk hc
  obtain rfl := patchPoint_ext hv ht hk hc
  simp

/-- Different points at one vertex in one sheet have different bits on one side. -/
theorem spot_ne_of_ne {p q : Σ ℓ, PatchPoint S pl ℓ}
    (hv : loopNode S pl p.1 p.2.1.2.1 = loopNode S pl q.1 q.2.1.2.1)
    (ht : p.2.2.2.1 = q.2.2.2.1) (hne : p ≠ q) :
    ((patchSpot p.2).1, p.2.2.1, orderBit corner p) ≠
      ((patchSpot q.2).1, q.2.2.1, orderBit corner q) := by
  intro h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hk, hc, hb⟩ := h
  obtain hf | ⟨hℓ, -, -⟩ := eq_or_occupied (corner := corner) hv ht hk hc
  · exact hne hf
  · have hd : (place S pl corner p).1 = (place S pl corner q).1 := by
      simp only [patchSpot] at hk
      simp only [place_dart, hv, hk]
    obtain ⟨ℓ, x⟩ := p
    obtain ⟨ℓ', z⟩ := q
    dsimp only at hc
    simp only [orderBit, hd, hc] at hb
    revert hb
    simp only at hℓ
    subst hℓ
    generalize isFirst S pl corner (place S pl corner ⟨!ℓ, z⟩).1 z.2.1 = b
    cases ℓ <;> cases b <;> simp

set_option synthInstance.maxSize 2000 in
/-- The chords of a patch are those of its passage, with the slots as they are. -/
theorem partner_mem_chords : ∀ (o : Bool) (r : Option (Fin 3 × Bool)) (x : Patch.Side),
    Patch.onSide (Patch.dips o r) x = true →
      let y := Patch.partner (Patch.dips o r) x
      ((x.1, x.2.1), (y.1, y.2.1)) ∈ NodeLoop.chords (0, 1, Patch.dips o r) x.2.2 ∨
        ((y.1, y.2.1), (x.1, x.2.1)) ∈ NodeLoop.chords (0, 1, Patch.dips o r) x.2.2 := by
  decide +kernel

/-- The chords of a passage with renumbered slots. -/
theorem chords_map (f : Fin 3 → Fin 3) (a b : Fin 3) (d : Option (Fin 3 × Fin 3)) (top : Bool) :
    NodeLoop.chords (f a, f b, d.map (Prod.map f f)) top =
      (NodeLoop.chords (a, b, d) top).map (Prod.map (Prod.map f id) (Prod.map f id)) := by
  cases top <;> rcases d with _ | ⟨x, y⟩ <;> rfl

/-- The chord at a point of a patch is a chord of the passage of its visit. -/
theorem chord_mem_visitLoop {ℓ : Bool} (x : PatchPoint S pl ℓ) :
    let y := (plaquetteLoop S (pl ℓ)).chord x
    (((patchSpot x).1, x.2.1), ((patchSpot (pl := pl) (ℓ := ℓ) y).1, y.2.1)) ∈
        (visitLoop S (pl ℓ) x.1.2.1).chords x.2.2.1 ∨
      (((patchSpot (pl := pl) (ℓ := ℓ) y).1, y.2.1), ((patchSpot x).1, x.2.1)) ∈
        (visitLoop S (pl ℓ) x.1.2.1).chords x.2.2.1 := by
  intro y
  obtain ⟨h₁, h₂, -⟩ := Patch.chord_sides (visitOri S (pl ℓ))
    (fun i => S.route (visit S (pl ℓ) i)) x
  have hy₁ : y.1 = (x.1.1, x.1.2.1, _) := h₁
  have hy₂ : y.2.1 = _ := h₂
  have hmem := partner_mem_chords (visitOri S (pl ℓ) x.1.2.1)
    (S.route (visit S (pl ℓ) x.1.2.1)) (x.1.2.2, x.2.1, x.2.2.1) (Patch.onSide_point _ _ x).2
  have hmap := chords_map (visitSlot S (pl ℓ) x.1.2.1) 0 1
    (Patch.dips (visitOri S (pl ℓ) x.1.2.1) (S.route (visit S (pl ℓ) x.1.2.1))) x.2.2.1
  simp only [patchSpot, hy₁, hy₂]
  rw [show visitLoop S (pl ℓ) x.1.2.1 = _ from rfl, visitLoop, hmap]
  exact hmem.imp (fun h => List.mem_map.2 ⟨_, h, rfl⟩) fun h => List.mem_map.2 ⟨_, h, rfl⟩

/-- At a shared node the order on a side is that of the two visits there. -/
theorem isFirst_shared {i : Fin (loopLength S (pl false))} {j : Fin (loopLength S (pl true))}
    (h : loopNode S pl false i = loopNode S pl true j) (s : Bool) (k : Fin 3) (c : Bool) :
    isFirst S pl corner (s, loopNode S pl false i, k) c =
      nodeFirst S (visit S (pl false) i).node (visit S (pl false) i).inward
        (visit S (pl true) j).inward (corner (loopNode S pl false i)) (k, c) := by
  have hn : (visit S (pl false) i).node = (visit S (pl true) j).node := congrArg Subtype.val h
  have hQ : inwardAt S (pl true) (visit S (pl false) i).node = (visit S (pl true) j).inward := by
    rw [hn, inwardAt_node]
  rw [← inwardAt_node (pl false) i, ← hQ, isFirst]
  rfl

/-- The place of a point by its bit. -/
theorem sidePlace_eq (p : Σ ℓ, PatchPoint S pl ℓ) (first : Bool)
    (h : first = xor p.1 (isFirst S pl corner (place S pl corner p).1 p.2.2.1)) :
    sidePlace ((patchSpot p.2).1, p.2.2.1) first =
      spotPlace (patchSpot p.2).1 p.2.2.1 (orderBit corner p) := by
  subst h
  exact (spotPlace_eq_sidePlace _ _ _).symm

/-- **At a shared node no chord of one loop separates the ends of a chord of the other.** -/
theorem separates_of_compatible (h : Compatible S pl corner) (x : PatchPoint S pl false)
    (z : PatchPoint S pl true) (hv : loopNode S pl false x.1.2.1 = loopNode S pl true z.1.2.1)
    (ht : x.2.2.1 = z.2.2.1) :
    let a := (⟨false, x⟩ : Σ ℓ, PatchPoint S pl ℓ)
    let a' := (⟨false, (plaquetteLoop S (pl false)).chord x⟩ : Σ ℓ, PatchPoint S pl ℓ)
    let b := (⟨true, z⟩ : Σ ℓ, PatchPoint S pl ℓ)
    let b' := (⟨true, (plaquetteLoop S (pl true)).chord z⟩ : Σ ℓ, PatchPoint S pl ℓ)
    let pla := fun p : Σ ℓ, PatchPoint S pl ℓ =>
      spotPlace (patchSpot p.2).1 p.2.2.1 (orderBit corner p)
    separates (pla a) (pla a') (pla b) = separates (pla a) (pla a') (pla b') := by
  intro a a' b b' pla
  have hdis := h.disjoint x.1.2.1 z.1.2.1 (congrArg Subtype.val hv) x.2.2.1
  set first := nodeFirst S (visit S (pl false) x.1.2.1).node (visit S (pl false) x.1.2.1).inward
    (visit S (pl true) z.1.2.1).inward (corner (loopNode S pl false x.1.2.1))
  have hP : ∀ w : PatchPoint S pl false, w.1.2.1 = x.1.2.1 →
      sidePlace ((patchSpot w).1, w.2.1) (first ((patchSpot w).1, w.2.1)) = pla ⟨false, w⟩ := by
    intro w hw
    refine sidePlace_eq ⟨false, w⟩ _ ?_
    rw [place_dart]
    dsimp only
    rw [hw, Bool.false_xor, isFirst_shared hv, patchSpot, hw]
  have hQ : ∀ w : PatchPoint S pl true, w.1.2.1 = z.1.2.1 →
      sidePlace ((patchSpot w).1, w.2.1) (!first ((patchSpot w).1, w.2.1)) = pla ⟨true, w⟩ := by
    intro w hw
    refine sidePlace_eq ⟨true, w⟩ _ ?_
    rw [place_dart]
    dsimp only
    rw [hw, ← hv, Bool.true_xor, isFirst_shared hv, patchSpot, hw]
  have hx' : ((plaquetteLoop S (pl false)).chord x).1.2.1 = x.1.2.1 :=
    congrArg Prod.snd ((plaquetteLoop S (pl false)).chord_vert x)
  have hz' : ((plaquetteLoop S (pl true)).chord z).1.2.1 = z.1.2.1 :=
    congrArg Prod.snd ((plaquetteLoop S (pl true)).chord_vert z)
  rcases chord_mem_visitLoop x with ha | ha <;> rcases chord_mem_visitLoop z with hb | hb <;>
    rw [← ht] at hb <;>
    have := hdis _ ha _ hb <;>
    simp only [hP _ rfl, hP _ hx', hQ _ rfl, hQ _ hz'] at this
  · exact this
  · exact this.symm
  · rw [separates_comm, this, separates_comm]
  · rw [separates_comm, ← this, separates_comm]

/-- The chords of the two patches on the graph. -/
noncomputable def chord (corner : loopNodes S pl → Fin 3 → Bool) : Equiv.Perm (Point S pl) :=
  (Equiv.ofBijective _ (place_bijective (corner := corner))).permCongr
    (Equiv.sigmaCongrRight fun ℓ => (plaquetteLoop S (pl ℓ)).chord)

/-- The chord at a placed point is the placed chord. -/
theorem chord_place (p : Σ ℓ, PatchPoint S pl ℓ) :
    chord corner (place S pl corner p) =
      place S pl corner ⟨p.1, (plaquetteLoop S (pl p.1)).chord p.2⟩ := by
  simp only [chord, Equiv.permCongr_apply]
  erw [Equiv.ofBijective_symm_apply_apply]
  rfl

/-- The placed chord at a point is at its vertex and in its sheet. -/
theorem chord_node {ℓ : Bool} (x : PatchPoint S pl ℓ) :
    loopNode S pl ℓ ((plaquetteLoop S (pl ℓ)).chord x).1.2.1 = loopNode S pl ℓ x.1.2.1 :=
  congrArg (loopNode S pl ℓ) (congrArg Prod.snd ((plaquetteLoop S (pl ℓ)).chord_vert x))

/-- **The chords of the two loops do not cross.** -/
theorem noncrossing_place (h : Compatible S pl corner) (p q : Σ ℓ, PatchPoint S pl ℓ)
    (hv : loopNode S pl q.1 q.2.1.2.1 = loopNode S pl p.1 p.2.1.2.1)
    (ht : q.2.2.2.1 = p.2.2.2.1) (hne : q ≠ p)
    (hlt : arcPosition (place S pl corner p) (place S pl corner q) <
      arcPosition (place S pl corner p) (chord corner (place S pl corner p))) :
    arcPosition (place S pl corner p) (chord corner (place S pl corner q)) <
      arcPosition (place S pl corner p) (chord corner (place S pl corner p)) := by
  obtain ⟨ℓ, x⟩ := p
  obtain ⟨ℓ', z⟩ := q
  simp only [chord_place] at hlt ⊢
  dsimp only at hv ht hlt ⊢
  set x' := (plaquetteLoop S (pl ℓ)).chord x with hx'def
  set z' := (plaquetteLoop S (pl ℓ')).chord z with hz'def
  have htx : x'.2.2.1 = x.2.2.1 := (plaquetteLoop S (pl ℓ)).chord_sheet x
  have htz : z'.2.2.1 = z.2.2.1 := (plaquetteLoop S (pl ℓ')).chord_sheet z
  have hnx : loopNode S pl ℓ x'.1.2.1 = loopNode S pl ℓ x.1.2.1 := chord_node x
  have hnz : loopNode S pl ℓ' z'.1.2.1 = loopNode S pl ℓ' z.1.2.1 := chord_node z
  have hvert : ∀ a b : Σ ℓ, PatchPoint S pl ℓ,
      loopNode S pl a.1 a.2.1.2.1 = loopNode S pl b.1 b.2.1.2.1 →
      arcPosition (place S pl corner a) (place S pl corner b) =
        spotArc (spotOf (place S pl corner a)) (spotOf (place S pl corner b)) := fun a b hab =>
    arcPosition_eq_spotArc (by rw [place_dart]) (by rw [place_dart])
      (by simp only [place_dart, hab])
  rw [hvert ⟨ℓ, x⟩ ⟨ℓ', z⟩ hv.symm, hvert ⟨ℓ, x⟩ ⟨ℓ, x'⟩ hnx.symm] at hlt
  rw [hvert ⟨ℓ, x⟩ ⟨ℓ', z'⟩ (hv.symm.trans hnz.symm), hvert ⟨ℓ, x⟩ ⟨ℓ, x'⟩ hnx.symm]
  by_cases hℓ : ℓ' = ℓ
  · subst hℓ
    have hi : z.1.2.1 = x.1.2.1 := loopNode_injective _ hv
    have hix : x'.1.2.1 = x.1.2.1 := loopNode_injective _ hnx
    have hiz : z'.1.2.1 = x.1.2.1 := (loopNode_injective _ hnz).trans hi
    rw [spotArc_lt_congr (sameOrder_patch hi.symm ht.symm) (sameOrder_patch hix.symm htx.symm)
      (sameOrder_patch (hi.trans hix.symm) (ht.trans htx.symm))] at hlt
    rw [spotArc_lt_congr (sameOrder_patch hiz.symm (ht.symm.trans htz.symm))
      (sameOrder_patch hix.symm htx.symm)
      (sameOrder_patch (hiz.trans hix.symm) (htz.trans (ht.trans htx.symm)))]
    simp only [spotOf_place] at hlt ⊢
    have hne' : z ≠ x := fun e => hne (congrArg (Sigma.mk _) e)
    have key := (plaquetteLoop S (pl ℓ')).noncrossing x z
      (Prod.ext ((patchPoint_spec z).1.trans (patchPoint_spec x).1.symm) hi) ht hne'
    have e₁ := arcPosition_patch (x := x) (y := z) hi.symm
    have e₂ := arcPosition_patch (x := x) (y := x') hix.symm
    have e₃ := arcPosition_patch (x := x) (y := z') hiz.symm
    exact lt_of_eq_of_lt e₃.symm
      (lt_of_lt_of_eq (key (lt_of_eq_of_lt e₁ (lt_of_lt_of_eq hlt e₂.symm))) e₂)
  · have hord := fun a b : Σ ℓ, PatchPoint S pl ℓ =>
      sameOrder_orderBit (corner := corner) (p := a) (q := b)
    rw [spotArc_lt_congr (hord ⟨ℓ, x⟩ ⟨ℓ', z⟩ hv.symm ht.symm)
      (hord ⟨ℓ, x⟩ ⟨ℓ, x'⟩ hnx.symm htx.symm)
      (hord ⟨ℓ', z⟩ ⟨ℓ, x'⟩ (hv.trans hnx.symm) (ht.trans htx.symm))] at hlt
    rw [spotArc_lt_congr (hord ⟨ℓ, x⟩ ⟨ℓ', z'⟩ (hv.symm.trans hnz.symm) (ht.symm.trans htz.symm))
      (hord ⟨ℓ, x⟩ ⟨ℓ, x'⟩ hnx.symm htx.symm)
      (hord ⟨ℓ', z'⟩ ⟨ℓ, x'⟩ (hnz.trans (hv.trans hnx.symm)) (htz.trans (ht.trans htx.symm)))]
    simp only [spotOf_place] at hlt ⊢
    let trip := fun p : Σ ℓ, PatchPoint S pl ℓ =>
      ((patchSpot p.2).1, p.2.2.1, orderBit corner p)
    have hne₁ : trip ⟨ℓ', z⟩ ≠ trip ⟨ℓ, x⟩ := spot_ne_of_ne hv ht hne
    have hne₂ : trip ⟨ℓ', z'⟩ ≠ trip ⟨ℓ, x'⟩ :=
      spot_ne_of_ne (hnz.trans (hv.trans hnx.symm)) (htz.trans (ht.trans htx.symm))
        fun e => hℓ (congrArg Sigma.fst e)
    refine spotArc_lt_of_separates (x := trip ⟨ℓ, x⟩) (x' := trip ⟨ℓ, x'⟩) (z := trip ⟨ℓ', z⟩)
      (z' := trip ⟨ℓ', z'⟩) hne₁ hne₂ ?_ hlt
    cases ℓ <;> cases ℓ' <;> try exact absurd rfl hℓ
    · exact separates_of_compatible h x z hv.symm ht.symm
    · have hpla : ∀ a b : Σ ℓ, PatchPoint S pl ℓ,
          loopNode S pl a.1 a.2.1.2.1 = loopNode S pl b.1 b.2.1.2.1 →
          a.2.2.2.1 = b.2.2.2.1 → a ≠ b →
          spotPlace (trip a).1 (trip a).2.1 (trip a).2.2 ≠
            spotPlace (trip b).1 (trip b).2.1 (trip b).2.2 := fun a b h₁ h₂ h₃ e => by
        obtain ⟨e₁, e₂, e₃⟩ := spotPlace_injective e
        exact spot_ne_of_ne h₁ h₂ h₃ (Prod.ext e₁ (Prod.ext e₂ e₃))
      have hcx : x' ≠ x := (plaquetteLoop S (pl true)).chord_ne x
      exact separates_symm
        (hpla ⟨false, z⟩ ⟨true, x⟩ hv ht fun e => nomatch congrArg Sigma.fst e)
        (hpla ⟨false, z⟩ ⟨true, x'⟩ (hv.trans hnx.symm) (ht.trans htx.symm) fun e =>
          nomatch congrArg Sigma.fst e)
        (hpla ⟨false, z'⟩ ⟨true, x⟩ (hnz.trans hv) (htz.trans ht) fun e =>
          nomatch congrArg Sigma.fst e)
        (hpla ⟨false, z'⟩ ⟨true, x'⟩ (hnz.trans (hv.trans hnx.symm))
          (htz.trans (ht.trans htx.symm)) fun e => nomatch congrArg Sigma.fst e)
        (hpla ⟨true, x⟩ ⟨true, x'⟩ hnx.symm htx.symm fun e =>
          hcx (eq_of_heq (Sigma.mk.inj e).2).symm)
        (separates_of_compatible h z x hv ht)

/-- The two loops follow their patches on the graph. -/
theorem iterate_place (h : Compatible S pl corner) (ℓ : Bool) (x : PatchPoint S pl ℓ) (n : ℕ) :
    (fun y => joinPoint (chord corner y))^[n] (place S pl corner ⟨ℓ, x⟩) =
      place S pl corner ⟨ℓ, (plaquetteLoop S (pl ℓ)).next^[n] x⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih, chord_place]
    refine (joinPoint_place h _).trans ?_
    exact congrArg (fun z => place S pl corner ⟨ℓ, z⟩)
      (iterate_succ_apply' (plaquetteLoop S (pl ℓ)).next n x).symm

/-- **The loops of the two plaquettes as curves on the graph of their nodes.** -/
noncomputable def curves (h : Compatible S pl corner) :
    PlaquetteCurves (NodeGraph.map S (loopNodes S pl)) Bool where
  trivalent := NodeGraph.isTrivalent_map
  mid := midCount S pl
  corner := cornerCount S pl
  chord := chord corner
  start ℓ := place S pl corner ⟨ℓ, (plaquetteLoop S (pl ℓ)).start ()⟩
  chord_chord y := by
    obtain ⟨p, rfl⟩ := place_surjective (corner := corner) y
    rw [chord_place, chord_place]
    exact congrArg (fun z => place S pl corner ⟨p.1, z⟩) ((plaquetteLoop S (pl p.1)).chord_chord _)
  chord_ne y := by
    obtain ⟨p, rfl⟩ := place_surjective (corner := corner) y
    rw [chord_place]
    intro e
    obtain ⟨ℓ, x⟩ := p
    exact (plaquetteLoop S (pl ℓ)).chord_ne x (eq_of_heq (Sigma.mk.inj (place_injective e)).2)
  chord_vert y := by
    obtain ⟨p, rfl⟩ := place_surjective (corner := corner) y
    rw [chord_place]
    change ((place S pl corner _).1.1, (place S pl corner _).1.2.1) =
      ((place S pl corner p).1.1, (place S pl corner p).1.2.1)
    simp only [place_dart, chord_node]
  chord_sheet y := by
    obtain ⟨p, rfl⟩ := place_surjective (corner := corner) y
    rw [chord_place]
    simp only [place_sheet]
    exact (plaquetteLoop S (pl p.1)).chord_sheet p.2
  noncrossing x z := by
    obtain ⟨p, rfl⟩ := place_surjective (corner := corner) x
    obtain ⟨q, rfl⟩ := place_surjective (corner := corner) z
    intro hv ht hne hlt
    have hv' : loopNode S pl q.1 q.2.1.2.1 = loopNode S pl p.1 p.2.1.2.1 := by
      change ((place S pl corner q).1.1, (place S pl corner q).1.2.1) =
        ((place S pl corner p).1.1, (place S pl corner p).1.2.1) at hv
      simpa only [place_dart, Prod.mk.injEq, true_and] using hv
    simp only [place_sheet] at ht
    exact noncrossing_place h p q hv' ht (fun e => hne (congrArg _ e)) hlt
  start_mid ℓ := (place_side _).trans ((plaquetteLoop S (pl ℓ)).start_mid ())
  cover y := by
    obtain ⟨⟨ℓ, x⟩, rfl⟩ := place_surjective (corner := corner) y
    obtain ⟨⟨⟩, ⟨n, hn⟩, -⟩ := (plaquetteLoop S (pl ℓ)).cover x
    refine ⟨ℓ, ⟨n, ?_⟩, fun ℓ' hℓ' => ?_⟩
    · refine hn.imp (fun e => ?_) fun e => ?_
      · exact (iterate_place h ℓ _ n).trans (congrArg (fun z => place S pl corner ⟨ℓ, z⟩) e)
      · exact ((iterate_place h ℓ _ n).trans (congrArg (fun z => place S pl corner ⟨ℓ, z⟩) e)).trans
          (chord_place ⟨ℓ, x⟩).symm
    · obtain ⟨m, hm⟩ := hℓ'
      have hit := iterate_place h ℓ' ((plaquetteLoop S (pl ℓ')).start ()) m
      rcases hm with hm | hm
      · exact congrArg Sigma.fst (place_injective (hit.symm.trans hm))
      · exact congrArg Sigma.fst (place_injective ((hit.symm.trans hm).trans (chord_place ⟨ℓ, x⟩)))

/-- **Each curve follows the loop of its patch.** -/
theorem loop_curves (h : Compatible S pl corner) (ℓ : Bool) :
    (curves h).loop ℓ =
      ((plaquetteLoop S (pl ℓ)).loop ()).map fun x => place S pl corner ⟨ℓ, x⟩ := by
  have hit := iterate_place h ℓ ((plaquetteLoop S (pl ℓ)).start ())
  have hper : minimalPeriod (curves h).next ((curves h).start ℓ) =
      minimalPeriod (plaquetteLoop S (pl ℓ)).next ((plaquetteLoop S (pl ℓ)).start ()) := by
    refine minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
    unfold IsPeriodicPt IsFixedPt
    constructor
    · intro e
      exact eq_of_heq (Sigma.mk.inj (place_injective ((hit n).symm.trans e))).2
    · intro e
      exact (hit n).trans (congrArg (fun z => place S pl corner ⟨ℓ, z⟩) e)
  refine List.ext_getElem ?_ fun n h1 h2 => ?_
  · unfold PlaquetteCurves.loop
    rw [hper]
    exact (List.length_iterate ..).trans
      ((List.length_map _).trans (List.length_iterate ..)).symm
  · simp only [PlaquetteCurves.loop]
    refine (List.getElem_iterate ..).trans ((hit n).trans ?_)
    erw [List.getElem_map, List.getElem_iterate]
    rfl

end FurtherTheory.WalkerWang.TwoLoops
