/-
The points of two plaquette loops on the graph of their nodes.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.NodeGraph
import Canon.Lemmas.FurtherTheory.WalkerWang.SideOrder

/-!
# The points of two loops on the graph of their nodes

The patches of two plaquettes map to the graph on the nodes of both loops. On a side where both
loops have a point their order is that of `FurtherTheory.WalkerWang.nodeFirst`, so the points of
the two patches are the points on the sides of this graph.

## Main definitions

* `FurtherTheory.WalkerWang.TwoLoops.loopDart`: the map of darts.
* `FurtherTheory.WalkerWang.TwoLoops.Compatible`: orders with which the loops do not cross.
* `FurtherTheory.WalkerWang.TwoLoops.place`: a point of a patch as a point of the graph.

## Main results

* `FurtherTheory.WalkerWang.TwoLoops.place_bijective`: the points are those of the two patches.
* `FurtherTheory.WalkerWang.TwoLoops.joinPoint_place`: across a side they stay so.
-/

open CombinatorialMapB

namespace FurtherTheory.WalkerWang.TwoLoops

open HigherFusion.WalkerWang

variable (S : HalfSpaceLattice) (pl : Bool → Plaquette)

/-- The nodes of the two loops. -/
noncomputable def loopNodes : Finset Node :=
  (Set.finite_range fun v : Σ ℓ, Fin (loopLength S (pl ℓ)) =>
    (visit S (pl v.1) v.2).node).toFinset

/-- The node of a visit of one of the loops. -/
noncomputable def loopNode (ℓ : Bool) (i : Fin (loopLength S (pl ℓ))) : loopNodes S pl :=
  ⟨(visit S (pl ℓ) i).node, (Set.Finite.mem_toFinset _).2 ⟨⟨ℓ, i⟩, rfl⟩⟩

/-- A dart of a patch as a dart of the graph. -/
noncomputable def loopDart (ℓ : Bool) (d : Patch.Dart (loopLength S (pl ℓ))) :
    NodeGraph.Dart (loopNodes S pl) :=
  (d.1, loopNode S pl ℓ d.2.1, visitSlot S (pl ℓ) d.2.1 d.2.2)

/-- The points of the loop on the patch of one of the plaquettes. -/
abbrev PatchPoint (ℓ : Bool) : Type :=
  (Patch.prism (visitOri S (pl ℓ))).SidePoint Patch.midCount
    (Patch.cornerCount (visitOri S (pl ℓ)) fun i => S.route (visit S (pl ℓ) i))

variable {S pl}

/-- A visit is at the node with its number. -/
theorem loopNode_injective (ℓ : Bool) : Function.Injective (loopNode S pl ℓ) := fun _ _ h =>
  visit_node_injective (S := S) (pl ℓ) (congrArg Subtype.val h)

/-- Different darts of a patch are different darts of the graph. -/
theorem loopDart_injective (ℓ : Bool) : Function.Injective (loopDart S pl ℓ) := by
  rintro ⟨s, i, j⟩ ⟨s', i', j'⟩ h
  simp only [loopDart, Prod.mk.injEq] at h
  obtain ⟨rfl, hn, hj⟩ := h
  obtain rfl := loopNode_injective ℓ hn
  rw [visitSlot_injective S _ _ hj]

/-- The map keeps the turns on the cycle of the patch. -/
theorem rot_loopDart {ℓ : Bool} {d : Patch.Dart (loopLength S (pl ℓ))} (hd : d.1 = false) :
    NodeGraph.rot _ (loopDart S pl ℓ d) =
      loopDart S pl ℓ ((Patch.prism (visitOri S (pl ℓ))).rot d) := by
  obtain ⟨s, i, j⟩ := d
  obtain rfl : s = false := hd
  simp [NodeGraph.rot_apply, loopDart, Patch.prism, Patch.rot, visitSlot_succSlot]

/-- The map keeps the edges of the cycle of the patch. -/
theorem flipFun_loopDart {ℓ : Bool} {d : Patch.Dart (loopLength S (pl ℓ))} (hd : d.1 = false)
    (hj : d.2.2 ≠ 2) :
    NodeGraph.flipFun S (loopDart S pl ℓ d) = loopDart S pl ℓ (Patch.flipFun d) := by
  obtain ⟨s, i, j⟩ := d
  obtain rfl : s = false := hd
  have key : ∀ i, NodeGraph.flipFun S (loopDart S pl ℓ (false, i, 1)) =
      loopDart S pl ℓ (false, finRotate _ i, 0) := by
    intro i
    obtain ⟨he, hs⟩ := joins_visit (S := S) (pl ℓ) i
    refine NodeGraph.flipFun_of_eq (s := false)
      (p := (loopNode S pl ℓ i, visitSlot S _ i 1))
      (q := (loopNode S pl ℓ (finRotate _ i), visitSlot S _ (finRotate _ i) 0)) ?_ fun h => ?_
    · simp only [NodeGraph.latticeEdge, loopNode, ccwEnd_visitSlot, slotEnd]
      exact he.symm
    · have h' := congrArg (fun p : loopNodes S pl × Fin 3 => End.sense (ccwEnd S p.1.1 p.2)) h
      simp only [loopNode, ccwEnd_visitSlot] at h'
      exact Bool.not_ne_self _ (hs.symm.trans h'.symm)
  have h0 : ∀ i : Fin (loopLength S (pl ℓ)),
      Patch.flipFun (false, i, (0 : Fin 3)) = (false, (finRotate _).symm i, 1) := fun i => rfl
  have h1 : ∀ i : Fin (loopLength S (pl ℓ)),
      Patch.flipFun (false, i, (1 : Fin 3)) = (false, finRotate _ i, 0) := fun i => rfl
  fin_cases j
  · refine (congrArg (NodeGraph.flipFun S) ?_).trans
      ((NodeGraph.flipFun_involutive (S := S)) _ |>.trans (congrArg _ (h0 i).symm))
    rw [key, Equiv.apply_symm_apply]
    rfl
  · exact (key i).trans (congrArg _ (h1 i).symm)
  · exact absurd rfl hj

/-- The map keeps the directions of the edges at the cycle of the patch. -/
theorem isOut_loopDart {ℓ : Bool} {d : Patch.Dart (loopLength S (pl ℓ))} (hd : d.1 = false) :
    NodeGraph.isOut S (loopDart S pl ℓ d) = true ↔
      (patchBranching S (pl ℓ)).1 ((Patch.prism (visitOri S (pl ℓ))).edge d) = d := by
  obtain ⟨s, i, j⟩ := d
  obtain rfl : s = false := hd
  simp [NodeGraph.isOut, NodeGraph.leavesAt, loopDart, loopNode, ccwEnd_visitSlot,
    patchBranching_slot]

/-- A point lies on the cycle, in the middle of an edge only in the upper sheet and on the edges
of the cycle. -/
theorem patchPoint_spec {ℓ : Bool} (x : PatchPoint S pl ℓ) :
    x.1.1 = false ∧ (x.2.1 = false → x.2.2.1 = true ∧ x.1.2.2 ≠ 2) := by
  obtain ⟨hs, hon⟩ := Patch.onSide_point _ _ x
  obtain ⟨⟨s, i, j⟩, c, t, l⟩ := x
  refine ⟨hs, fun hc => ?_⟩
  obtain rfl : c = false := hc
  simp only [Patch.onSide, Bool.and_eq_true, decide_eq_true_eq] at hon
  exact hon

/-- Whether a loop has a point on a side of the graph. -/
noncomputable def occupied (S : HalfSpaceLattice) (pl : Bool → Plaquette) (ℓ : Bool)
    (d : NodeGraph.Dart (loopNodes S pl)) (c top : Bool) : Bool :=
  @decide (∃ x : PatchPoint S pl ℓ, loopDart S pl ℓ x.1 = d ∧ x.2.1 = c ∧ x.2.2.1 = top)
    (Classical.propDecidable _)

/-- A side is occupied by the loops that have a point on it. -/
theorem occupied_iff {ℓ : Bool} {d : NodeGraph.Dart (loopNodes S pl)} {c top : Bool} :
    occupied S pl ℓ d c top = true ↔
      ∃ x : PatchPoint S pl ℓ, loopDart S pl ℓ x.1 = d ∧ x.2.1 = c ∧ x.2.2.1 = top := by
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- The side of a point is occupied. -/
theorem occupied_of_point {ℓ : Bool} (x : PatchPoint S pl ℓ) :
    occupied S pl ℓ (loopDart S pl ℓ x.1) x.2.1 x.2.2.1 = true :=
  occupied_iff.2 ⟨x, rfl, rfl, rfl⟩

/-- The sides of the point across a side. -/
theorem joinPoint_sides {D V E F : Type*} [Finite D] {Γ : CombinatorialMapB D V E F}
    {mid : E → Bool → ℕ} {corner : D → ℕ} : ∀ x : Γ.SidePoint mid corner,
    (joinPoint x).1 = (if x.2.1 then x.1 else Γ.flip x.1) ∧ (joinPoint x).2.1 = x.2.1 ∧
      (joinPoint x).2.2.1 = if x.2.1 then !x.2.2.1 else x.2.2.1
  | ⟨_, true, _, _⟩ => ⟨rfl, rfl, rfl⟩
  | ⟨_, false, _, _⟩ => ⟨rfl, rfl, rfl⟩

/-- The point across a side is on the side across. -/
theorem loopDart_joinPoint {ℓ : Bool} (x : PatchPoint S pl ℓ) :
    loopDart S pl ℓ (joinPoint x).1 =
      if x.2.1 then loopDart S pl ℓ x.1 else NodeGraph.flipFun S (loopDart S pl ℓ x.1) := by
  rw [(joinPoint_sides x).1]
  cases hc : x.2.1
  · simp only [Bool.false_eq_true, if_false]
    exact (flipFun_loopDart (patchPoint_spec x).1 ((patchPoint_spec x).2 hc).2).symm
  · rfl

/-- Across the middle of an edge both sides are occupied or neither. -/
theorem occupied_flipFun (ℓ : Bool) (d : NodeGraph.Dart (loopNodes S pl)) (top : Bool) :
    occupied S pl ℓ (NodeGraph.flipFun S d) false top = occupied S pl ℓ d false top := by
  have key : ∀ d, occupied S pl ℓ d false top = true →
      occupied S pl ℓ (NodeGraph.flipFun S d) false top = true := by
    intro d h
    obtain ⟨x, hd, hc, ht⟩ := occupied_iff.1 h
    obtain ⟨-, h₂, h₃⟩ := joinPoint_sides x
    refine occupied_iff.2 ⟨joinPoint x, ?_, h₂.trans hc, ?_⟩
    · rw [loopDart_joinPoint]; simp [hc, hd]
    · rw [h₃]; simp [hc, ht]
  refine Bool.eq_iff_iff.2 ⟨fun h => ?_, key d⟩
  have := key _ h
  rwa [NodeGraph.flipFun_involutive (S := S) d] at this

/-- Across a corner both sides are occupied or neither. -/
theorem occupied_corner (ℓ : Bool) (d : NodeGraph.Dart (loopNodes S pl)) (top : Bool) :
    occupied S pl ℓ d true (!top) = occupied S pl ℓ d true top := by
  have key : ∀ top, occupied S pl ℓ d true top = true →
      occupied S pl ℓ d true (!top) = true := by
    intro top h
    obtain ⟨x, hd, hc, ht⟩ := occupied_iff.1 h
    obtain ⟨-, h₂, h₃⟩ := joinPoint_sides x
    refine occupied_iff.2 ⟨joinPoint x, ?_, h₂.trans hc, ?_⟩
    · rw [loopDart_joinPoint]; simp [hc, hd]
    · rw [h₃]; simp [hc, ht]
  refine Bool.eq_iff_iff.2 ⟨fun h => ?_, key top⟩
  have := key _ h
  rwa [Bool.not_not] at this

/-- The number of loops on the middle of an edge. -/
noncomputable def midCount (S : HalfSpaceLattice) (pl : Bool → Plaquette)
    (e : NodeGraph.Edge S (loopNodes S pl)) (top : Bool) : ℕ :=
  (occupied S pl false e.1 false top).toNat + (occupied S pl true e.1 false top).toNat

/-- The number of loops on a corner. -/
noncomputable def cornerCount (S : HalfSpaceLattice) (pl : Bool → Plaquette)
    (d : NodeGraph.Dart (loopNodes S pl)) : ℕ :=
  (occupied S pl false d true true).toNat + (occupied S pl true d true true).toNat

/-- The points on the sides of the graph. -/
abbrev Point (S : HalfSpaceLattice) (pl : Bool → Plaquette) : Type :=
  (NodeGraph.map S (loopNodes S pl)).SidePoint (midCount S pl) (cornerCount S pl)

/-- As many points are on a side as loops occupy it. -/
theorem sidePoints_eq (d : NodeGraph.Dart (loopNodes S pl)) (c top : Bool) :
    (NodeGraph.map S (loopNodes S pl)).sidePoints (midCount S pl) (cornerCount S pl) d c top =
      (occupied S pl false d c top).toNat + (occupied S pl true d c top).toNat := by
  cases c
  · change midCount S pl (NodeGraph.edgeOf d) top = _
    simp only [midCount, NodeGraph.edgeOf]
    split_ifs with h
    · rfl
    · simp only [occupied_flipFun]
  · change cornerCount S pl d = _
    cases top
    · simp only [cornerCount, ← occupied_corner _ d false, Bool.not_false]
    · rfl

/-- The vector into a plaquette at a node of its loop. -/
noncomputable def inwardAt (S : HalfSpaceLattice) (P : Plaquette) (x : Node) : Fin 3 → ℝ :=
  haveI := Classical.propDecidable (∃ i, (visit S P i).node = x)
  if h : ∃ i, (visit S P i).node = x then (visit S P h.choose).inward else 0

/-- At the node of a visit it is the vector of that visit. -/
theorem inwardAt_node (P : Plaquette) (i : Fin (loopLength S P)) :
    inwardAt S P (visit S P i).node = (visit S P i).inward := by
  have h : ∃ j, (visit S P j).node = (visit S P i).node := ⟨i, rfl⟩
  rw [inwardAt, dif_pos h, visit_node_injective (S := S) P h.choose_spec]

/-- Whether the first loop comes first on a side. -/
noncomputable def isFirst (S : HalfSpaceLattice) (pl : Bool → Plaquette)
    (corner : loopNodes S pl → Fin 3 → Bool) (d : NodeGraph.Dart (loopNodes S pl)) (c : Bool) :
    Bool :=
  nodeFirst S d.2.1 (inwardAt S (pl false) d.2.1) (inwardAt S (pl true) d.2.1) (corner d.2.1)
    (d.2.2, c)

/-- Orders on the corners with which the two loops do not cross: on the middle of an edge shared
by both the order is reversed at the other end, and at a shared node the passages are disjoint. -/
structure Compatible (S : HalfSpaceLattice) (pl : Bool → Plaquette)
    (corner : loopNodes S pl → Fin 3 → Bool) : Prop where
  isFirst_flipFun : ∀ d, (∀ ℓ, occupied S pl ℓ d false true = true) →
    isFirst S pl corner (NodeGraph.flipFun S d) false = !isFirst S pl corner d false
  disjoint : ∀ (i : Fin (loopLength S (pl false))) (j : Fin (loopLength S (pl true))),
    (visit S (pl false) i).node = (visit S (pl true) j).node →
    NodeLoop.Disjoint
      (nodeFirst S (visit S (pl false) i).node (visit S (pl false) i).inward
        (visit S (pl true) j).inward (corner (loopNode S pl false i)))
      (visitLoop S (pl false) i) (visitLoop S (pl true) j)

variable {corner : loopNodes S pl → Fin 3 → Bool}

/-- The index of a loop on a side. -/
noncomputable def sideIndex (S : HalfSpaceLattice) (pl : Bool → Plaquette)
    (corner : loopNodes S pl → Fin 3 → Bool) (ℓ : Bool) (d : NodeGraph.Dart (loopNodes S pl))
    (c top : Bool) : ℕ :=
  if occupied S pl (!ℓ) d c top then (if xor ℓ (isFirst S pl corner d c) then 0 else 1) else 0

/-- The index of a point is less than the number of points. -/
theorem sideIndex_lt {ℓ : Bool} (x : PatchPoint S pl ℓ) :
    sideIndex S pl corner ℓ (loopDart S pl ℓ x.1) x.2.1 x.2.2.1 <
      (NodeGraph.map S (loopNodes S pl)).sidePoints (midCount S pl) (cornerCount S pl)
        (loopDart S pl ℓ x.1) x.2.1 x.2.2.1 := by
  rw [sidePoints_eq, sideIndex]
  have h := occupied_of_point x
  revert h
  generalize loopDart S pl ℓ x.1 = d
  cases ℓ <;> intro h <;> simp only [h, Bool.not_false, Bool.not_true] <;> split_ifs <;>
    simp [*]

/-- A point of a patch as a point of the graph. -/
noncomputable def place (S : HalfSpaceLattice) (pl : Bool → Plaquette)
    (corner : loopNodes S pl → Fin 3 → Bool) (p : Σ ℓ, PatchPoint S pl ℓ) : Point S pl :=
  ⟨loopDart S pl p.1 p.2.1, p.2.2.1, p.2.2.2.1,
    ⟨sideIndex S pl corner p.1 (loopDart S pl p.1 p.2.1) p.2.2.1 p.2.2.2.1, sideIndex_lt p.2⟩⟩

/-- The dart of a placed point. -/
theorem place_fst (p : Σ ℓ, PatchPoint S pl ℓ) :
    (place S pl corner p).1 = loopDart S pl p.1 p.2.1 := rfl

/-- A placed point is on a corner when the point is. -/
theorem place_side (p : Σ ℓ, PatchPoint S pl ℓ) : (place S pl corner p).2.1 = p.2.2.1 := rfl

/-- The sheet of a placed point. -/
theorem place_sheet (p : Σ ℓ, PatchPoint S pl ℓ) :
    (place S pl corner p).2.2.1 = p.2.2.2.1 := rfl

/-- The index of a placed point. -/
theorem place_index (p : Σ ℓ, PatchPoint S pl ℓ) :
    ((place S pl corner p).2.2.2 : ℕ) =
      sideIndex S pl corner p.1 (loopDart S pl p.1 p.2.1) p.2.2.1 p.2.2.2.1 := rfl

/-- A point is determined by its side and its index. -/
theorem point_ext {D V E F : Type*} [Finite D] {Γ : CombinatorialMapB D V E F}
    {mid : E → Bool → ℕ} {corner : D → ℕ} {x y : Γ.SidePoint mid corner} (h₁ : x.1 = y.1)
    (h₂ : x.2.1 = y.2.1) (h₃ : x.2.2.1 = y.2.2.1) (h₄ : (x.2.2.2 : ℕ) = y.2.2.2) : x = y := by
  obtain ⟨d, c, t, i⟩ := x
  obtain ⟨d', c', t', i'⟩ := y
  subst h₁ h₂ h₃
  obtain rfl : i = i' := Fin.ext h₄
  rfl

/-- Different points of the patches are different points. -/
theorem place_injective : Function.Injective (place S pl corner) := by
  rintro ⟨ℓ, x⟩ ⟨ℓ', y⟩ h
  have h₁ : loopDart S pl ℓ x.1 = loopDart S pl ℓ' y.1 := congrArg (fun z => z.1) h
  have h₂ : x.2.1 = y.2.1 := congrArg (fun z : Point S pl => z.2.1) h
  have h₃ : x.2.2.1 = y.2.2.1 := congrArg (fun z : Point S pl => z.2.2.1) h
  obtain rfl : ℓ = ℓ' := by
    by_contra hne
    obtain rfl : ℓ' = !ℓ := by cases ℓ <;> cases ℓ' <;> simp_all
    have hx := occupied_of_point x
    have hy := occupied_of_point y
    have h₄ := congrArg (fun z : Point S pl => (z.2.2.2 : ℕ)) h
    simp only [place, sideIndex, ← h₁, ← h₂, ← h₃] at h₄ hy
    rw [Bool.not_not, hx, hy, if_pos rfl, if_pos rfl] at h₄
    revert h₄
    generalize isFirst S pl corner (loopDart S pl ℓ x.1) x.2.1 = b
    cases ℓ <;> cases b <;> simp
  exact congrArg (Sigma.mk ℓ) (Patch.sidePoint_ext _ _ (loopDart_injective ℓ h₁) h₂ h₃)

/-- Every point on the graph is a point of one of the patches. -/
theorem place_surjective : Function.Surjective (place S pl corner) := by
  rintro ⟨d, c, t, n, hn⟩
  have hn' := hn.trans_eq (sidePoints_eq d c t)
  obtain ⟨ℓ, hℓ, hidx⟩ : ∃ ℓ, occupied S pl ℓ d c t = true ∧
      sideIndex S pl corner ℓ d c t = n := by
    simp only [sideIndex]
    cases h₀ : occupied S pl false d c t <;> cases h₁ : occupied S pl true d c t <;>
      simp only [h₀, h₁, Bool.toNat_false, Bool.toNat_true] at hn'
    · omega
    · exact ⟨true, h₁, by simp [h₀]; omega⟩
    · exact ⟨false, h₀, by simp [h₁]; omega⟩
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;>
        cases hf : isFirst S pl corner d c
      · exact ⟨true, h₁, by simp [h₀]⟩
      · exact ⟨false, h₀, by simp [h₁]⟩
      · exact ⟨false, h₀, by simp [h₁]⟩
      · exact ⟨true, h₁, by simp [h₀]⟩
  obtain ⟨x, rfl, rfl, rfl⟩ := occupied_iff.1 hℓ
  exact ⟨⟨ℓ, x⟩, point_ext rfl rfl rfl hidx⟩

/-- The points on the graph are the points of the two patches. -/
theorem place_bijective : Function.Bijective (place S pl corner) :=
  ⟨place_injective, place_surjective⟩

/-- The number of the point across a side: reversed across the middle of an edge. -/
theorem joinPoint_index {D V E F : Type*} [Finite D] {Γ : CombinatorialMapB D V E F}
    {mid : E → Bool → ℕ} {corner : D → ℕ} : ∀ x : Γ.SidePoint mid corner,
    ((joinPoint x).2.2.2 : ℕ) = if x.2.1 then (x.2.2.2 : ℕ)
      else Γ.sidePoints mid corner x.1 x.2.1 x.2.2.1 - ((x.2.2.2 : ℕ) + 1)
  | ⟨_, true, _, _⟩ => rfl
  | ⟨_, false, _, i⟩ => Fin.val_rev i

/-- **Across a side the points stay those of the patches.** -/
theorem joinPoint_place (h : Compatible S pl corner) {ℓ : Bool} (x : PatchPoint S pl ℓ) :
    joinPoint (place S pl corner ⟨ℓ, x⟩) = place S pl corner ⟨ℓ, joinPoint x⟩ := by
  obtain ⟨h₁, h₂, h₃⟩ := joinPoint_sides (Γ := NodeGraph.map S (loopNodes S pl))
    (mid := midCount S pl) (corner := cornerCount S pl) (place S pl corner ⟨ℓ, x⟩)
  obtain ⟨-, h₂', h₃'⟩ := joinPoint_sides x
  have hflip := NodeGraph.map_flip_apply (S := S) (N := loopNodes S pl)
  have hd : (place S pl corner ⟨ℓ, x⟩).1 = loopDart S pl ℓ x.1 := rfl
  have hc' : (place S pl corner ⟨ℓ, x⟩).2.1 = x.2.1 := rfl
  have ht' : (place S pl corner ⟨ℓ, x⟩).2.2.1 = x.2.2.1 := rfl
  simp only [hc', ht', hflip] at h₁ h₂ h₃
  simp only [hd] at h₁
  refine point_ext ?_ ?_ ?_ ?_
  · rw [h₁]; exact (loopDart_joinPoint x).symm
  · rw [h₂]; exact h₂'.symm
  · rw [h₃]; exact h₃'.symm
  rw [joinPoint_index]
  simp only [place, sideIndex, loopDart_joinPoint, h₂', h₃', sidePoints_eq]
  have hocc := occupied_of_point x
  rcases Bool.eq_false_or_eq_true x.2.1 with hc | hc
  · simp only [hc, if_true, occupied_corner]
  · obtain ⟨ht, -⟩ := (patchPoint_spec x).2 hc
    simp only [hc, ht] at hocc
    simp only [hc, ht, Bool.false_eq_true, if_false, occupied_flipFun]
    revert hocc
    generalize loopDart S pl ℓ x.1 = d
    intro hocc
    cases ho : occupied S pl (!ℓ) d false true
    · cases ℓ <;> simp_all
    · have hrev := h.isFirst_flipFun d fun ℓ' => by cases ℓ <;> cases ℓ' <;> simp_all
      cases ℓ <;> simp only [Bool.not_false, Bool.not_true] at ho <;>
        cases hf : isFirst S pl corner d false <;> simp [hocc, ho, hrev, hf]

end FurtherTheory.WalkerWang.TwoLoops
