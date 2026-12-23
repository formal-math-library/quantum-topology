/-
Each of two loops on the graph of their nodes has the neighbourhood of its patch.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.CurveLocality
import Canon.Lemmas.FurtherTheory.WalkerWang.TwoLoops.Curves
import Canon.Lemmas.HigherFusion.WalkerWang.Plaquette.PatchConfigurations
import Canon.Lemmas.HigherFusion.WalkerWang.Plaquette.VacuumLoop

/-!
# The neighbourhoods of two loops on the graph of their nodes

Each of the two loops passes the vertices of its own nodes, with the cyclic orders and directions
of its patch, and its moving end takes the steps that it takes on the patch.

## Main definitions

* `FurtherTheory.WalkerWang.TwoLoops.curveMap`: the map from a patch to the graph.

## Main results

* `FurtherTheory.WalkerWang.TwoLoops.loopSteps_curves`: the steps agree.
-/

open CombinatorialMapB LatticeConjectures Function

-- the darts of the graph are nested pairs over a finite set of nodes
set_option synthInstance.maxSize 2000

namespace FurtherTheory.WalkerWang.TwoLoops

open HigherFusion.WalkerWang LatticeConjectures.PlaquetteCurves

variable {S : HalfSpaceLattice} {pl : Bool → Plaquette}
  {corner : loopNodes S pl → Fin 3 → Bool}

/-- The tail of the edge of a dart at the cycle is the image of that on the patch. -/
theorem branching_loopDart {ℓ : Bool} {d : Patch.Dart (loopLength S (pl ℓ))} (hd : d.1 = false) :
    NodeGraph.branching.1 ((NodeGraph.map S (loopNodes S pl)).edge (loopDart S pl ℓ d)) =
        loopDart S pl ℓ d ↔
      (patchBranching S (pl ℓ)).1 ((Patch.prism (visitOri S (pl ℓ))).edge d) = d :=
  (NodeGraph.branch_edge_iff _).trans (isOut_loopDart hd)

/-- Turns on the graph are turns on the patch. -/
theorem rot_pow_loopDart {ℓ : Bool} {d : Patch.Dart (loopLength S (pl ℓ))} (hd : d.1 = false) :
    ∀ j : ℕ, ((NodeGraph.map S (loopNodes S pl)).rot ^ j) (loopDart S pl ℓ d) =
      loopDart S pl ℓ (((Patch.prism (visitOri S (pl ℓ))).rot ^ j) d) ∧
        (((Patch.prism (visitOri S (pl ℓ))).rot ^ j) d).1 = false := by
  intro j
  induction j with
  | zero => exact ⟨rfl, hd⟩
  | succ j ih =>
    simp only [pow_succ', Equiv.Perm.mul_apply, ih.1]
    exact ⟨rot_loopDart ih.2, ih.2⟩

/-- A chord passes as many legs on the graph as on the patch. -/
theorem legsPassed_chord (ℓ : Bool) (x : PatchPoint S pl ℓ) :
    legsPassed (place S pl corner ⟨ℓ, x⟩)
        (place S pl corner ⟨ℓ, (plaquetteLoop S (pl ℓ)).chord x⟩) =
      legsPassed x ((plaquetteLoop S (pl ℓ)).chord x) := by
  set y := (plaquetteLoop S (pl ℓ)).chord x
  have hv : x.1.2.1 = y.1.2.1 :=
    (congrArg Prod.snd ((plaquetteLoop S (pl ℓ)).chord_vert x)).symm
  have ht : x.2.2.1 = y.2.2.1 := ((plaquetteLoop S (pl ℓ)).chord_sheet x).symm
  rw [legsPassed_eq_spotLegs (by rw [place_dart]) (by rw [place_dart])
    (by simp only [place_dart, hv]),
    spotLegs_congr (sameOrder_patch hv ht), spotOf_place, spotOf_place]
  exact (legsPassed_patch (x := x) (y := y) hv).symm

set_option maxHeartbeats 400000 in
-- comparing the two lists of steps unfolds the points of two graphs
/-- The steps along a chord on the graph are those on the patch. -/
theorem chordSteps_place (h : Compatible S pl corner) (ℓ : Bool) (x : PatchPoint S pl ℓ) :
    (curves h).chordSteps NodeGraph.branching (place S pl corner ⟨ℓ, x⟩)
        (place S pl corner ⟨ℓ, (plaquetteLoop S (pl ℓ)).chord x⟩) =
      ((plaquetteLoop S (pl ℓ)).chordSteps (patchBranching S (pl ℓ)) x
        ((plaquetteLoop S (pl ℓ)).chord x)).map (mapStep (loopDart S pl ℓ)) := by
  set y := (plaquetteLoop S (pl ℓ)).chord x
  have hl : legsPassed (mid := (curves h).mid) (corner := (curves h).corner)
      (place S pl corner ⟨ℓ, x⟩) (place S pl corner ⟨ℓ, y⟩) = legsPassed x y :=
    legsPassed_chord ℓ x
  have hs : (place S pl corner ⟨ℓ, x⟩).2.2.1 = x.2.2.1 := place_sheet _
  have hx := (patchPoint_spec x).1
  have hy := (patchPoint_spec (y : PatchPoint S pl ℓ)).1
  have hxd : (place S pl corner ⟨ℓ, x⟩).1 = loopDart S pl ℓ x.1 := place_fst _
  have hyd : (place S pl corner ⟨ℓ, y⟩).1 = loopDart S pl ℓ y.1 := place_fst _
  have hxc : (place S pl corner ⟨ℓ, x⟩).2.1 = x.2.1 := place_side _
  have hyc : (place S pl corner ⟨ℓ, y⟩).2.1 = y.2.1 := place_side _
  have hrot := fun j => ((rot_pow_loopDart (S := S) (pl := pl) hx) j).1
  unfold PlaquetteCurves.chordSteps
  simp only [hl, hs, hxd, hyd, hxc, hyc, hrot, ne_eq, branching_loopDart hx,
    branching_loopDart hy, List.map_append, List.map_flatMap, apply_ite (List.map (mapStep _)),
    List.map_cons, List.map_nil, mapStep]
  congr

/-- A loop of a patch passes the middle of each edge once. -/
theorem eq_start_of_edge_eq (ℓ : Bool) {x : PatchPoint S pl ℓ}
    (hx : x ∈ (plaquetteLoop S (pl ℓ)).loop ()) (hc : x.2.1 = false)
    (he : (Patch.prism (visitOri S (pl ℓ))).edge x.1 =
      (Patch.prism (visitOri S (pl ℓ))).edge ((plaquetteLoop S (pl ℓ)).start ()).1) :
    x = (plaquetteLoop S (pl ℓ)).start () := by
  obtain ⟨n, rfl⟩ := (plaquetteLoop S (pl ℓ)).mem_loop_iff_iterate.1 hx
  exact (Patch.loopSystem (visitOri S (pl ℓ)) fun i => S.route (visit S (pl ℓ) i)).once () n 0 hc
    ((plaquetteLoop S (pl ℓ)).start_mid ()) he

/-- **The moving end takes the steps that it takes on the patch.** -/
theorem loopSteps_curves (h : Compatible S pl corner) (ℓ : Bool) :
    (curves h).loopSteps NodeGraph.branching ℓ =
      ((plaquetteLoop S (pl ℓ)).loopSteps (patchBranching S (pl ℓ)) ()).map
        (mapStep (loopDart S pl ℓ)) := by
  rw [PlaquetteCurves.loopSteps, loop_curves h ℓ, PlaquetteCurves.loopSteps, List.map_flatMap]
  erw [List.flatMap_map]
  refine List.flatMap_congr fun x hx => ?_
  have hch : (curves h).chord (place S pl corner ⟨ℓ, x⟩) =
      place S pl corner ⟨ℓ, (plaquetteLoop S (pl ℓ)).chord x⟩ := chord_place _
  rw [hch, chordSteps_place, List.map_append]
  refine congrArg (· ++ _) ?_
  rw [if_neg, if_neg]
  · rfl
  · rintro ⟨hne, hc, he⟩
    exact hne (eq_start_of_edge_eq ℓ hx hc he)
  · rintro ⟨hne, hc, he⟩
    have hc' : x.2.1 = false := (place_side _).symm.trans hc
    refine hne (congrArg (fun z => place S pl corner ⟨ℓ, z⟩) (eq_start_of_edge_eq ℓ hx hc' ?_))
    set x₀ := (plaquetteLoop S (pl ℓ)).start ()
    have hd : (place S pl corner ⟨ℓ, x⟩).1 = loopDart S pl ℓ x.1 := place_fst _
    have hd₀ : ((curves h).start ℓ).1 = loopDart S pl ℓ x₀.1 := place_fst _
    rw [hd, hd₀] at he
    rcases ((NodeGraph.map S (loopNodes S pl)).edge_eq_iff _ _).1 he with e | e
    · rw [loopDart_injective ℓ e]
    · rw [NodeGraph.map_flip_apply,
        flipFun_loopDart (patchPoint_spec x).1 ((patchPoint_spec x).2 hc').2] at e
      rw [loopDart_injective ℓ e]
      exact ((Patch.prism (visitOri S (pl ℓ))).edge_eq_iff x.1 _).2 (Or.inr rfl)

/-- The vertices that a loop passes on the graph: the first copies of its nodes. -/
theorem mem_plaquetteVertices_curves (h : Compatible S pl corner) (ℓ : Bool)
    (v : Bool × loopNodes S pl) :
    v ∈ (curves h).plaquetteVertices ℓ ↔ v.1 = false ∧ ∃ i, loopNode S pl ℓ i = v.2 := by
  simp only [PlaquetteCurves.plaquetteVertices, List.mem_toFinset, loop_curves h]
  constructor
  · intro hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    exact ⟨congrArg Prod.fst (place_dart (corner := corner) ⟨ℓ, x⟩), x.1.2.1,
      (congrArg (fun d => d.2.1) (place_dart (corner := corner) ⟨ℓ, x⟩)).symm⟩
  · obtain ⟨s, n⟩ := v
    rintro ⟨hs, i, hi⟩
    simp only at hs hi
    subst hs hi
    have hm := (plaquetteVertices_plaquetteLoop (S := S) (pl ℓ) (false, i)).2 rfl
    simp only [PlaquetteCurves.plaquetteVertices, List.mem_toFinset, List.mem_map] at hm
    obtain ⟨x, hx, hxi⟩ := hm
    refine List.mem_map.2 ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, ?_⟩
    have hxi' : x.1.2.1 = i := congrArg Prod.snd hxi
    change ((place S pl corner ⟨ℓ, x⟩).1.1, (place S pl corner ⟨ℓ, x⟩).1.2.1) = _
    rw [place_dart, hxi']

/-- The vertices of the patch and of the graph that the loop passes. -/
noncomputable def vertexEquiv (h : Compatible S pl corner) (ℓ : Bool) :
    (plaquetteLoop S (pl ℓ)).plaquetteVertices () ≃ (curves h).plaquetteVertices ℓ :=
  Equiv.ofBijective
    (fun v => ⟨(false, loopNode S pl ℓ v.1.2),
      (mem_plaquetteVertices_curves h ℓ _).2 ⟨rfl, _, rfl⟩⟩)
    ⟨fun v w e => by
      have e' := congrArg (fun u : (curves h).plaquetteVertices ℓ => u.1.2) e
      exact Subtype.ext (Prod.ext
        (((plaquetteVertices_plaquetteLoop _ _).1 v.2).trans
          ((plaquetteVertices_plaquetteLoop _ _).1 w.2).symm) (loopNode_injective ℓ e')),
    fun w => by
      obtain ⟨hw, i, hi⟩ := (mem_plaquetteVertices_curves h ℓ _).1 w.2
      exact ⟨⟨(false, i), (plaquetteVertices_plaquetteLoop _ _).2 rfl⟩,
        Subtype.ext (Prod.ext hw.symm hi)⟩⟩

/-- A dart at a vertex of the loop on the patch is at the cycle. -/
theorem fst_eq_false_of_mem {ℓ : Bool} {d : Patch.Dart (loopLength S (pl ℓ))}
    (hd : (Patch.prism (visitOri S (pl ℓ))).vert d ∈
      (plaquetteLoop S (pl ℓ)).plaquetteVertices ()) : d.1 = false :=
  (plaquetteVertices_plaquetteLoop _ _).1 hd

/-- **Each loop on the graph has the neighbourhood of its patch.** -/
noncomputable def curveMap (h : Compatible S pl corner) (ℓ : Bool) :
    CurveMap (plaquetteLoop S (pl ℓ)) (patchBranching S (pl ℓ)) ()
      (curves h) NodeGraph.branching ℓ where
  dart := loopDart S pl ℓ
  vert := vertexEquiv h ℓ
  vert_dart d hd := by
    change ((loopDart S pl ℓ d).1, (loopDart S pl ℓ d).2.1) = (false, loopNode S pl ℓ d.2.1)
    rw [loopDart, fst_eq_false_of_mem hd]
  dart_surj d' hd' := by
    obtain ⟨hs, i, hi⟩ := (mem_plaquetteVertices_curves h ℓ _).1 hd'
    obtain ⟨j, hj⟩ := Finite.surjective_of_injective (visitSlot_injective S (pl ℓ) i) d'.2.2
    refine ⟨(false, i, j), (plaquetteVertices_plaquetteLoop _ _).2 rfl, ?_⟩
    rw [loopDart, hj]
    exact Prod.ext hs.symm (Prod.ext hi rfl)
  rot_dart d hd := rot_loopDart (fst_eq_false_of_mem hd)
  out_dart d hd := branching_loopDart (fst_eq_false_of_mem hd)
  loopSteps_eq := loopSteps_curves h ℓ
  start_dart := place_fst _

end FurtherTheory.WalkerWang.TwoLoops
