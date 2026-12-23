/-
A diagram code with its crossings listed in another order.
-/
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.Raw.Relabel
import Canon.Lemmas.Diagram.ResolveCommute
import Canon.Diagram.Reidemeister

/-!
# Renumbering the crossings of a code

Lee's formulas for the Reidemeister moves are stated for moves at the first two, at the last or
at the last three crossings of a code.  This file moves crossings there: it lists the crossings of
a code in another order, and shows that erasing crossings is carried along.

## Main definitions and results

* `Diagram.PD.renumber D σ`: the code in which the crossing `c` of `D` has the number `σ c`.
* `Diagram.PD.renumberOrientation`, `Diagram.PD.sign_renumber`: the directions and signs.
* `Diagram.PD.straightened_renumber`, `Diagram.PD.ErasesVia.renumber`: erased crossings.
-/

namespace Diagram

/-- Cutting a pair out of a pairing commutes with an injective map of the points. -/
theorem detach_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {e : α → α} {e' : β → β} (h : ∀ x, e' (f x) = f (e x))
    (a b x : α) : detach e' (f a) (f b) (f x) = f (detach e a b x) := by
  simp only [detach, h, hf.swap_apply]

namespace PD

variable (D : PD) (σ : Equiv.Perm D.Crossing)

/-- The code `D` with its crossings listed in another order: the crossing `c` gets the number
`σ c`, and keeps the names of its darts. -/
def renumber : PD where
  numCrossings := D.numCrossings
  edge d := (σ (D.edge (σ.symm d.1, d.2)).1, (D.edge (σ.symm d.1, d.2)).2)
  edge_edge d := by simp [D.edge_edge]
  edge_ne d h := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact D.edge_ne (σ.symm d.1, d.2) (Prod.ext (σ.eq_symm_apply.2 h1) h2)
  isOver d := D.isOver (σ.symm d.1, d.2)
  isOver_rot c i := D.isOver_rot (σ.symm c) i
  loops := D.loops
  planar := ⟨⟨fun d => by simp [D.edge_edge],
    planar_of_relabel D.edge_edge _ σ (fun _ => 0) (fun c i => by simp)
      ((isPlanarPairing_iff D.edge_edge).1 D.planar.out)⟩⟩

/-- The code with its crossings renumbered is a relabelling of the code. -/
theorem isIsoVia_renumber : D.IsIsoVia (D.renumber σ) σ fun _ => 0 := by
  refine ⟨rfl, fun c i => ?_, fun c i => ?_⟩
  · show (σ (D.edge (σ.symm (σ c), i + 0)).1, (D.edge (σ.symm (σ c), i + 0)).2) =
      (σ (D.edge (c, i)).1, (D.edge (c, i)).2 + 0)
    rw [Equiv.symm_apply_apply, add_zero, add_zero]
  · show D.isOver (σ.symm (σ c), i + 0) = D.isOver (c, i)
    rw [Equiv.symm_apply_apply, add_zero]

/-- The arcs of the renumbered code. -/
theorem edge_renumber (c : D.Crossing) (i : ZMod 4) :
    (D.renumber σ).edge (σ c, i) = (σ (D.edge (c, i)).1, (D.edge (c, i)).2) := by
  show (σ (D.edge (σ.symm (σ c), i)).1, (D.edge (σ.symm (σ c), i)).2) = _
  rw [Equiv.symm_apply_apply]

/-- The over strands of the renumbered code. -/
theorem isOver_renumber (c : D.Crossing) (i : ZMod 4) :
    (D.renumber σ).isOver (σ c, i) = D.isOver (c, i) := by
  show D.isOver (σ.symm (σ c), i) = _
  rw [Equiv.symm_apply_apply]

/-- The renumbered code with the same directions. -/
def renumberOrientation (o : D.Orientation) : (D.renumber σ).Orientation where
  out d := o.out (σ.symm d.1, d.2)
  out_edge d := by
    show o.out (σ.symm (σ (D.edge (σ.symm d.1, d.2)).1), (D.edge (σ.symm d.1, d.2)).2) = _
    rw [Equiv.symm_apply_apply]
    exact o.out_edge _
  out_opp d := o.out_opp (σ.symm d.1, d.2)
  loopDir l := o.loopDir l

/-- The renumbered directions at a renumbered crossing. -/
theorem out_renumberOrientation (o : D.Orientation) (c : D.Crossing) (i : ZMod 4) :
    (D.renumberOrientation σ o).out (σ c, i) = o.out (c, i) := by
  show o.out (σ.symm (σ c), i) = _
  rw [Equiv.symm_apply_apply]

/-- A renumbered crossing keeps its sign. -/
theorem sign_renumber (o : D.Orientation) (c : D.Crossing) :
    (D.renumber σ).sign (D.renumberOrientation σ o) (σ c) = D.sign o c := by
  unfold sign oddOver
  rw [out_renumberOrientation, out_renumberOrientation, isOver_renumber]

/-- Renumbered darts are different. -/
theorem renumber_dart_injective :
    Function.Injective (fun d : D.Dart => ((σ d.1, d.2) : (D.renumber σ).Dart)) := by
  intro d d' h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (σ.injective h1) h2

/-- The renumbered code with strands pulled straight. -/
theorem straightened_renumber : ∀ (cs : List D.Crossing) (c : D.Crossing) (i : ZMod 4),
    (D.renumber σ).straightened (cs.map σ) (σ c, i) =
      (σ (D.straightened cs (c, i)).1, (D.straightened cs (c, i)).2)
  | [], c, i => D.edge_renumber σ c i
  | a :: cs, c, i => by
    have hinj := D.renumber_dart_injective σ
    exact detach_map_injective hinj
      (fun d => detach_map_injective hinj (fun d => straightened_renumber cs d.1 d.2)
        (a, 0) (a, 2) d) (a, 1) (a, 3) (c, i)

/-- The strands that close up in the renumbered code. -/
theorem closedStrands_renumber : ∀ cs : List D.Crossing,
    (D.renumber σ).closedStrands (cs.map σ) = D.closedStrands cs
  | [] => rfl
  | a :: cs => by
    have hinj := D.renumber_dart_injective σ
    have hd := fun d : D.Dart => D.straightened_renumber σ cs d.1 d.2
    have key : ∀ (g : D.Dart → D.Dart) (g' : (D.renumber σ).Dart → (D.renumber σ).Dart),
        (∀ d : D.Dart, g' (σ d.1, d.2) = (σ (g d).1, (g d).2)) → ∀ x y : D.Dart,
        (g' (σ x.1, x.2) = ((σ y.1, y.2) : (D.renumber σ).Dart)) ↔ g x = y := fun g g' hg x y =>
      ⟨fun h => hinj ((hg x).symm.trans h), fun h => (hg x).trans (h ▸ rfl)⟩
    simp only [closedStrands]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (closedStrands_renumber cs) ?_) ?_
    · exact if_congr (key _ _ hd (a, 0) (a, 2)) rfl rfl
    · exact if_congr
        (key _ _ (fun d => detach_map_injective hinj hd (a, 0) (a, 2) d) (a, 1) (a, 3)) rfl rfl

variable {D} in
/-- Erasing crossings is carried along by a renumbering. -/
theorem ErasesVia.renumber {E : PD} {cs : List D.Crossing} {f : E.Crossing → D.Crossing}
    {r : E.Crossing → ZMod 4} (h : D.ErasesVia cs E f r) :
    (D.renumber σ).ErasesVia (cs.map σ) E (fun x => σ (f x)) r := by
  obtain ⟨hl, hf, hcs, hedge, hover⟩ := h
  refine ⟨hl.trans (congrArg (D.loops + ·) (D.closedStrands_renumber σ cs).symm),
    σ.injective.comp hf, fun b => ?_, fun x i => ?_, fun x i => ?_⟩
  · obtain ⟨b', rfl⟩ := σ.surjective b
    exact ((List.mem_map_of_injective σ.injective).trans (hcs b')).trans
      (forall_congr' fun x => not_congr σ.injective.eq_iff.symm)
  · exact (D.straightened_renumber σ cs (f x) (i + r x)).trans (congrArg
      (fun d : D.Dart => ((σ d.1, d.2) : (D.renumber σ).Dart)) (hedge x i))
  · exact (D.isOver_renumber σ (f x) (i + r x)).trans (hover x i)

end PD

end Diagram
