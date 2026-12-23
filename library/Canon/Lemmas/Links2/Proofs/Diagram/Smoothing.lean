import Canon.Bridge.Proofs.Diagram.Code
import Canon.Lemmas.Diagram.ResolveOriented
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.LoopsAtCrossing

/-!
# Smoothing and switching one crossing of a code

The codes `Canon.UnorientedDiagram` keep the over strand of every crossing on the odd slots, and the
official codes `Diagram.PD` carry labels. Reading an official code with the over strands on the odd
slots commutes with the two smoothings of a crossing and with its switch, up to a renumbering.

## Main results

* `Published2.Links.Smoothing.isIso_smooth`: the smoothings agree.
* `Published2.Links.Smoothing.isIso_switchCrossing`: the switched crossings agree.
-/

namespace Published2.Links.Smoothing

open Diagram Canon.UnorientedDiagram

variable (P : PD) (c : P.Crossing) (b : Bool)

/-- The edges of a code read with the over strands on the odd slots. -/
def slotEdge (x : P.Dart) : P.Dart := P.toUnoriented.edge x

/-- The arcs of a smoothing of a code read with the over strands on the odd slots. -/
def slotArc (x : P.Dart) : P.Dart := P.toUnoriented.arcPartner b x

/-- The slot names carry edges to edges. -/
theorem slotMap_slotEdge (x : P.Dart) : P.slotMap (slotEdge P x) = P.edge (P.slotMap x) :=
  P.slotMap_edge_toUnoriented x

/-- The slot names carry the arcs of a smoothing to the arcs of the same smoothing. -/
theorem slotMap_slotArc (x : P.Dart) :
    P.slotMap (slotArc P b x) = P.smooth (fun _ => b) (P.slotMap x) := by
  have ha : (slotArc P b x).2 =
      if b then (![3, 2, 1, 0] : Fin 4 → Fin 4) x.2 else ![1, 0, 3, 2] x.2 := by
    cases b
    · rfl
    · exact if_pos (Finset.mem_univ _)
  have key : ∀ (b : Bool) (s k : Fin 4),
      (if b then (![3, 2, 1, 0] : Fin 4 → Fin 4) s else ![1, 0, 3, 2] s) + k =
        s + k + if decide (s = 1 ∨ s = 3) = b then 1 else 3 := by decide
  have hs := key b x.2 (P.slotShift x.1)
  rw [← ha] at hs
  unfold PD.smooth
  rw [P.isOver_slotMap x]
  split_ifs with h
  · exact Prod.ext rfl (hs.trans (congrArg _ (if_pos h)))
  · exact Prod.ext rfl ((hs.trans (congrArg _ (if_neg h))).trans
      ((by decide : ∀ a : ZMod 4, a + 3 = a - 1) _))

/-- The slot names carry the runs through a smoothed crossing to the arcs of the smoothed code. -/
theorem slotMap_bypass {x : P.Dart} (hx : x.1 ≠ c) :
    P.slotMap (P.toUnoriented.bypass c b x) = P.resolveEdge c b (P.slotMap x) := by
  have hB : P.toUnoriented.bypass c b x = if (slotEdge P x).1 ≠ c then slotEdge P x else
      if (slotEdge P (slotArc P b (slotEdge P x))).1 ≠ c then
        slotEdge P (slotArc P b (slotEdge P x))
      else slotEdge P (slotArc P b (slotEdge P (slotArc P b (slotEdge P x)))) := rfl
  have h1 : ∀ y : P.Dart, (P.slotMap y).1 = y.1 := fun _ => rfl
  have hR : P.resolveEdge c b (P.slotMap x) = _ := if_neg hx
  simp only [← slotMap_slotEdge, ← slotMap_slotArc, h1] at hR
  refine (congrArg P.slotMap hB).trans (Eq.trans ?_ hR.symm)
  split_ifs <;> rfl

/-- Smoothing a crossing closes up as many circles in the two codes. -/
theorem loopsAt_toUnoriented : P.toUnoriented.loopsAt c b = P.resolveLoops c b := by
  have hE : ∀ x, slotEdge P (slotEdge P x) = x := P.toUnoriented.edge_edge
  have hne : ∀ x, slotEdge P x ≠ x := P.toUnoriented.edge_ne
  have hA : ∀ x, slotArc P b (slotArc P b x) = x := P.toUnoriented.arcPartner_arcPartner b
  obtain ⟨-, h02, -, h20, -⟩ := P.smooth_zero_two_ne (fun _ => b) c
  obtain ⟨u, hu0⟩ := P.slotMap.surjective (c, 0)
  obtain ⟨v, hv0⟩ := P.slotMap.surjective (c, 2)
  have hu : u.1 = c := congrArg Prod.fst hu0
  have hv : v.1 = c := congrArg Prod.fst hv0
  have huv : v ≠ u := fun h => h02 (by rw [← hu0, ← hv0, h])
  have huv' : v ≠ slotArc P b u := fun h => h20 (by rw [← hu0, ← hv0, h, slotMap_slotArc])
  have hfst : ∀ w : P.Dart, w.1 = c → w = u ∨ w = slotArc P b u ∨ w = v ∨ w = slotArc P b v :=
    fun w hw => P.toUnoriented.eq_of_fst_eq b (hv.trans hu.symm) (hw.trans hu.symm) huv huv'
  have h1 : P.toUnoriented.loopsAt c b =
      if (if slotEdge P u = slotArc P b u then 1 else 0) +
          (if slotEdge P v = slotArc P b v then 1 else 0) = 0 ∧
        ∀ x : P.Dart, x.1 = c → (slotEdge P x).1 = c then 1
      else (if slotEdge P u = slotArc P b u then 1 else 0) +
        (if slotEdge P v = slotArc P b v then 1 else 0) := by
    refine (loopsAt_eq (D := P.toUnoriented) hu hv huv huv').trans ?_
    congr
  rw [h1, P.resolveLoops_eq c b (P.slotMap u) (P.slotMap v) hu hv (P.slotMap.injective.ne huv)
    (by rw [← slotMap_slotArc]; exact P.slotMap.injective.ne huv')]
  simp only [← slotMap_slotEdge, ← slotMap_slotArc, P.slotMap.apply_eq_iff_eq]
  have hAu : slotArc P b u ≠ u := P.toUnoriented.arcPartner_ne b u
  have hE' : ∀ {x y}, slotEdge P x = y → slotEdge P y = x := fun {x y} h => h ▸ hE x
  have hA' : ∀ {x y}, slotArc P b x = slotArc P b y → x = y := fun {x y} h => by
    rw [← hA x, h, hA]
  have hcross : slotEdge P u ≠ slotArc P b u → slotEdge P v ≠ slotArc P b v →
      ((∀ x : P.Dart, x.1 = c → (slotEdge P x).1 = c) ↔
        slotEdge P u = v ∧ slotEdge P (slotArc P b u) = slotArc P b v ∨
          slotEdge P u = slotArc P b v ∧ slotEdge P (slotArc P b u) = v) := by
    intro h₁ h₂
    constructor
    · intro h
      rcases hfst _ (h u hu) with e | e | e | e
      · exact absurd e (hne u)
      · exact absurd e h₁
      · rcases hfst _ (h (slotArc P b u) hu) with e' | e' | e' | e'
        · exact absurd (hE' e') h₁
        · exact absurd e' (hne _)
        · exact absurd ((hE' e').symm.trans (hE' e)) hAu
        · exact Or.inl ⟨e, e'⟩
      · rcases hfst _ (h (slotArc P b u) hu) with e' | e' | e' | e'
        · exact absurd (hE' e') h₁
        · exact absurd e' (hne _)
        · exact Or.inr ⟨e, e'⟩
        · exact absurd ((hE' e').symm.trans (hE' e)) hAu
    · intro h x hx
      rcases h with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rcases hfst x hx with rfl | rfl | rfl | rfl <;>
        first
          | exact (congrArg Prod.fst e).trans hv
          | exact (congrArg Prod.fst e').trans hv
          | exact (congrArg Prod.fst (hE' e)).trans hu
          | exact (congrArg Prod.fst (hE' e')).trans hu
  by_cases h₁ : slotEdge P u = slotArc P b u
  · have hc : ¬ (slotEdge P u = v ∧ slotEdge P (slotArc P b u) = slotArc P b v ∨
        slotEdge P u = slotArc P b v ∧ slotEdge P (slotArc P b u) = v) := by
      rintro (⟨e, -⟩ | ⟨e, -⟩)
      · exact huv' (e.symm.trans h₁)
      · exact huv (hA' (h₁.symm.trans e)).symm
    rw [if_neg hc, if_neg (by simp [h₁]), add_zero]
  by_cases h₂ : slotEdge P v = slotArc P b v
  · have hc : ¬ (slotEdge P u = v ∧ slotEdge P (slotArc P b u) = slotArc P b v ∨
        slotEdge P u = slotArc P b v ∧ slotEdge P (slotArc P b u) = v) := by
      rintro (⟨e, -⟩ | ⟨-, e⟩)
      · exact huv' (by rw [← hE' e, h₂, hA])
      · exact huv (hA' ((hE' e).symm.trans h₂)).symm
    rw [if_neg hc, if_neg (by simp [h₂]), add_zero]
  simp only [if_neg h₁, if_neg h₂, hcross h₁ h₂, add_zero, zero_add, true_and]

/-- The slots away from a crossing, renumbered, come from the same slots in the two codes. -/
theorem resolveDart_slotsAway (x : {x : P.Dart // x.1 ≠ c}) :
    P.resolveDart c b (P.toUnoriented.slotsAway c x) = x.1 := by
  have h : ∀ i, PD.skip c i = ((Canon.skipEquiv c).symm i : Fin P.numCrossings) := fun i =>
    Fin.ext (PD.skip_val c i)
  refine Prod.ext ((h _).trans ?_) rfl
  exact congrArg Subtype.val ((Canon.skipEquiv c).symm_apply_apply ⟨x.1.1, x.2⟩)

/-- **Smoothings of a crossing agree.** The official code with the crossing `c` smoothed, read with
the over strands on the odd slots, is the code read in this way with the same crossing smoothed: by
`A` if `b` is false and by `B` if `b` is true. -/
theorem isIso_smooth : (P.toUnoriented.smooth c b).IsIso (P.resolve c b).toUnoriented := by
  set R := P.resolve c b
  have key : ∀ x : R.Dart, slotEdge R x = (P.toUnoriented.smooth c b).edge x := by
    intro x
    obtain ⟨y, rfl⟩ := (P.toUnoriented.slotsAway c).surjective x
    have hU : (P.toUnoriented.smooth c b).edge (P.toUnoriented.slotsAway c y) =
        P.toUnoriented.slotsAway c (P.toUnoriented.bypassPerm c b y) :=
      congrArg (fun z => P.toUnoriented.slotsAway c (P.toUnoriented.bypassPerm c b z))
        ((P.toUnoriented.slotsAway c).symm_apply_apply y)
    refine P.resolveDart_injective c b (P.slotMap.injective ?_)
    calc P.slotMap (P.resolveDart c b (slotEdge R (P.toUnoriented.slotsAway c y)))
        = P.resolveDart c b (R.edge (R.slotMap (P.toUnoriented.slotsAway c y))) :=
          congrArg (P.resolveDart c b) (slotMap_slotEdge R _)
      _ = P.resolveEdge c b (P.slotMap (P.resolveDart c b (P.toUnoriented.slotsAway c y))) :=
          P.resolveDart_edge c b _
      _ = P.resolveEdge c b (P.slotMap y.1) :=
          congrArg (fun z => P.resolveEdge c b (P.slotMap z)) (resolveDart_slotsAway P c b y)
      _ = P.slotMap (P.toUnoriented.bypass c b y.1) := (slotMap_bypass P c b y.2).symm
      _ = P.slotMap (P.resolveDart c b (P.toUnoriented.slotsAway c
            (P.toUnoriented.bypassPerm c b y))) :=
          congrArg P.slotMap (resolveDart_slotsAway P c b (P.toUnoriented.bypassPerm c b y)).symm
      _ = P.slotMap (P.resolveDart c b
            ((P.toUnoriented.smooth c b).edge (P.toUnoriented.slotsAway c y))) :=
          congrArg (fun z => P.slotMap (P.resolveDart c b z)) hU.symm
  refine ⟨congrArg (P.loops + ·) (loopsAt_toUnoriented P c b), Equiv.refl _, fun _ => false,
    fun x => ?_⟩
  have h0 : ∀ y : Fin R.numCrossings × Fin 4, (y.1, y.2 + if false then 2 else 0) = y := fun y =>
    Prod.ext rfl (add_zero y.2)
  exact (h0 _).trans ((key x).symm.trans (congrArg (slotEdge R) (h0 x).symm))

/-- **Switched crossings agree.** The official code with the crossing `c` changed, read with the
over strands on the odd slots, is the code read in this way with the same crossing switched. -/
theorem isIso_switchCrossing :
    (P.toUnoriented.switchCrossing c).IsIso (P.crossingChange c).toUnoriented := by
  set R := P.crossingChange c
  let k : P.Crossing → ZMod 4 := fun d => if d = c then 1 else 0
  let r : P.Crossing → Bool := fun d => decide (d = c) && !P.oddOver d
  let φ : P.Dart → R.Dart := fun x => (x.1, x.2 + if r x.1 then 2 else 0)
  have hφ : ∀ x, R.slotMap (φ x) = P.slotMap (x.1, x.2 + k x.1) := by
    rintro ⟨d, s⟩
    have hodd : R.oddOver d = if d = c then !P.oddOver d else P.oddOver d := rfl
    have key : ∀ (u v : Bool) (s : ZMod 4), s + (if (u && !v) then 2 else 0) +
        (if (if u then !v else v) then 0 else 1) = s + (if u then 1 else 0) +
          if v then 0 else 1 := by decide
    refine Prod.ext rfl ?_
    have h := key (decide (d = c)) (P.oddOver d) s
    simp only [decide_eq_true_eq] at h
    show s + (if r d then 2 else 0) + (if R.oddOver d then 0 else 1) =
      s + k d + if P.oddOver d then 0 else 1
    rw [hodd]
    exact h
  have key : ∀ x : P.Dart, φ ((P.toUnoriented.switchCrossing c).edge x) = slotEdge R (φ x) := by
    intro x
    have hE : P.toUnoriented.rotateSlots k ((P.toUnoriented.switchCrossing c).edge x) =
        slotEdge P (x.1, x.2 + k x.1) := (P.toUnoriented.rotateSlots k).apply_symm_apply _
    refine R.slotMap.injective ?_
    have h1 : R.slotMap (φ ((P.toUnoriented.switchCrossing c).edge x)) =
        P.slotMap (slotEdge P (x.1, x.2 + k x.1)) := (hφ _).trans (congrArg P.slotMap hE)
    have h2 : P.slotMap (slotEdge P (x.1, x.2 + k x.1)) = P.edge (R.slotMap (φ x)) :=
      (slotMap_slotEdge P _).trans (congrArg P.edge (hφ x).symm)
    exact (h1.trans h2).trans (slotMap_slotEdge R _).symm
  exact ⟨rfl, Equiv.refl _, r, key⟩

end Published2.Links.Smoothing
