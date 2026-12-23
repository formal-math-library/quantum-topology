import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.InsertCrossing
import Canon.Lemmas.Diagram.OrientedMoves
import Canon.Lemmas.Diagram.ResolveCurl
import Canon.Lemmas.LinkPoly.KauffmanLevels
import Canon.Other.Proofs.Lemmas.Knot.Band.Face
import Canon.Other.Proofs.Lemmas.Knot.Band.Shading
import Canon.Published3.LinkDiagram.SaddleMove

/-!
# Saddles along bands and official saddle moves

A saddle along a band rejoins the edges of a code with slots; the official relation asks for a third
code with two smoothings of one crossing. For planar codes the two describe the same moves.
-/

open Diagram Diagram.PD Published3.LinkDiagram

namespace Published3.Links.SaddleMoves

/-- Relabellings with directions, for equal codes. -/
private theorem isoCarrying_congr {D D' E : PD} (h : D = D')
    {dir : Fin D.numCrossings × ZMod 4 → Bool} {dir' : Fin D'.numCrossings × ZMod 4 → Bool}
    {dirE : E.Dart → Bool} (hdir : HEq dir dir') (hE : IsoCarrying D E dir dirE) :
    IsoCarrying D' E dir' dirE := by
  subst h
  cases hdir
  exact hE

/-- A saddle move can be undone by a saddle move. -/
theorem isSaddleMove_symm {X Y : Σ D : PD, D.Orientation} (h : IsSaddleMove X Y) :
    IsSaddleMove Y X := by
  obtain ⟨Q, c, dir, hX, hY⟩ := h
  exact ⟨Q.crossingChange c, c, dir,
    isoCarrying_congr (Q.resolve_crossingChange c false).symm HEq.rfl hY,
    isoCarrying_congr (Q.resolve_crossingChange c true).symm HEq.rfl hX⟩

section Nondegenerate

variable {Q : PD} {c : Q.Crossing} (h : ∀ d : Q.Dart, d.1 = c → (Q.edge d).1 ≠ c)

include h

/-- If no arc returns to a crossing, an arc that ends there goes on along one arc of the smoothing
and one further arc. -/
theorem resolveEdge_of_forall_ne (b : Bool) {d : Q.Dart} (hd : d.1 ≠ c) :
    Q.resolveEdge c b d = if (Q.edge d).1 = c then Q.edge (Q.smooth (fun _ => b) (Q.edge d))
      else Q.edge d := by
  rw [resolveEdge, if_neg hd]
  by_cases hc : (Q.edge d).1 = c
  · rw [if_neg (not_not.2 hc), if_pos (h _ ((Q.smooth_fst _ _).trans hc)), if_pos hc]
  · rw [if_pos hc, if_neg hc]

/-- If no arc returns to a crossing, smoothing it closes up no circle. -/
theorem resolveLoops_of_forall_ne (b : Bool) : Q.resolveLoops c b = 0 := by
  have h' : ∀ i d, d.1 = c → Q.edge (c, i) ≠ d := fun i d hd e => h (c, i) rfl (e ▸ hd)
  rw [resolveLoops, if_neg (h' 0 _ (Q.smooth_fst _ _)), if_neg (h' 2 _ (Q.smooth_fst _ _)),
    if_neg fun e => h (c, 0) rfl e.1]

end Nondegenerate

/-! ### From official saddle moves to bands -/

/-- Renumbering a code carries bands along. -/
theorem exists_saddle_of_isIso {D E D' : Canon.LinkDiagram} (h : D.IsIso E) (b : E.SaddleBand)
    (hb : (E.saddle b).IsIso D') : ∃ b : D.SaddleBand, (D.saddle b).IsIso D' := by
  obtain ⟨hl, e, hp, he⟩ := h.symm
  suffices key : ∃ b' : D.SaddleBand, (E.saddle b).IsIso (D.saddle b') from
    key.imp fun b' h' => h'.symm.trans hb
  set φ : Fin E.numCrossings × Fin 4 ≃ Fin D.numCrossings × Fin 4 := e.prodCongr (Equiv.refl _)
  have hφe : ∀ x, φ (E.edge x) = D.edge (φ x) := he
  have hout : ∀ x, D.isOutgoing (φ x) = E.isOutgoing x := fun x => by
    show (![false, D.isPositive (e x.1), true, !D.isPositive (e x.1)] : Fin 4 → Bool) x.2 = _
    rw [hp]
    rfl
  cases b with
  | betweenEdges x u hx hu ne hf =>
    have hmem : ∀ {f g : Fin E.numCrossings × Fin 4 → _} {f' g' : Fin D.numCrossings × Fin 4 → _}
        (_ : ∀ x, φ (f x) = f' (φ x)) (_ : ∀ x, φ (g x) = g' (φ x)) (v w),
        φ v ∈ Canon.closureUnder f' g' (φ w) ↔ v ∈ Canon.closureUnder f g w := by
      intro f g f' g' h1 h2 v w
      rw [← Canon.closureUnder_map φ h1 h2, Finset.mem_image]
      exact ⟨fun ⟨v', hv, e'⟩ => φ.injective e' ▸ hv, fun hv => ⟨v, hv, rfl⟩⟩
    refine ⟨.betweenEdges (φ x) (φ u) ((hout x).trans hx) ((hout u).trans hu)
      (φ.injective.ne ne) fun hmem' => ?_, hl, e, hp,
        fun (y : Fin E.numCrossings × Fin 4) => ?_⟩
    · have h1 := hf ((hmem hφe (fun _ => rfl) u x).1 hmem')
      refine h1.imp (fun h2 => (hmem (fun y => ?_) (fun _ => rfl) u x).2 h2) fun h2 => ?_
      · rw [← hφe]; rfl
      · rw [← hφe, ← hφe]
        refine (hmem (fun y => ?_) (fun _ => rfl) _ _).2 h2
        rw [← hφe]; rfl
    · show φ (Equiv.swap x u (Equiv.swap (E.edge x) (E.edge u) (E.edge y))) =
        Equiv.swap (φ x) (φ u) (Equiv.swap (D.edge (φ x)) (D.edge (φ u)) (D.edge (φ y)))
      rw [← hφe, ← hφe, ← hφe, φ.injective.map_swap, φ.injective.map_swap]
  | edgeCircle x i => exact ⟨.edgeCircle (φ x) (Fin.cast hl i), congrArg (· - 1) hl, e, hp, he⟩
  | onEdge x => exact ⟨.onEdge (φ x), congrArg (· + 1) hl, e, hp, he⟩
  | betweenCircles i j ne =>
    exact ⟨.betweenCircles (Fin.cast hl i) (Fin.cast hl j) fun h => ne (Fin.cast_injective hl h),
      congrArg (· - 1) hl, e, hp, he⟩
  | onCircle i => exact ⟨.onCircle (Fin.cast hl i), congrArg (· + 1) hl, e, hp, he⟩

section Resolve

variable {Q : PD} {c : Q.Crossing} {o₀ : (Q.resolve c false).Orientation}
  {o₁ : (Q.resolve c true).Orientation}

/-- The two smoothings of a crossing, with the same directions away from it, have the same signs. -/
theorem isPositiveAt_resolve (ho : o₁.out = o₀.out) (x : Fin (Q.numCrossings - 1)) :
    (Q.resolve c true).isPositiveAt o₁ x = (Q.resolve c false).isPositiveAt o₀ x :=
  congrArg₂ (fun u v => (u == v) != Q.oddOver (skip c x)) (congrFun ho (x, 0)) (congrFun ho (x, 1))

/-- If no arc returns to a crossing of an official code, its two smoothings, with the same
directions away from it, differ by a saddle along a band between two edges, those that lead to the
crossing at opposite places. -/
theorem exists_betweenEdges (h : ∀ d : Q.Dart, d.1 = c → (Q.edge d).1 ≠ c) (ho : o₁.out = o₀.out) :
    ∃ (i : ZMod 4) (x u : Fin ((Q.resolve c false).toLinkDiagram o₀).numCrossings × Fin 4)
      (hx : ((Q.resolve c false).toLinkDiagram o₀).isOutgoing x = true)
      (hu : ((Q.resolve c false).toLinkDiagram o₀).isOutgoing u = true) (ne : x ≠ u)
      (hf : ((Q.resolve c false).toLinkDiagram o₀).CanBand x u),
      Q.resolveDart c false ((Q.resolve c false).slotDart o₀ x) = Q.edge (c, i) ∧
        Q.resolveDart c false ((Q.resolve c false).slotDart o₀ u) = Q.edge (c, i + 2) ∧
          ∀ z : Fin (Q.numCrossings - 1) × Fin 4,
            (((Q.resolve c false).toLinkDiagram o₀).saddle (.betweenEdges x u hx hu ne hf)).edge z =
              ((Q.resolve c true).toLinkDiagram o₁).edge z := by
  set D₀ := (Q.resolve c false).toLinkDiagram o₀ with hD₀
  set D₁ := (Q.resolve c true).toLinkDiagram o₁ with hD₁
  let ψ : Fin D₀.numCrossings × Fin 4 → Q.Dart := fun y =>
    Q.resolveDart c false ((Q.resolve c false).slotDart o₀ y)
  let e₁ : Fin D₀.numCrossings × Fin 4 → Fin D₀.numCrossings × Fin 4 := D₁.edge
  have hψ₁ : ∀ y : Fin D₀.numCrossings × Fin 4,
      Q.resolveDart c true ((Q.resolve c true).slotDart o₁ y) = ψ y := fun y => by
    have h1 : o₁ = ⟨o₀.out, ho ▸ o₁.out_edge, ho ▸ o₁.out_opp, o₁.loopDir⟩ := by
      cases o₁
      cases ho
      rfl
    rw [h1]
    rfl
  have hE₀ : ∀ y, ψ (D₀.edge y) = Q.resolveEdge c false (ψ y) := fun y =>
    (congrArg (Q.resolveDart c false)
      ((Q.resolve c false).slotDart_toLinkDiagram_edge o₀ y)).trans (Q.resolveDart_edge c false _)
  have hE₁ : ∀ y, ψ (e₁ y) = Q.resolveEdge c true (ψ y) := fun y =>
    (hψ₁ _).symm.trans ((congrArg (Q.resolveDart c true)
      ((Q.resolve c true).slotDart_toLinkDiagram_edge o₁ y)).trans
        ((Q.resolveDart_edge c true _).trans (congrArg _ (hψ₁ y))))
  have hψc : ∀ y, (ψ y).1 ≠ c := fun y => Q.resolveDart_fst_ne c false _
  have hψi : Function.Injective ψ :=
    (Q.resolveDart_injective c false).comp ((Q.resolve c false).slotDart o₀).injective
  have hψs : ∀ d : Q.Dart, d.1 ≠ c → ∃ y, ψ y = d := fun d hd => by
    obtain ⟨z, hz⟩ := Q.exists_resolveDart_eq c false hd
    exact ⟨((Q.resolve c false).slotDart o₀).symm z,
      (congrArg _ (((Q.resolve c false).slotDart o₀).apply_symm_apply z)).trans hz⟩
  -- the slots joined to the crossing
  choose y hy using fun i : ZMod 4 => hψs (Q.edge (c, i)) (h _ rfl)
  have hcross : ∀ b i, Q.resolveEdge c b (ψ (y i)) = ψ (y (Q.smooth (fun _ => b) (c, i)).2) := by
    intro b i
    rw [resolveEdge_of_forall_ne h b (hψc _), hy, hy, Q.edge_edge, if_pos rfl]
    exact congrArg Q.edge (Prod.ext (Q.smooth_fst _ _) rfl)
  have hother : ∀ z, (∀ i, z ≠ y i) → e₁ z = D₀.edge z := fun z hz => hψi <| by
    have hc : (Q.edge (ψ z)).1 ≠ c := fun hc => hz (Q.edge (ψ z)).2 <| hψi <| by
      have e : Q.edge (ψ z) = (c, (Q.edge (ψ z)).2) := Prod.ext hc rfl
      rw [hy, ← e, Q.edge_edge]
    rw [hE₁, hE₀, resolveEdge_of_forall_ne h _ (hψc _), resolveEdge_of_forall_ne h _ (hψc _),
      if_neg hc, if_neg hc]
  have h₀ : ∀ i, D₀.edge (y i) = y (Q.smooth (fun _ => false) (c, i)).2 := fun i =>
    hψi ((hE₀ _).trans (hcross _ _))
  have h₁ : ∀ i, e₁ (y i) = y (Q.smooth (fun _ => true) (c, i)).2 := fun i =>
    hψi ((hE₁ _).trans (hcross _ _))
  have hσ : ∀ b i, (Q.smooth (fun _ => b) (c, i)).2 =
      if (decide (i = 1 ∨ i = 3) == Q.oddOver c) = b then i + 1 else i - 1 := fun b i => by
    rw [← Q.isOver_eq c i, smooth]
    split_ifs <;> rfl
  simp only [hσ] at h₀ h₁
  have hout : ∀ z : Fin D₀.numCrossings × Fin 4, D₁.isOutgoing z = D₀.isOutgoing z := fun z =>
    congrArg (fun p : Bool => (![false, p, true, !p] : Fin 4 → Bool) z.2)
      (isPositiveAt_resolve ho z.1)
  have hout₁ : ∀ z, D₀.isOutgoing (e₁ z) = !D₀.isOutgoing z := fun z =>
    (hout _).symm.trans ((D₁.isOutgoing_edge z).trans (congrArg not (hout z)))
  have hout₀ : ∀ z, D₀.isOutgoing (D₀.edge z) = !D₀.isOutgoing z := D₀.isOutgoing_edge
  obtain ⟨i, hi⟩ : ∃ i, D₀.isOutgoing (y i) = true := by
    cases h0 : D₀.isOutgoing (y 0)
    · exact ⟨_, by rw [← h₀ 0, hout₀, h0]; rfl⟩
    · exact ⟨0, h0⟩
  have key : ∀ (w : Bool) (i : ZMod 4),
      (if (decide (i = 1 ∨ i = 3) == w) = true then i + 1 else i - 1) =
        (if (decide (i + 2 = 1 ∨ i + 2 = 3) == w) = false then i + 2 + 1 else i + 2 - 1) ∧
      (if (decide (i + 2 = 1 ∨ i + 2 = 3) == w) = true then i + 2 + 1 else i + 2 - 1) =
        (if (decide (i = 1 ∨ i = 3) == w) = false then i + 1 else i - 1) := by decide
  have hex : e₁ (y i) = D₀.edge (y (i + 2)) := by rw [h₁, h₀, (key _ i).1]
  have heu : e₁ (y (i + 2)) = D₀.edge (y i) := by rw [h₁, h₀, (key _ i).2]
  have hu : D₀.isOutgoing (y (i + 2)) = true := by
    have := hout₀ (y (i + 2))
    rwa [← hex, hout₁, hi, Bool.not_true, eq_comm, Bool.not_eq_false'] at this
  have hne : y i ≠ y (i + 2) := fun e => by
    have := congrArg ψ e
    rw [hy, hy] at this
    have h2 : i = i + 2 := congrArg Prod.snd ((Function.Involutive.injective Q.edge_edge) this)
    exact absurd h2 ((by decide : ∀ i : ZMod 4, i ≠ i + 2) i)
  have heq : ∀ z, z ≠ y i → z ≠ y (i + 2) → z ≠ D₀.edge (y i) → z ≠ D₀.edge (y (i + 2)) →
      e₁ z = D₀.edge z := fun z h1 h2 h3 h4 => hother z fun j => by
    rw [h₀] at h3 h4
    rintro rfl
    have hj : ∀ (w : Bool) (i j : ZMod 4), j = i ∨ j = i + 2 ∨
        j = (if (decide (i = 1 ∨ i = 3) == w) = false then i + 1 else i - 1) ∨
        j = (if (decide (i + 2 = 1 ∨ i + 2 = 3) == w) = false then i + 2 + 1 else i + 2 - 1) := by
      decide
    rcases hj (Q.oddOver c) i j with e | e | e | e
    exacts [h1 (congrArg y e), h2 (congrArg y e), h3 (congrArg y e), h4 (congrArg y e)]
  have he₁ : Function.Involutive e₁ := D₁.edge_edge
  have hband : D₀.CanBand (y i) (y (i + 2)) :=
    Canon.LinkDiagram.canBand_of_exists_potential ((Q.resolve c false).toLinkDiagram_isPlanar o₀) hi
      hu hex heu he₁ heq fun _ hz hz' =>
        ((Q.resolve c true).toLinkDiagram_isPlanar o₁).exists_potential hz hz'
  refine ⟨i, y i, y (i + 2), hi, hu, hne, hband, hy i, hy (i + 2), fun z => ?_⟩
  let E : Fin D₀.numCrossings × Fin 4 → Fin D₀.numCrossings × Fin 4 :=
    (D₀.saddle (.betweenEdges (y i) (y (i + 2)) hi hu hne hband)).edge
  obtain ⟨s₁, s₂, s₃⟩ : E (y i) = D₀.edge (y (i + 2)) ∧ E (y (i + 2)) = D₀.edge (y i) ∧
      ∀ z : Fin D₀.numCrossings × Fin 4, z ≠ y i → z ≠ y (i + 2) → z ≠ D₀.edge (y i) →
        z ≠ D₀.edge (y (i + 2)) → E z = D₀.edge z :=
    Canon.LinkDiagram.edge_saddle_betweenEdges hi hu hne hband
  have hE : ∀ z : Fin D₀.numCrossings × Fin 4, E (E z) = z :=
    (D₀.saddle (.betweenEdges (y i) (y (i + 2)) hi hu hne hband)).edge_edge
  change Fin D₀.numCrossings × Fin 4 at z
  show E z = e₁ z
  by_cases h1 : z = y i
  · rw [h1, s₁, hex]
  by_cases h2 : z = y (i + 2)
  · rw [h2, s₂, heu]
  by_cases h3 : z = D₀.edge (y i)
  · rw [h3, ← s₂, hE, s₂, ← heu, he₁]
  by_cases h4 : z = D₀.edge (y (i + 2))
  · rw [h4, ← s₁, hE, s₁, ← hex, he₁]
  rw [s₃ z h1 h2 h3 h4, heq z h1 h2 h3 h4]

/-- If no arc returns to a crossing of an official code, its two smoothings, with the same
directions away from it, differ by a saddle. -/
theorem exists_saddle_of_forall_ne (h : ∀ d : Q.Dart, d.1 = c → (Q.edge d).1 ≠ c)
    (ho : o₁.out = o₀.out) : ∃ b : ((Q.resolve c false).toLinkDiagram o₀).SaddleBand,
      (((Q.resolve c false).toLinkDiagram o₀).saddle b).IsIso
        ((Q.resolve c true).toLinkDiagram o₁) := by
  obtain ⟨i, x, u, hx, hu, ne, hf, -, -, he⟩ := exists_betweenEdges h ho
  exact ⟨.betweenEdges x u hx hu ne hf,
    congrArg (Q.loops + ·) ((resolveLoops_of_forall_ne h false).trans
      (resolveLoops_of_forall_ne h true).symm), Equiv.refl _, isPositiveAt_resolve ho, he⟩

end Resolve

/-- An arc that returns to its crossing joins neighbouring darts. -/
theorem edge_eq_of_fst_eq {Q : PD} {c : Q.Crossing} {i : ZMod 4} (h : (Q.edge (c, i)).1 = c) :
    Q.edge (c, i) = (c, i + 1) ∨ Q.edge (c, i) = (c, i - 1) := by
  have e : Q.edge (c, i) = (c, (Q.edge (c, i)).2) := Prod.ext h rfl
  have key : ∀ i j : ZMod 4, j ≠ i → j ≠ i + 2 → j = i + 1 ∨ j = i - 1 := by decide
  exact (key i _ (fun h' => Q.edge_ne (c, i) (e.trans (congrArg _ h')))
    fun h' => Q.isPlanar.edge_ne_opp (c, i) (e.trans (congrArg _ h'))).imp
      (fun h' => e.trans (congrArg _ h')) fun h' => e.trans (congrArg _ h')

/-- An arc that returns to its crossing forms a curl. -/
theorem exists_curl {Q : PD} {c : Q.Crossing} (h : ¬∀ d : Q.Dart, d.1 = c → (Q.edge d).1 ≠ c) :
    ∃ i : ZMod 4, Q.edge (c, i) = Q.rot (c, i) := by
  push Not at h
  obtain ⟨⟨c', i⟩, rfl, hd⟩ := h
  rcases edge_eq_of_fst_eq hd with e | e
  · exact ⟨i, e⟩
  · exact ⟨i - 1, ((congrArg Q.edge e.symm).trans (Q.edge_edge _)).trans
      (congrArg _ (sub_add_cancel i 1).symm)⟩

/-- Smoothing the only crossing of a code closes up a circle. -/
theorem resolveLoops_ne_zero {Q : PD} {c : Q.Crossing} (h : Q.numCrossings - 1 = 0) (b : Bool) :
    Q.resolveLoops c b ≠ 0 := by
  have hc : ∀ d : Q.Dart, d.1 = c := fun d => Fin.ext (by have := d.1.2; have := c.2; omega)
  rw [resolveLoops]
  by_cases h0 : Q.edge (c, 0) = Q.smooth (fun _ => b) (c, 0)
  · rw [if_pos h0]
    omega
  · rw [if_pos (c := _ ∧ _) ⟨hc _, hc _, h0⟩]
    omega

/-- Codes that agree but for one more free circle in the second differ by a saddle, in both
directions, unless the first is empty. -/
theorem exists_saddle_of_succ {D D' : Canon.LinkDiagram}
    (h : D.numCrossings ≠ 0 ∨ D.numFreeCircles ≠ 0)
    (hD' : D'.IsIso { D with numFreeCircles := D.numFreeCircles + 1 }) :
    (∃ b : D.SaddleBand, (D.saddle b).IsIso D') ∧ ∃ b : D'.SaddleBand, (D'.saddle b).IsIso D := by
  set E : Canon.LinkDiagram := { D with numFreeCircles := D.numFreeCircles + 1 }
  rcases h with h | h
  · have x : Fin D.numCrossings × Fin 4 := (⟨0, Nat.pos_of_ne_zero h⟩, 0)
    exact ⟨⟨.onEdge x, Canon.LinkDiagram.IsIso.trans
      ⟨rfl, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩ hD'.symm⟩,
      exists_saddle_of_isIso hD' (.edgeCircle x (Fin.last D.numFreeCircles))
        ⟨rfl, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩⟩
  · have i : Fin D.numFreeCircles := ⟨0, Nat.pos_of_ne_zero h⟩
    exact ⟨⟨.onCircle i, Canon.LinkDiagram.IsIso.trans
      ⟨rfl, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩ hD'.symm⟩,
      exists_saddle_of_isIso hD' (.betweenCircles i.castSucc (Fin.last D.numFreeCircles)
        (Fin.castSucc_ne_last i)) ⟨rfl, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩⟩

/-- A free circle added to an official code is added to the code with slots. -/
theorem isIso_toLinkDiagram_addLoop {P P' : PD} (h : P' = P.addLoop) {o : P.Orientation}
    {o' : P'.Orientation} (ho : HEq o'.out o.out) : (P'.toLinkDiagram o').IsIso
      { P.toLinkDiagram o with numFreeCircles := (P.toLinkDiagram o).numFreeCircles + 1 } := by
  subst h
  cases o
  cases o'
  cases ho
  exact ⟨rfl, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩

/-- The two smoothings of a crossing of an official code, with the same directions away from it,
differ by a saddle. -/
theorem exists_saddle_resolve {Q : PD} {c : Q.Crossing} {o₀ : (Q.resolve c false).Orientation}
    {o₁ : (Q.resolve c true).Orientation} (ho : o₁.out = o₀.out) :
    ∃ b : ((Q.resolve c false).toLinkDiagram o₀).SaddleBand,
      (((Q.resolve c false).toLinkDiagram o₀).saddle b).IsIso
        ((Q.resolve c true).toLinkDiagram o₁) := by
  by_cases h : ∀ d : Q.Dart, d.1 = c → (Q.edge d).1 ≠ c
  · exact exists_saddle_of_forall_ne h ho
  obtain ⟨i, hi⟩ := exists_curl h
  have hne : ∀ b, Q.numCrossings - 1 ≠ 0 ∨ Q.loops + Q.resolveLoops c b ≠ 0 := fun b => by
    by_cases h0 : Q.numCrossings - 1 = 0
    · exact Or.inr fun h1 => resolveLoops_ne_zero h0 b (Nat.eq_zero_of_add_eq_zero_left h1)
    · exact Or.inl h0
  have key := Q.resolve_curl_eq_addLoop hi
  cases hb : Q.isOver (c, i) <;> rw [hb] at key
  · exact (exists_saddle_of_succ (hne true)
      (isIso_toLinkDiagram_addLoop key (heq_of_eq ho.symm))).2
  · exact (exists_saddle_of_succ (hne false)
      (isIso_toLinkDiagram_addLoop key (heq_of_eq ho))).1

/-- Official saddle moves come from bands. -/
theorem exists_saddle_of_isSaddleMove {D D' : Canon.LinkDiagram} (hD : D.IsPlanar)
    (hD' : D'.IsPlanar)
    (h : IsSaddleMove ⟨ofUnoriented D.toUnorientedDiagram hD, ofLinkOrientation D hD⟩
      ⟨ofUnoriented D'.toUnorientedDiagram hD', ofLinkOrientation D' hD'⟩) :
    ∃ b : D.SaddleBand, (D.saddle b).IsIso D' := by
  have key : ∀ (P : PD) (dir : P.Dart → Bool) (Z : Σ D : PD, D.Orientation),
      P.IsoCarrying Z.1 dir Z.2.out → ∃ o : P.Orientation, o.out = dir ∧
        (P.toLinkDiagram o).IsIso (Z.1.toLinkDiagram Z.2) := by
    intro P dir Z hZ
    obtain ⟨hl, e, r, he, hov, hd⟩ := hZ
    refine ⟨⟨dir, fun d => ?_, fun d => ?_, fun _ => false⟩, rfl,
      IsIsoVia.isIso_toLinkDiagram ⟨hl, he, hov⟩ fun d => hd d.1 d.2⟩
    · rw [← hd, ← hd, ← he d.1 d.2, Z.2.out_edge]
    · rw [← hd, ← hd, ← Z.2.out_opp]
      exact congrArg _ (Prod.ext rfl (add_right_comm _ _ _))
  obtain ⟨Q, c, dir, h0, h1⟩ := h
  obtain ⟨o₀, ho₀, hi₀⟩ := key _ _ _ h0
  obtain ⟨o₁, ho₁, hi₁⟩ := key _ _ _ h1
  obtain ⟨b, hb⟩ := exists_saddle_resolve (ho₁.trans ho₀.symm)
  exact exists_saddle_of_isIso (hi₀.trans (D.isIso_toLinkDiagram_ofUnoriented hD)).symm b
    (hb.trans (hi₁.trans (D'.isIso_toLinkDiagram_ofUnoriented hD')))

/-! ### From bands to official saddle moves -/

/-- Two edges that a band joins run along one face, or lie in different pieces: every flow has a
potential on the faces that agrees on two of their ends. -/
theorem exists_potential_of_canBand {D : Canon.LinkDiagram} (hD : D.IsPlanar)
    {x u : Fin D.numCrossings × Fin 4} (h : D.CanBand x u) :
    ∃ a b : Fin D.numCrossings × Fin 4, (a = x ∧ D.edge b = u ∨ a = D.edge x ∧ b = u) ∧
      ∀ z : Fin D.numCrossings × ZMod 4 → ℤ, (∀ d, z (D.dartEdge d) = -z d) →
        (∀ c, ∑ i : ZMod 4, z (c, i) = 0) →
        ∃ g : Fin D.numCrossings × ZMod 4 → ℚ,
          (∀ d, g ((D.dartEdge d).1, (D.dartEdge d).2 + 1) = g d) ∧
          (∀ d, (z d : ℚ) = g d - g (D.dartEdge d)) ∧ g a = g (D.dartEdge b) := by
  classical
  have flow : ∀ z : Fin D.numCrossings × ZMod 4 → ℤ, (∀ d, z (D.dartEdge d) = -z d) →
      (∀ c, ∑ i : ZMod 4, z (c, i) = 0) → ∃ g : Fin D.numCrossings × ZMod 4 → ℚ,
        (∀ d, g ((D.dartEdge d).1, (D.dartEdge d).2 + 1) = g d) ∧
        ∀ d, (z d : ℚ) = g d - g (D.dartEdge d) :=
    (ofUnoriented D.toUnorientedDiagram hD).isPlanar.exists_flow_potential
  have hface : ∀ {a b : Fin D.numCrossings × Fin 4}, b ∈ Canon.closureUnder
      (fun y => D.turn (D.edge y)) id a → ∀ g : Fin D.numCrossings × ZMod 4 → ℚ,
      (∀ d, g ((D.dartEdge d).1, (D.dartEdge d).2 + 1) = g d) → g a = g b := by
    intro a b hab g hg
    have hle : D.faceSetoid ≤ Setoid.ker (α := Fin D.numCrossings × Fin 4) g := by
      refine Setoid.eqvGen_le ?_
      rintro y _ (rfl | rfl)
      · exact (hg y).symm
      · rfl
    exact hle ((Canon.mem_closureUnder_iff (D.turn_injective.comp D.edge.injective)
      Function.injective_id).1 hab)
  by_cases hp : D.pieceSetoid x u
  · rcases h ((Canon.mem_closureUnder_iff D.edge.injective D.turn_injective).2 hp) with hf | hf
    · refine ⟨x, D.edge u, .inl ⟨rfl, D.edge_edge u⟩, fun z hz hc => ?_⟩
      obtain ⟨g, h1, h2⟩ := flow z hz hc
      exact ⟨g, h1, h2, (hface hf g h1).trans (congrArg g (D.edge_edge u).symm)⟩
    · refine ⟨D.edge x, u, .inr ⟨rfl, rfl⟩, fun z hz hc => ?_⟩
      obtain ⟨g, h1, h2⟩ := flow z hz hc
      exact ⟨g, h1, h2, hface hf g h1⟩
  · refine ⟨x, D.edge u, .inl ⟨rfl, D.edge_edge u⟩, fun z hz hc => ?_⟩
    obtain ⟨g, h1, h2⟩ := flow z hz hc
    obtain ⟨k, hk, hkx, hku⟩ : ∃ k : Fin D.numCrossings × ZMod 4 → ℚ,
        (∀ y w, D.pieceSetoid y w → k w = k y) ∧ k x = g u - g x ∧ k u = 0 :=
      ⟨fun y => if D.pieceSetoid x y then g u - g x else 0, fun y w h => if_congr
        ⟨fun h' => D.pieceSetoid.trans h' (D.pieceSetoid.symm h),
          fun h' => D.pieceSetoid.trans h' h⟩ rfl rfl, if_pos (D.pieceSetoid.refl x), if_neg hp⟩
    refine ⟨fun y => g y + k y, fun y => congrArg₂ (· + ·) (h1 y) (hk y (D.turn (D.edge y))
      (D.pieceSetoid.trans (.rel _ _ (Or.inl rfl)) (.rel _ _ (Or.inr rfl)))), fun y => ?_, ?_⟩
    · have e : k (D.dartEdge y) = k y := hk y _ (.rel _ _ (Or.inl rfl))
      exact (h2 y).trans (by simp only [e, add_sub_add_right_eq_sub])
    · exact ((congrArg (g x + ·) hkx).trans (add_sub_cancel _ _)).trans
        (((congrArg (g u + ·) hku).trans (add_zero _)).symm.trans
          (congrArg (fun y => g y + k y) (D.edge_edge u).symm))

/-- A crossing put between two arcs `a – e a` and `e b – b` of a code, passing over on its odd
darts: one smoothing gives back the arcs, the other joins `a` to `b` and `e a` to `e b`. -/
theorem resolveEdge_insEdge {n : ℕ} {e e' : Fin n × ZMod 4 → Fin n × ZMod 4} {a b : Fin n × ZMod 4}
    (he : ∀ d, e (e d) = d) (he' : ∀ d, e' (e' d) = d) (h₁ : e' a = b) (h₂ : e' (e a) = e b)
    (h₃ : ∀ d, d ≠ a → d ≠ b → d ≠ e a → d ≠ e b → e' d = e d) {Q : PD}
    {c : Q.Crossing} (hQ : ∀ d : Q.Dart, d.1 = c → (Q.edge d).1 ≠ c)
    (φ : Fin n × ZMod 4 → Q.Dart) (hφ : ∀ d, (φ d).1 ≠ c)
    (hc : Q.edge (c, 0) = φ a ∧ Q.edge (c, 1) = φ b ∧ Q.edge (c, 3) = φ (e a) ∧
      Q.edge (c, 2) = φ (e b))
    (ho : ∀ d, d ≠ a → d ≠ b → d ≠ e a → d ≠ e b → Q.edge (φ d) = φ (e d))
    (hov : Q.oddOver c = true) (d : Fin n × ZMod 4) :
    Q.resolveEdge c true (φ d) = φ (e d) ∧ Q.resolveEdge c false (φ d) = φ (e' d) := by
  obtain ⟨c₀, c₁, c₃, c₂⟩ := hc
  have hs : ∀ (β : Bool) (i : ZMod 4), Q.smooth (fun _ => β) (c, i) =
      (c, if (decide (i = 1 ∨ i = 3) == true) = β then i + 1 else i - 1) := fun β i => by
    rw [← hov, ← Q.isOver_eq c i, smooth]
    split_ifs <;> rfl
  have hstep : ∀ (β : Bool) {d : Fin n × ZMod 4} {i : ZMod 4}, Q.edge (c, i) = φ d →
      Q.resolveEdge c β (φ d) =
        Q.edge (c, if (decide (i = 1 ∨ i = 3) == true) = β then i + 1 else i - 1) := by
    intro β d i hi
    have hi' : Q.edge (φ d) = (c, i) := by rw [← hi, Q.edge_edge]
    rw [resolveEdge_of_forall_ne hQ β (hφ d), hi', if_pos rfl, hs]
  by_cases d₀ : d = a
  · subst d₀
    exact ⟨(hstep true c₀).trans c₃, (hstep false c₀).trans (c₁.trans (congrArg φ h₁.symm))⟩
  by_cases d₁ : d = b
  · subst d₁
    exact ⟨(hstep true c₁).trans c₂, (hstep false c₁).trans (c₀.trans (congrArg φ
      (by rw [← h₁, he'])))⟩
  by_cases d₃ : d = e a
  · subst d₃
    exact ⟨(hstep true c₃).trans (c₀.trans (congrArg φ (he a).symm)),
      (hstep false c₃).trans (c₂.trans (congrArg φ h₂.symm))⟩
  by_cases d₂ : d = e b
  · subst d₂
    exact ⟨(hstep true c₂).trans (c₁.trans (congrArg φ (he b).symm)),
      (hstep false c₂).trans (c₃.trans (congrArg φ (by rw [← h₂, he'])))⟩
  have h := ho d d₀ d₁ d₃ d₂
  have hβ : ∀ β, Q.resolveEdge c β (φ d) = φ (e d) := fun β => by
    rw [resolveEdge_of_forall_ne hQ β (hφ d), h, if_neg (hφ _)]
  exact ⟨hβ true, (hβ false).trans (congrArg φ (h₃ d d₀ d₁ d₃ d₂).symm)⟩

/-- Two edges joined by a band can be led through a new crossing whose smoothings are the code and
the code after the saddle. -/
theorem isSaddleMove_betweenEdges {D : Canon.LinkDiagram} (hD : D.IsPlanar)
    {x u : Fin D.numCrossings × Fin 4} (hx : D.isOutgoing x = true) (hu : D.isOutgoing u = true)
    (ne : x ≠ u) (h : D.CanBand x u)
    (hD' : (D.saddle (.betweenEdges x u hx hu ne h)).IsPlanar) :
    IsSaddleMove ⟨ofUnoriented D.toUnorientedDiagram hD, ofLinkOrientation D hD⟩
      ⟨ofUnoriented (D.saddle (.betweenEdges x u hx hu ne h)).toUnorientedDiagram hD',
        ofLinkOrientation (D.saddle (.betweenEdges x u hx hu ne h)) hD'⟩ := by
  obtain ⟨a, b, hab, hpot⟩ := exists_potential_of_canBand hD h
  let e : Fin D.numCrossings × ZMod 4 → Fin D.numCrossings × ZMod 4 := D.dartEdge
  let e' : Fin D.numCrossings × ZMod 4 → Fin D.numCrossings × ZMod 4 :=
    (D.saddle (.betweenEdges x u hx hu ne h)).dartEdge
  have he : ∀ d, e (e d) = d := D.edge_edge
  have he' : ∀ d, e' (e' d) = d := (D.saddle (.betweenEdges x u hx hu ne h)).edge_edge
  have hne : ∀ d, e d ≠ d := D.edge_ne
  obtain ⟨s₁, s₂, s₃⟩ : e' x = e u ∧ e' u = e x ∧ ∀ z : Fin D.numCrossings × ZMod 4,
      z ≠ x → z ≠ u → z ≠ e x → z ≠ e u → e' z = e z :=
    Canon.LinkDiagram.edge_saddle_betweenEdges hx hu ne h
  have hxu : e x ≠ u := fun h' => by
    have := D.isOutgoing_edge x
    rw [hx] at this
    exact absurd ((congrArg D.isOutgoing h').symm.trans this) (by rw [hu]; decide)
  obtain ⟨hab₁, hab₂, h₁, h₂, h₃⟩ : a ≠ b ∧ e a ≠ b ∧ e' a = b ∧ e' (e a) = e b ∧
      ∀ d : Fin D.numCrossings × ZMod 4, d ≠ a → d ≠ b → d ≠ e a → d ≠ e b → e' d = e d := by
    have s₄ : e' (e x) = u := (congrArg e' s₂).symm.trans (he' u)
    rcases hab with ⟨rfl, hb⟩ | ⟨rfl, rfl⟩
    · obtain rfl : b = e u := (he b).symm.trans (congrArg e hb)
      refine ⟨fun h' => hxu ((congrArg e h').trans (he u)), fun h' => ne ?_, s₁,
        s₄.trans (he u).symm, fun d h1 h2 h3 h4 =>
          s₃ d h1 (fun h' => h4 (h'.trans (he u).symm)) h3 h2⟩
      exact (he a).symm.trans ((congrArg e h').trans (he u))
    · refine ⟨hxu, fun h' => ne ((he x).symm.trans h'), s₄, (congrArg e' (he x)).trans s₁,
        fun d h1 h2 h3 h4 => s₃ d (fun h' => h3 (h'.trans (he x).symm)) h2 h1 h4⟩
  have hp : IsPlanarPairing (insEdge e a b) := isPlanarPairing_insEdge he hne hab₁ hpot
  let Q : PD :=
    { numCrossings := D.numCrossings + 1
      edge := insEdge e a b
      edge_edge := insEdge_insEdge he a b
      edge_ne := insEdge_ne hne a b
      isOver := overOfOdd fun _ => true
      isOver_rot := overOfOdd_rot _
      loops := D.numFreeCircles
      planar := ⟨hp⟩ }
  obtain ⟨v₀, v₁, va, vb, v₃, v₂, vd⟩ := insEdge_values he hne hab₁
  have hba : e b ≠ a := fun h' => hab₂ ((congrArg e h').symm.trans (he b))
  rw [if_neg hab₂] at v₃
  rw [if_neg hba] at v₂
  have hnd : ∀ d : Q.Dart, d.1 = Fin.last D.numCrossings →
      (Q.edge d).1 ≠ Fin.last D.numCrossings := by
    rintro ⟨c', i⟩ rfl
    have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases hi i with rfl | rfl | rfl | rfl
    exacts [fun h' => liftDart_fst_ne_last _ ((congrArg Prod.fst v₀).symm.trans h'),
      fun h' => liftDart_fst_ne_last _ ((congrArg Prod.fst v₁).symm.trans h'),
      fun h' => liftDart_fst_ne_last _ ((congrArg Prod.fst v₂).symm.trans h'),
      fun h' => liftDart_fst_ne_last _ ((congrArg Prod.fst v₃).symm.trans h')]
  have hQ := resolveEdge_insEdge he he' h₁ h₂ h₃ hnd liftDart
    liftDart_fst_ne_last ⟨v₀, v₁, v₃, v₂⟩ (fun d d₀ d₁ d₃ d₂ => (vd d d₀ d₁).trans
      ((if_neg fun h' => d₃ ((he d).symm.trans (congrArg e h'))).trans
        (if_neg fun h' => d₂ ((he d).symm.trans (congrArg e h'))))) rfl
  have hdart : ∀ β (z : (Q.resolve (Fin.last D.numCrossings) β).Dart),
      Q.resolveDart (Fin.last D.numCrossings) β z = liftDart (n := D.numCrossings) z := fun β z =>
    Prod.ext (Fin.ext ((skip_val _ _).trans (if_pos z.1.2))) rfl
  have hedge : ∀ β (f : Fin D.numCrossings × ZMod 4 → Fin D.numCrossings × ZMod 4),
      (∀ d, Q.resolveEdge (Fin.last D.numCrossings) β (liftDart d) = liftDart (f d)) →
      ∀ z : Fin D.numCrossings × ZMod 4, f z = (Q.resolve (Fin.last D.numCrossings) β).edge z :=
    fun β f hf z => liftDart_injective <| (hf z).symm.trans <|
      (congrArg _ (hdart β z).symm).trans <| (Q.resolveDart_edge _ β z).symm.trans (hdart β _)
  have hloops : ∀ β, Q.loops + Q.resolveLoops (Fin.last D.numCrossings) β = D.numFreeCircles :=
    fun β => congrArg (D.numFreeCircles + ·) (resolveLoops_of_forall_ne hnd β)
  have hcast : ∀ β (z : (Q.resolve (Fin.last D.numCrossings) β).Dart),
      (Fin.lastCases (motive := fun _ => Bool) false (fun c => D.isOutgoing (c, z.2))
        (Q.resolveDart (Fin.last D.numCrossings) β z).1 : Bool) = D.isOutgoing z := fun β z => by
    rw [hdart]
    exact Fin.lastCases_castSucc ..
  refine isSaddleMove_symm ⟨Q, Fin.last D.numCrossings, fun d =>
    Fin.lastCases (motive := fun _ => Bool) false (fun c => D.isOutgoing (c, d.2)) d.1,
    ⟨hloops false, Equiv.refl _, fun _ => 0, fun c i => ?_, fun c i => ?_, fun c i => ?_⟩,
    ⟨hloops true, Equiv.refl _, fun _ => 0, fun c i => ?_, fun c i => ?_, fun c i => ?_⟩⟩
  · rw [add_zero, add_zero]
    exact hedge false e' (fun d => (hQ d).2) (c, i)
  · rw [add_zero]
    rfl
  · rw [add_zero]
    exact (hcast false (c, i)).symm
  · rw [add_zero, add_zero]
    exact hedge true e (fun d => (hQ d).1) (c, i)
  · rw [add_zero]
    rfl
  · rw [add_zero]
    exact (hcast true (c, i)).symm

/-- Codes that agree but for one more free circle in the second differ by an official saddle move,
unless the first is empty. -/
theorem isSaddleMove_of_succ {D D' : Canon.LinkDiagram} (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (h : D.numCrossings ≠ 0 ∨ D.numFreeCircles ≠ 0)
    (hi : D'.IsIso { D with numFreeCircles := D.numFreeCircles + 1 }) :
    IsSaddleMove ⟨ofUnoriented D.toUnorientedDiagram hD, ofLinkOrientation D hD⟩
      ⟨ofUnoriented D'.toUnorientedDiagram hD', ofLinkOrientation D' hD'⟩ := by
  suffices key : ∃ (Q : PD) (c : Q.Crossing) (dir : Q.Dart → Bool),
      IsoCarrying (Q.resolve c false) (ofUnoriented D.toUnorientedDiagram hD)
        (fun d => dir (Q.resolveDart c false d)) (ofLinkOrientation D hD).out ∧
      IsoCarrying (Q.resolve c true) (ofUnoriented D.toUnorientedDiagram hD).addLoop
        (fun d => dir (Q.resolveDart c true d)) (ofLinkOrientation D hD).out from by
    obtain ⟨Q, c, dir, h0, h1⟩ := key
    exact ⟨Q, c, dir, h0, h1.trans (hi.symm.isoCarrying_ofLinkOrientation hD hD')⟩
  set P := ofUnoriented D.toUnorientedDiagram hD
  by_cases h0 : D.numCrossings = 0
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (h.resolve_left (not_not.2 h0))
    have hempty : IsEmpty (Fin D.numCrossings) := h0 ▸ Fin.isEmpty
    let Q : PD := { Example.kinkNeg with loops := k }
    have hl : ∀ β, k + Example.kinkNeg.resolveLoops (0 : Fin 1) β = k + if β then 2 else 1 :=
      fun β => congrArg (k + ·) ((by decide : ∀ β, Example.kinkNeg.resolveLoops (0 : Fin 1) β =
        if β then 2 else 1) β)
    exact ⟨Q, (0 : Fin 1), fun _ => true,
      ⟨(hl false).trans hk.symm, Equiv.equivOfIsEmpty (Fin 0) (Fin D.numCrossings), fun _ => 0,
        fun c => c.elim0, fun c => c.elim0, fun c => c.elim0⟩,
      ⟨(hl true).trans (congrArg (· + 1) hk.symm),
        Equiv.equivOfIsEmpty (Fin 0) (Fin D.numCrossings), fun _ => 0,
        fun c => c.elim0, fun c => c.elim0, fun c => c.elim0⟩⟩
  · let x : P.Dart := (⟨0, Nat.pos_of_ne_zero h0⟩, 0)
    have hx : x ≠ P.edge x := (P.edge_ne x).symm
    have hf : ∀ g : P.Dart → ℚ, (∀ d, g (P.rot (P.edge d)) = g d) → g x = g (P.edge (P.edge x)) :=
      fun g _ => (congrArg g (P.edge_edge x)).symm
    set Q := P.insertCrossing x (P.edge x) false hx hf
    have hcurl : Q.edge (Fin.last P.numCrossings, 2) = Q.rot (Fin.last P.numCrossings, 2) :=
      (P.insertCrossing_edge_last_two x (P.edge x) false hx hf).trans (if_pos (P.edge_edge x))
    have hover : Q.isOver (Fin.last P.numCrossings, 2) = true :=
      P.insertCrossing_isOver_last x (P.edge x) false hx hf 2
    have key := Q.resolve_curl_eq_addLoop hcurl
    rw [hover] at key
    obtain ⟨hl, he, ho⟩ := P.insertCrossing_resolve_last x (P.edge x) false hx hf
    let out : P.Dart → Bool := (ofLinkOrientation D hD).out
    let dir : Q.Dart → Bool := fun d =>
      Fin.lastCases (motive := fun _ => Bool) false (fun c => out (c, d.2)) d.1
    have hlift : ∀ d, dir (liftDart d) = out d := fun d => Fin.lastCases_castSucc ..
    have hdir : ∀ (c : (Q.resolve (Fin.last P.numCrossings) false).Crossing) (i : ZMod 4),
        out (finCongr (P.insertCrossing_resolve_numCrossings x _ false hx hf) c, i + 0) =
          dir (Q.resolveDart (Fin.last P.numCrossings) false (c, i)) := fun c i => by
      rw [P.insertCrossing_resolveDart_last x (P.edge x) false hx hf, hlift, add_zero]
    exact ⟨Q, Fin.last P.numCrossings, dir, ⟨hl, _, _, he, ho, hdir⟩,
      isoCarrying_congr key.symm HEq.rfl ⟨congrArg (· + 1) hl, _, _, he, ho, hdir⟩⟩

/-! ### The two notions agree -/

/-- **Saddle moves agree.**  Two planar codes with slots differ by an official saddle move exactly
if a saddle along a band leads from the first to the second, up to renumbering. -/
theorem isSaddleMove_iff {D D' : Canon.LinkDiagram} (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    IsSaddleMove ⟨ofUnoriented D.toUnorientedDiagram hD, ofLinkOrientation D hD⟩
      ⟨ofUnoriented D'.toUnorientedDiagram hD', ofLinkOrientation D' hD'⟩ ↔
      ∃ b : D.SaddleBand, (D.saddle b).IsIso D' := by
  refine ⟨exists_saddle_of_isSaddleMove hD hD', fun ⟨b, hb⟩ => ?_⟩
  have hP := Canon.LinkDiagram.isPlanar_saddle hD b
  suffices key : IsSaddleMove ⟨ofUnoriented D.toUnorientedDiagram hD, ofLinkOrientation D hD⟩
      ⟨ofUnoriented (D.saddle b).toUnorientedDiagram hP, ofLinkOrientation (D.saddle b) hP⟩ from by
    obtain ⟨Q, c, dir, h0, h1⟩ := key
    exact ⟨Q, c, dir, h0, h1.trans (hb.isoCarrying_ofLinkOrientation hP hD')⟩
  cases b with
  | betweenEdges x u hx hu ne h => exact isSaddleMove_betweenEdges hD hx hu ne h hP
  | edgeCircle x i =>
    exact isSaddleMove_symm (isSaddleMove_of_succ hP hD (.inl x.1.pos.ne')
      ⟨(Nat.sub_add_cancel i.pos).symm, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩)
  | onEdge x =>
    exact isSaddleMove_of_succ hD hP (.inl x.1.pos.ne')
      ⟨rfl, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩
  | betweenCircles i j ne =>
    have h2 : 1 < D.numFreeCircles := by
      have := i.2
      have := j.2
      have := Fin.val_ne_of_ne ne
      omega
    exact isSaddleMove_symm (isSaddleMove_of_succ hP hD (.inr (Nat.sub_pos_of_lt h2).ne')
      ⟨(Nat.sub_add_cancel i.pos).symm, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩)
  | onCircle i =>
    exact isSaddleMove_of_succ hD hP (.inr i.pos.ne')
      ⟨rfl, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩

/-- Saddle moves agree on official codes: two of them differ by a saddle move exactly if a saddle
along a band leads from the first, written with slots, to the second, up to renumbering. -/
theorem isSaddleMove_iff_toLinkDiagram (X Y : Σ D : PD, D.Orientation) :
    IsSaddleMove X Y ↔ ∃ b : (X.1.toLinkDiagram X.2).SaddleBand,
      ((X.1.toLinkDiagram X.2).saddle b).IsIso (Y.1.toLinkDiagram Y.2) := by
  have hX := X.1.isoCarrying_ofUnoriented_toLinkDiagram X.2
  have hY := Y.1.isoCarrying_ofUnoriented_toLinkDiagram Y.2
  rw [← isSaddleMove_iff (X.1.toLinkDiagram_isPlanar X.2) (Y.1.toLinkDiagram_isPlanar Y.2)]
  exact ⟨fun ⟨Q, c, dir, h0, h1⟩ => ⟨Q, c, dir, h0.trans hX.symm, h1.trans hY.symm⟩,
    fun ⟨Q, c, dir, h0, h1⟩ => ⟨Q, c, dir, h0.trans hX, h1.trans hY⟩⟩

end Published3.Links.SaddleMoves
