import Canon.Bridge.Proofs.LinkHomology.Realization
import Canon.Lemmas.HomotopyCoherent.Pullback
import Canon.Lemmas.Links2.Proofs.LinkHomology.CoherentDiagram
import Mathlib.Order.WithBot

/-!
# Homotopy colimits over a partially ordered set

The proofs about the Khovanov homotopy type glue the homotopy colimit of a homotopy coherent
diagram over a partially ordered set from the strictly decreasing chains.  Officially it is glued
from all sequences of composable morphisms, with more identifications.  The two are homeomorphic, by
the map that sends the cell of a chain to the cell of the sequence through it.

For the inverse map the partially ordered set gets a bottom element, and the diagram is extended to
it by the homotopy colimit itself: a chain that ends at the bottom is sent to its own cell.  The
official diagram of this extension has maps for all sequences that end at the bottom, and its laws
are the identifications of the official homotopy colimit.

## Main definitions

* `Published2.Links.HomotopyColimit.cone`: the extension of a diagram by its homotopy colimit.
* `Published2.Links.HomotopyColimit.hocolimHomeomorph`: the homeomorphism.

## Main result

* `Published2.Links.HomotopyColimit.exists_homeomorph_hocolim`: the homotopy colimit of a diagram of
  the proofs is that of its official diagram.
-/

namespace Published2.Links.HomotopyColimit

open CategoryTheory OrderDual Burnside
open Canon.LinkHomology (IsChainBetween ChainBelow)
open _root_.HomotopyCoherentDiagram Published2.Links.CoherentDiagram
open scoped unitInterval

variable {P : Type} [PartialOrder P]

section Cone

variable (D : Canon.LinkHomology.HomotopyCoherentDiagram P)

/-- The spaces of a diagram, with its homotopy colimit below all of them. -/
def coneSpace : WithBot P → Type
  | none => D.Hocolim
  | some x => D.space x

instance coneTopology : ∀ x : WithBot P, TopologicalSpace (coneSpace D x)
  | none => inferInstanceAs (TopologicalSpace D.Hocolim)
  | some x => D.topologicalSpace x

/-- The base points of these spaces. -/
def coneBase : ∀ x : WithBot P, coneSpace D x
  | none => Canon.LinkHomology.HomotopyCoherentDiagram.Hocolim.basePoint D
  | some x => D.base x

/-- Elements that are not the bottom, as elements of the partially ordered set. -/
def unbotChain {y : WithBot P} {m : ℕ} (c : Fin m → WithBot P) (h : ∀ i, y < c i) (i : Fin m) : P :=
  (c i).unbot (ne_bot_of_gt (h i))

theorem coe_unbotChain {y : WithBot P} {m : ℕ} (c : Fin m → WithBot P) (h : ∀ i, y < c i) :
    (fun i => ((unbotChain c h i : P) : WithBot P)) = c :=
  funext fun _ => WithBot.coe_unbot _ _

/-- A chain stays a chain when a bottom element is added. -/
theorem isChainBetween_coe {x y : P} {m : ℕ} {c : Fin m → P} :
    IsChainBetween (x : WithBot P) (fun i => (c i : WithBot P)) y ↔ IsChainBetween x c y := by
  simp only [IsChainBetween, WithBot.coe_lt_coe]

/-- A chain between two elements that are not the bottom comes from the partially ordered set. -/
theorem isChainBetween_unbot {x y : P} {m : ℕ} {c : Fin m → WithBot P}
    (hc : IsChainBetween (x : WithBot P) c y) : IsChainBetween x (unbotChain c hc.2.2.1) y :=
  isChainBetween_coe.1 (by rwa [coe_unbotChain])

/-- A chain that ends at the bottom, without its last element. -/
def chainOfBot {x : P} {m : ℕ} {c : Fin m → WithBot P} (hc : IsChainBetween (x : WithBot P) c ⊥) :
    ChainBelow P :=
  ⟨x, m, unbotChain c hc.2.2.1, fun i => by
    rw [← WithBot.coe_lt_coe, unbotChain, WithBot.coe_unbot]
    exact hc.2.1 i, fun i j h => by
    rw [← WithBot.coe_lt_coe, unbotChain, unbotChain, WithBot.coe_unbot, WithBot.coe_unbot]
    exact hc.2.2.2 i j h⟩

/-- The map of the cells of a chain into the homotopy colimit. -/
def cellMap (C : ChainBelow P) : C((Fin C.length → I) × D.space C.top, D.Hocolim) :=
  ⟨fun q => Quot.mk _ (.inl ⟨C, q⟩),
    continuous_quot_mk.comp (continuous_inl.comp continuous_sigmaMk)⟩

/-- The maps of the extended diagram: a chain that ends at the bottom is sent to its cells. -/
def coneMap : ∀ {x y : WithBot P} {m : ℕ} {c : Fin m → WithBot P}, IsChainBetween x c y →
    C((Fin m → I) × coneSpace D x, coneSpace D y)
  | none, _, _, _, hc => absurd hc.1 not_lt_bot
  | some _, some _, _, _, hc => D.map (isChainBetween_unbot hc)
  | some _, none, _, _, hc => cellMap D (chainOfBot hc)

/-- **A diagram, extended by its homotopy colimit** at a new bottom element. -/
def cone : Canon.LinkHomology.HomotopyCoherentDiagram (WithBot P) where
  space := coneSpace D
  topologicalSpace := coneTopology D
  base := coneBase D
  map := coneMap D
  map_base {x y m c} hc t := by
    rcases x with - | x
    · exact absurd hc.1 not_lt_bot
    rcases y with - | y
    · exact Quot.sound (r := D.CellRel) (Or.inr (Or.inr ⟨chainOfBot hc, t, rfl, rfl⟩))
    · exact D.map_base _ _
  map_one {x y m c} hc i t ht a := by
    rcases x with - | x
    · exact absurd hc.1 not_lt_bot
    rcases y with - | y
    · exact Quot.sound (r := D.CellRel) (Or.inl ⟨x, m, _, (chainOfBot hc).2.2.2.1,
        (chainOfBot hc).2.2.2.2, i, t, a, ht, rfl, rfl⟩)
    · exact D.map_one (isChainBetween_unbot hc) i t ht a
  map_zero {x y m c} hc i t ht a := by
    rcases x with - | x
    · exact absurd hc.1 not_lt_bot
    obtain ⟨c, rfl⟩ : ∃ c' : Fin m → P, c = fun i => (c' i : WithBot P) :=
      ⟨_, (coe_unbotChain c hc.2.2.1).symm⟩
    rcases y with - | y
    · exact Quot.sound (r := D.CellRel) (Or.inr (Or.inl ⟨chainOfBot hc, i, t, a, ht, rfl, rfl⟩))
    · exact D.map_zero (isChainBetween_unbot hc) i t ht a

end Cone

section Inverse

variable {X : Pᵒᵈ → Type} [∀ c, TopologicalSpace (X c)] {base : ∀ c, X c}
  (G : _root_.HomotopyCoherentDiagram X base)

/-- The inclusion of a partially ordered set into the one with a bottom element. -/
def inclusion (P : Type) [PartialOrder P] : Pᵒᵈ ⥤ (WithBot P)ᵒᵈ :=
  (WithBot.coe_mono.dual : Monotone (toDual ∘ ((↑) : P → WithBot P) ∘ ofDual)).functor

/-- The official diagram of a diagram of the proofs has the same maps along chains. -/
theorem toProofs_ofProofs_map {Q : Type} [PartialOrder Q]
    (D : Canon.LinkHomology.HomotopyCoherentDiagram Q) {x y : Q} {m : ℕ} {c : Fin m → Q}
    (hc : IsChainBetween x c y) : (toProofs (ofProofs D)).map hc = D.map hc := by
  have h := eq_of_heq (Canon.LinkHomology.HomotopyCoherentDiagram.mk.inj
    (toProofs_ofProofs D)).2.2.2
  exact congrArg (fun F : ∀ {x y : Q} {m : ℕ} {c : Fin m → Q}, IsChainBetween x c y →
    C((Fin m → I) × D.space x, D.space y) => F hc) h

/-- The official diagram of the extended diagram. -/
noncomputable def officialCone : _root_.HomotopyCoherentDiagram
    (fun x : (WithBot P)ᵒᵈ => coneSpace (toProofs G) (ofDual x))
    fun x => coneBase (toProofs G) (ofDual x) :=
  ofProofs (cone (toProofs G))

/-- The official diagram of the extended diagram restricts to the given diagram. -/
theorem pullback_officialCone :
    ((officialCone G).pullback (inclusion P) : _root_.HomotopyCoherentDiagram X base) = G := by
  refine toProofs_injective ?_
  have key : ∀ {x y : P} {m : ℕ} {c : Fin m → P} (hc : IsChainBetween x c y),
      (toProofs ((officialCone G).pullback (inclusion P) :
        _root_.HomotopyCoherentDiagram X base)).map hc = (toProofs G).map hc := by
    intro x y m c hc
    refine ContinuousMap.ext fun ⟨t, a⟩ => ?_
    have hc' := isChainBetween_coe.2 hc
    have hpath : (inclusion P).toPrefunctor.mapPath (CoherentDiagram.chainPath hc) =
        CoherentDiagram.chainPath hc' := by
      refine path_eq_of_objects_eq _ _ ((pathObjects_mapPath _ _).trans
        (Eq.trans ?_ (CoherentDiagram.pathObjects_chainPath hc').symm))
      rw [CoherentDiagram.pathObjects_chainPath, List.map_cons, List.map_reverse, List.map_ofFn]
      rfl
    exact ((officialCone G).map_congr_of_eq (t := extendSeq t) (t' := extendSeq t) hpath
      (fun _ _ => rfl) rfl).trans
        (DFunLike.congr_fun (toProofs_ofProofs_map (cone (toProofs G)) hc') (t, a))
  have key' : @Canon.LinkHomology.HomotopyCoherentDiagram.map P _
      (toProofs ((officialCone G).pullback (inclusion P) :
        _root_.HomotopyCoherentDiagram X base)) =
      @Canon.LinkHomology.HomotopyCoherentDiagram.map P _ (toProofs G) := by
    funext x y m c hc
    exact key hc
  exact (Canon.LinkHomology.HomotopyCoherentDiagram.mk.injEq ..).mpr
    ⟨rfl, HEq.rfl, HEq.rfl, heq_of_eq key'⟩

/-- The morphism from an element to the bottom. -/
def toBot (y : Pᵒᵈ) : (inclusion P).toPrefunctor.obj y ⟶ toDual (⊥ : WithBot P) :=
  homOfLE (show toDual ((ofDual y : P) : WithBot P) ≤ toDual ⊥ from toDual_le_toDual.2 bot_le)

/-- The point of the homotopy colimit of the proofs of an official cell: the image of the point
under the map of the sequence that goes on to the bottom. -/
noncomputable def coneCell ⦃x y : Pᵒᵈ⦄ (p : Quiver.Path x y) (t : Fin p.length → I) (a : X x) :
    (toProofs G).Hocolim :=
  (officialCone G).map (((inclusion P).toPrefunctor.mapPath p).cons (toBot y))
    (fun j => t (Fin.cast (length_mapPath (inclusion P) p) j), a)

/-- The point of an official cell, by any sequence with the same objects. -/
theorem coneCell_apply {x y : Pᵒᵈ} (p : Quiver.Path x y)
    (r : Quiver.Path ((inclusion P).toPrefunctor.obj x) (toDual ⊥))
    (hr : toDual ⊥ :: (pathObjects p).map (inclusion P).toPrefunctor.obj = pathObjects r)
    {t t' : ℕ → I} (ht : ∀ j, j < p.length → t j = t' j) (a : X x) :
    coneCell G p (fun j => t j) a = (officialCone G).map r (fun j => t' j, a) :=
  (officialCone G).map_congr_of_eq (path_eq_of_objects_eq _ _
    ((congrArg (toDual ⊥ :: ·) (pathObjects_mapPath (inclusion P) p)).trans hr))
    (fun j hj => ht j (by
      rw [Quiver.Path.length_cons, length_mapPath] at hj
      omega)) rfl

/-- The identifications of the official homotopy colimit hold in that of the proofs. -/
theorem cellsLift_coneCell_eq (c c' : HocolimCells X) (h : HocolimRel G c c') :
    Hocolim.cellsLift (Canon.LinkHomology.HomotopyCoherentDiagram.Hocolim.basePoint _)
        (coneCell G) c =
      Hocolim.cellsLift (Canon.LinkHomology.HomotopyCoherentDiagram.Hocolim.basePoint _)
        (coneCell G) c' := by
  have hmap : ∀ {x y : Pᵒᵈ} (p : Quiver.Path x y),
      pathObjects ((inclusion P).toPrefunctor.mapPath p) =
        (pathObjects p).map (inclusion P).toPrefunctor.obj :=
    fun p => pathObjects_mapPath (inclusion P) p
  have hlen : ∀ {x y : Pᵒᵈ} (p : Quiver.Path x y),
      ((inclusion P).toPrefunctor.mapPath p).length = p.length := length_mapPath _
  refine Hocolim.cellsLift_eq_of_hocolimRel G _ _ ?_ ?_ ?_ ?_ ?_ ?_ c c' h
  · intro x y q t a
    refine (coneCell_apply G _ _ ?_ (fun _ _ => rfl) a).trans
      ((officialCone G).map_id_first (((inclusion P).toPrefunctor.mapPath q).cons (toBot y)) t a)
    rw [pathObjects_comp, pathObjects_comp, List.map_append, pathObjects, hmap]
    rfl
  · intro w x y z p f q t a
    let F := ((inclusion P).toPrefunctor.mapPath p).cons ((inclusion P).toPrefunctor.map f)
    let Q := ((inclusion P).toPrefunctor.mapPath q).cons (toBot z)
    refine (coneCell_apply G _ (F.comp ((𝟙 _ : _ ⟶ _).toPath.comp Q)) ?_ (fun _ _ => rfl) a).trans
      (((officialCone G).map_id_middle F Q t a (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)).trans
        (coneCell_apply G _ (F.comp Q) ?_ (fun _ _ => ?_) a).symm)
    · simp only [pathObjects_comp, List.map_append, pathObjects, hmap, F, Q]
      rfl
    · simp only [pathObjects_comp, List.map_append, pathObjects, hmap, F, Q]
      rfl
    · rw [Quiver.Path.length_cons, hlen, Nat.add_sub_cancel]
  · intro w x y z p f q t a ht
    let F := ((inclusion P).toPrefunctor.mapPath p).cons ((inclusion P).toPrefunctor.map f)
    let Q := ((inclusion P).toPrefunctor.mapPath q).cons (toBot z)
    have hF : F.length = p.length + 1 := congrArg (· + 1) (hlen p)
    have hG : (officialCone G).map F (fun j => t j, a) = G.map (p.cons f) (fun j => t j, a) :=
      congrArg (fun G' : _root_.HomotopyCoherentDiagram X base => G'.map (p.cons f)
        (fun j => t j, a)) (pullback_officialCone G)
    refine (coneCell_apply G _ (F.comp Q) ?_ (fun _ _ => rfl) a).trans
      (((officialCone G).map_zero F Q t a (by rwa [hF])).trans
        ((congrArg (fun b => (officialCone G).map Q (fun j => t (F.length + j), b)) hG).trans
          (coneCell_apply G q Q ?_ (t := fun j => t (p.length + 1 + j))
            (t' := fun j => t (F.length + j)) (fun j _ => ?_) _).symm))
    · simp only [pathObjects_comp, List.map_append, pathObjects, hmap, F, Q]
      rfl
    · simp only [pathObjects, hmap, Q]
    · rw [hF]
  · intro w x y z z' p f g q t a ht
    let p' := (inclusion P).toPrefunctor.mapPath p
    let Q := ((inclusion P).toPrefunctor.mapPath q).cons (toBot z')
    refine (coneCell_apply G _ ((p'.cons ((inclusion P).toPrefunctor.map f)).comp
      (((inclusion P).toPrefunctor.map g).toPath.comp Q)) ?_ (fun _ _ => rfl) a).trans
      (((officialCone G).map_one p' _ _ Q t a (by rwa [hlen])).trans
        (coneCell_apply G _ ((p'.cons ((inclusion P).toPrefunctor.map f ≫
          (inclusion P).toPrefunctor.map g)).comp Q) ?_ (fun _ _ => by rw [hlen]) a).symm)
    · simp only [pathObjects_comp, List.map_append, pathObjects, hmap, p', Q]
      rfl
    · simp only [pathObjects_comp, List.map_append, pathObjects, hmap, p', Q]
      rfl
  · intro x y z p f t a ht
    let p' := (inclusion P).toPrefunctor.mapPath p
    refine (coneCell_apply G _ ((p'.cons ((inclusion P).toPrefunctor.map f)).comp
      ((toBot z).toPath.comp .nil)) ?_ (fun _ _ => rfl) a).trans
      (((officialCone G).map_one p' _ (toBot z) .nil t a (by rwa [hlen])).trans
        (coneCell_apply G _ ((p'.cons ((inclusion P).toPrefunctor.map f ≫ toBot z)).comp .nil) ?_
          (fun j hj => ?_) a).symm)
    · simp only [pathObjects_comp, pathObjects, hmap, p']
      rfl
    · simp only [pathObjects_comp, pathObjects, hmap, p']
      rfl
    · rw [skip_of_lt _ (by rwa [hlen])]
  · intro x y p t
    exact (officialCone G).map_base _ _

/-- The map from the official homotopy colimit to that of the proofs. -/
noncomputable def ofHocolim : (Hocolim G).right → (toProofs G).Hocolim :=
  Hocolim.lift G _ (coneCell G) (cellsLift_coneCell_eq G)

theorem continuous_ofHocolim : Continuous (ofHocolim G) :=
  Hocolim.continuous_lift G _ _ _ fun _ y p =>
    ((officialCone G).map (((inclusion P).toPrefunctor.mapPath p).cons (toBot y))).continuous.comp
      ((continuous_pi fun _ => (continuous_apply _).comp continuous_fst).prodMk continuous_snd)

end Inverse

section Cells

/-- The sequence of morphisms through a chain. -/
def belowPath (C : ChainBelow P) :
    Quiver.Path (toDual C.top) (lastObject (fun i => toDual (C.vertices i)) (toDual C.top)) :=
  pathBelow _ (fun i => toDual (C.vertices i)) (fun i j h => homOfLE (C.anti i j h).le)
    fun i => homOfLE (C.lt_top i).le

/-- The objects of the sequence through a chain. -/
theorem pathObjects_belowPath (C : ChainBelow P) :
    pathObjects (belowPath C) = (List.ofFn fun i => toDual (C.vertices i)).reverse :=
  pathObjects_pathBelow _ _ _ _

/-- The sequence through a chain has one morphism for each element below the greatest. -/
theorem length_belowPath (C : ChainBelow P) : (belowPath C).length = C.length :=
  length_pathBelow _ _ _ _

/-- The sequence through a chain is the sequence down to one of its elements, followed by the
sequence through the rest. -/
theorem pathObjects_belowPath_eq_comp (C : ChainBelow P) (i : Fin C.length) :
    pathObjects (belowPath C) = pathObjects
      ((CoherentDiagram.chainPath (C.isChainBetween_take i)).comp (belowPath (C.drop i))) := by
  refine (pathObjects_belowPath C).trans (Eq.trans ?_ ((pathObjects_comp _ _).trans
    (congrArg₂ (· ++ ·) (pathObjects_belowPath (C.drop i))
      (CoherentDiagram.pathObjects_chainPath _))).symm)
  rw [ofFn_eq_before_append_after (fun j => toDual (C.vertices j)) i, List.reverse_append,
    List.reverse_cons, List.append_assoc]
  rfl

/-- A sequence without identities has the objects of the sequence through a chain. -/
theorem exists_pathObjects_eq {x : P} {y : Pᵒᵈ} (p : Quiver.Path (toDual x) y)
    (hp : NoIdentity p) :
    ∃ (m : ℕ) (c : Fin m → P) (h : (∀ i, c i < x) ∧ ∀ i j, i < j → c j < c i),
      pathObjects p = pathObjects (belowPath ⟨x, m, c, h⟩) := by
  by_cases h0 : p.length = 0
  · exact ⟨0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩,
      List.eq_nil_of_length_eq_zero ((length_pathObjects p).trans h0)⟩
  · obtain ⟨m, c, hc, rfl⟩ := exists_chainPath_eq p hp h0
    refine ⟨m + 1, Fin.snoc (α := fun _ => P) c (ofDual y), ⟨fun i => ?_, fun i j h => ?_⟩, ?_⟩
    · induction i using Fin.lastCases with
      | last => simpa using hc.1
      | cast i => simpa using hc.2.1 i
    · induction i using Fin.lastCases with
      | last => exact absurd h (Fin.le_last j).not_gt
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa using hc.2.2.1 i
        | cast j => simpa using hc.2.2.2 i j h
    · refine (CoherentDiagram.pathObjects_chainPath hc).trans
        (Eq.trans ?_ (pathObjects_belowPath _).symm)
      show _ = (List.ofFn fun i => toDual (Fin.snoc (α := fun _ => P) c (ofDual y) i)).reverse
      rw [List.ofFn_succ_last]
      simp

variable {X : Pᵒᵈ → Type} [∀ c, TopologicalSpace (X c)] {base : ∀ c, X c}
  (G : _root_.HomotopyCoherentDiagram X base)

/-- The point of the official homotopy colimit of a cell of a chain. -/
noncomputable def cellPoint (C : ChainBelow P) (t : Fin C.length → I) (a : X (toDual C.top)) :
    (Hocolim G).right :=
  Hocolim.mk G (belowPath C) (fun j => extendSeq t j) a

/-- The point of a cell, by any sequence with the same objects. -/
theorem mk_eq_cellPoint (C : ChainBelow P) {y : Pᵒᵈ} (p : Quiver.Path (toDual C.top) y)
    (hp : pathObjects p = pathObjects (belowPath C)) (T : ℕ → I) (t : Fin C.length → I)
    (hT : ∀ j : Fin C.length, T j = t j) (a : X (toDual C.top)) :
    Hocolim.mk G p (fun j => T j) a = cellPoint G C t a :=
  mk_eq_of_objects_eq G p (belowPath C) hp _ _ (fun j j' h => by
    have hj' : (j' : ℕ) < C.length := j'.2.trans_eq (length_belowPath C)
    rw [h, extendSeq_of_lt t hj']
    exact hT ⟨j', hj'⟩) a

/-- Where a parameter is `0`, the point is moved to the element of the chain. -/
theorem cellPoint_of_zero (C : ChainBelow P) (i : Fin C.length) (t : Fin C.length → I)
    (a : X (toDual C.top)) (ht : t i = 0) :
    cellPoint G C t a = cellPoint G (C.drop i)
      (fun j : Fin (C.length - (i + 1)) => t ⟨i + 1 + j, by omega⟩)
      ((toProofs G).map (C.isChainBetween_take i) (t ∘ Fin.castLE i.isLt.le, a)) := by
  have hlen := CoherentDiagram.length_chainPath (C.isChainBetween_take i)
  obtain ⟨u, p, f, hp⟩ := exists_eq_cons (CoherentDiagram.chainPath (C.isChainBetween_take i))
    (hlen.trans_ne (Nat.succ_ne_zero _))
  have hpi : p.length = i := by
    rw [hp, Quiver.Path.length_cons] at hlen
    omega
  have hobj := pathObjects_belowPath_eq_comp C i
  rw [hp] at hobj
  refine (mk_eq_cellPoint G C _ hobj.symm (extendSeq t) t (fun j => extendSeq_of_lt t j.2)
    a).symm.trans ((Hocolim.mk_zero G p f _ (extendSeq t) a ?_).trans
      (Eq.trans ?_ (mk_eq_cellPoint G (C.drop i) _ rfl
        (fun j => extendSeq t (p.length + 1 + j)) _ (fun j => ?_) _)))
  · rw [hpi, extendSeq_of_lt t i.2]
    exact ht
  · refine congrArg (Hocolim.mk G (belowPath (C.drop i)) _) ?_
    refine G.map_congr_of_eq (t' := extendSeq (t ∘ Fin.castLE i.isLt.le)) hp.symm (fun j hj => ?_)
      rfl
    rw [Quiver.Path.length_cons] at hj
    rw [extendSeq_of_lt _ (by omega), extendSeq_of_lt _ (by omega)]
    rfl
  · have : (j : ℕ) < C.length - (i + 1) := j.2
    rw [hpi, extendSeq_of_lt _ (by omega)]

/-- Where a parameter is `1`, the element of the chain is left out. -/
theorem cellPoint_of_one {x : P} {m : ℕ} {c : Fin (m + 1) → P} (h₁ : ∀ i, c i < x)
    (h₂ : ∀ i j, i < j → c j < c i) (i : Fin (m + 1)) (t : Fin (m + 1) → I) (a : X (toDual x))
    (ht : t i = 1) :
    cellPoint G ⟨x, m + 1, c, h₁, h₂⟩ t a =
      cellPoint G (ChainBelow.removeNth c h₁ h₂ i) (t ∘ i.succAbove) a := by
  let C : ChainBelow P := ⟨x, m + 1, c, h₁, h₂⟩
  have hlen := CoherentDiagram.length_chainPath (C.isChainBetween_take i)
  have hobj := pathObjects_belowPath_eq_comp C i
  have hp' := CoherentDiagram.pathObjects_chainPath (C.isChainBetween_take i)
  have hq := pathObjects_belowPath (C.drop i)
  have hqlen := length_belowPath (C.drop i)
  revert hobj hq hqlen
  generalize belowPath (C.drop i) = q
  intro hobj hq hqlen
  obtain ⟨u, p, f, hp⟩ := exists_eq_cons (CoherentDiagram.chainPath (C.isChainBetween_take i))
    (hlen.trans_ne (Nat.succ_ne_zero _))
  have hpi : p.length = i := by
    rw [hp, Quiver.Path.length_cons] at hlen
    omega
  rw [hp] at hobj hp'
  replace hp' := (List.cons_eq_cons.1 hp').2
  have hobj' : pathObjects (belowPath (ChainBelow.removeNth c h₁ h₂ i)) =
      pathObjects q ++ pathObjects p := by
    refine (pathObjects_belowPath _).trans (Eq.trans ?_ (congrArg₂ (· ++ ·) hq hp').symm)
    rw [← List.reverse_append]
    exact congrArg List.reverse (ofFn_succAbove_eq_append (fun j => toDual (c j)) i)
  have ht' : ∀ j : Fin m, skip i (extendSeq t) j = t (i.succAbove j) := fun j =>
    (skip_apply i (extendSeq t) j).trans (extendSeq_of_lt t (Fin.isLt _))
  have hone : extendSeq t p.length = 1 := by
    rw [hpi, extendSeq_of_lt t i.2]
    exact ht
  by_cases hq0 : q.length = 0
  · have hq' : pathObjects q = [] :=
      List.eq_nil_of_length_eq_zero ((length_pathObjects q).trans hq0)
    have hi : (i : ℕ) = m := by
      have h0 : m + 1 - ((i : ℕ) + 1) = 0 := hqlen.symm.trans hq0
      have h1 : (i : ℕ) < m + 1 := i.2
      omega
    refine (mk_eq_cellPoint G C (p.cons f) ?_ (extendSeq t) t (fun j => extendSeq_of_lt t j.2)
      a).symm.trans ((Hocolim.mk_one_last G p f (extendSeq t) a hone).trans
        (mk_eq_cellPoint G (ChainBelow.removeNth c h₁ h₂ i) p ?_ _ _ (fun j => ?_) a))
    · exact (hobj.trans ((pathObjects_comp _ q).trans (congrArg (· ++ _) hq'))).symm
    · exact (hobj'.trans (congrArg (· ++ pathObjects p) hq')).symm
    · exact (skip_of_lt _ (j.2.trans_eq hi.symm)).symm.trans (ht' j)
  · obtain ⟨v, g, q, rfl⟩ := exists_eq_toPath_comp q hq0
    refine (mk_eq_cellPoint G C _ hobj.symm (extendSeq t) t (fun j => extendSeq_of_lt t j.2)
      a).symm.trans ((Hocolim.mk_one G p f g q (extendSeq t) a hone).trans
        (mk_eq_cellPoint G (ChainBelow.removeNth c h₁ h₂ i) _ (Eq.trans ?_ hobj'.symm) _ _
          (fun j => ?_) a))
    · exact (pathObjects_comp (p.cons (f ≫ g)) q).trans ((List.append_assoc _ [v] _).symm.trans
        (congrArg (· ++ pathObjects p) (pathObjects_comp g.toPath q).symm))
    · rw [hpi]
      exact ht' j

/-- Every point of the official homotopy colimit is the base point or the point of a cell. -/
theorem eq_pt_or_eq_cellPoint (z : (Hocolim G).right) :
    z = (Hocolim G).pt ∨ ∃ C t a, z = cellPoint G C t a := by
  refine Hocolim.induction_on G (motive := fun z => z = _ ∨ ∃ C t a, z = cellPoint G C t a) z
    (Or.inl rfl) fun {x y} p t a => ?_
  rcases Hocolim.exists_reduced G (fun _ => Set.univ) (fun _ _ _ _ => trivial) p t a with
    h | ⟨x', y', p', t', a', hp', -, -, h, -, -⟩
  · exact Or.inl h
  obtain ⟨m, c, hc, hobj⟩ := exists_pathObjects_eq (x := ofDual x') p' hp'
  refine Or.inr ⟨⟨ofDual x', m, c, hc⟩, fun j => extendSeq t' j, a', h.trans ?_⟩
  obtain ⟨T, rfl⟩ := exists_eq_restrict t'
  have hlen : p'.length = m := (length_pathObjects p').symm.trans
    ((congrArg List.length hobj).trans ((length_pathObjects _).trans (length_belowPath _)))
  exact mk_eq_cellPoint G ⟨ofDual x', m, c, hc⟩ p' hobj T _
    (fun j => (extendSeq_restrict T (j.2.trans_eq hlen.symm)).symm) a'

/-- The map from the homotopy colimit of the proofs to the official one: the cell of a chain goes to
the cell of the sequence through it. -/
noncomputable def toHocolim : (toProofs G).Hocolim → (Hocolim G).right :=
  Quot.lift (Sum.elim (fun c => cellPoint G c.1 c.2.1 c.2.2) fun _ => (Hocolim G).pt) (by
    rintro _ _ (⟨x, m, c, h₁, h₂, i, t, a, ht, rfl, rfl⟩ | ⟨C, i, t, a, ht, rfl, rfl⟩ |
      ⟨C, t, rfl, rfl⟩)
    · exact cellPoint_of_one G h₁ h₂ i t a ht
    · exact cellPoint_of_zero G C i t a ht
    · exact Hocolim.mk_base G _ _)

theorem continuous_toHocolim : Continuous (toHocolim G) :=
  continuous_quot_lift _ (continuous_sum_dom.2 ⟨continuous_sigma fun C =>
    (Hocolim.continuous_mk G (belowPath C)).comp
      ((continuous_restrict_extendSeq.comp continuous_fst).prodMk continuous_snd),
    continuous_const⟩)

/-- The point of the cell of a chain goes back to this cell. -/
theorem ofHocolim_cellPoint (C : ChainBelow P) (t : Fin C.length → I) (a : X (toDual C.top)) :
    ofHocolim G (cellPoint G C t a) = cellMap (toProofs G) C (t, a) := by
  have hc : IsChainBetween (C.top : WithBot P) (fun i => (C.vertices i : WithBot P)) ⊥ :=
    ⟨WithBot.bot_lt_coe _, fun i => WithBot.coe_lt_coe.2 (C.lt_top i),
      fun _ => WithBot.bot_lt_coe _, fun i j h => WithBot.coe_lt_coe.2 (C.anti i j h)⟩
  refine (coneCell_apply G (belowPath C) (CoherentDiagram.chainPath hc) ?_ (fun _ _ => rfl)
    a).trans (DFunLike.congr_fun (toProofs_ofProofs_map (cone (toProofs G)) hc) (t, a))
  rw [pathObjects_belowPath, List.map_reverse, List.map_ofFn]
  exact (CoherentDiagram.pathObjects_chainPath hc).symm

/-- **The homotopy colimit of the proofs is the official homotopy colimit.** -/
noncomputable def hocolimHomeomorph : (toProofs G).Hocolim ≃ₜ (Hocolim G).right where
  toFun := toHocolim G
  invFun := ofHocolim G
  left_inv z := by
    rcases z with ⟨C, t, a⟩ | ⟨⟩
    · exact ofHocolim_cellPoint G C t a
    · rfl
  right_inv z := by
    obtain rfl | ⟨C, t, a, rfl⟩ := eq_pt_or_eq_cellPoint G z
    · rfl
    · exact congrArg (toHocolim G) (ofHocolim_cellPoint G C t a)
  continuous_toFun := continuous_toHocolim G
  continuous_invFun := continuous_ofHocolim G

end Cells

/-- **The homotopy colimit of every diagram of the proofs is that of its official diagram**, by a
homeomorphism that keeps the base point. -/
theorem exists_homeomorph_hocolim (D : Canon.LinkHomology.HomotopyCoherentDiagram P) :
    ∃ e : D.Hocolim ≃ₜ (Hocolim (ofProofs D)).right,
      e (Canon.LinkHomology.HomotopyCoherentDiagram.Hocolim.basePoint D) =
        (Hocolim (ofProofs D)).pt := by
  have key : ∀ D' : Canon.LinkHomology.HomotopyCoherentDiagram P, toProofs (ofProofs D) = D' →
      ∃ e : D'.Hocolim ≃ₜ (Hocolim (ofProofs D)).right,
        e (Canon.LinkHomology.HomotopyCoherentDiagram.Hocolim.basePoint D') =
          (Hocolim (ofProofs D)).pt := by
    rintro _ rfl
    exact ⟨hocolimHomeomorph (ofProofs D), rfl⟩
  exact key D (toProofs_ofProofs D)

end Published2.Links.HomotopyColimit
