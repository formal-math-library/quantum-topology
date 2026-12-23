/-
Webs and cycle steps of the local model of two braid-like triangles.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelWebs
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiCycle
import Canon.Lemmas.Logic.Numerals

/-!
# The steps of the local model

Thicknesses on the edges of the model, with those of a state outside, form a web on the pieces
when the model says so, and the walk of a step that fits gives a cycle step between two such webs.

* `GlFoam.DrawnDiagram.modelThickness`, `GlFoam.DrawnDiagram.IsBraidWord.modelWeb`: the webs.
* `GlFoam.DrawnDiagram.edgeWalk`: the pieces along a walk.
* `GlFoam.DrawnDiagram.IsBraidWord.isCycleStep`: the steps.
-/

namespace GlFoam

open BraidModel

attribute [local instance 5000] QuickDecide.forallFin QuickDecide.forallLt QuickDecide.forallMem

namespace BraidModel

/-- The edges at a node are those that end there. -/
theorem mem_edgesAt : ∀ v < 16, ∀ k < 27, k ∈ edgesAt v ↔ source k = v ∨ target k = v := by
  decide

/-- Only edges are at nodes. -/
theorem edgesAt_lt : ∀ v < 16, ∀ k ∈ edgesAt v, k < 27 ∧ (edgesAt v).Nodup := by
  decide

/-- The resolutions are balanced. -/
theorem balanced_stateWeb {s : ℕ} (hs : s < 16) : balanced (stateWeb s) = true := by
  have := isWeb_stateWeb hs
  simp only [isWeb, Bool.and_eq_true] at this
  exact this.1.1.2

/-- A resolution has thin arcs and legs. -/
theorem getD_stateWeb (s : ℕ) {k : ℕ} (hk : k < 27) (h16 : 16 ≤ k) : (stateWeb s).getD k 0 = 1 := by
  simp [stateWeb, List.getD_eq_getElem?_getD, hk, not_lt.2 h16]

end BraidModel

namespace DrawnDiagram

variable (D : DrawnDiagram) (c : Fin 4 → Fin D.numCrossings)

open Classical in
/-- The state with thick edges at the crossings of the word whose bits are in `s` and as `r`
elsewhere. -/
noncomputable def modelState (r : D.State) (s : ℕ) : D.State := fun d =>
  if h : ∃ i, c i = d then
    ⟨min (if hasBit s h.choose.val then 1 else 0) (min (D.leftColour d) (D.rightColour d)),
      by omega⟩
  else r d

open Classical in
/-- The thicknesses that the model gives: `g` on its edges and those of `r` elsewhere. -/
noncomputable def modelThickness (r : D.State) (g : List ℕ) (x : D.Piece) : ℕ :=
  if h : ∃ k < 27, x ∈ D.edgePath c k then g.getD h.choose 0 else D.pieceThickness r x

/-- The pieces along one step of a walk in the model. -/
noncomputable def edgeSteps (e : ℕ × Bool) : List (D.Piece × Bool) :=
  if e.2 then (D.edgePath c e.1).map (·, true) else (D.edgePath c e.1).reverse.map (·, false)

/-- The pieces along a walk in the model. -/
noncomputable def edgeWalk (w : List (ℕ × Bool)) : List (D.Piece × Bool) :=
  w.flatMap (D.edgeSteps c)

variable {D c}

namespace IsBraidWord

variable (h : D.IsBraidWord c) (hD : D.IsUncoloured) (r : D.State)
include h

/-- A piece of an edge has its thickness. -/
theorem modelThickness_edge (g : List ℕ) {k : ℕ} (hk : k < 27) {x : D.Piece}
    (hx : x ∈ D.edgePath c k) : D.modelThickness c r g x = g.getD k 0 := by
  classical
  have hex : ∃ k < 27, x ∈ D.edgePath c k := ⟨k, hk, hx⟩
  rw [modelThickness, dif_pos hex, h.edge_unique hex.choose_spec.1 hk hex.choose_spec.2 hx]

omit h in
/-- A piece on no edge keeps the thickness of the state. -/
theorem modelThickness_outer (g : List ℕ) {x : D.Piece}
    (hx : ∀ k < 27, x ∉ D.edgePath c k) : D.modelThickness c r g x = D.pieceThickness r x :=
  dif_neg fun ⟨k, hk, hm⟩ => hx k hk hm

include hD

/-- A state of the model is thick where its bits say. -/
theorem modelState_apply (s : ℕ) (i : Fin 4) :
    (D.modelState c r s (c i) : ℕ) = if hasBit s i.val then 1 else 0 := by
  have hex : ∃ j, c j = c i := ⟨i, rfl⟩
  simp only [modelState, dif_pos hex, h.injective hex.choose_spec,
    show D.leftColour (c i) = 1 from hD _, show D.rightColour (c i) = 1 from hD _]
  split_ifs <;> rfl

/-- **The thicknesses of a state of the model.** -/
theorem pieceThickness_modelState (s : ℕ) (hs : s < 16) (x : D.Piece) :
    D.pieceThickness (D.modelState c r s) x = D.modelThickness c r (stateWeb s) x := by
  by_cases hx : ∃ k < 27, x ∈ D.edgePath c k
  · obtain ⟨k, hk, hx⟩ := hx
    rw [h.modelThickness_edge r _ hk hx]
    rcases h.mem_edgePath hk hx with ⟨t, ht, rfl⟩ | ⟨hA, n, hn, rfl⟩
    · rw [hD.pieceThickness_inr, h.modelState_apply hD r s t.1]
      have key : ∀ s < 16, ∀ k < 27, ∀ t ∈ slotTable.getD k [],
          (![1, 1, 1 + (if hasBit s t.1.val then 1 else 0),
              1 - (if hasBit s t.1.val then 1 else 0), if hasBit s t.1.val then 1 else 0,
              if hasBit s t.1.val then 1 else 0, 1, 1] : Fin 8 → ℕ) t.2 =
            cell (packedState s) k := by
        decide +kernel
      rw [← unpack_packedState s hs, getD_unpack hk]
      exact key s hs k hk t ht
    · rw [getD_stateWeb s hk hA.1]
      exact (if_pos (D.isPlain_iterate hn)).trans (hD _)
  · simp only [not_exists, not_and] at hx
    rw [modelThickness_outer r _ hx]
    rcases x with e | ⟨d, j⟩
    · exact (D.pieceThickness_inl _ e).trans (D.pieceThickness_inl r e).symm
    · have hd : ∀ i, c i ≠ d := fun i e => by
        subst e
        obtain ⟨k, hk, -, hm⟩ := h.exists_edge i j
        exact hx k hk hm
      rw [hD.pieceThickness_inr, hD.pieceThickness_inr]
      simp only [modelState, dif_neg (not_exists.2 hd)]

omit hD in
/-- The ends of an edge are nodes. -/
theorem exists_edgeRun {k : ℕ} (hk : k < 21) :
    ∃ u w : Fin 16, u.val = source k ∧ w.val = target k ∧
      IsEdgeRun D (D.edgePath c k) (D.modelNode c u) (D.modelNode c w) := by
  have key : ∀ k < 21, source k < 16 ∧ target k < 16 := by decide
  exact ⟨⟨_, (key k hk).1⟩, ⟨_, (key k hk).2⟩, rfl, rfl, h.isEdgeRun hk rfl rfl⟩

omit h hD in
open Classical in
/-- Along an edge the ends telescope. -/
theorem sum_edgeRun {L : List D.Piece} {p q : ℝ × ℝ} (hL : IsEdgeRun D L p q) (z : ℝ × ℝ) :
    (L.map fun x => (if D.pieceHead x = z then (1 : ℤ) else 0) -
      if D.pieceTail x = z then 1 else 0).sum =
      (if q = z then 1 else 0) - if p = z then 1 else 0 := by
  obtain ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hchain, -, -⟩ := hL
  induction L generalizing a with
  | nil => simp at ha
  | cons x L ih =>
    obtain rfl : x = a := Option.some.inj ha
    cases L with
    | nil =>
      obtain rfl : x = b := Option.some.inj hb
      simp
    | cons y L =>
      rw [List.isChain_cons_cons] at hchain
      have := ih (a := y) hchain.2 rfl (by rw [List.getLast?_cons_cons] at hb; exact hb)
      simp only [List.map_cons, List.sum_cons] at this ⊢
      rw [this, hchain.1]
      exact sub_add_sub_cancel' _ _ _

omit hD in
open Classical in
/-- **Flow.**  A change of thickness on edges that is balanced at the nodes keeps the flow. -/
theorem sum_edge_change {g g' : List ℕ} (hg : balanced g = true) (hg' : balanced g' = true)
    (hlegs : ∀ k, 21 ≤ k → k < 27 → g'.getD k 0 = g.getD k 0) (p : ℝ × ℝ) :
    ∑ x, ((D.modelThickness c r g' x : ℤ) - D.modelThickness c r g x) *
      ((if D.pieceHead x = p then 1 else 0) - if D.pieceTail x = p then 1 else 0) = 0 := by
  set F : D.Piece → ℤ := fun x =>
    (if D.pieceHead x = p then 1 else 0) - if D.pieceTail x = p then 1 else 0
  set d : ℕ → ℤ := fun k => (g'.getD k 0 : ℤ) - g.getD k 0
  have hdec : ∀ x, ((D.modelThickness c r g' x : ℤ) - D.modelThickness c r g x) * F x =
      ∑ k ∈ Finset.range 21, d k * if x ∈ D.edgePath c k then F x else 0 := by
    intro x
    by_cases hx : ∃ k < 27, x ∈ D.edgePath c k
    · obtain ⟨k, hk, hx⟩ := hx
      rw [h.modelThickness_edge r _ hk hx, h.modelThickness_edge r _ hk hx]
      by_cases hk' : k < 21
      · rw [Finset.sum_eq_single k, if_pos hx]
        · intro j hj hne
          rw [if_neg fun hm => hne (h.edge_unique (by simp at hj; omega) hk hm hx), mul_zero]
        · simp [hk']
      · rw [Finset.sum_eq_zero, hlegs k (by omega) hk, sub_self, zero_mul]
        intro j hj
        simp only [Finset.mem_range] at hj
        rw [if_neg fun hm => hk' (by rw [← h.edge_unique (by omega) hk hm hx]; exact hj), mul_zero]
    · simp only [not_exists, not_and] at hx
      rw [modelThickness_outer r _ hx, modelThickness_outer r _ hx, sub_self, zero_mul,
        Finset.sum_eq_zero]
      intro j hj
      simp only [Finset.mem_range] at hj
      rw [if_neg (hx j (by omega)), mul_zero]
  change ∑ x, ((D.modelThickness c r g' x : ℤ) - D.modelThickness c r g x) * F x = 0
  rw [Finset.sum_congr rfl fun x _ => hdec x, Finset.sum_comm]
  have hpath : ∀ k < 21, ∑ x, (if x ∈ D.edgePath c k then F x else 0) =
      ((D.edgePath c k).map F).sum := by
    intro k hk
    rw [← Finset.sum_filter, ← List.sum_toFinset _ (h.nodup_edgePath (by omega))]
    exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl
  simp only [← Finset.mul_sum]
  by_cases hp : ∃ v, D.modelNode c v = p
  · obtain ⟨v, rfl⟩ := hp
    have hterm : ∀ k ∈ Finset.range 21,
        d k * ∑ x, (if x ∈ D.edgePath c k then F x else 0) =
          d k * ((if target k = v.val then 1 else 0) - if source k = v.val then 1 else 0) := by
      intro k hk
      simp only [Finset.mem_range] at hk
      obtain ⟨u, w, hu, hw, hrun⟩ := h.exists_edgeRun hk
      rw [hpath k hk, sum_edgeRun hrun, ← hu, ← hw]
      simp only [h.modelNode_injective.eq_iff, Fin.ext_iff]
    rw [Finset.sum_congr rfl hterm]
    have hbal : ∀ f : List ℕ, balanced f = true →
        ∑ k ∈ Finset.range 27, (f.getD k 0 : ℤ) *
          ((if target k = v.val then 1 else 0) - if source k = v.val then 1 else 0) = 0 := by
      intro f hf
      have hv := List.all_eq_true.1 hf v.val (List.mem_range.2 v.isLt)
      rw [beq_iff_eq] at hv
      have hset : ∀ e : ℕ → ℕ, (∀ k < 27, e k = v.val → k ∈ edgesAt v.val) →
          ∑ k ∈ Finset.range 27, (if e k = v.val then f.getD k 0 else 0) =
            (((edgesAt v.val).filter (e · == v.val)).map (f.getD · 0)).sum := by
        intro e he
        rw [← Finset.sum_filter, ← List.sum_toFinset _
          (List.Nodup.filter _ (by
            have hmem : ∃ k, k ∈ edgesAt v.val :=
              ⟨_, List.mem_of_mem_head? (a := (edgesAt v.val).headD 0) (by
                have : ∀ v : Fin 16, (edgesAt v.val).head? = some ((edgesAt v.val).headD 0) := by
                  decide
                rw [this v]; rfl)⟩
            obtain ⟨k, hk⟩ := hmem
            exact (edgesAt_lt v.val v.isLt k hk).2))]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
          beq_iff_eq]
        exact ⟨fun ⟨hk, hek⟩ => ⟨he k hk hek, hek⟩,
          fun ⟨hk, hek⟩ => ⟨(edgesAt_lt v.val v.isLt k hk).1, hek⟩⟩
      rw [← hset target fun k hk e => (mem_edgesAt _ v.isLt k hk).2 (Or.inr e),
        ← hset source fun k hk e => (mem_edgesAt _ v.isLt k hk).2 (Or.inl e)] at hv
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, sub_eq_zero]
      exact_mod_cast hv
    have h0 := hbal g hg
    have h1 := hbal g' hg'
    have hzero : ∀ k ∈ Finset.range 27, k ∉ Finset.range 21 →
        d k * ((if target k = v.val then 1 else 0) - if source k = v.val then 1 else 0) = 0 := by
      intro k hk hk'
      simp only [Finset.mem_range] at hk hk'
      rw [show d k = 0 by simp only [d, hlegs k (by omega) hk, sub_self], zero_mul]
    rw [Finset.sum_subset (Finset.range_mono (by norm_num : 21 ≤ 27)) hzero]
    simp only [d, sub_mul, Finset.sum_sub_distrib, h0, h1, sub_self]
  · refine Finset.sum_eq_zero fun k hk => ?_
    simp only [Finset.mem_range] at hk
    obtain ⟨u, w, -, -, hrun⟩ := h.exists_edgeRun hk
    rw [hpath k hk, sum_edgeRun hrun, if_neg fun e => hp ⟨w, e⟩, if_neg fun e => hp ⟨u, e⟩,
      sub_self, mul_zero]

omit h hD in
/-- A web of the model has a state that holds it, thin legs and balance. -/
theorem isWeb_spec {g : List ℕ} (hg : isWeb g = true) : g.length = 27 ∧ balanced g = true ∧
    (∀ k, 21 ≤ k → k < 27 → g.getD k 0 = 1) ∧
    ∃ s < 16, ∀ k < 27, g.getD k 0 ≠ 0 → (stateWeb s).getD k 0 ≠ 0 := by
  simp only [isWeb, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    List.any_eq_true, Bool.or_eq_true, bne_iff_ne] at hg
  obtain ⟨⟨⟨hlen, hb⟩, hl⟩, s, hs, hS⟩ := hg
  refine ⟨hlen, hb, fun k h₁ h₂ => ?_, s, hs, fun k hk hne => (hS k hk).resolve_left hne⟩
  simpa [show 21 + (k - 21) = k by omega] using hl (k - 21) (by omega)

/-- **The webs.** -/
theorem isThinning_model {g : List ℕ} (hg : isWeb g = true) :
    ∃ s, D.IsThinning (D.modelState c r s) (D.modelThickness c r g) := by
  classical
  obtain ⟨-, hb, hl, s, hs, hS⟩ := isWeb_spec hg
  refine ⟨s, fun x hx => ?_, fun p => ?_⟩
  · rw [h.pieceThickness_modelState hD r s hs] at hx
    by_cases hm : ∃ k < 27, x ∈ D.edgePath c k
    · obtain ⟨k, hk, hm⟩ := hm
      rw [h.modelThickness_edge r _ hk hm] at hx ⊢
      by_contra hne
      exact hS k hk hne hx
    · simp only [not_exists, not_and] at hm
      rwa [modelThickness_outer r _ hm] at hx ⊢
  · have hbase := (D.isThinning_pieceThickness (D.modelState c r s)).flow p
    simp only [h.pieceThickness_modelState hD r s hs] at hbase
    have hdiff := h.sum_edge_change r (balanced_stateWeb hs) hb (fun k h₁ h₂ => by
      rw [hl k h₁ h₂, getD_stateWeb s h₂ (by omega)]) p
    simp only [sub_mul, Finset.sum_sub_distrib, hbase, sub_zero] at hdiff
    exact hdiff

/-- The web of thicknesses on the edges. -/
noncomputable def modelWeb {g : List ℕ} (hg : isWeb g = true) : PlaneWeb :=
  D.pieceWeb (h.isThinning_model hD r hg).choose_spec

omit hD in
/-- No piece is twice in a walk without repeated edges. -/
theorem nodup_edgeWalk {w : List (ℕ × Bool)} (hw : ∀ e ∈ w, e.1 < 21)
    (hnd : (w.map Prod.fst).Nodup) : ((D.edgeWalk c w).map Prod.fst).Nodup := by
  induction w with
  | nil => simp [edgeWalk]
  | cons e w ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hfst : ∀ f : ℕ × Bool, ∀ x, x ∈ (D.edgeSteps c f).map Prod.fst ↔
        x ∈ D.edgePath c f.1 := by
      rintro ⟨k, b⟩ x
      cases b <;> simp [edgeSteps, Function.comp_def]
    simp only [edgeWalk, List.flatMap_cons, List.map_append, List.nodup_append]
    refine ⟨?_, ih (fun f hf => hw f (List.mem_cons_of_mem _ hf)) hnd.2, ?_⟩
    · obtain ⟨k, b⟩ := e
      have := hw (k, b) List.mem_cons_self
      cases b <;> simp [edgeSteps, Function.comp_def, h.nodup_edgePath (k := k) (by omega)]
    · intro a ha b hb hab
      subst hab
      simp only [List.map_flatMap, List.mem_flatMap] at hb
      obtain ⟨f, hf, hb⟩ := hb
      have he := h.edge_unique (by have := hw e List.mem_cons_self; omega)
        (by have := hw f (List.mem_cons_of_mem _ hf); omega) ((hfst e a).1 ha) ((hfst f a).1 hb)
      exact hnd.1 (List.mem_map.2 ⟨f, hf, he.symm⟩)

variable {S : D.Piece → Prop} {left : Bool}

omit hD in
/-- An edge has clear corners inside. -/
theorem isChain_edgeSteps (hS : ∀ z, S z → D.IsValidPiece z) {e : ℕ × Bool} (he : e.1 < 21) :
    (D.edgeSteps c e).IsChain fun a b => D.IsClearCorner S left a b := by
  obtain ⟨u, w, -, -, hrun⟩ := h.exists_edgeRun he
  have key : ∀ left', (D.edgePath c e.1).IsChain fun a b =>
      D.IsClearCorner S left' (a, true) (b, true) := by
    intro left'
    rw [List.isChain_iff_getElem]
    intro i hi
    have hlink := (List.isChain_iff_getElem.1 hrun.chain) i hi
    obtain ⟨f, hf⟩ := hrun.inner (D.edgePath c e.1)[i] (by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp; omega, List.getElem_dropLast _⟩)
    exact isClearCorner_head hS (hrun.valid _ (List.getElem_mem _))
      (hrun.valid _ (List.getElem_mem _)) hf (hlink ▸ hf)
  obtain ⟨k, b⟩ := e
  cases b
  · simp only [edgeSteps, if_false, Bool.false_eq_true, List.isChain_map]
    refine List.isChain_reverse.2 ((key (!left)).imp fun a b hab => ?_)
    simpa using hab.reverse
  · simp only [edgeSteps, if_true, List.isChain_map]
    exact key left

omit hD in
/-- The first and the last piece of a step of a walk, at its nodes. -/
theorem edgeSteps_ends {e : ℕ × Bool} (he : e.1 < 21) :
    (∀ v : Fin 16, v.val = stepFrom e →
      ∃ x, (D.edgeSteps c e).head? = some x ∧
        x.1 = .inr (c (nodeCrossing v), slotAt (nodeCrossing v) e.1) ∧
        D.stepStart x = D.modelNode c v ∧ D.stepEnd x = D.edgeFar c v e.1) ∧
    ∀ v : Fin 16, v.val = stepTo e →
      ∃ x, (D.edgeSteps c e).getLast? = some x ∧
        x.1 = .inr (c (nodeCrossing v), slotAt (nodeCrossing v) e.1) ∧
        D.stepEnd x = D.modelNode c v ∧ D.stepStart x = D.edgeFar c v e.1 := by
  obtain ⟨e₁, e₂⟩ := h.edgePath_ends e.1 (by omega)
  have key : ∀ k < 21, ∀ v : Fin 16,
      (v.val = source k → (endSlots k).1 = (nodeCrossing v, slotAt (nodeCrossing v) k) ∧
        ladderSource (endSlots k).1.2 = nodePlace v ∧
        ladderTarget (endSlots k).1.2 = ladderOther (nodePlace v) (slotAt (nodeCrossing v) k)) ∧
      (v.val = target k → (endSlots k).2 = (nodeCrossing v, slotAt (nodeCrossing v) k) ∧
        ladderTarget (endSlots k).2.2 = nodePlace v ∧
        ladderSource (endSlots k).2.2 = ladderOther (nodePlace v) (slotAt (nodeCrossing v) k)) := by
    decide +kernel
  obtain ⟨k, b⟩ := e
  cases b <;> constructor <;> intro v hv
  · obtain ⟨f, g, g'⟩ := (key k he v).2 hv
    refine ⟨(.inr (c (endSlots k).2.1, (endSlots k).2.2), false), by simp [edgeSteps, e₂],
      ?_, ?_, ?_⟩
    all_goals rw [f] at g g' ⊢
    all_goals simp [stepStart, stepEnd, pieceHead, pieceTail, modelNode, edgeFar, g, g']
  · obtain ⟨f, g, g'⟩ := (key k he v).1 hv
    refine ⟨(.inr (c (endSlots k).1.1, (endSlots k).1.2), false), by simp [edgeSteps, e₁],
      ?_, ?_, ?_⟩
    all_goals rw [f] at g g' ⊢
    all_goals simp [stepStart, stepEnd, pieceHead, pieceTail, modelNode, edgeFar, g, g']
  · obtain ⟨f, g, g'⟩ := (key k he v).1 hv
    refine ⟨(.inr (c (endSlots k).1.1, (endSlots k).1.2), true), by simp [edgeSteps, e₁],
      ?_, ?_, ?_⟩
    all_goals rw [f] at g g' ⊢
    all_goals simp [stepStart, stepEnd, pieceHead, pieceTail, modelNode, edgeFar, g, g']
  · obtain ⟨f, g, g'⟩ := (key k he v).2 hv
    refine ⟨(.inr (c (endSlots k).2.1, (endSlots k).2.2), true), by simp [edgeSteps, e₂],
      ?_, ?_, ?_⟩
    all_goals rw [f] at g g' ⊢
    all_goals simp [stepStart, stepEnd, pieceHead, pieceTail, modelNode, edgeFar, g, g']

omit hD in
/-- A corner that fits is clear. -/
theorem isClearCorner_of_fits {g g' : List ℕ} {x x' : ℕ × Bool} (hx : x.1 < 21) (hx' : x'.1 < 21)
    (hfit : cornerFits g g' left x x' = true) :
    ∀ a ∈ (D.edgeSteps c x).getLast?, ∀ b ∈ (D.edgeSteps c x').head?,
      D.IsClearCorner
        (fun z => D.modelThickness c r g z ≠ 0 ∨ D.modelThickness c r g' z ≠ 0) left a b := by
  simp only [cornerFits, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
    Bool.or_eq_true, List.all_eq_true] at hfit
  obtain ⟨⟨⟨hto, hlt⟩, hne⟩, hthird⟩ := hfit
  set v : Fin 16 := ⟨stepTo x, hlt⟩ with hv
  obtain ⟨a, ha, ha₁, ha₂, ha₃⟩ := (h.edgeSteps_ends hx).2 v rfl
  obtain ⟨b, hb, hb₁, hb₂, hb₃⟩ := (h.edgeSteps_ends hx').1 v hto
  rw [ha, hb]
  simp only [Option.mem_def, Option.some.injEq, forall_eq']
  refine ⟨ha₂.trans hb₂.symm, fun z hz q hq hza hzb => ?_⟩
  rw [hb₂] at hq ⊢
  rw [hb₃, ha₃]
  have hzv : D.pieceTail z = D.modelNode c v ∨ D.pieceHead z = D.modelNode c v :=
    (Sym2.eq_iff.1 hq).imp (·.1) (·.2)
  obtain ⟨j, rfl, hj⟩ := IsBraidWord.piece_at_node hzv
  obtain ⟨k, hk, hkv, hzk⟩ := h.exists_edgeAt hzv
  have hslot : j = slotAt (nodeCrossing v) k := by
    obtain ⟨k', hk', hs, hm⟩ := h.exists_edge (nodeCrossing v) j
    rw [h.edge_unique hk hk' hzk hm]
    have key : ∀ k < 27, ∀ s ∈ slotTable.getD k [], s.2 = slotAt s.1 k := by decide +kernel
    exact key k' hk' _ hs
  subst hslot
  have hkx : k ≠ x.1 := fun e => hza (by rw [ha₁, e])
  have hkx' : k ≠ x'.1 := fun e => hzb (by rw [hb₁, e])
  have hother : q = D.edgeFar c v k := by
    rcases Sym2.eq_iff.1 hq with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
      simp only [pieceTail, pieceHead, Sum.elim_inr, modelNode] at e₁ e₂
    · rw [← e₂, edgeFar, ladderOther, if_pos (D.node_injective _ e₁)]
    · have := D.node_injective _ e₂
      rw [← e₁, edgeFar, ladderOther, if_neg fun e => ?_]
      revert this e
      generalize slotAt (nodeCrossing v) k = j
      generalize nodePlace v = n
      rintro rfl e
      fin_cases j <;> simp [ladderSource, ladderTarget] at e
  have hturn := hthird.resolve_left fun hall => by
    rcases hall k hkv with (e | e) | ⟨e₁, e₂⟩
    · exact hkx e
    · exact hkx' e
    · rw [h.modelThickness_edge r _ hk hzk, h.modelThickness_edge r _ hk hzk] at hz
      exact hz.elim (fun e => e e₁) fun e => e e₂
  have hrot : ∀ (v : Fin 16) (a b k : ℕ), follows v.val a b = true → k ∈ edgesAt v.val →
      k ≠ a → k ≠ b →
      edgesAt v.val = [a, b, k] ∨ edgesAt v.val = [b, k, a] ∨ edgesAt v.val = [k, a, b] := by
    intro v a b k hab hk hka hkb
    obtain ⟨s, t, u, e⟩ : ∃ s t u, edgesAt v.val = [s, t, u] := by
      have key : ∀ v : Fin 16, edgesAt v.val = [(edgesAt v.val).getD 0 0,
          (edgesAt v.val).getD 1 0, (edgesAt v.val).getD 2 0] := by decide
      exact ⟨_, _, _, key v⟩
    simp only [follows, e, List.tail_cons, List.take_succ_cons, List.take_zero, List.cons_append,
      List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.contains_iff_mem,
      List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hab hk
    rw [e]
    simp only [List.cons.injEq, and_true]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hk with rfl | rfl | rfl <;> simp_all
  rw [hother]
  have hlist : ∀ a b, follows v.val a b = true → k ≠ a → k ≠ b →
      TurnsLeft (D.edgeFar c v a - D.modelNode c v) (D.edgeFar c v b - D.modelNode c v)
        (D.edgeFar c v k - D.modelNode c v) := by
    intro a b hab hka hkb
    rcases hrot v a b k hab hkv hka hkb with e | e | e
    exacts [turnsLeft_modelNode v e, (turnsLeft_modelNode v e).rotate.rotate,
      (turnsLeft_modelNode v e).rotate]
  cases left
  · simp only [Bool.false_eq_true, if_false] at hturn ⊢
    exact hlist _ _ hturn hkx hkx'
  · simp only [if_true] at hturn ⊢
    exact hlist _ _ hturn hkx' hkx

omit h hD in
/-- The conditions on a step that fits. -/
theorem fits_spec {s : Step} {g : List ℕ} (hs : s.fits g = true) :
    s.walk ≠ [] ∧ 0 < s.m ∧ (s.walk.map Prod.fst).Nodup ∧
      (∀ x ∈ s.walk, x.1 < 21 ∧ (x.2 = false → s.m ≤ g.getD x.1 0)) ∧
      (s.walk ++ s.walk.take 1).IsChain (fun a b => cornerFits g (s.web g) s.left a b = true) ∧
      isWeb (s.web g) = true := by
  simp only [Step.fits, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩ := hs
  refine ⟨h₁, h₂, h₃, fun x hx => ⟨(h₄ x hx).1, fun e => (h₄ x hx).2.resolve_left (by simp [e])⟩,
    ?_, h₆⟩
  rw [List.isChain_iff_getElem]
  intro i hi
  refine h₅ (_, _) ?_
  rw [List.mem_iff_getElem]
  refine ⟨i, by simp only [List.length_zip, List.length_tail]; omega, ?_⟩
  simp only [List.getElem_zip, List.getElem_tail]

omit hD in
/-- A walk of pieces is not empty. -/
theorem edgeWalk_ne_nil {w : List (ℕ × Bool)} (hw : w ≠ []) (hlt : ∀ e ∈ w, e.1 < 21) :
    D.edgeWalk c w ≠ [] := by
  obtain ⟨e, w, rfl⟩ := List.exists_cons_of_ne_nil hw
  obtain ⟨u, v, -, -, hrun⟩ := h.exists_edgeRun (hlt e List.mem_cons_self)
  obtain ⟨x, hx, -⟩ := hrun.first
  have hne : D.edgePath c e.1 ≠ [] := fun e' => by simp [e'] at hx
  obtain ⟨k, b⟩ := e
  cases b <;> simp [edgeWalk, edgeSteps, hne]

omit hD in
/-- The thicknesses after a step are those before plus the flow of its walk. -/
theorem modelThickness_web {s : Step} {g : List ℕ} (hg : isWeb g = true) (hs : s.fits g = true)
    [NeZero (D.edgeWalk c s.walk).length] (x : D.Piece) :
    (D.modelThickness c r (s.web g) x : ℤ) =
      D.modelThickness c r g x + s.m * D.walkFlow (D.edgeWalk c s.walk).get x := by
  classical
  obtain ⟨-, -, hnd, hw, -, -⟩ := fits_spec hs
  have hlen := (isWeb_spec hg).1
  have hpn := h.nodup_edgeWalk (fun e he => (hw e he).1) hnd
  have hinj : Function.Injective fun j => ((D.edgeWalk c s.walk).get j).1 := fun i j e =>
    Fin.ext ((hpn.getElem_inj_iff (hi := by simp) (hj := by simp)).1 (by simpa using e))
  have hmem : ∀ k b, ((k, b) ∈ s.walk ∧ x ∈ D.edgePath c k) →
      ∃ j, (D.edgeWalk c s.walk).get j = (x, b) := by
    rintro k b ⟨hkb, hxk⟩
    refine List.get_of_mem ?_
    simp only [edgeWalk, List.mem_flatMap]
    exact ⟨(k, b), hkb, by cases b <;> simp [edgeSteps, hxk]⟩
  by_cases hx : ∃ k < 27, x ∈ D.edgePath c k
  · obtain ⟨k, hk, hxk⟩ := hx
    rw [h.modelThickness_edge r _ hk hxk, h.modelThickness_edge r _ hk hxk]
    have hget : (s.web g).getD k 0 = if s.walk.contains (k, true) then g.getD k 0 + s.m
        else if s.walk.contains (k, false) then g.getD k 0 - s.m else g.getD k 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [Step.web, hk])]
      simp [Step.web]
    rw [hget]
    by_cases ht : (k, true) ∈ s.walk
    · obtain ⟨j, hj⟩ := hmem k true ⟨ht, hxk⟩
      have := D.walkFlow_apply hinj j
      rw [hj] at this
      simp only [List.contains_iff_mem, ht, if_true, this, cond_true, mul_one]
      push_cast
      exact rfl
    · by_cases hf : (k, false) ∈ s.walk
      · obtain ⟨j, hj⟩ := hmem k false ⟨hf, hxk⟩
        have := D.walkFlow_apply hinj j
        rw [hj] at this
        simp only [List.contains_iff_mem, ht, if_false, hf, if_true, this, cond_false,
          Nat.cast_sub ((hw _ hf).2 rfl)]
        ring
      · simp only [List.contains_iff_mem, ht, hf, if_false]
        rw [D.walkFlow_of_notMem, mul_zero, add_zero]
        intro j hj
        have hm := List.get_mem (D.edgeWalk c s.walk) j
        generalize (D.edgeWalk c s.walk).get j = z at hm hj
        simp only [edgeWalk, List.mem_flatMap] at hm
        obtain ⟨⟨k', b⟩, hk', hm⟩ := hm
        have hxk' : x ∈ D.edgePath c k' := by
          cases b <;>
            simp only [edgeSteps, Bool.false_eq_true, if_false, if_true, List.mem_map,
              List.mem_reverse] at hm <;>
            obtain ⟨a, ha, rfl⟩ := hm <;> exact hj ▸ ha
        obtain rfl := h.edge_unique hk (by have := (hw _ hk').1; simp at this; omega) hxk hxk'
        cases b
        exacts [hf hk', ht hk']
  · simp only [not_exists, not_and] at hx
    rw [modelThickness_outer r _ hx, modelThickness_outer r _ hx, D.walkFlow_of_notMem, mul_zero,
      add_zero]
    intro j hj
    have hm := List.get_mem (D.edgeWalk c s.walk) j
    generalize (D.edgeWalk c s.walk).get j = z at hm hj
    simp only [edgeWalk, List.mem_flatMap] at hm
    obtain ⟨⟨k', b⟩, hk', hm⟩ := hm
    refine hx k' (by have := (hw _ hk').1; simp at this; omega) ?_
    cases b <;>
            simp only [edgeSteps, Bool.false_eq_true, if_false, if_true, List.mem_map,
              List.mem_reverse] at hm <;>
            obtain ⟨a, ha, rfl⟩ := hm <;> exact hj ▸ ha

/-- **The corners of a walk that fits are clear**, where a web at either end is present. -/
theorem isClearCorner_edgeWalk {s : Step} {g : List ℕ} (hg : isWeb g = true)
    (hs : s.fits g = true) (hg' : isWeb (s.web g) = true)
    [NeZero (D.edgeWalk c s.walk).length] (j : Fin (D.edgeWalk c s.walk).length) :
    D.IsClearCorner (fun z => D.modelThickness c r g z ≠ 0 ∨ D.modelThickness c r (s.web g) z ≠ 0)
      s.left ((D.edgeWalk c s.walk).get j) ((D.edgeWalk c s.walk).get (j + 1)) := by
  classical
  obtain ⟨hne, -, -, hw, hchain, -⟩ := fits_spec hs
  have t := (h.isThinning_model hD r hg).choose_spec
  have t' := (h.isThinning_model hD r hg').choose_spec
  let S : D.Piece → Prop := fun z =>
    D.modelThickness c r g z ≠ 0 ∨ D.modelThickness c r (s.web g) z ≠ 0
  have hS : ∀ z, S z → D.IsValidPiece z := fun z hz => hz.elim
    (fun e => D.isValidPiece_of_present fun e' => e (t.vanish z e'))
    fun e => D.isValidPiece_of_present fun e' => e (t'.vanish z e')
  have hnil : ∀ e ∈ s.walk, D.edgeSteps c e ≠ [] := fun e he h0 => by
    have := h.edgeWalk_ne_nil (w := [e]) (by simp) (fun f hf => by
      rw [List.mem_singleton.1 hf]; exact (hw e he).1)
    exact this (by simp [edgeWalk, h0])
  have hall : ∀ l ∈ (s.walk ++ s.walk.take 1).map (D.edgeSteps c),
      l ≠ [] ∧ l.IsChain fun a b => D.IsClearCorner S s.left a b := by
    intro l hl
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
    have he' : e ∈ s.walk := (List.mem_append.1 he).elim id List.mem_of_mem_take
    exact ⟨hnil e he', h.isChain_edgeSteps hS (hw e he').1⟩
  have hflat : ((s.walk ++ s.walk.take 1).map (D.edgeSteps c)).flatten.IsChain
      fun a b => D.IsClearCorner S s.left a b := by
    rw [List.isChain_flatten fun h0 => (hall [] h0).1 rfl]
    refine ⟨fun l hl => (hall l hl).2, (List.isChain_map _).2 ?_⟩
    refine List.isChain_iff_getElem.2 fun i hi => ?_
    have hlt : ∀ e ∈ s.walk ++ s.walk.take 1, e.1 < 21 := fun e he =>
      (hw e ((List.mem_append.1 he).elim id List.mem_of_mem_take)).1
    exact h.isClearCorner_of_fits r (hlt _ (List.getElem_mem _)) (hlt _ (List.getElem_mem _))
      ((List.isChain_iff_getElem.1 hchain) i hi)
  rw [List.map_append, List.flatten_append, List.isChain_append] at hflat
  obtain ⟨h₁, -, h₂⟩ := hflat
  refine rel_get_of_isChain (R := fun a b => D.IsClearCorner S s.left a b)
    (by simpa [edgeWalk, List.flatMap] using h₁) (fun a ha b hb => ?_) j
  refine h₂ a (by simpa [edgeWalk, List.flatMap] using ha) b ?_
  obtain ⟨e, w, he⟩ := List.exists_cons_of_ne_nil hne
  have hne' := hnil e (by rw [he]; exact List.mem_cons_self)
  simp only [edgeWalk, he, List.flatMap_cons, List.take_succ_cons, List.take_zero,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.head?_append_of_ne_nil _ hne'] at hb ⊢
  exact hb

/-- **The steps.**  A step that fits is a cycle step round the pieces of its walk. -/
theorem isCycleStep {s : Step} {g : List ℕ} (hg : isWeb g = true) (hs : s.fits g = true)
    (hg' : isWeb (s.web g) = true) [NeZero (D.edgeWalk c s.walk).length] :
    IsCycleStep (h.modelWeb hD r hg) (h.modelWeb hD r hg') s.m
      (fun j => D.stepStart ((D.edgeWalk c s.walk).get j)) s.left := by
  classical
  obtain ⟨-, hm, hnd, hw, -, -⟩ := fits_spec hs
  have t := (h.isThinning_model hD r hg).choose_spec
  have t' := (h.isThinning_model hD r hg').choose_spec
  let S : D.Piece → Prop := fun z =>
    D.modelThickness c r g z ≠ 0 ∨ D.modelThickness c r (s.web g) z ≠ 0
  have hS : ∀ z, S z → D.IsValidPiece z := fun z hz => hz.elim
    (fun e => D.isValidPiece_of_present fun e' => e (t.vanish z e'))
    fun e => D.isValidPiece_of_present fun e' => e (t'.vanish z e')
  have hpn := h.nodup_edgeWalk (fun e he => (hw e he).1) hnd
  have hinj : Function.Injective fun j => ((D.edgeWalk c s.walk).get j).1 := fun i j e =>
    Fin.ext ((hpn.getElem_inj_iff (hi := by simp) (hj := by simp)).1 (by simpa using e))
  have hflow := h.modelThickness_web r hg hs
  refine D.isCycleStep_walk t t' (S := S) (fun x => id) hS hm (fun j => ?_) hinj hflow ?_
  · have e := hflow ((D.edgeWalk c s.walk).get j).1
    rw [D.walkFlow_apply hinj j] at e
    by_contra h0
    simp only [S, not_or, not_not] at h0
    rw [h0.1, h0.2] at e
    cases hb : ((D.edgeWalk c s.walk).get j).2 <;> rw [hb] at e <;> simp at e <;> omega
  · exact h.isClearCorner_edgeWalk hD r hg hs hg'

end IsBraidWord

end DrawnDiagram

end GlFoam
