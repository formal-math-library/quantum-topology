/-
The surfaces of a coloured step round a local walk.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepMonochrome
import Canon.Lemmas.LinkPoly.FoamEvaluation.LocalWalkColours

/-!
# Surfaces of steps round local walks

The pigments are constant along the plain runs of a local walk, so the legs at which a pigment,
or the difference of two, changes lie between consecutive steps of the walk.  Twice the Euler
characteristic of the surfaces of the step is therefore two less the changes of a finite list,
read off the pigments at the pieces of the ladders.

* `GlFoam.cyclicChanges`: the changes round a cyclic list.
* `GlFoam.LocalStep.pigmentTurn`: the signed presence of a pigment along a step.
* `GlFoam.DrawnDiagram.two_mul_eulerChar_monochrome_localWalk`,
  `GlFoam.DrawnDiagram.two_mul_eulerChar_bichrome_localWalk`: the surfaces.
-/

namespace GlFoam

open Triangulation

variable {α β : Type*} [DecidableEq α]

/-- The changes along a list that follows `a`. -/
def changesFrom : α → List α → ℕ
  | _, [] => 0
  | a, b :: l => (if a ≠ b then 1 else 0) + changesFrom b l

/-- The changes round a cyclic list. -/
def cyclicChanges (l : List α) : ℕ :=
  match l.getLast? with
  | none => 0
  | some a => changesFrom a l

/-- A block of one value counts as that value. -/
theorem changesFrom_append_const (a b : α) (l rest : List α) (hl : ∀ x ∈ l, x = b) (hne : l ≠ []) :
    changesFrom a (l ++ rest) = (if a ≠ b then 1 else 0) + changesFrom b rest := by
  induction l generalizing a with
  | nil => exact absurd rfl hne
  | cons x l ih =>
    obtain rfl := hl x List.mem_cons_self
    rcases eq_or_ne l [] with rfl | hl'
    · rfl
    · simp only [List.cons_append, changesFrom]
      rw [ih x (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hl', if_neg (not_not.2 rfl), zero_add]

/-- Blocks of one value each count as their values. -/
theorem cyclicChanges_flatMap (g : β → List α) (v : β → α) (L : List β)
    (hne : ∀ x ∈ L, g x ≠ []) (hconst : ∀ x ∈ L, ∀ y ∈ g x, y = v x) :
    cyclicChanges (L.flatMap g) = cyclicChanges (L.map v) := by
  have key : ∀ (L : List β), (∀ x ∈ L, g x ≠ []) → (∀ x ∈ L, ∀ y ∈ g x, y = v x) →
      ∀ a, changesFrom a (L.flatMap g) = changesFrom a (L.map v) := by
    intro L
    induction L with
    | nil => exact fun _ _ _ => rfl
    | cons x L ih =>
      intro hne hconst a
      simp only [List.flatMap_cons, List.map_cons]
      rw [changesFrom_append_const a (v x) _ _ (hconst x List.mem_cons_self)
          (hne x List.mem_cons_self), changesFrom,
        ih (fun y hy => hne y (List.mem_cons_of_mem _ hy))
          (fun y hy => hconst y (List.mem_cons_of_mem _ hy))]
  rcases L.eq_nil_or_concat with rfl | ⟨L₀, b, rfl⟩
  · rfl
  · obtain ⟨z, hz⟩ : ∃ z, (g b).getLast? = some z :=
      ⟨_, List.getLast?_eq_some_getLast (hne b (by simp))⟩
    have hlast : ((L₀.concat b).flatMap g).getLast? = some (v b) := by
      rw [List.concat_eq_append, List.flatMap_append, List.flatMap_singleton,
        List.getLast?_append, hz]
      exact congrArg some (hconst b (by simp) z (List.mem_of_mem_getLast? hz))
    have hlast' : ((L₀.concat b).map v).getLast? = some (v b) := by simp
    simp only [cyclicChanges, hlast, hlast', key _ hne hconst]

/-- The changes round the cycle of the values of a function. -/
theorem card_changes_eq_cyclicChanges {n : ℕ} [NeZero n] (F : Fin n → α) :
    (Finset.univ.filter fun k => F (k - 1) ≠ F k).card = cyclicChanges (List.ofFn F) := by
  have key : ∀ (n : ℕ) (F : Fin n → α) (a : α), changesFrom a (List.ofFn F) =
      ∑ k : Fin n, if (Fin.cons a F : Fin (n + 1) → α) k.castSucc ≠ F k then 1 else 0 := by
    intro n
    induction n with
    | zero => intro F a; rfl
    | succ n ih =>
      intro F a
      rw [List.ofFn_succ, changesFrom, ih, Fin.sum_univ_succ]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
      rw [Fin.castSucc_succ, Fin.cons_succ]
      refine if_congr (not_congr ?_) rfl rfl
      generalize k.castSucc = l
      cases l using Fin.cases <;> simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
  have hlast : (List.ofFn F).getLast? = some (F (Fin.last m)) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
    simp [Fin.last]
  rw [Finset.card_filter, cyclicChanges, hlast]
  show _ = changesFrom (F (Fin.last m)) (List.ofFn F)
  rw [key]
  refine Finset.sum_congr rfl fun k _ => if_congr (not_congr (Eq.congr_left ?_)) rfl rfl
  cases k using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, Fin.cons_zero, zero_sub]
    exact congrArg F (Fin.ext (by simp [Fin.coe_neg_one]))
  | succ k => rw [Fin.castSucc_succ, Fin.cons_succ, ← Fin.coeSucc_eq_succ, add_sub_cancel_right]

namespace LocalStep

/-- The signed presence of a pigment along a step, from the pigments at the pieces. -/
def pigmentTurn {ι : Type*} {N : ℕ} (κ : ι → Fin 8 → Finset (Fin N)) (i : Fin N)
    (s : LocalStep ι) : ℤ :=
  (if s.up then 1 else -1) * if i ∈ κ s.crossing s.piece then 1 else 0

end LocalStep

namespace DrawnDiagram

open LocalStep

variable {D : DrawnDiagram} {N : ℕ} {r r' : D.State} {g : D.Piece → ℕ}

variable {ι : Type*} [DecidableEq ι] {c : ι → Fin D.numCrossings}
  {next : ι × Bool → ι × Bool} {θ : ι → Fin 8 → ℕ} {m : ℕ} {left : Bool}
  {L : List (LocalStep ι)}
  (hc : Function.Injective c) (h : IsLocalWalk next θ m left L) (hg : D.IsThinning r g)
  (hθ : ∀ i k, g (.inr (c i, k)) = θ i k)
  (hnext : ∀ s ∈ L, ∀ l, exitSide s.piece = some l →
    D.arcEnd (c s.crossing, l) = Prod.map c id (next (s.crossing, l)))
  (hg' : D.IsThinning r' (D.shiftThickness g m (D.localWalk c L)))
  [NeZero (D.localWalk c L).length]
  (hs : IsCycleStep (D.pieceWeb hg) (D.pieceWeb hg') m
    (fun j => D.stepStart ((D.localWalk c L).get j)) left)
  (E : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) (y : Colouring N hs.foam)

open Classical in
include hc h hθ hnext in
/-- The flow of a pigment along a walk is constant on the steps of a local step, and changes
where the signed presence does. -/
theorem exists_flow_localWalk :
    let γ := (hs.slab E).bottomPigments y
    let κ := fun i k => D.webColour g γ (.inr (c i, k))
    ∃ F : D.Piece × Bool → Fin N → ℤ,
      (∀ s ∈ L, ∀ u ∈ D.localBlock c s, ∀ i, F u i = pigmentTurn κ i s) ∧
      ∀ (k : Fin (D.localWalk c L).length) (i : Fin N),
        turnFlow (D.pieceWeb hg) γ (fun j => D.stepStart ((D.localWalk c L).get j)) i k =
          F ((D.localWalk c L).get (k - 1)) i - F ((D.localWalk c L).get k) i := by
  intro γ κ
  have hκ : D.IsPieceColouring g (D.webColour g γ) :=
    (isPieceColouring_webColour_iff hg).2 ((hs.slab E).isColouring_bottomPigments y)
  have hflow := shiftThickness_eq hc h hg hθ
  have hvalid : ∀ x, g x ≠ 0 ∨ D.shiftThickness g m (D.localWalk c L) x ≠ 0 → D.IsValidPiece x :=
    fun x hx => hx.elim (fun h0 => D.isValidPiece_of_present fun e => h0 (hg.vanish x e))
      fun h0 => D.isValidPiece_of_present fun e => h0 (hg'.vanish x e)
  have hnd := nodup_localWalk (D := D) hc h
  have hinj : Function.Injective fun j => ((D.localWalk c L).get j).1 := fun a b e =>
    Fin.ext ((hnd.getElem_inj_iff (hi := by simp) (hj := by simp)).1 (by simpa using e))
  have hval : ∀ k, D.IsValidPiece ((D.localWalk c L).get k).1 := fun k => by
    have e := hflow ((D.localWalk c L).get k).1
    rw [D.walkFlow_apply hinj] at e
    refine hvalid _ ?_
    by_contra hno
    simp only [not_or, not_not] at hno
    rw [hno.1, hno.2] at e
    have := h.1
    generalize ((D.localWalk c L).get k).2 = b at e
    cases b <;> simp at e <;> omega
  have hclosed : ∀ k, D.stepEnd ((D.localWalk c L).get k) =
      D.stepStart ((D.localWalk c L).get (k + 1)) := fun k =>
    (isClearCorner_localWalk hc h hθ hnext hvalid k).1
  let F : D.Piece × Bool → Fin N → ℤ := fun u i =>
    (if u.2 then 1 else -1) * if i ∈ D.webColour g γ u.1 then 1 else 0
  have hfl : ∀ k i, (D.pieceWeb hg).pigmentFlow γ i (D.stepStart ((D.localWalk c L).get k))
      (D.stepEnd ((D.localWalk c L).get k)) = F ((D.localWalk c L).get k) i := by
    intro k i
    have e : (D.pieceWeb hg).pigmentFlow γ i (D.pieceTail ((D.localWalk c L).get k).1)
        (D.pieceHead ((D.localWalk c L).get k).1) =
          if i ∈ D.webColour g γ ((D.localWalk c L).get k).1 then 1 else 0 := by
      rw [pigmentFlow_pieceWeb hg, D.sum_pieceSign (fun x hx => by
        simp [webColour_of_absent (g := g) γ (hg.of_not_valid hx)]) (hval k)]
    simp only [F, stepStart, stepEnd]
    cases ((D.localWalk c L).get k).2
    · simp only [cond_false, Bool.false_eq_true, if_false]
      rw [PlaneWeb.pigmentFlow_swap, e]
      ring
    · simp only [cond_true, if_true, one_mul]
      exact e
  refine ⟨F, fun s _ u hu i => ?_, fun k i => ?_⟩
  · obtain ⟨hb, hu⟩ := mem_localBlock.1 hu
    simp only [F, pigmentTurn, κ, hb]
    rcases hu with hu | hu
    · rw [hu]
    · obtain ⟨l, hl, hu⟩ := of_mem_localRun hu
      rw [hκ.eq_of_mem_plainRun hg hu, exitPiece_of_exitSide hl]
  · have e₀ : D.stepEnd ((D.localWalk c L).get (k - 1)) =
        D.stepStart ((D.localWalk c L).get k) := by
      rw [hclosed, sub_add_cancel]
    rw [turnFlow, ← hfl, ← hfl, e₀, ← hclosed k]

open Classical in
include hc h hθ hnext in
/-- **The monochrome surfaces** of a coloured step round a local walk. -/
theorem two_mul_eulerChar_monochrome_localWalk (i : Fin N) :
    2 * eulerChar (hs.slab E).vertex (y.monochrome i) =
      if i ∈ y.1 hs.membraneFacet then
        2 - (cyclicChanges (L.map (pigmentTurn
          (fun a k => D.webColour g ((hs.slab E).bottomPigments y) (.inr (c a, k))) i)) : ℤ)
      else 0 := by
  obtain ⟨F, hblock, hturn⟩ := exists_flow_localWalk hc h hg hθ hnext hg' hs E y
  rw [hs.two_mul_eulerChar_monochrome E y i]
  refine if_congr Iff.rfl (congrArg (fun t : ℕ => 2 - (t : ℤ)) ?_) rfl
  rw [← cyclicChanges_flatMap (fun s => (D.localBlock c s).map fun u => F u i) _ L
      (fun s _ => by simp [localBlock]; cases s.up <;> simp)
      (fun s hs x hx => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
        exact hblock s hs u hu i),
    ← List.map_flatMap, ← localWalk, ← List.ofFn_getElem_eq_map, ← card_changes_eq_cyclicChanges]
  refine congrArg Finset.card (Finset.filter_congr fun k _ => ?_)
  rw [hturn, sub_ne_zero]
  rfl

open Classical in
include hc h hθ hnext in
/-- **The bichrome surfaces** of a coloured step round a local walk. -/
theorem two_mul_eulerChar_bichrome_localWalk (i j : Fin N) :
    2 * eulerChar (hs.slab E).vertex (y.bichrome i j) =
      if (i ∈ y.1 hs.membraneFacet ↔ j ∈ y.1 hs.membraneFacet) then 0 else
        2 - (cyclicChanges (L.map fun s =>
          pigmentTurn (fun a k => D.webColour g ((hs.slab E).bottomPigments y) (.inr (c a, k)))
              i s -
            pigmentTurn (fun a k => D.webColour g ((hs.slab E).bottomPigments y) (.inr (c a, k)))
              j s) : ℤ) := by
  obtain ⟨F, hblock, hturn⟩ := exists_flow_localWalk hc h hg hθ hnext hg' hs E y
  rw [hs.two_mul_eulerChar_bichrome E y i j]
  refine if_congr Iff.rfl rfl (congrArg (fun t : ℕ => 2 - (t : ℤ)) ?_)
  rw [← cyclicChanges_flatMap (fun s => (D.localBlock c s).map fun u => F u i - F u j) _ L
      (fun s _ => by simp [localBlock]; cases s.up <;> simp)
      (fun s hs x hx => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
        rw [hblock s hs u hu i, hblock s hs u hu j]),
    ← List.map_flatMap, ← localWalk, ← List.ofFn_getElem_eq_map, ← card_changes_eq_cyclicChanges]
  refine congrArg Finset.card (Finset.filter_congr fun k _ => ?_)
  rw [hturn, hturn]
  refine not_congr ?_
  simp only [List.get_eq_getElem]
  omega

end DrawnDiagram

end GlFoam
