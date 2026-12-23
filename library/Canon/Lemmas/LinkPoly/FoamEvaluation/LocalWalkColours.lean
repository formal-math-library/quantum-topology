/-
Colours on pieces changed along local walks.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceSteps
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceWalkLocal

/-!
# Colours along local walks

A pigment is constant along the plain run after a piece, so the colours after one unit round a
local walk are given by the table of the colours at the crossings of the walk: the pigment is
added where the walk follows a piece and taken away where it runs against it.

* `GlFoam.LocalStep.shiftTable`, `GlFoam.LocalStep.CanShift`: the change of a table.
* `GlFoam.DrawnDiagram.IsPieceColouring.eq_of_mem_plainRun`: colours along a run.
* `GlFoam.DrawnDiagram.IsPigmentChange.eq_shiftTable`,
  `GlFoam.DrawnDiagram.exists_change_of_canShift`: the changes are those of the tables.
-/

namespace GlFoam

namespace LocalStep

variable {ι : Type*} [DecidableEq ι] {C C' : Type*} [DecidableEq C] [DecidableEq C']

/-- The colours with `a` added where the walk follows a piece and taken away where it runs against
it. -/
def shiftTable (L : List (LocalStep ι)) (a : C) (T : ι → Fin 8 → Finset C) (i : ι) (k : Fin 8) :
    Finset C :=
  if flow L i k = 1 then insert a (T i k) else if flow L i k = -1 then (T i k).erase a else T i k

/-- The pigment is absent where the walk follows a piece and there where it runs against one. -/
def CanShift (L : List (LocalStep ι)) (a : C) (T : ι → Fin 8 → Finset C) : Prop :=
  ∀ i k, (flow L i k = 1 → a ∉ T i k) ∧ (flow L i k = -1 → a ∈ T i k)

instance [Fintype ι] (L : List (LocalStep ι)) (a : C) (T : ι → Fin 8 → Finset C) :
    Decidable (CanShift L a T) := by
  unfold CanShift
  infer_instance

/-- A step of a local walk carries one unit at most. -/
theorem flow_cases (L : List (LocalStep ι)) (i : ι) (k : Fin 8) :
    flow L i k = 0 ∨ flow L i k = 1 ∨ flow L i k = -1 := by
  unfold flow
  split_ifs <;> simp

omit [DecidableEq C] [DecidableEq C'] in
/-- A pigment can be shifted if its image under an injective renaming can. -/
theorem canShift_image [DecidableEq C'] (L : List (LocalStep ι)) {f : C → C'}
    (hf : Function.Injective f) (a : C) (T : ι → Fin 8 → Finset C) :
    CanShift L (f a) (fun i k => (T i k).image f) ↔ CanShift L a T := by
  simp only [CanShift, Finset.mem_image, hf.eq_iff, exists_eq_right]

/-- Renamed tables shift alike. -/
theorem shiftTable_image (L : List (LocalStep ι)) {f : C → C'} (hf : Function.Injective f) (a : C)
    (T : ι → Fin 8 → Finset C) (i : ι) (k : Fin 8) :
    shiftTable L (f a) (fun i k => (T i k).image f) i k = (shiftTable L a T i k).image f := by
  unfold shiftTable
  split_ifs
  · rw [Finset.image_insert]
  · rw [Finset.image_erase hf]
  · rfl

end LocalStep

open LocalStep

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {r : D.State} {g g' : D.Piece → ℕ}
  {κ κ' : D.Piece → Finset (Fin N)}

/-- **Colours along a run.**  The plain pieces of an arc carry the colours of what leaves its
crossing. -/
theorem IsPieceColouring.eq_of_mem_plainRun (hκ : D.IsPieceColouring g κ) (hg : D.IsThinning r g)
    {x : Fin D.numCrossings × Bool} {z : D.Piece}
    (hz : z ∈ D.plainRun (D.strand x) (D.arcLength x)) : κ z = κ (D.exitPiece x) := by
  classical
  ext i
  have hi : D.IsThinning r fun y => if i ∈ κ y then 1 else 0 := by
    refine ⟨fun y hy => ?_, fun p => ?_⟩
    · simp [hκ.eq_empty (hg.vanish y hy)]
    · simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hκ.flow p i
  have h := hi.eq_of_mem_plainRun hz
  by_cases h₁ : i ∈ κ z <;> by_cases h₂ : i ∈ κ (D.exitPiece x) <;> simp_all

variable {ι : Type*} [DecidableEq ι] {c : ι → Fin D.numCrossings}
  {next : ι × Bool → ι × Bool} {θ : ι → Fin 8 → ℕ} {left : Bool} {L : List (LocalStep ι)}
  (hc : Function.Injective c) (hL : IsLocalWalk next θ 1 left L) (hg : D.IsThinning r g)
  (hθ : ∀ i k, g (.inr (c i, k)) = θ i k)

include hc hL hg hθ

/-- **The colours after a step are those of the shifted table.** -/
theorem IsPigmentChange.eq_shiftTable {a : Fin N}
    (h : D.IsPigmentChange a g (D.shiftThickness g 1 (D.localWalk c L)) κ κ') (i : ι) (k : Fin 8) :
    κ' (.inr (c i, k)) = shiftTable L a (fun i k => κ (.inr (c i, k))) i k ∧
      (flow L i k = 1 → a ∉ κ (.inr (c i, k))) ∧ (flow L i k = -1 → a ∈ κ (.inr (c i, k))) := by
  have e := shiftThickness_eq hc hL hg hθ (.inr (c i, k))
  rw [walkFlow_localWalk hc hL, Nat.cast_one, one_mul] at e
  unfold shiftTable
  rcases flow_cases L i k with hf | hf | hf <;> rw [hf] at e ⊢
  · exact ⟨by simpa using h.eq_of_eq (x := .inr (c i, k)) (by omega), by simp, by simp⟩
  · obtain ⟨hn, he⟩ := h.of_succ (x := .inr (c i, k)) (by omega)
    exact ⟨by simpa using he, fun _ => hn, by simp⟩
  · obtain ⟨hn, he⟩ := h.symm.of_succ (x := .inr (c i, k)) (by omega)
    refine ⟨?_, by simp, fun _ => he ▸ Finset.mem_insert_self _ _⟩
    simp only [he]
    simp [Finset.erase_insert hn]

/-- **A pigment that can be shifted in the table can be shifted.** -/
theorem exists_change_of_canShift {r' : D.State}
    (hg' : D.IsThinning r' (D.shiftThickness g 1 (D.localWalk c L)))
    (hκ : D.IsPieceColouring g κ) {a : Fin N}
    (ha : CanShift L a fun i k => κ (.inr (c i, k))) :
    ∃ κ', D.IsPieceColouring (D.shiftThickness g 1 (D.localWalk c L)) κ' ∧
      D.IsPigmentChange a g (D.shiftThickness g 1 (D.localWalk c L)) κ κ' := by
  refine exists_pigmentChange hg hg' hκ a fun x => ?_
  have hnd := nodup_localWalk (D := D) hc hL
  have e := shiftThickness_eq hc hL hg hθ x
  rw [Nat.cast_one, one_mul] at e
  by_cases hx : ∃ j, ((D.localWalk c L).get j).1 = x
  swap
  · rw [D.walkFlow_of_notMem fun j e' => hx ⟨j, e'⟩] at e
    exact .inl (by omega)
  obtain ⟨j, rfl⟩ := hx
  rw [D.walkFlow_apply fun p q e' =>
    Fin.ext ((hnd.getElem_inj_iff (hi := by simp) (hj := by simp)).1 (by simpa using e'))] at e
  have hm := List.get_mem (D.localWalk c L) j
  generalize (D.localWalk c L).get j = u at hm e ⊢
  obtain ⟨s, hs, hu⟩ := List.mem_flatMap.1 hm
  obtain ⟨hb, hu⟩ := mem_localBlock.1 hu
  have hflow : flow L s.crossing s.piece = bif s.up then 1 else -1 := by
    obtain ⟨i, k, b⟩ := s
    have hne : (⟨i, k, !b⟩ : LocalStep ι) ∉ L := fun hn => by
      have := List.inj_on_of_nodup_map hL.2.1 hn hs rfl
      simp at this
    cases b <;> simp_all [flow]
  have hcol : κ u.1 = κ (.inr (c s.crossing, s.piece)) := by
    rcases hu with hu | hu
    · rw [hu]
    · obtain ⟨l, hl, hu⟩ := of_mem_localRun hu
      rw [hκ.eq_of_mem_plainRun hg hu, exitPiece_of_exitSide hl]
  rw [hcol]
  obtain ⟨h₁, h₂⟩ := ha s.crossing s.piece
  rw [hflow, ← hb] at h₁ h₂
  revert e h₁ h₂
  cases u.2 <;> intro e h₁ h₂ <;> simp only [cond_true, cond_false] at e h₁ h₂
  · exact .inr (.inr ⟨by omega, h₂ trivial⟩)
  · exact .inr (.inl ⟨by omega, h₁ trivial⟩)

end DrawnDiagram

end GlFoam
