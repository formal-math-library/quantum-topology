/-
The fans of a membrane triangulation.
-/
import Canon.LinkPoly.FoamEvaluation.MembraneData
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackLaws
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The fans of a membrane triangulation

The triangles of a membrane triangulation make up fans of four triangles around centres: one over
each segment of either web and one in the quadrilateral.  The centres differ from each other and
from the corners, so the edges at a centre are shared by two opposite sides of one fan, and the
other edges join corners.

* `GlFoam.IsSquareStep.turn_ne_zero`, `GlFoam.IsSquareStep.corner_injective`: the quadrilateral.
* `GlFoam.membraneFan`, `GlFoam.fanCorner`, `GlFoam.fanCentre`: the fans.
* `GlFoam.membraneFan_edge_cases`: the sides along a given edge.
-/

namespace GlFoam

open Triangulation

variable {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}

/-- The centre of a quadrilateral. -/
noncomputable def quadCentre (P : Fin 4 → ℝ × ℝ) : ℝ × ℝ :=
  (1 / 4 : ℝ) • (P 0 + P 1 + P 2 + P 3)

namespace IsSquareStep

variable (h : IsSquareStep Γ Γ' P)
include h

/-- The centre lies strictly on one side of every side of the quadrilateral. -/
theorem turn_ne_zero (j : Fin 4) : det2 (P (j + 1) - P j) (quadCentre P - P j) ≠ 0 := by
  have key : det2 (P (j + 1) - P j) (quadCentre P - P j) =
      (det2 (P (j + 1) - P j) (P (j + 2) - P (j + 1)) +
        det2 (P (j + 3 + 1) - P (j + 3)) (P (j + 3 + 2) - P (j + 3 + 1))) / 4 := by
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals simp [det2, quadCentre]; ring
  rw [key]
  rcases h.convex with hc | hc <;> have h₁ := hc j <;> have h₂ := hc (j + 3) <;>
    intro e <;> linarith

/-- The corners differ. -/
theorem corner_injective : Function.Injective P := by
  have hne : ∀ j, P j ≠ P (j + 1) ∧ P j ≠ P (j + 2) := fun j => by
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rcases h.convex with hc | hc <;> have := hc j <;>
        rw [← e] at this <;> simp [det2] at this
    · rcases h.convex with hc | hc <;> have := hc j <;>
        rw [← e] at this <;> simp only [det2, Prod.fst_sub, Prod.snd_sub] at this <;> linarith
  intro i j e
  by_contra hij
  obtain rfl | rfl | rfl : j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by omega
  · exact (hne i).1 e
  · exact (hne i).2 e
  · have := (hne (i + 3)).1
    rw [show i + 3 + 1 = i by omega] at this
    exact this e.symm

/-- The centre is no corner. -/
theorem centre_ne_corner (j : Fin 4) : quadCentre P ≠ P j := fun e =>
  h.turn_ne_zero j (by rw [e, sub_self]; simp [det2])

omit h in
/-- The centre lies in the quadrilateral. -/
theorem centre_mem_convexHull : quadCentre P ∈ convexHull ℝ (Set.range P) := by
  have he : quadCentre P = ∑ j : Fin 4, (1 / 4 : ℝ) • P j := by
    simp [quadCentre, Fin.sum_univ_four, smul_add]
  rw [he]
  exact (convex_convexHull ℝ _).sum_mem (fun _ _ => by norm_num) (by simp)
    fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩

/-- The centre is no end of a segment of either web. -/
theorem centre_ne_end (x : Fin Γ.numEdges ⊕ Fin Γ'.numEdges) :
    quadCentre P ≠ unionTail Γ Γ' x ∧ quadCentre P ≠ unionHead Γ Γ' x := by
  have hmem : ∀ q, q = unionTail Γ Γ' x ∨ q = unionHead Γ Γ' x → quadCentre P ≠ q := by
    intro q hq e
    obtain ⟨j, hj⟩ : ∃ j, q = P j := by
      rcases h.quad x with ⟨j, hj⟩ | hsub
      · have : q ∈ ({P j, P (j + 1)} : Set (ℝ × ℝ)) := by rw [← hj]; simpa using hq
        rcases this with h' | h'
        exacts [⟨j, h'⟩, ⟨j + 1, h'⟩]
      · obtain ⟨j, hj⟩ := (hsub ⟨centre_mem_convexHull, by
          rw [e]; rcases hq with rfl | rfl
          exacts [left_mem_segment .., right_mem_segment ..]⟩).1
        exact ⟨j, e ▸ hj.symm⟩
    exact h.centre_ne_corner j (e.trans hj)
  exact ⟨hmem _ (Or.inl rfl), hmem _ (Or.inr rfl)⟩

end IsSquareStep

/-- The fans of a membrane triangulation: over the segments of the lower web, over those of the
upper web, and in the quadrilateral. -/
abbrev MembraneFanIndex (Γ Γ' : PlaneWeb) : Type :=
  Fin Γ.numEdges ⊕ Fin Γ'.numEdges ⊕ Unit

/-- The triangle `j` of a fan. -/
def membraneFan (Γ Γ' : PlaneWeb) (i : MembraneFanIndex Γ Γ') (j : Fin 4) :
    Fin (membraneSize Γ Γ') :=
  Sum.elim (fun e => Fin.castAdd _ (finProdFinEquiv (e, j)))
    (Sum.elim (fun e => Fin.natAdd _ (Fin.castAdd _ (finProdFinEquiv (e, j))))
      fun _ => Fin.natAdd _ (Fin.natAdd _ j)) i

/-- The four corners of a fan, in their order. -/
noncomputable def fanCorner (Γ Γ' : PlaneWeb) (P : Fin 4 → ℝ × ℝ) :
    MembraneFanIndex Γ Γ' → Fin 4 → (ℝ × ℝ) × ℝ
  | Sum.inl e => ![(Γ.head e, 0), (Γ.tail e, 0), (Γ.tail e, 1 / 2), (Γ.head e, 1 / 2)]
  | Sum.inr (Sum.inl e) =>
    ![(Γ'.tail e, 1), (Γ'.head e, 1), (Γ'.head e, 1 / 2), (Γ'.tail e, 1 / 2)]
  | Sum.inr (Sum.inr _) => fun j => (P j, 1 / 2)

/-- The centre of a fan. -/
noncomputable def fanCentre (Γ Γ' : PlaneWeb) (P : Fin 4 → ℝ × ℝ) :
    MembraneFanIndex Γ Γ' → (ℝ × ℝ) × ℝ
  | Sum.inl e => ((1 / 2 : ℝ) • (Γ.head e + Γ.tail e), (0 + 1 / 2) / 2)
  | Sum.inr (Sum.inl e) => ((1 / 2 : ℝ) • (Γ'.tail e + Γ'.head e), (1 + 1 / 2) / 2)
  | Sum.inr (Sum.inr _) => (quadCentre P, 1 / 2)

/-- Every triangle lies in a fan. -/
theorem membraneFan_surjective (t : Fin (membraneSize Γ Γ')) :
    ∃ i j, t = membraneFan Γ Γ' i j := by
  induction t using Fin.addCases with
  | left u =>
    exact ⟨Sum.inl (finProdFinEquiv.symm u).1, (finProdFinEquiv.symm u).2,
      by simp only [membraneFan, Sum.elim_inl, Prod.mk.eta, Equiv.apply_symm_apply]⟩
  | right u =>
    induction u using Fin.addCases with
    | left u =>
      exact ⟨Sum.inr (Sum.inl (finProdFinEquiv.symm u).1), (finProdFinEquiv.symm u).2,
        by simp only [membraneFan, Sum.elim_inl, Sum.elim_inr, Prod.mk.eta,
          Equiv.apply_symm_apply]⟩
    | right u => exact ⟨Sum.inr (Sum.inr ()), u, rfl⟩

/-- A triangle lies in one fan at one place. -/
theorem membraneFan_injective {i i' : MembraneFanIndex Γ Γ'} {j j' : Fin 4}
    (h : membraneFan Γ Γ' i j = membraneFan Γ Γ' i' j') : i = i' ∧ j = j' := by
  rcases i with e | e | u <;> rcases i' with e' | e' | u' <;>
    have hv := congrArg Fin.val h <;>
    simp only [membraneFan, Sum.elim_inl, Sum.elim_inr, Fin.val_castAdd, Fin.val_natAdd,
      finProdFinEquiv_apply_val, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and,
      true_and] at hv ⊢
  all_goals omega

/-- The vertices of a triangle of a fan. -/
theorem membraneVertex_membraneFan (P : Fin 4 → ℝ × ℝ) (i : MembraneFanIndex Γ Γ') (j : Fin 4) :
    membraneVertex Γ Γ' P (membraneFan Γ Γ' i j) =
      ![fanCorner Γ Γ' P i j, fanCorner Γ Γ' P i (j + 1), fanCentre Γ Γ' P i] := by
  rcases i with e | e | u
  all_goals
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals
    simp only [membraneVertex, membraneFan, Sum.elim_inl, Sum.elim_inr, Fin.append_left,
      Fin.append_right,
      Equiv.symm_apply_apply]
    simp [fanCorner, fanCentre, collarFan, quadCentre]

/-- The thickness of a fan. -/
def fanLabel (Γ Γ' : PlaneWeb) : MembraneFanIndex Γ Γ' → ℕ
  | Sum.inl e => Γ.thickness e
  | Sum.inr (Sum.inl e) => Γ'.thickness e
  | Sum.inr (Sum.inr _) => 1

/-- The label of a triangle of a fan is the thickness of the fan. -/
theorem membraneLabel_membraneFan (i : MembraneFanIndex Γ Γ') (j : Fin 4) :
    membraneLabel Γ Γ' (membraneFan Γ Γ' i j) = fanLabel Γ Γ' i := by
  rcases i with e | e | u <;>
    simp only [membraneLabel, membraneFan, fanLabel, Sum.elim_inl, Sum.elim_inr, Fin.append_left,
      Fin.append_right, Equiv.symm_apply_apply]

variable (h : IsSquareStep Γ Γ' P)

/-- The middle of a segment is a middle of no other segment. -/
theorem middle_inj (Δ : PlaneWeb) {e e' : Fin Δ.numEdges}
    (he : (1 / 2 : ℝ) • (Δ.tail e + Δ.head e) = (1 / 2 : ℝ) • (Δ.tail e' + Δ.head e')) :
    e = e' := by
  by_contra hne
  have hm : ∀ a : Fin Δ.numEdges,
      (1 / 2 : ℝ) • (Δ.tail a + Δ.head a) ∈ segment ℝ (Δ.tail a) (Δ.head a) := fun a =>
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, (smul_add _ _ _).symm⟩
  rcases (Δ.meet e e' hne ⟨hm e, he ▸ hm e'⟩).1 with hh | hh
  · exact Δ.tail_ne_head e (Prod.ext (by have := congrArg Prod.fst hh; simp at this; linarith)
      (by have := congrArg Prod.snd hh; simp at this; linarith))
  · rw [Set.mem_singleton_iff] at hh
    exact Δ.tail_ne_head e (Prod.ext (by have := congrArg Prod.fst hh; simp at this; linarith)
      (by have := congrArg Prod.snd hh; simp at this; linarith))

/-- Different fans have different centres. -/
theorem fanCentre_injective : Function.Injective (fanCentre Γ Γ' P) := by
  intro i i' he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  rcases i with e | e | u <;> rcases i' with e' | e' | u' <;>
    simp only [fanCentre] at h₁ h₂ <;> try norm_num at h₂
  · rw [add_comm (Γ.head e), add_comm (Γ.head e')] at h₁
    rw [middle_inj Γ h₁]
  · rw [middle_inj Γ' h₁]
  · rfl

include h in
/-- No centre is a corner. -/
theorem fanCentre_ne_corner (i i' : MembraneFanIndex Γ Γ') (j : Fin 4) :
    fanCentre Γ Γ' P i ≠ fanCorner Γ Γ' P i' j := by
  intro he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals
    rcases i with e | e | u <;> rcases i' with e' | e' | u' <;>
      simp [fanCentre, fanCorner] at h₁ h₂ <;> norm_num at h₂ <;>
      first
        | exact h.centre_ne_corner _ h₁
        | exact (h.centre_ne_end (Sum.inl e')).1 h₁
        | exact (h.centre_ne_end (Sum.inl e')).2 h₁
        | exact (h.centre_ne_end (Sum.inr e')).1 h₁
        | exact (h.centre_ne_end (Sum.inr e')).2 h₁

include h in
/-- The corners of a fan differ. -/
theorem fanCorner_injective (i : MembraneFanIndex Γ Γ') :
    Function.Injective (fanCorner Γ Γ' P i) := by
  rcases i with e | e | u
  · have h₁ := Γ.tail_ne_head e
    intro j k hjk
    fin_cases j <;> fin_cases k <;> simp [fanCorner, h₁, h₁.symm] at hjk ⊢
  · have h₁ := Γ'.tail_ne_head e
    intro j k hjk
    fin_cases j <;> fin_cases k <;> simp [fanCorner, h₁, h₁.symm] at hjk ⊢
  · exact fun j k hjk => h.corner_injective (congrArg Prod.fst hjk)

include h in
/-- A triangle has three different vertices. -/
theorem membraneVertex_injective (t : Fin (membraneSize Γ Γ')) :
    Function.Injective (membraneVertex Γ Γ' P t) := by
  obtain ⟨i, j, rfl⟩ := membraneFan_surjective t
  rw [membraneVertex_membraneFan]
  have h₁ : fanCorner Γ Γ' P i j ≠ fanCorner Γ Γ' P i (j + 1) :=
    fun e => absurd (fanCorner_injective h i e) (by omega)
  have h₂ := fanCentre_ne_corner h i i j
  have h₃ := fanCentre_ne_corner h i i (j + 1)
  intro k l hkl
  fin_cases k <;> fin_cases l <;>
    simp [h₁, h₁.symm, h₂, h₂.symm, h₃, h₃.symm] at hkl ⊢

include h in
/-- A triangle is fixed by its vertices. -/
theorem membraneTriangle_injective :
    Function.Injective fun t => Finset.univ.image (membraneVertex Γ Γ' P t) := by
  intro t t' he
  obtain ⟨i, j, rfl⟩ := membraneFan_surjective t
  obtain ⟨i', j', rfl⟩ := membraneFan_surjective t'
  simp only [membraneVertex_membraneFan] at he
  have hmem : ∀ x, (x = fanCorner Γ Γ' P i j ∨ x = fanCorner Γ Γ' P i (j + 1) ∨
      x = fanCentre Γ Γ' P i) → (x = fanCorner Γ Γ' P i' j' ∨
      x = fanCorner Γ Γ' P i' (j' + 1) ∨ x = fanCentre Γ Γ' P i') := by
    intro x hx
    have : x ∈ Finset.univ.image
        ![fanCorner Γ Γ' P i j, fanCorner Γ Γ' P i (j + 1), fanCentre Γ Γ' P i] := by
      simp [Finset.mem_image, Fin.exists_fin_succ, hx, eq_comm]
    rw [he] at this
    simpa [Finset.mem_image, Fin.exists_fin_succ, eq_comm] using this
  obtain rfl : i = i' := by
    rcases hmem _ (Or.inr (Or.inr rfl)) with e | e | e
    exacts [absurd e (fanCentre_ne_corner h _ _ _), absurd e (fanCentre_ne_corner h _ _ _),
      fanCentre_injective e]
  have inj := fanCorner_injective h i
  have hc : ∀ x, fanCorner Γ Γ' P i x ≠ fanCentre Γ Γ' P i :=
    fun x => (fanCentre_ne_corner h _ _ _).symm
  have h₀ := hmem _ (Or.inl rfl)
  have h₁ := hmem _ (Or.inr (Or.inl rfl))
  simp only [hc, or_false, inj.eq_iff] at h₀ h₁
  rw [show j = j' by omega]

/-- The side over the corners `j`, `j + 1` of a fan. -/
abbrev rimSide (Γ Γ' : PlaneWeb) (i : MembraneFanIndex Γ Γ') (j : Fin 4) :
    Fin (membraneSize Γ Γ') × Fin 3 :=
  (membraneFan Γ Γ' i j, 0)

/-- The rim sides differ. -/
theorem rimSide_injective {i i' : MembraneFanIndex Γ Γ'} {j j' : Fin 4}
    (e : rimSide Γ Γ' i j = rimSide Γ Γ' i' j') : i = i' ∧ j = j' :=
  membraneFan_injective (congrArg Prod.fst e)

/-- The ends of a rim side. -/
theorem ends_rimSide (P : Fin 4 → ℝ × ℝ) (i : MembraneFanIndex Γ Γ') (j : Fin 4) :
    tail (membraneVertex Γ Γ' P) (rimSide Γ Γ' i j) = fanCorner Γ Γ' P i j ∧
      head (membraneVertex Γ Γ' P) (rimSide Γ Γ' i j) = fanCorner Γ Γ' P i (j + 1) ∧
      membraneVertex Γ Γ' P (rimSide Γ Γ' i j).1 ((rimSide Γ Γ' i j).2 + 2) =
        fanCentre Γ Γ' P i := by
  simp [tail, head, membraneVertex_membraneFan]

include h in
/-- An edge at a centre is shared by two opposite sides of the fan; the other edges are rims, and
the sides along them are rim sides. -/
theorem membraneFan_edge_cases (s : Fin (membraneSize Γ Γ') × Fin 3) :
    (∃ s', sidesAlong (membraneVertex Γ Γ' P) s = {s, s'} ∧ s ≠ s' ∧
      tail (membraneVertex Γ Γ' P) s' = head (membraneVertex Γ Γ' P) s ∧
      membraneLabel Γ Γ' s'.1 = membraneLabel Γ Γ' s.1) ∨
    ∃ i j, s = rimSide Γ Γ' i j ∧ ∀ x, x ∈ sidesAlong (membraneVertex Γ Γ' P) s ↔
      ∃ i' j', x = rimSide Γ Γ' i' j' ∧
        s(fanCorner Γ Γ' P i' j', fanCorner Γ Γ' P i' (j' + 1)) =
          s(fanCorner Γ Γ' P i j, fanCorner Γ Γ' P i (j + 1)) := by
  obtain ⟨t, k⟩ := s
  obtain ⟨i, j, rfl⟩ := membraneFan_surjective t
  have hsplit : ∀ x : Fin (membraneSize Γ Γ') × Fin 3, ∃ i' j' k',
      x = (membraneFan Γ Γ' i' j', k') := fun x => by
    obtain ⟨i', j', e⟩ := membraneFan_surjective x.1
    exact ⟨i', j', x.2, Prod.ext e rfl⟩
  have hcc := fanCentre_ne_corner h
  have hcc' : ∀ i i' j', fanCorner Γ Γ' P i' j' ≠ fanCentre Γ Γ' P i :=
    fun i i' j' => (hcc i i' j').symm
  have hinj := fun i => fanCorner_injective h i
  have hci : Function.Injective (fanCentre Γ Γ' P) := fanCentre_injective
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · refine Or.inr ⟨i, j, rfl, fun x => ⟨fun hx => ?_, ?_⟩⟩
    · obtain ⟨i', j', k', rfl⟩ := hsplit x
      obtain rfl | rfl | rfl : k' = 0 ∨ k' = 1 ∨ k' = 2 := by omega
      · exact ⟨i', j', rfl, by simpa [sidesAlong, edge, tail, head, membraneVertex_membraneFan]
          using hx⟩
      · simp [sidesAlong, edge, tail, head, membraneVertex_membraneFan, hcc] at hx
      · simp [sidesAlong, edge, tail, head, membraneVertex_membraneFan, hcc] at hx
    · rintro ⟨i', j', rfl, he⟩
      simpa [sidesAlong, edge, tail, head, membraneVertex_membraneFan] using he
  · refine Or.inl ⟨(membraneFan Γ Γ' i (j + 1), 2), ?_, by simp, ?_, ?_⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨i', j', k', rfl⟩ := hsplit x
        obtain rfl | rfl | rfl : k' = 0 ∨ k' = 1 ∨ k' = 2 := by omega
        · simp [sidesAlong, edge, tail, head, membraneVertex_membraneFan, hcc'] at hx
        all_goals
          simp [sidesAlong, edge, tail, head, membraneVertex_membraneFan, hcc, hcc',
            hci.eq_iff] at hx
          obtain ⟨hx, hi⟩ : _ ∧ i' = i := by tauto
          subst i'
          simp only [(hinj i).eq_iff, add_left_inj] at hx
          obtain rfl := hx
          simp
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;>
          simp [sidesAlong, edge, tail, head, membraneVertex_membraneFan]
    · simp [tail, head, membraneVertex_membraneFan]
    · simp [membraneLabel_membraneFan]
  · refine Or.inl ⟨(membraneFan Γ Γ' i (j - 1), 1), ?_, by simp, ?_, ?_⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨i', j', k', rfl⟩ := hsplit x
        obtain rfl | rfl | rfl : k' = 0 ∨ k' = 1 ∨ k' = 2 := by omega
        · simp [sidesAlong, edge, tail, head, membraneVertex_membraneFan, hcc'] at hx
        all_goals
          simp [sidesAlong, edge, tail, head, membraneVertex_membraneFan, hcc, hcc',
            hci.eq_iff] at hx
          obtain ⟨hx, hi⟩ : _ ∧ i' = i := by tauto
          subst i'
          simp only [(hinj i).eq_iff] at hx
          obtain rfl := hx
          simp
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;>
          simp [sidesAlong, edge, tail, head, membraneVertex_membraneFan]
    · simp [tail, head, membraneVertex_membraneFan]
    · simp [membraneLabel_membraneFan]

end GlFoam
