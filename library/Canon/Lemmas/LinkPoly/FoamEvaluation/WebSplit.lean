/-
Webs with their segments cut into equal pieces.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackLaws
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Analysis.Convex.Segment

/-!
# Webs with segments cut into pieces

A number `κ a b` for each pair of points says into how many pieces, less one, a segment from `a`
to `b` is cut; the pieces have equal lengths.  Cut in this way, a web stays a web and is a
subdivision of itself, and two webs are cut alike where they agree.

* `GlFoam.cutPoint`: the cut points of a segment.
* `GlFoam.PlaneWeb.split`: the web of the pieces, numbered by `GlFoam.PlaneWeb.splitEquiv`.
* `GlFoam.PlaneWeb.isSubdivision_split`: it is a subdivision.
* `GlFoam.IsSquareStep.split`: square steps whose sides are not cut go to square steps.
-/

namespace GlFoam

section

variable (κ : ℝ × ℝ → ℝ × ℝ → ℕ)

/-- The `i`-th of the points that cut the segment from `a` to `b` into `κ a b + 1` equal pieces. -/
noncomputable def cutPoint (a b : ℝ × ℝ) (i : ℕ) : ℝ × ℝ :=
  AffineMap.lineMap a b ((i : ℝ) / ((κ a b : ℝ) + 1))

/-- The first point is the tail. -/
@[simp]
theorem cutPoint_zero (a b : ℝ × ℝ) : cutPoint κ a b 0 = a := by
  simp [cutPoint]

/-- The last point is the head. -/
@[simp]
theorem cutPoint_last (a b : ℝ × ℝ) : cutPoint κ a b (κ a b + 1) = b := by
  have h : (κ a b : ℝ) + 1 ≠ 0 := by positivity
  simp [cutPoint, div_self h]

/-- The shares of a segment before its cuts increase. -/
theorem cutShare_le {a b : ℝ × ℝ} {i j : ℕ} :
    (i : ℝ) / ((κ a b : ℝ) + 1) ≤ (j : ℝ) / ((κ a b : ℝ) + 1) ↔ i ≤ j := by
  rw [div_le_div_iff_of_pos_right (by positivity), Nat.cast_le]

/-- Different cuts of a segment are different points. -/
theorem cutPoint_injective {a b : ℝ × ℝ} (hab : a ≠ b) : Function.Injective (cutPoint κ a b) :=
  fun _ _ h => le_antisymm ((cutShare_le κ).1 (AffineMap.lineMap_injective ℝ hab h).le)
    ((cutShare_le κ).1 (AffineMap.lineMap_injective ℝ hab h).ge)

/-- Cut points lie on their segment. -/
theorem cutPoint_mem {a b : ℝ × ℝ} {i : ℕ} (hi : i ≤ κ a b + 1) :
    cutPoint κ a b i ∈ segment ℝ a b := by
  rw [segment_eq_image_lineMap]
  refine ⟨_, ⟨by positivity, ?_⟩, rfl⟩
  rw [div_le_one (by positivity)]
  exact_mod_cast hi

/-- Pieces lie in their segment. -/
theorem piece_subset {a b : ℝ × ℝ} {i : ℕ} (hi : i ≤ κ a b) :
    segment ℝ (cutPoint κ a b i) (cutPoint κ a b (i + 1)) ⊆ segment ℝ a b :=
  (convex_segment a b).segment_subset (cutPoint_mem κ (by omega)) (cutPoint_mem κ (by omega))

/-- A point on a piece has a share between those of the ends. -/
theorem exists_share {a b : ℝ × ℝ} {i : ℕ} {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (cutPoint κ a b i) (cutPoint κ a b (i + 1))) :
    ∃ t, (i : ℝ) / ((κ a b : ℝ) + 1) ≤ t ∧ t ≤ ((i + 1 : ℕ) : ℝ) / ((κ a b : ℝ) + 1) ∧
      AffineMap.lineMap a b t = z := by
  rw [cutPoint, cutPoint, ← image_segment, segment_eq_Icc ((cutShare_le κ).2 (Nat.le_succ i))] at hz
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := hz
  exact ⟨t, h0, h1, rfl⟩

/-- The cut points on a piece are its ends. -/
theorem eq_or_eq_of_cutPoint_mem {a b : ℝ × ℝ} (hab : a ≠ b) {i n : ℕ}
    (h : cutPoint κ a b n ∈ segment ℝ (cutPoint κ a b i) (cutPoint κ a b (i + 1))) :
    n = i ∨ n = i + 1 := by
  obtain ⟨t, h0, h1, ht⟩ := exists_share κ h
  obtain rfl := AffineMap.lineMap_injective ℝ hab ht
  have := (cutShare_le κ).1 h0
  have := (cutShare_le κ).1 h1
  omega

/-- Two segments coincide or have at most common ends in common. -/
def MeetsWell (a b a' b' : ℝ × ℝ) : Prop :=
  (a = a' ∧ b = b') ∨ segment ℝ a b ∩ segment ℝ a' b' ⊆ ({a, b} : Set (ℝ × ℝ)) ∩ {a', b'}

/-- The new points of a segment are on no other segment. -/
theorem eq_of_cutPoint_eq {a b a' b' : ℝ × ℝ} (hab : a ≠ b) (h : MeetsWell a b a' b')
    {i i' : ℕ} (h0 : 0 < i) (h1 : i ≤ κ a b) (hi' : i' ≤ κ a' b' + 1)
    (he : cutPoint κ a b i = cutPoint κ a' b' i') : a' = a ∧ b' = b ∧ i' = i := by
  rcases h with ⟨rfl, rfl⟩ | h
  · exact ⟨rfl, rfl, (cutPoint_injective κ hab he).symm⟩
  have := (h ⟨cutPoint_mem κ (by omega), he ▸ cutPoint_mem κ hi'⟩).1
  rcases this with hh | hh
  · have := cutPoint_injective κ hab (hh.trans (cutPoint_zero κ a b).symm)
    omega
  · have := cutPoint_injective κ hab
      ((Set.mem_singleton_iff.1 hh).trans (cutPoint_last κ a b).symm)
    omega

/-- An end of a segment on one of its pieces is an end of the piece. -/
theorem end_mem_piece {a b z : ℝ × ℝ} (hab : a ≠ b) {i : ℕ} (hz : z ∈ ({a, b} : Set (ℝ × ℝ)))
    (hm : z ∈ segment ℝ (cutPoint κ a b i) (cutPoint κ a b (i + 1))) :
    z ∈ ({cutPoint κ a b i, cutPoint κ a b (i + 1)} : Set (ℝ × ℝ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, cutPoint κ a b n = z := by
    rcases hz with rfl | hz
    exacts [⟨0, cutPoint_zero κ _ b⟩,
      ⟨κ a b + 1, (cutPoint_last κ a b).trans (Set.mem_singleton_iff.1 hz).symm⟩]
  rcases eq_or_eq_of_cutPoint_mem κ hab hm with rfl | rfl
  exacts [.inl rfl, .inr rfl]

/-- Two pieces of segments that meet well coincide or meet at most in common ends. -/
theorem piece_inter {a b a' b' : ℝ × ℝ} (hab : a ≠ b) (hab' : a' ≠ b') (h : MeetsWell a b a' b')
    {i i' : ℕ} (hi : i ≤ κ a b) (hi' : i' ≤ κ a' b') (hne : ¬ (a = a' ∧ b = b' ∧ i = i')) :
    segment ℝ (cutPoint κ a b i) (cutPoint κ a b (i + 1)) ∩
        segment ℝ (cutPoint κ a' b' i') (cutPoint κ a' b' (i' + 1)) ⊆
      ({cutPoint κ a b i, cutPoint κ a b (i + 1)} : Set (ℝ × ℝ)) ∩
        {cutPoint κ a' b' i', cutPoint κ a' b' (i' + 1)} := by
  rintro z ⟨hz, hz'⟩
  rcases h with ⟨rfl, rfl⟩ | h
  · obtain ⟨n, rfl⟩ : ∃ n, cutPoint κ a b n = z := by
      obtain ⟨t, h0, h1, rfl⟩ := exists_share κ hz
      obtain ⟨t', h0', h1', ht⟩ := exists_share κ hz'
      obtain rfl := AffineMap.lineMap_injective ℝ hab ht
      rcases Nat.lt_or_lt_of_ne (fun h => hne ⟨rfl, rfl, h⟩) with hlt | hlt
      · exact ⟨i + 1, congrArg _ (le_antisymm (((cutShare_le κ).2 hlt).trans h0') h1)⟩
      · exact ⟨i' + 1, congrArg _ (le_antisymm (((cutShare_le κ).2 hlt).trans h0) h1')⟩
    refine ⟨?_, ?_⟩
    · rcases eq_or_eq_of_cutPoint_mem κ hab hz with rfl | rfl
      exacts [.inl rfl, .inr rfl]
    · rcases eq_or_eq_of_cutPoint_mem κ hab hz' with rfl | rfl
      exacts [.inl rfl, .inr rfl]
  · have hends := h ⟨piece_subset κ hi hz, piece_subset κ hi' hz'⟩
    exact ⟨end_mem_piece κ hab hends.1 hz, end_mem_piece κ hab' hends.2 hz'⟩

open Classical in
/-- How many new points of a segment are at a point, as a sum. -/
theorem sum_piece_ends (a b p : ℝ × ℝ) :
    ((∑ i : Fin (κ a b + 1), if cutPoint κ a b i = p then 1 else 0) =
        (if a = p then 1 else 0) +
          ∑ i : Fin (κ a b), if cutPoint κ a b (i + 1) = p then 1 else 0) ∧
      (∑ i : Fin (κ a b + 1), if cutPoint κ a b (i + 1) = p then 1 else 0) =
        (if b = p then 1 else 0) +
          ∑ i : Fin (κ a b), if cutPoint κ a b (i + 1) = p then 1 else 0 := by
  constructor
  · rw [Fin.sum_univ_succ, Fin.val_zero, cutPoint_zero]
    rfl
  · rw [Fin.sum_univ_castSucc, Fin.val_last, cutPoint_last, add_comm]
    rfl

end

namespace PlaneWeb

variable (Γ : PlaneWeb) (κ : ℝ × ℝ → ℝ × ℝ → ℕ)

/-- Two segments of a web meet well. -/
theorem meetsWell (e e' : Fin Γ.numEdges) :
    MeetsWell (Γ.tail e) (Γ.head e) (Γ.tail e') (Γ.head e') := by
  rcases eq_or_ne e e' with rfl | h
  exacts [.inl ⟨rfl, rfl⟩, .inr (Γ.meet e e' h)]

/-- A sum over the pieces is a double sum. -/
theorem sum_splitPieces (F : (Σ e : Fin Γ.numEdges, Fin (κ (Γ.tail e) (Γ.head e) + 1)) → ℕ) :
    ∑ x, F (finSigmaFinEquiv.symm x) = ∑ e, ∑ i, F ⟨e, i⟩ :=
  (finSigmaFinEquiv.symm.sum_comp F).trans (Fintype.sum_sigma _)

open Classical in
/-- The web of the pieces. -/
noncomputable def split : PlaneWeb where
  numEdges := ∑ e : Fin Γ.numEdges, (κ (Γ.tail e) (Γ.head e) + 1)
  tail x := cutPoint κ (Γ.tail (finSigmaFinEquiv.symm x).1) (Γ.head (finSigmaFinEquiv.symm x).1)
    (finSigmaFinEquiv.symm x).2
  head x := cutPoint κ (Γ.tail (finSigmaFinEquiv.symm x).1) (Γ.head (finSigmaFinEquiv.symm x).1)
    ((finSigmaFinEquiv.symm x).2 + 1)
  thickness x := Γ.thickness (finSigmaFinEquiv.symm x).1
  thickness_pos _ := Γ.thickness_pos _
  tail_ne_head x h := absurd (cutPoint_injective κ (Γ.tail_ne_head _) h) (by omega)
  meet x x' hne := by
    have hne' : finSigmaFinEquiv.symm x ≠ finSigmaFinEquiv.symm x' :=
      fun h => hne (finSigmaFinEquiv.symm.injective h)
    generalize finSigmaFinEquiv.symm x = a at hne' ⊢
    generalize finSigmaFinEquiv.symm x' = a' at hne' ⊢
    obtain ⟨e, i⟩ := a
    obtain ⟨e', i'⟩ := a'
    refine piece_inter κ (Γ.tail_ne_head e) (Γ.tail_ne_head e') (Γ.meetsWell e e')
      (Nat.le_of_lt_succ i.2) (Nat.le_of_lt_succ i'.2) fun h => hne' ?_
    obtain rfl := Γ.eq_of_ends (Sym2.eq_iff.2 (.inl ⟨h.1, h.2.1⟩))
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h.2.2))
  degree p hp := by
    set I := fun e => ∑ i : Fin (κ (Γ.tail e) (Γ.head e)),
      if cutPoint κ (Γ.tail e) (Γ.head e) (i + 1) = p then 1 else 0 with hI
    have hsum : (Finset.univ.filter fun x : Fin (∑ e, (κ (Γ.tail e) (Γ.head e) + 1)) =>
        cutPoint κ (Γ.tail (finSigmaFinEquiv.symm x).1) (Γ.head (finSigmaFinEquiv.symm x).1)
          (finSigmaFinEquiv.symm x).2 = p ∨
        cutPoint κ (Γ.tail (finSigmaFinEquiv.symm x).1) (Γ.head (finSigmaFinEquiv.symm x).1)
          ((finSigmaFinEquiv.symm x).2 + 1) = p).card =
        (Finset.univ.filter fun e => Γ.tail e = p ∨ Γ.head e = p).card + 2 * ∑ e, I e := by
      rw [Finset.card_filter, Γ.sum_splitPieces κ fun a =>
        if cutPoint κ (Γ.tail a.1) (Γ.head a.1) a.2 = p ∨
          cutPoint κ (Γ.tail a.1) (Γ.head a.1) (a.2 + 1) = p then 1 else 0, Finset.card_filter,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have h2 : (if Γ.tail e = p ∨ Γ.head e = p then 1 else 0) =
          (if Γ.tail e = p then 1 else 0) + if Γ.head e = p then 1 else 0 := by
        by_cases h : Γ.tail e = p <;> by_cases h' : Γ.head e = p <;> simp [h, h']
        exact Γ.tail_ne_head e (h.trans h'.symm)
      have h3 : ∀ i : Fin (κ (Γ.tail e) (Γ.head e) + 1),
          (if cutPoint κ (Γ.tail e) (Γ.head e) i = p ∨
            cutPoint κ (Γ.tail e) (Γ.head e) (i + 1) = p then 1 else 0) =
          (if cutPoint κ (Γ.tail e) (Γ.head e) i = p then 1 else 0) +
            if cutPoint κ (Γ.tail e) (Γ.head e) (i + 1) = p then 1 else 0 := fun i => by
        by_cases h : cutPoint κ (Γ.tail e) (Γ.head e) i = p <;>
          by_cases h' : cutPoint κ (Γ.tail e) (Γ.head e) (i + 1) = p <;> simp [h, h']
        exact absurd (cutPoint_injective κ (Γ.tail_ne_head e) (h.trans h'.symm)) (by omega)
      rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_add_distrib,
        (sum_piece_ends κ _ _ p).1, (sum_piece_ends κ _ _ p).2, h2, hI]
      ring
    rw [hsum]
    by_cases hnew : ∃ (e : Fin Γ.numEdges) (i : Fin (κ (Γ.tail e) (Γ.head e))),
        cutPoint κ (Γ.tail e) (Γ.head e) (i + 1) = p
    · obtain ⟨e, i, rfl⟩ := hnew
      have hkey : ∀ e' n, n ≤ κ (Γ.tail e') (Γ.head e') + 1 →
          cutPoint κ (Γ.tail e') (Γ.head e') n = cutPoint κ (Γ.tail e) (Γ.head e) (i + 1) →
          e' = e ∧ n = i.1 + 1 := fun e' n hn h => by
        obtain ⟨ht, hh, rfl⟩ := eq_of_cutPoint_eq κ (Γ.tail_ne_head e) (Γ.meetsWell e e')
          (Nat.succ_pos i.1) (Nat.succ_le_of_lt i.2) hn h.symm
        exact ⟨Γ.eq_of_ends (Sym2.eq_iff.2 (.inl ⟨ht, hh⟩)), rfl⟩
      have huniq : ∀ e', e' ≠ e → I e' = 0 := fun e' he => Finset.sum_eq_zero fun i' _ =>
        if_neg fun h => he (hkey e' _ (by omega) h).1
      have h1 : I e = 1 := by
        rw [hI]
        refine (Finset.sum_eq_single i (fun i' _ hi => if_neg fun h => hi ?_) (by simp)).trans
          (if_pos rfl)
        exact Fin.ext (Nat.succ.inj (hkey e _ (by omega) h).2)
      rw [Finset.sum_eq_single e (fun e' _ he => huniq e' he) (by simp), h1,
        Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun e' _ h => ?_)]
      · decide
      rcases h with h | h
      · have := (hkey e' 0 (Nat.zero_le _) ((cutPoint_zero κ _ _).trans h)).2
        omega
      · obtain ⟨rfl, h'⟩ := hkey e' _ le_rfl ((cutPoint_last κ _ _).trans h)
        omega
    · simp only [not_exists] at hnew
      have h0 : ∀ e, I e = 0 := fun e => Finset.sum_eq_zero fun i _ => if_neg (hnew e i)
      rw [Finset.sum_eq_zero fun e _ => h0 e, mul_zero, add_zero]
      refine Γ.degree p ?_
      have old : ∀ (e : Fin Γ.numEdges) (n : ℕ), n ≤ κ (Γ.tail e) (Γ.head e) + 1 →
          cutPoint κ (Γ.tail e) (Γ.head e) n = p → p ∈ Set.range Γ.tail ∪ Set.range Γ.head := by
        intro e n hn h
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · exact .inl ⟨e, (cutPoint_zero κ _ _).symm.trans h⟩
        rcases eq_or_lt_of_le hn with rfl | hlt
        · exact .inr ⟨e, (cutPoint_last κ _ _).symm.trans h⟩
        · refine absurd ?_ (hnew e ⟨n - 1, by omega⟩)
          rwa [show n - 1 + 1 = n by omega]
      rcases hp with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact old _ _ (Nat.le_of_lt (finSigmaFinEquiv.symm x).2.isLt) hx
      · exact old _ _ (Nat.succ_le_of_lt (finSigmaFinEquiv.symm x).2.isLt) hx
  flow p := by
    simp only [Finset.sum_filter]
    rw [Γ.sum_splitPieces κ fun a =>
        if cutPoint κ (Γ.tail a.1) (Γ.head a.1) (a.2 + 1) = p then Γ.thickness a.1 else 0,
      Γ.sum_splitPieces κ fun a =>
        if cutPoint κ (Γ.tail a.1) (Γ.head a.1) a.2 = p then Γ.thickness a.1 else 0]
    have h : ∀ (e : Fin Γ.numEdges) (f : Fin (κ (Γ.tail e) (Γ.head e) + 1) → Prop)
        [DecidablePred f], (∑ i, if f i then Γ.thickness e else 0) =
          Γ.thickness e * ∑ i, if f i then 1 else 0 := fun e f _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    simp only [h, (fun e => (sum_piece_ends κ (Γ.tail e) (Γ.head e) p).1),
      (fun e => (sum_piece_ends κ (Γ.tail e) (Γ.head e) p).2),
      mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_filter (fun e => Γ.tail e = p), Γ.flow p]

/-- The segment of a piece and its place on it. -/
noncomputable def splitEquiv :
    Fin (Γ.split κ).numEdges ≃ Σ e : Fin Γ.numEdges, Fin (κ (Γ.tail e) (Γ.head e) + 1) :=
  finSigmaFinEquiv.symm

/-- Where a piece starts. -/
@[simp]
theorem split_tail (x : Fin (Γ.split κ).numEdges) : (Γ.split κ).tail x =
    cutPoint κ (Γ.tail (Γ.splitEquiv κ x).1) (Γ.head (Γ.splitEquiv κ x).1)
      (Γ.splitEquiv κ x).2 :=
  rfl

/-- Where a piece ends. -/
@[simp]
theorem split_head (x : Fin (Γ.split κ).numEdges) : (Γ.split κ).head x =
    cutPoint κ (Γ.tail (Γ.splitEquiv κ x).1) (Γ.head (Γ.splitEquiv κ x).1)
      ((Γ.splitEquiv κ x).2 + 1) :=
  rfl

/-- A piece is as thick as its segment. -/
@[simp]
theorem split_thickness (x : Fin (Γ.split κ).numEdges) :
    (Γ.split κ).thickness x = Γ.thickness (Γ.splitEquiv κ x).1 :=
  rfl

/-- The segment of a piece. -/
noncomputable def splitParent (x : Fin (Γ.split κ).numEdges) : Fin Γ.numEdges :=
  (Γ.splitEquiv κ x).1

/-- **The pieces form a subdivision.** -/
theorem isSubdivision_split : IsSubdivision Γ (Γ.split κ) (Γ.splitParent κ) where
  tail_mem x := cutPoint_mem κ (Nat.le_of_lt (Γ.splitEquiv κ x).2.isLt)
  head_mem x := cutPoint_mem κ (Nat.succ_le_of_lt (Γ.splitEquiv κ x).2.isLt)
  forward x := by
    refine ⟨((κ (Γ.tail (Γ.splitParent κ x)) (Γ.head (Γ.splitParent κ x)) : ℝ) + 1)⁻¹,
      by positivity, ?_⟩
    simp only [split_tail, split_head, splitParent, cutPoint, AffineMap.lineMap_apply_module,
      Nat.cast_add, Nat.cast_one, add_div, one_div]
    module
  thickness_eq _ := rfl
  exists_first e := ⟨(Γ.splitEquiv κ).symm ⟨e, 0⟩, by simp [splitParent],
    by rw [split_tail, Equiv.apply_symm_apply, Fin.val_zero, cutPoint_zero]⟩
  exists_last e := ⟨(Γ.splitEquiv κ).symm ⟨e, Fin.last _⟩, by simp [splitParent],
    by rw [split_head, Equiv.apply_symm_apply, Fin.val_last, cutPoint_last]⟩

end PlaneWeb

end GlFoam
