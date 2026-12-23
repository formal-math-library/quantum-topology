/-
Lemmas only: exactness of the top levels of a grid with a meridian around one mark.
-/
import Canon.Lemmas.Grid.HopfSum.Block
import Canon.Lemmas.Grid.HopfSum.DeleteMarks
import Canon.Lemmas.Grid.HopfSum.Meridian
import Canon.Lemmas.Grid.WeightedLevel

/-!
# The top levels after adding a meridian

Let `G'` be `G` with a meridian around the `O` of the column `c` (a connected sum with a Hopf
link), and weigh the old components as in `G`, the one encircled by `w ≥ 0`, and the meridian by
`v ≥ 0`.  If every level of `G` from `a` on is exact, then every level of `G'` from
`a + (w + v) / 2` on is (`Grid.Diagram.IsMeridianSum.isExactWithin_levelStates`).
-/

open Finsupp

namespace Grid

variable {n : ℕ} {k : Type*} [CommRing k]

/-- The value of a merged line. -/
theorem val_predAbove {m : ℕ} (p : Fin m) (l : Fin (m + 1)) :
    (p.predAbove l : ℕ) = if (p : ℕ) < l then (l : ℕ) - 1 else l := by
  unfold Fin.predAbove
  simp only [Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

namespace Diagram

/-- Exact levels from a threshold on make the states above it exact. -/
theorem isExactWithin_of_levels (G : Diagram n) {S : EmptyRectB n → ℤˣ} {w : G.Component → ℤ}
    {a : ℚ} (h : ∀ s, a ≤ s →
      IsExactWithin (avoidingBoundary k S G.markCells) (G.levelStates w s))
    {b : ℚ} (hb : a ≤ b) :
    IsExactWithin (avoidingBoundary k S G.markCells) {x | b ≤ G.weightedAlexander w x} := by
  refine IsExactWithin.of_fibres (G.weightedAlexander w) (fun t => ?_) fun t z hz x _ hne =>
    avoidingBoundary_apply_eq_zero hz fun r hs ht hr => hne ?_
  · by_cases ht : b ≤ t
    · suffices e : {x | x ∈ {x | b ≤ G.weightedAlexander w x} ∧ G.weightedAlexander w x = t} =
          G.levelStates w t by
        rw [e]
        exact h t (hb.trans ht)
      exact Set.ext fun x => ⟨fun hx => hx.2,
        fun hx => ⟨ht.trans_eq (show G.weightedAlexander w x = t from hx).symm, hx⟩⟩
    · exact fun z hz _ => ⟨0, zero_mem _, fun x hx => absurd (hx.2 ▸ hx.1) ht⟩
  · exact ht ▸ ((G.isClosedUnder_levelStates G.containsMarks_markCells w t r hr).1 hs.2)

namespace IsMeridianSum

variable {G : Diagram n} {G' : Diagram (n + 2)} {c : Fin n}

/-- The cells of the old marks. -/
theorem mem_markCells_iff (h : G.IsMeridianSum G' c) :
    G'.markCells = Prod.map (oldLine c) (oldLine (G.O c)) '' G.markCells ∪
      {(loLine c, loLine (G.O c)), (hiLine c, loLine (G.O c)), (loLine c, hiLine (G.O c)),
        (hiLine c, hiLine (G.O c))} := by
  ext ⟨l, u⟩
  simp only [markCells, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Prod.exists,
    Prod.map_apply, Prod.mk.injEq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hm
    rcases eq_newLine_or_exists_oldLine c l with hl | ⟨i, rfl⟩
    · right
      rcases hl with rfl | rfl <;> rcases h.new_marks with ⟨a, b, d, e⟩ | ⟨a, b, d, e⟩ <;>
        rcases hm with rfl | rfl <;> simp_all
    · left
      rcases hm with rfl | rfl
      · exact ⟨i, G.X i, .inl rfl, rfl, (h.X_old i).symm⟩
      · exact ⟨i, G.O i, .inr rfl, rfl, (h.O_old i).symm⟩
  · rintro (⟨i, t, hm, rfl, rfl⟩ | hm)
    · rcases hm with rfl | rfl
      exacts [.inl (h.X_old i), .inr (h.O_old i)]
    · rcases h.new_marks with ⟨a, b, d, e⟩ | ⟨a, b, d, e⟩ <;>
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

/-- The weighted Alexander function of the old components. -/
def oldAlexander (h : G.IsMeridianSum G' c) (w : G.Component → ℤ)
    (y : Equiv.Perm (Fin (n + 2))) : ℚ :=
  ∑ q, (w q : ℚ) * G'.alexander y (h.component q)

/-- The old components' gradings only see their own marks. -/
theorem isClosedUnder_oldAlexander (h : G.IsMeridianSum G' c) (w : G.Component → ℤ) (b : ℚ) :
    IsClosedUnder (Prod.map (oldLine c) (oldLine (G.O c)) '' G.markCells)
      {y | b ≤ h.oldAlexander w y} := by
  intro r hr
  have hold : h.oldAlexander w r.src = h.oldAlexander w r.tgt := by
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    rw [← sub_eq_zero, G'.alexander_src_sub_tgt r, h.columns_component]
    norm_cast
    rw [Finset.sum_image (oldLine_injective c).injOn]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [h.X_old, h.O_old, hr (oldLine c i, _) ⟨(i, G.X i), .inl rfl, rfl⟩,
      hr (oldLine c i, _) ⟨(i, G.O i), .inr rfl, rfl⟩, sub_zero]
  simp only [Set.mem_ofPred_eq, hold]

/-- The two circles merged twice. -/
theorem merge_lines (j i : Fin n) :
    j.predAbove (j.succ.predAbove (oldLine j i)) = i ∧
      j.predAbove (j.castSucc.predAbove (oldLine j i)) = i ∧
      ∀ l ∈ ({loLine j, midLine j, hiLine j} : Set (Fin (n + 2))),
        j.predAbove (j.succ.predAbove l) = j ∧ j.predAbove (j.castSucc.predAbove l) = j := by
  have hj := val_lines j
  have hi := val_oldLine j i
  refine ⟨Fin.ext ?_, Fin.ext ?_, fun l hl => ⟨Fin.ext ?_, Fin.ext ?_⟩⟩
  · simp only [val_predAbove, Fin.val_succ]
    split_ifs <;> omega
  · simp only [val_predAbove, Fin.val_castSucc]
    split_ifs <;> omega
  all_goals
    rcases hl with rfl | rfl | rfl <;> simp only [val_predAbove, Fin.val_succ, Fin.val_castSucc] <;>
      split_ifs <;> omega

/-- The old circles are those left by the two insertions. -/
theorem succAbove_eq_oldCircle (j i : Fin n) :
    j.succ.succ.succAbove (j.succ.succAbove i) = oldCircle j i ∧
      j.castSucc.succ.succAbove (j.succ.succAbove i) = oldCircle j i := by
  have := val_oldCircle j i
  constructor <;> refine Fin.ext ?_ <;> unfold Fin.succAbove <;>
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] <;> split_ifs <;>
    simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- **A diagonal pair.**  The states through a diagonal pair are exact with all nine cells of the
block marked, in the gradings in which the states of the old grid are. -/
theorem isExactWithin_pair (h : G.IsMeridianSum G' c) {S : EmptyRectB n → ℤˣ}
    (hS : IsSignFunction k S) {S' : EmptyRectB (n + 2) → ℤˣ} (hS' : IsSignFunction k S')
    {w : G.Component → ℤ} {a : ℚ} (hG : ∀ s, a ≤ s →
      IsExactWithin (avoidingBoundary k S G.markCells) (G.levelStates w s))
    {j : Fin (n + 1)} (hj : j = (G.O c).succ ∨ j = (G.O c).castSucc) {b : ℚ}
    (hb : a ≤ b + if j = (G.O c).succ then (w (G.comp c) : ℚ) / 2 else -(w (G.comp c) : ℚ) / 2) :
    IsExactWithin (avoidingBoundary k S' (Prod.map (oldLine c) (oldLine (G.O c)) '' G.markCells ∪
        ({loLine c, midLine c, hiLine c} : Set (Fin (n + 2))) ×ˢ
          ({loLine (G.O c), midLine (G.O c), hiLine (G.O c)} : Set (Fin (n + 2)))))
      {y | b ≤ h.oldAlexander w y ∧ y (hiLine c) = j.succ ∧
        y (midLine c) = j.succ.succAbove (G.O c).succ} := by
  classical
  set r := G.O c with hr
  obtain ⟨T⟩ := nonempty_signAssignment (n + 1)
  set M := Prod.map (oldLine c) (oldLine r) '' G.markCells ∪
    ({loLine c, midLine c, hiLine c} : Set (Fin (n + 2))) ×ˢ
      ({loLine r, midLine r, hiLine r} : Set (Fin (n + 2))) with hM
  -- the merged marks are those of `G`
  have hcr : (c, r) ∈ G.markCells := .inr rfl
  have hm : (fun p : Fin (n + 1) × Fin (n + 1) => (c.predAbove p.1, r.predAbove p.2)) ''
      ((fun p : Fin (n + 2) × Fin (n + 2) => (c.succ.predAbove p.1, j.predAbove p.2)) '' M) =
      G.markCells := by
    rw [Set.image_image]
    have hrow : ∀ l t, t = r.predAbove (j.predAbove l) →
        (∀ i, l = oldLine r i → t = i) ∧
        (l ∈ ({loLine r, midLine r, hiLine r} : Set (Fin (n + 2))) → t = r) := by
      rintro l t rfl
      refine ⟨fun i hi => ?_, fun hl => ?_⟩ <;> rcases hj with rfl | rfl
      · exact hi ▸ (merge_lines r i).1
      · exact hi ▸ (merge_lines r i).2.1
      · exact ((merge_lines r r).2.2 l hl).1
      · exact ((merge_lines r r).2.2 l hl).2
    refine Set.Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨⟨l, u⟩, hp, rfl⟩
      rcases hp with ⟨⟨i, t⟩, hp, e⟩ | ⟨hl, hu⟩
      · simp only [Prod.map_apply, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simp only [(merge_lines c i).1, (hrow _ _ rfl).1 t rfl]
        exact hp
      · simp only [((merge_lines c c).2.2 l hl).1, (hrow _ _ rfl).2 hu]
        exact hcr
    · exact ⟨_, .inl ⟨p, hp, rfl⟩,
        Prod.ext (merge_lines c p.1).1 ((hrow _ _ rfl).1 p.2 rfl)⟩
  have hblock₂ : ∀ p : Fin (n + 2) × Fin (n + 2), (p.1 = c.succ.castSucc ∨ p.1 = c.succ.succ) →
      (p.2 = j.castSucc ∨ p.2 = j.succ) → p ∈ M := by
    rintro ⟨l, u⟩ hl hu
    refine .inr ⟨?_, ?_⟩
    · rcases hl with rfl | rfl
      exacts [.inr (.inl rfl), .inr (.inr rfl)]
    · rcases hj with rfl | rfl <;> rcases hu with rfl | rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      · exact .inl rfl
      · exact .inr (.inl (Fin.succ_castSucc r))
  have hblock₁ : ∀ p : Fin (n + 1) × Fin (n + 1), (p.1 = c.castSucc ∨ p.1 = c.succ) →
      (p.2 = r.castSucc ∨ p.2 = r.succ) →
      p ∈ (fun p : Fin (n + 2) × Fin (n + 2) => (c.succ.predAbove p.1, j.predAbove p.2)) '' M := by
    rintro ⟨l, u⟩ hl hu
    have hpre : ∀ (i : Fin n) (q : Fin (n + 1)), (q = i.succ ∨ q = i.castSucc) →
        ∀ v, (v = i.castSucc ∨ v = i.succ) →
        ∃ l' ∈ ({loLine i, midLine i, hiLine i} : Set (Fin (n + 2))), q.predAbove l' = v := by
      intro i q hq v hv
      have := val_lines i
      rcases hv with rfl | rfl
      · refine ⟨loLine i, .inl rfl, Fin.ext ?_⟩
        rcases hq with rfl | rfl <;> simp only [val_predAbove, Fin.val_castSucc, Fin.val_succ] <;>
          split_ifs <;> omega
      · refine ⟨hiLine i, .inr (.inr rfl), Fin.ext ?_⟩
        rcases hq with rfl | rfl <;> simp only [val_predAbove, Fin.val_castSucc, Fin.val_succ] <;>
          split_ifs <;> omega
    obtain ⟨l', hl', el⟩ := hpre c c.succ (.inl rfl) l hl
    obtain ⟨u', hu', eu⟩ := hpre r j hj u hu
    exact ⟨(l', u'), .inr ⟨hl', hu'⟩, Prod.ext el eu⟩
  -- the states through the pair are those of `G` with the two points inserted
  let ι : Equiv.Perm (Fin n) → Equiv.Perm (Fin (n + 2)) := fun x =>
    insertPoint c.succ.succ j.succ (insertPoint c.succ r.succ x)
  have hmid : midLine c = c.succ.succ.succAbove c.succ :=
    (Fin.succAbove_succ_self c.succ).symm
  have hline : ∀ x, ι x (hiLine c) = j.succ ∧ ι x (midLine c) = j.succ.succAbove r.succ ∧
      ∀ i, ι x (oldCircle c i) = oldCircle r (x i) := fun x => by
    refine ⟨insertPoint_apply_self _ _ _, ?_, fun i => ?_⟩
    · simp only [ι, hmid, insertPoint_apply_succAbove, insertPoint_apply_self]
    · simp only [ι, ← (succAbove_eq_oldCircle c i).1, insertPoint_apply_succAbove]
      rcases hj with rfl | rfl
      exacts [(succAbove_eq_oldCircle r (x i)).1, (succAbove_eq_oldCircle r (x i)).2]
  have hpair : ∀ x, (j = r.succ ∧ ι x (midLine c) = midLine r ∧ ι x (hiLine c) = hiLine r) ∨
      (j ≠ r.succ ∧ ι x (midLine c) = hiLine r ∧ ι x (hiLine c) = midLine r) := fun x => by
    rw [(hline x).1, (hline x).2.1]
    rcases hj with rfl | rfl
    · exact .inl ⟨rfl, Fin.succAbove_succ_self r.succ, rfl⟩
    · refine .inr ⟨Fin.castSucc_lt_succ.ne, ?_, Fin.succ_castSucc r⟩
      rw [Fin.succAbove_of_le_castSucc _ _ (by simp)]
      rfl
  have hval : ∀ x, h.oldAlexander w (ι x) = G.weightedAlexander w x +
      if j = r.succ then -(w (G.comp c) : ℚ) / 2 else (w (G.comp c) : ℚ) / 2 := fun x => by
    have hp : (ι x (midLine c) = midLine r ∧ ι x (hiLine c) = hiLine r) ∨
        (ι x (midLine c) = hiLine r ∧ ι x (hiLine c) = midLine r) :=
      (hpair x).imp (fun e => e.2) fun e => e.2
    have hne : hiLine r ≠ midLine r := by
      have := val_lines r
      simp only [ne_eq, Fin.ext_iff]
      omega
    simp only [oldAlexander, weightedAlexander, h.alexander_of_pair x (hline x).2.2 hp, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rcases hpair x with ⟨e, e', -⟩ | ⟨e, e', -⟩ <;>
      simp only [← hr, e, e', hne, if_true, if_false] <;> ring
  -- exactness upwards
  have hA : IsExactWithin (avoidingBoundary k S G.markCells) {x | b ≤ h.oldAlexander w (ι x)} := by
    have e : {x | b ≤ h.oldAlexander w (ι x)} =
        {x | b + (if j = r.succ then (w (G.comp c) : ℚ) / 2 else -(w (G.comp c) : ℚ) / 2) ≤
          G.weightedAlexander w x} := by
      ext x
      simp only [Set.mem_ofPred_eq, hval]
      split_ifs <;> constructor <;> intro <;> linarith
    rw [e]
    exact G.isExactWithin_of_levels hG hb
  rw [← hm] at hA
  have h₁ := isExactWithin_image_insertPoint hS (.inr ⟨T, rfl⟩) hblock₁ hA
  have h₂ := isExactWithin_image_insertPoint (.inr ⟨T, rfl⟩) hS' hblock₂ h₁
  rw [Set.image_image] at h₂
  suffices e : {y : Equiv.Perm (Fin (n + 2)) | b ≤ h.oldAlexander w y ∧ y (hiLine c) = j.succ ∧
      y (midLine c) = j.succ.succAbove r.succ} = ι '' {x | b ≤ h.oldAlexander w (ι x)} by
    rw [e]
    exact h₂
  refine Set.Subset.antisymm ?_ ?_
  · rintro y ⟨hy, hy₂, hy₁⟩
    have e₂ := insertPoint_removePoint _ _ y hy₂
    have e₁ : removePoint c.succ.succ j.succ y c.succ = r.succ := by
      refine Fin.succAbove_right_injective (p := j.succ) ?_
      refine (insertPoint_apply_succAbove c.succ.succ j.succ _ c.succ).symm.trans ?_
      rw [← hmid]
      exact (congrArg (fun z : Equiv.Perm (Fin (n + 2)) => z (midLine c)) e₂).trans hy₁
    have e : ι (removePoint c.succ r.succ (removePoint c.succ.succ j.succ y)) = y := by
      simp only [ι]
      rw [insertPoint_removePoint _ _ _ e₁]
      exact e₂
    refine ⟨removePoint c.succ r.succ (removePoint c.succ.succ j.succ y), ?_, e⟩
    rw [Set.mem_ofPred_eq, e]
    exact hy
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx, (hline x).1, (hline x).2.1⟩

/-- **Exactness of the top levels with a meridian.**  If every level of `G` from `a` on is exact
and `G'` is `G` with a meridian of weight `v` around a component of weight `w`, then every level
of `G'` from `a + (w + v) / 2` on is exact, for non-negative `v` and `w`. -/
theorem isExactWithin_levelStates (h : G.IsMeridianSum G' c) {S : EmptyRectB n → ℤˣ}
    (hS : IsSignFunction k S) {S' : EmptyRectB (n + 2) → ℤˣ} (hS' : IsSignFunction k S')
    {w : G.Component → ℤ} {w' : G'.Component → ℤ}
    (hw : ∀ i, w' (G'.comp (oldLine c i)) = w (G.comp i)) (hwc : 0 ≤ w (G.comp c))
    (hv : 0 ≤ w' (G'.comp (loLine c))) {a : ℚ} (hG : ∀ s, a ≤ s →
      IsExactWithin (avoidingBoundary k S G.markCells) (G.levelStates w s))
    {s : ℚ} (hs : a + ((w (G.comp c) : ℚ) + w' (G'.comp (loLine c))) / 2 ≤ s) :
    IsExactWithin (avoidingBoundary k S' G'.markCells) (G'.levelStates w' s) := by
  classical
  set r := G.O c with hr
  set b := a + (w (G.comp c) : ℚ) / 2 with hb
  have hwc' : (0 : ℚ) ≤ w (G.comp c) := Int.cast_nonneg hwc
  have vr := val_lines r
  have vc := val_lines c
  have hC : IsExactWithin (avoidingBoundary k S' G'.markCells) {y | b ≤ h.oldAlexander w y} := by
    have hA := h.isExactWithin_pair hS hS' hG (j := r.succ) (.inl rfl) (b := b)
      (by rw [if_pos rfl]; linarith)
    have hB := h.isExactWithin_pair hS hS' hG (j := r.castSucc) (.inr rfl) (b := b)
      (by rw [if_neg Fin.castSucc_lt_succ.ne]; linarith)
    rw [show r.succ.succ.succAbove r.succ = midLine r from Fin.succAbove_succ_self r.succ] at hA
    rw [show r.castSucc.succ.succAbove r.succ = hiLine r by
      rw [Fin.succAbove_of_le_castSucc _ _ (by simp)]; rfl,
      show r.castSucc.succ = midLine r from Fin.succ_castSucc r] at hB
    refine isExactWithin_of_block (c₀ := loLine c) (c₁ := midLine c) (c₂ := hiLine c)
      (r₀ := loLine r) (r₁ := midLine r) (r₂ := hiLine r) (by omega) (by omega) (by omega)
      (by omega) hS' (O := Prod.map (oldLine c) (oldLine r) '' G.markCells)
      ⟨(c, r), .inr rfl, by simp [oldLine_self]⟩ ?_ rfl h.mem_markCells_iff
      (fun u => ⟨G'.O.symm u, .inr (G'.O.apply_symm_apply u)⟩) (fun i => ⟨G'.O i, .inr rfl⟩)
      (h.isClosedUnder_oldAlexander w b) ?_ ?_
    · rintro _ ⟨p, -, rfl⟩
      exact oldLine_ne r p.2
    · convert hA using 1
      exact Set.ext fun y => and_congr_right fun _ => and_comm
    · convert hB using 1
      exact Set.ext fun y => and_congr_right fun _ => and_comm
  -- the level lies above the threshold
  have hcl := G'.isClosedUnder_levelStates G'.containsMarks_markCells w' s
  have hsub : G'.levelStates w' s ⊆ {y | b ≤ h.oldAlexander w y} := by
    intro y hy
    have hy' : G'.weightedAlexander w' y = s := hy
    have hmu := h.alexander_new_le y
    have hw' : ∀ q, w' (h.component q) = w q := fun q => by
      induction q using Quotient.inductionOn with
      | h i => exact hw i
    rw [weightedAlexander, h.sum_component] at hy'
    simp only [hw'] at hy'
    have := mul_le_mul_of_nonneg_left hmu (Int.cast_nonneg hv : (0 : ℚ) ≤ w' (G'.comp (loLine c)))
    simp only [Set.mem_ofPred_eq, oldAlexander]
    linarith
  rw [← Set.inter_eq_right.2 hsub]
  exact isExactWithin_inter_of_isClosedUnder hC hcl

end IsMeridianSum

end Diagram

end Grid
