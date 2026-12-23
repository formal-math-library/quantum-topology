import Canon.Lemmas.GarsideBaxter.Polyhedron.Extension

/-!
# Weights on chains

Weights on a finite set give weights on its nonempty subsets whose positive members form a chain,
as in the barycentric subdivision. The chain complex of a map to an ordered set has as faces the
finite sets with totally ordered image.

* `GarsideBaxter.Polyhedron.gapWeight`: the weight of a subset.
* `GarsideBaxter.Polyhedron.sum_gapWeight`: these weights have the same total.
* `GarsideBaxter.Polyhedron.chainComplex`: the chain complex.
-/

open Set Topology

namespace GarsideBaxter.Polyhedron

section Gap

variable {α : Type*} [Fintype α]

open Classical in
/-- The drop from the weights on a subset to those off it, or zero if there is none. -/
noncomputable def gap (S : Finset α) (w : α → ℝ) : ℝ :=
  if h : S.Nonempty then
    max 0 (S.inf' h w - Finset.univ.sup' (h.mono (Finset.subset_univ S))
      (fun i => if i ∈ S then 0 else w i))
  else 0

/-- The barycentric weight of a subset. -/
noncomputable def gapWeight (S : Finset α) (w : α → ℝ) : ℝ := S.card * gap S w

/-- Drops are not negative. -/
theorem gap_nonneg (S : Finset α) (w : α → ℝ) : 0 ≤ gap S w := by
  rw [gap]; split_ifs <;> simp

/-- Barycentric weights are not negative. -/
theorem gapWeight_nonneg (S : Finset α) (w : α → ℝ) : 0 ≤ gapWeight S w :=
  mul_nonneg (Nat.cast_nonneg _) (gap_nonneg S w)

/-- Barycentric weights are continuous. -/
theorem continuous_gapWeight (S : Finset α) : Continuous (gapWeight S) := by
  classical
  refine continuous_const.mul ?_
  unfold gap
  by_cases h : S.Nonempty
  · simp only [dif_pos h]
    refine continuous_const.max ((Continuous.finset_inf'_apply h fun i _ => continuous_apply i).sub
      (Continuous.finset_sup'_apply _ fun i _ => ?_))
    by_cases hi : i ∈ S <;> simp only [hi, ↓reduceIte]
    · exact continuous_const
    · exact continuous_apply i
  · simp only [dif_neg h]
    exact continuous_const

/-- A subset of positive weight carries larger weights than everything off it. -/
theorem lt_of_gapWeight_pos {S : Finset α} {w : α → ℝ} (h : 0 < gapWeight S w) :
    S.Nonempty ∧ ∀ i ∈ S, 0 < w i ∧ ∀ j ∉ S, w j < w i := by
  classical
  have hg : 0 < gap S w := pos_of_mul_pos_right h (Nat.cast_nonneg _)
  by_cases hS : S.Nonempty
  · refine ⟨hS, fun i hi => ?_⟩
    rw [gap, dif_pos hS, lt_max_iff, sub_pos] at hg
    replace hg := hg.resolve_left (lt_irrefl 0)
    have hi' : (S.inf' hS w) ≤ w i := Finset.inf'_le _ hi
    have h0 := Finset.le_sup' (fun j => if j ∈ S then 0 else w j) (Finset.mem_univ i)
    simp only [hi, ↓reduceIte] at h0
    refine ⟨by linarith, fun j hj => ?_⟩
    have := Finset.le_sup' (fun j => if j ∈ S then 0 else w j) (Finset.mem_univ j)
    simp only [hj, ↓reduceIte] at this
    linarith
  · rw [gap, dif_neg hS] at hg
    exact absurd hg (lt_irrefl 0)

/-- The subsets of positive weight form a chain. -/
theorem subset_or_subset_of_gapWeight_pos {S T : Finset α} {w : α → ℝ} (hS : 0 < gapWeight S w)
    (hT : 0 < gapWeight T w) : S ⊆ T ∨ T ⊆ S := by
  by_contra h
  simp only [not_or, Finset.not_subset] at h
  obtain ⟨⟨i, hi, hiT⟩, j, hj, hjS⟩ := h
  have h1 := ((lt_of_gapWeight_pos hS).2 i hi).2 j hjS
  have h2 := ((lt_of_gapWeight_pos hT).2 j hj).2 i hiT
  exact lt_asymm h1 h2

open Classical in
/-- Lowering all positive weights by the least one lowers exactly the drop of the support. -/
theorem gap_sub_min {w : α → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hP : (Finset.univ.filter fun i => 0 < w i).Nonempty) (S : Finset α) :
    gap S w = gap S (fun i => max 0 (w i - (Finset.univ.filter fun i => 0 < w i).inf' hP w)) +
      if S = Finset.univ.filter (fun i => 0 < w i)
        then (Finset.univ.filter fun i => 0 < w i).inf' hP w else 0 := by
  set P := Finset.univ.filter fun i => 0 < w i with hPdef
  set m := P.inf' hP w with hm
  set w' := fun i => max 0 (w i - m) with hw'
  obtain ⟨p, hp, hpm⟩ := Finset.exists_mem_eq_inf' hP w
  have hPmem : ∀ i, i ∈ P ↔ 0 < w i := fun i => by simp [hPdef]
  have hmP : ∀ i ∈ P, m ≤ w i := fun i hi => Finset.inf'_le _ hi
  have hmpos : 0 < m := hm ▸ hpm ▸ (hPmem p).1 hp
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [if_neg fun h : ∅ = P => hP.ne_empty h.symm, add_zero]
    simp [gap]
  rw [gap, gap, dif_pos hS, dif_pos hS]
  by_cases hsub : S ⊆ P
  · rcases hsub.eq_or_ssubset with rfl | hlt
    · have hout : ∀ v : α → ℝ, (∀ i ∉ P, v i = 0) →
          Finset.univ.sup' (hS.mono (Finset.subset_univ P)) (fun i => if i ∈ P then 0 else v i)
            = 0 := fun v hv => by
        refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) ?_
        · split_ifs with hi
          · exact le_rfl
          · exact (hv i hi).le
        · exact (if_pos hp).ge.trans
            (Finset.le_sup' (fun i => if i ∈ P then 0 else v i) (Finset.mem_univ p))
      have h0 : ∀ i ∉ P, w i = 0 := fun i hi =>
        le_antisymm (not_lt.1 fun h => hi ((hPmem i).2 h)) (hw i)
      have hin : P.inf' hS w' = 0 := by
        refine le_antisymm ((Finset.inf'_le w' hp).trans ?_) (Finset.le_inf' _ _ fun i _ => ?_)
        · simp [hw', ← hpm, hm]
        · exact le_max_left _ _
      rw [hout w h0, hout w' fun i hi => by simp [hw', h0 i hi, hmpos.le], hin, if_pos rfl,
        ← hm]
      simp [hmpos.le]
    · rw [if_neg hlt.ne, add_zero]
      obtain ⟨j, hjP, hjS⟩ := Finset.exists_of_ssubset hlt
      obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' hS w
      have hin : S.inf' hS w' = S.inf' hS w - m := by
        refine le_antisymm ((Finset.inf'_le w' hi).trans ?_) (Finset.le_inf' _ _ fun k hk => ?_)
        · simp only [hw', he]
          exact max_le (sub_nonneg.2 (hmP i (hsub hi))) le_rfl
        · exact le_max_of_le_right (sub_le_sub_right (Finset.inf'_le w hk) m)
      obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' (hS.mono (Finset.subset_univ S))
        fun i => if i ∈ S then 0 else w i
      have hjle := Finset.le_sup' (fun i => if i ∈ S then 0 else w i) (Finset.mem_univ j)
      simp only [hjS, ↓reduceIte] at hjle
      set o := Finset.univ.sup' (hS.mono (Finset.subset_univ S)) (fun i => if i ∈ S then 0 else w i)
        with ho
      have hout : Finset.univ.sup' (hS.mono (Finset.subset_univ S))
          (fun i => if i ∈ S then 0 else w' i) = o - m := by
        have hmo : m ≤ o := (hmP j hjP).trans hjle
        refine le_antisymm (Finset.sup'_le _ _ fun l _ => ?_) ?_
        · split_ifs with hl
          · exact sub_nonneg.2 hmo
          · refine max_le (sub_nonneg.2 hmo) (sub_le_sub_right ?_ m)
            exact (if_neg hl).ge.trans (Finset.le_sup'
              (fun i => if i ∈ S then 0 else w i) (Finset.mem_univ l))
        · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ k))
          rw [hk] at hmo ⊢
          by_cases hl : k ∈ S
          · simp only [hl, ↓reduceIte] at hmo ⊢
            linarith
          · simp only [hl, ↓reduceIte] at hmo ⊢
            exact le_max_right _ _
      rw [hin, hout, sub_sub_sub_cancel_right]
  · obtain ⟨i, hi, hiP⟩ := Finset.not_subset.1 hsub
    have hwi : w i = 0 := le_antisymm (not_lt.1 fun h => hiP ((hPmem i).2 h)) (hw i)
    have hz : ∀ v : α → ℝ, v i = 0 → max 0 (S.inf' hS v -
        Finset.univ.sup' (hS.mono (Finset.subset_univ S)) fun i => if i ∈ S then 0 else v i)
          = 0 := fun v hv => by
      refine max_eq_left (sub_nonpos.2 ((Finset.inf'_le v hi).trans (hv.le.trans ?_)))
      exact (if_pos hi).ge.trans
        (Finset.le_sup' (fun i => if i ∈ S then 0 else v i) (Finset.mem_univ i))
    rw [if_neg fun h : S = P => hiP (h ▸ hi), hz w hwi, hz w' (by simp [hw', hwi, hmpos.le]),
      add_zero]

/-- **Barycentric subdivision**: the weights of the subsets have the total of the weights. -/
theorem sum_gapWeight [DecidableEq α] {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∑ S : Finset α, gapWeight S w = ∑ i, w i := by
  classical
  induction hn : (Finset.univ.filter fun i => 0 < w i).card using Nat.strong_induction_on
    generalizing w with
  | _ n ih =>
    by_cases hP : (Finset.univ.filter fun i => 0 < w i).Nonempty
    · set P := Finset.univ.filter fun i => 0 < w i with hPdef
      set m := P.inf' hP w
      set w' := fun i => max 0 (w i - m)
      obtain ⟨p, hp, hpm⟩ := Finset.exists_mem_eq_inf' hP w
      have hmem : ∀ i, i ∈ P ↔ 0 < w i := fun i => by simp [hPdef]
      have hmpos : 0 < m := by
        change 0 < P.inf' hP w
        rw [hpm]
        exact (hmem p).1 hp
      have hlt : (Finset.univ.filter fun i => 0 < w' i) ⊂ P := by
        refine Finset.ssubset_iff_of_subset (fun i hi => (hmem i).2 ?_) |>.2 ⟨p, hp, ?_⟩
        · simp only [w', Finset.mem_filter, Finset.mem_univ, true_and, lt_max_iff,
            lt_self_iff_false, false_or, sub_pos] at hi
          exact hmpos.trans hi
        · simp only [w', Finset.mem_filter, Finset.mem_univ, true_and, m, hpm, sub_self, max_self,
            lt_self_iff_false, not_false_eq_true]
      have h1 : ∀ S : Finset α, gapWeight S w =
          gapWeight S w' + (if S = P then (S.card : ℝ) * m else 0) := fun S => by
        rw [gapWeight, gapWeight, gap_sub_min hw hP S, mul_add]
        split_ifs <;> simp [w', m, hPdef]
      have h2 : ∀ i, w i = w' i + (if i ∈ P then m else 0) := fun i => by
        by_cases hi : i ∈ P
        · have hle : m ≤ w i := Finset.inf'_le _ hi
          simp [w', hi, max_eq_right (sub_nonneg.2 hle)]
        · have h0 : w i = 0 := le_antisymm (not_lt.1 fun h => hi ((hmem i).2 h)) (hw i)
          simp [w', hi, h0, hmpos.le]
      rw [Finset.sum_congr rfl fun S _ => h1 S, Finset.sum_congr rfl fun i _ => h2 i,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ P,
        Finset.sum_ite_mem]
      rw [ih _ (hn ▸ Finset.card_lt_card hlt) (fun i => le_max_left _ _) rfl]
      simp [w']
    · have h0 : ∀ i, w i = 0 := fun i => le_antisymm (not_lt.1 fun h => hP ⟨i, by simp [h]⟩) (hw i)
      have : ∀ S : Finset α, gapWeight S w = 0 := fun S => by
        refine le_antisymm (not_lt.1 fun h => ?_) (gapWeight_nonneg S w)
        obtain ⟨⟨i, hi⟩, hpos⟩ := lt_of_gapWeight_pos h
        exact (hpos i hi).1.ne' (h0 i)
      simp [this, h0]

end Gap

variable {ι P : Type*} [Preorder P]

/-- The complex of the finite sets with totally ordered image. -/
def chainComplex (ρ : ι → P) : PreAbstractSimplicialComplex ι where
  faces := {s | s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, ρ a ≤ ρ b ∨ ρ b ≤ ρ a}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ ht hne => ⟨hne, fun a ha b hb => hs.2 a (ht ha) b (ht hb)⟩⟩

/-- A chain has a greatest member. -/
theorem exists_greatest {ρ : ι → P} {s : Finset ι} (hs : s ∈ (chainComplex ρ).faces) :
    ∃ a ∈ s, ∀ b ∈ s, ρ b ≤ ρ a := by
  classical
  induction hs.1 using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, by simp⟩
  | cons a t ha ht ih =>
    obtain ⟨c, hc, hle⟩ := ih ((chainComplex ρ).isRelLowerSet_faces hs |>.2
      (Finset.subset_cons ha) ht)
    rcases hs.2 a (Finset.mem_cons_self a t) c (Finset.mem_cons_of_mem hc) with h | h
    · refine ⟨c, Finset.mem_cons_of_mem hc, fun b hb => ?_⟩
      rcases Finset.mem_cons.1 hb with rfl | hb
      · exact h
      · exact hle b hb
    · refine ⟨a, Finset.mem_cons_self a t, fun b hb => ?_⟩
      rcases Finset.mem_cons.1 hb with rfl | hb
      · exact le_rfl
      · exact (hle b hb).trans h

open Classical in
/-- A point above all members of a chain, taken as the greatest member. -/
noncomputable def chainTop (ρ : ι → P) (default : P) (s : Finset ι) : P :=
  if h : ∃ a ∈ s, ∀ b ∈ s, ρ b ≤ ρ a then ρ h.choose else default

/-- The top of a chain is above its members. -/
theorem le_chainTop {ρ : ι → P} (d : P) {s : Finset ι} (hs : s ∈ (chainComplex ρ).faces) {b : ι}
    (hb : b ∈ s) : ρ b ≤ chainTop ρ d s := by
  rw [chainTop, dif_pos (exists_greatest hs)]
  exact (exists_greatest hs).choose_spec.2 b hb

/-- The top of a chain is attained. -/
theorem exists_eq_chainTop {ρ : ι → P} (d : P) {s : Finset ι} (hs : s ∈ (chainComplex ρ).faces) :
    ∃ a ∈ s, chainTop ρ d s = ρ a := by
  rw [chainTop, dif_pos (exists_greatest hs)]
  exact ⟨_, (exists_greatest hs).choose_spec.1, rfl⟩

/-- A larger chain has a larger top. -/
theorem chainTop_mono {ρ : ι → P} (d : P) {s t : Finset ι} (hs : s ∈ (chainComplex ρ).faces)
    (ht : t ∈ (chainComplex ρ).faces) (hst : s ⊆ t) : chainTop ρ d s ≤ chainTop ρ d t := by
  obtain ⟨a, ha, he⟩ := exists_eq_chainTop d hs
  exact he ▸ le_chainTop d ht (hst ha)

end GarsideBaxter.Polyhedron
