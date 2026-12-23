/-
Sums of perturbations of the pairs of vertices of a cube.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.PairTerms

/-!
# Sums of perturbations of pairs

The perturbations of the pairs of vertices at the times of the cobordisms form a family which splits
where the metrics break.  The sums of the perturbations at one vertex split in the same way if they
are written with the times before and after the pieces.

## Main results

* `FurtherProofs.SingularCube.isCollarTerm_collarTerm`: the perturbations of the pairs at the
  times of the cobordisms.
* `FurtherProofs.SingularCube.collarSum_eq_pairSum`: their sums.
* `FurtherProofs.SingularCube.pairSum_eq_left`, `FurtherProofs.SingularCube.pairSum_eq_right`:
  the sums split.
-/

open SingularInstanton Finset

namespace FurtherProofs.SingularCube

variable {N : ℕ} {v w s r u : Fin N → Fin 2} {τ τ' : Fin N → ℝ} {a a' t T R R' c : ℝ}
  {d : (Fin N → Fin 2) → (Fin N → Fin 2) → PairTerm N}

theorem PairTerm.IsFor.mono {d : PairTerm N} (h : d.IsFor R v u) (hR : R ≤ R') : d.IsFor R' v u :=
  { h with le_add := fun h1 i hi j hj => (h.le_add h1 i hi j hj).trans (by gcongr) }

private theorem differing_comm : differing v u = differing u v := by
  ext i
  rw [mem_differing, mem_differing, ne_comm]

private theorem neg_eq_add {i : Fin N} (h : τ' i = τ i + c) : (-τ') i = (-τ) i + -c := by
  rw [Pi.neg_apply, Pi.neg_apply, h, neg_add]

theorem pairPath_of_lt (h : r < s) :
    pairPath d s r τ a a' = (d s r).coefficient τ • (d s r).before a' := if_pos h

theorem pairPath_of_gt (h : s < r) :
    pairPath d s r τ a a' = (d r s).coefficient τ • (d r s).after a := by
  rw [pairPath, if_neg h.asymm, if_pos h]

private theorem exists_lastTime_add_lt {A : Finset (Fin N)} (hA : A.Nonempty) (τ : Fin N → ℝ)
    (h : a ≤ 3 / 4 ∧ (a ≤ 7 / 16 ∨ ∃ i, A = {i})) : ∃ i ∈ A, lastTime A τ + a < τ i + 1 := by
  obtain ⟨h1, h2 | ⟨i, rfl⟩⟩ := h
  · obtain ⟨i, hi, h3⟩ := exists_lastTime_le hA τ
    exact ⟨i, hi, by linarith⟩
  · exact ⟨i, mem_singleton_self i, by rw [lastTime_singleton]; linarith⟩

/-- **The perturbations of the pairs** at the times of the cobordisms. -/
theorem isCollarTerm_collarTerm (hd : ∀ s r, r < s → (d s r).IsFor R s r) (s r : Fin N → Fin 2) :
    IsCollarTerm R s r (collarTerm d s r) := by
  have key : ∀ a b : Fin 2, a ≤ b → a ≠ b → a = 0 ∧ b = 1 := by decide
  by_cases h1 : r < s
  · have h := hd s r h1
    have h2 : collarTerm d s r = fun z => (d s r).coefficient z.1 • (d s r).before
        (-lastTime (differing s r) (-z.1) - z.2) := funext fun z => pairPath_of_lt h1
    have h3 (τ : Fin N → ℝ) {i} (hi : i ∈ differing s r) : -τ i ≤ _ := le_lastTime hi (τ := -τ)
    rw [h2]
    refine ⟨(h.contDiff_coefficient.comp contDiff_fst).smul (h.contDiff_before.comp
      ((contDiff_lastTime.comp contDiff_fst.neg).neg.sub contDiff_snd)), fun {τ τ' c t} h4 => ?_,
      fun {τ t} h4 i hi => ?_, fun {τ t} h4 => ?_, fun h4 => h.le_add (smul_ne_zero_iff.1 h4).1⟩
    · rw [h.coefficient_congr h4, lastTime_eq_add (differing_nonempty h1) fun i hi =>
        neg_eq_add (h4 i hi)]
      ring_nf
    · have h5 := h.before_ne_zero (smul_ne_zero_iff.1 h4).2
      exact .inl ⟨(key _ _ (h1.le i) (mem_differing.1 hi).symm).2, by linarith [h3 τ hi]⟩
    · obtain ⟨h5, h6⟩ := h.before_ne_zero (smul_ne_zero_iff.1 h4).2
      obtain ⟨i, hi, h7⟩ := exists_lastTime_add_lt (differing_nonempty h1) (-τ) h6
      rw [Pi.neg_apply] at h7
      exact ⟨i, hi, max_lt (by linarith) (by linarith [h3 τ hi])⟩
  by_cases h1 : s < r
  · have h := hd r s h1
    have h2 : collarTerm d s r = fun z => (d r s).coefficient z.1 • (d r s).after
        (z.2 - lastTime (differing r s) z.1 - 1) := funext fun z => pairPath_of_gt h1
    have h3 : differing s r = differing r s := differing_comm
    rw [h2]
    refine ⟨(h.contDiff_coefficient.comp contDiff_fst).smul (h.contDiff_after.comp
      ((contDiff_snd.sub (contDiff_lastTime.comp contDiff_fst)).sub contDiff_const)),
      fun {τ τ' c t} h4 => ?_, fun {τ t} h4 i hi => ?_, fun {τ t} h4 => ?_,
      fun h4 => h3 ▸ h.le_add (smul_ne_zero_iff.1 h4).1⟩
    · rw [h3] at h4
      rw [h.coefficient_congr h4, lastTime_eq_add (differing_nonempty h1) h4]
      ring_nf
    · rw [h3] at hi
      have h5 := h.after_ne_zero (smul_ne_zero_iff.1 h4).2
      exact .inr ⟨(key _ _ (h1.le i) (mem_differing.1 hi).symm).1, by
        linarith [le_lastTime hi (τ := τ)]⟩
    · obtain ⟨h5, h6⟩ := h.after_ne_zero (smul_ne_zero_iff.1 h4).2
      obtain ⟨i, hi, h7⟩ := exists_lastTime_add_lt (differing_nonempty h1) τ h6
      exact ⟨i, h3 ▸ hi, max_lt (by linarith [le_lastTime hi (τ := τ)]) (by linarith)⟩
  · have h2 : collarTerm d s r = 0 := funext fun z => by
      rw [collarTerm, pairPath, if_neg ‹_›, if_neg h1, Pi.zero_apply]
    rw [h2]
    exact ⟨contDiff_const, fun _ => rfl, fun h => (h rfl).elim, fun h => (h rfl).elim,
      fun h => (h rfl).elim⟩

/-- **The sums at the times of the cobordisms.** -/
theorem collarSum_eq_pairSum (hT : 1 ≤ T) (hs : s ≤ v) (hu : u ≤ s) :
    collarSum T (collarTerm d s) v s u (τ, t) = pairSum d T v s u τ
      (t - lastTime (differing v s) τ - 1) (-lastTime (differing s u) (-τ) - t) := by
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨hr, hrv⟩ := mem_Icc.1 hr
  by_cases h : cylinderWeight T v r u τ = 0
  · rw [h, mul_zero, zero_smul, zero_smul]
  have h1 := lt_of_cylinderWeight_ne_zero h
  refine congrArg _ ?_
  by_cases hrs : r < s
  · rw [collarTerm, pairPath_of_lt hrs, pairPath_of_lt hrs, differing_eq_union hrs.le hr,
      lastTime_union (differing_nonempty hrs) fun i hi => ?_]
    obtain ⟨j, hj⟩ := differing_nonempty hrs
    refine ⟨j, hj, ?_⟩
    rw [Pi.neg_apply, Pi.neg_apply]
    linarith [h1 j ((mem_differing_iff hs hrs.le).2 (.inr hj)) i hi]
  by_cases hsr : s < r
  · rw [collarTerm, pairPath_of_gt hsr, pairPath_of_gt hsr, differing_eq_union hrv hsr.le,
      union_comm, lastTime_union (differing_nonempty hsr) fun i hi => ?_]
    obtain ⟨j, hj⟩ := differing_nonempty hsr
    exact ⟨j, hj, by linarith [h1 i hi j ((mem_differing_iff hsr.le hu).2 (.inl hj))]⟩
  · rw [collarTerm, pairPath, pairPath, if_neg hrs, if_neg hrs, if_neg hsr, if_neg hsr]

/-! ### The sums split -/

theorem vertexOnset_congr (hs : s ≤ v) (hu : u ≤ s) (h : ∀ i ∈ differing v u, τ' i = τ i + c) :
    vertexOnset T v s u τ' a a' = vertexOnset T v s u τ a a' := by
  rw [vertexOnset, vertexOnset, cylinderWeight_congr hs hu h,
    onset_congr fun i hi => h i ((mem_differing_iff hs hu).2 (.inl hi)),
    onset_congr fun i hi => neg_eq_add (h i ((mem_differing_iff hs hu).2 (.inr hi)))]

theorem pairSum_congr (hd : ∀ s r, r < s → (d s r).IsFor R s r) (hs : s ≤ v) (hu : u ≤ s)
    (h : ∀ i ∈ differing v u, τ' i = τ i + c) :
    pairSum d T v s u τ' a a' = pairSum d T v s u τ a a' := by
  refine sum_congr rfl fun r hr => ?_
  have h1 {i} (hi : i ∈ differing s r) := h i (mem_differing_of_mem_Icc (mem_Icc.2 ⟨hu, hs⟩) hr hi)
  obtain ⟨hr, hrv⟩ := mem_Icc.1 hr
  rw [cylinderWeight_congr hs hu h, cylinderWeight_congr hrv hr h]
  refine congrArg _ ?_
  by_cases hrs : r < s
  · rw [pairPath_of_lt hrs, pairPath_of_lt hrs, (hd s r hrs).coefficient_congr fun i => h1]
  by_cases hsr : s < r
  · rw [pairPath_of_gt hsr, pairPath_of_gt hsr, (hd r s hsr).coefficient_congr fun i hi =>
      h1 (differing_comm ▸ hi)]
  · rw [pairPath, pairPath, if_neg hrs, if_neg hrs, if_neg hsr, if_neg hsr]

/-- **The factors split**: before much later pieces. -/
theorem vertexOnset_eq_left (hT : 1 ≤ T) (hR : T ≤ R) (hs : s ≤ v) (hw : w ≤ s) (hu : u ≤ w)
    (h : ∀ i ∈ differing v w, ∀ j ∈ differing w u, τ i + R + 1 ≤ τ j) (ha : s = w → 1 ≤ a') :
    vertexOnset T v s u τ a a' = vertexOnset T v s w τ a a' := by
  rw [vertexOnset, vertexOnset, cylinderWeight_eq_left hs hw hu fun i hi j hj => by
    linarith [h i hi j hj]]
  refine congrArg _ (congrArg _ ?_)
  rcases hw.eq_or_lt with rfl | h1
  · rw [onset_eq_one (ha rfl), onset_eq_one (ha rfl)]
  · rw [differing_eq_union hw hu, onset_union (differing_nonempty h1) fun i hi j hj => ?_]
    rw [Pi.neg_apply, Pi.neg_apply]
    linarith [h j ((mem_differing_iff hs hw).2 (.inr hj)) i hi]

/-- **The factors split**: after much earlier pieces. -/
theorem vertexOnset_eq_right (hT : 1 ≤ T) (hR : T ≤ R) (hw : w ≤ v) (hs : s ≤ w) (hu : u ≤ s)
    (h : ∀ i ∈ differing v w, ∀ j ∈ differing w u, τ i + R + 1 ≤ τ j) (ha : s = w → 1 ≤ a) :
    vertexOnset T v s u τ a a' = vertexOnset T w s u τ a a' := by
  rw [vertexOnset, vertexOnset, cylinderWeight_eq_right hw hs hu fun i hi j hj => by
    linarith [h i hi j hj]]
  refine congrArg _ (congrArg (· * _) ?_)
  rcases hs.eq_or_lt with rfl | h1
  · rw [onset_eq_one (ha rfl), onset_eq_one (ha rfl)]
  · rw [differing_eq_union hw hs, union_comm, onset_union (differing_nonempty h1)
      fun i hi j hj => by linarith [h i hi j ((mem_differing_iff hs hu).2 (.inl hj))]]

/-- **The sums split**: before much later pieces. -/
theorem pairSum_eq_left (hT : 1 ≤ T) (hR : T ≤ R) (hd : ∀ s r, r < s → (d s r).IsFor R s r)
    (hs : s ≤ v) (hw : w ≤ s) (hu : u ≤ w)
    (h : ∀ i ∈ differing v w, ∀ j ∈ differing w u, τ i + R + 1 ≤ τ j) (ha : s = w → 1 ≤ a') :
    pairSum d T v s u τ a a' = pairSum d T v s w τ a a' := by
  refine (sum_subset (Icc_subset_Icc_left hu) fun r hr hr' => ?_).symm.trans
    (sum_congr rfl fun r hr => ?_)
  · obtain ⟨hr, hrv⟩ := mem_Icc.1 hr
    obtain ⟨j, hj⟩ := not_forall.1 fun h => hr' (mem_Icc.2 ⟨h, hrv⟩)
    by_contra h0
    obtain ⟨h1, h2⟩ := smul_ne_zero_iff.1 h0
    have hsr : ¬s < r := fun h3 => hj ((hw.trans h3.le) j)
    have hrs : r < s := by_contra fun h3 => h2 (by rw [pairPath, if_neg h3, if_neg hsr])
    rw [pairPath_of_lt hrs] at h2
    obtain ⟨h2, h3⟩ := smul_ne_zero_iff.1 h2
    have key : ∀ a b c d e : Fin 2, b ≤ a → c ≤ b → e ≤ d → ¬c ≤ d → a ≠ d ∧ b ≠ d ∧ c ≠ e := by
      decide
    obtain ⟨h4, h5, h6⟩ := key _ _ _ _ _ (hs j) (hw j) (hr j) hj
    rcases hw.eq_or_lt with rfl | h7
    · linarith [ha rfl, (hd _ _ hrs).before_ne_zero h3]
    · obtain ⟨i, hi⟩ := differing_nonempty h7
      have h8 := h i ((mem_differing_iff hs hw).2 (.inr hi)) j (mem_differing.2 h6)
      by_cases h9 : s i = r i
      · have key : ∀ a b c : Fin 2, b ≤ a → c ≤ b → a ≠ b → a ≠ c := by decide
        linarith [lt_of_cylinderWeight_ne_zero (mul_ne_zero_iff.1 h1).2 j (mem_differing.2 h4) i
          (mem_differing.2 (h9 ▸ key _ _ _ (hw i) (hu i) (mem_differing.1 hi)))]
      · linarith [(hd _ _ hrs).le_add h2 i (mem_differing.2 h9) j (mem_differing.2 h5)]
  · obtain ⟨hr, hrv⟩ := mem_Icc.1 hr
    have h' (i) (hi : i ∈ differing v w) (j) (hj : j ∈ differing w u) : τ i + T + 1 ≤ τ j := by
      linarith [h i hi j hj]
    rw [cylinderWeight_eq_left hs hw hu h', cylinderWeight_eq_left hrv hr hu h']

/-- **The sums split**: after much earlier pieces. -/
theorem pairSum_eq_right (hT : 1 ≤ T) (hR : T ≤ R) (hd : ∀ s r, r < s → (d s r).IsFor R s r)
    (hw : w ≤ v) (hs : s ≤ w) (hu : u ≤ s)
    (h : ∀ i ∈ differing v w, ∀ j ∈ differing w u, τ i + R + 1 ≤ τ j) (ha : s = w → 1 ≤ a) :
    pairSum d T v s u τ a a' = pairSum d T w s u τ a a' := by
  refine (sum_subset (Icc_subset_Icc_right hw) fun r hr hr' => ?_).symm.trans
    (sum_congr rfl fun r hr => ?_)
  · obtain ⟨hr, hrv⟩ := mem_Icc.1 hr
    obtain ⟨j, hj⟩ := not_forall.1 fun h => hr' (mem_Icc.2 ⟨hr, h⟩)
    by_contra h0
    obtain ⟨h1, h2⟩ := smul_ne_zero_iff.1 h0
    have hrs : ¬r < s := fun h3 => hj ((h3.le.trans hs) j)
    have hsr : s < r := by_contra fun h3 => h2 (by rw [pairPath, if_neg hrs, if_neg h3])
    rw [pairPath_of_gt hsr] at h2
    obtain ⟨h2, h3⟩ := smul_ne_zero_iff.1 h2
    have key : ∀ a b c d e : Fin 2, d ≤ a → c ≤ b → e ≤ c → ¬d ≤ b → a ≠ b ∧ d ≠ c ∧ d ≠ e := by
      decide
    obtain ⟨h4, h5, h6⟩ := key _ _ _ _ _ (hrv j) (hs j) (hu j) hj
    rcases hs.eq_or_lt with rfl | h7
    · linarith [ha rfl, (hd _ _ hsr).after_ne_zero h3]
    · obtain ⟨i, hi⟩ := differing_nonempty h7
      have h8 := h j (mem_differing.2 h4) i ((mem_differing_iff hs hu).2 (.inl hi))
      by_cases h9 : r i = s i
      · have key : ∀ a b c : Fin 2, b ≤ a → c ≤ b → b ≠ c → a ≠ c := by decide
        linarith [lt_of_cylinderWeight_ne_zero (mul_ne_zero_iff.1 h1).2 i
          (mem_differing.2 (h9 ▸ key _ _ _ (hw i) (hs i) (mem_differing.1 hi))) j
            (mem_differing.2 h6)]
      · linarith [(hd _ _ hsr).le_add h2 j (mem_differing.2 h5) i (mem_differing.2 h9)]
  · obtain ⟨hr, hrv⟩ := mem_Icc.1 hr
    have h' (i) (hi : i ∈ differing v w) (j) (hj : j ∈ differing w u) : τ i + T + 1 ≤ τ j := by
      linarith [h i hi j hj]
    rw [cylinderWeight_eq_right hw hs hu h', cylinderWeight_eq_right hw hrv hr h']

end FurtherProofs.SingularCube
