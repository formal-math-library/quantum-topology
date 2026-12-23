/-
Braids that show the pictures of the crossing relation.
-/
import Canon.Lemmas.Homfly.SkeinCategory.Spanning
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsPlaced
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsStrands
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Tangle.FramingClass
import Canon.Lemmas.Tangle.GraphBraid.Levels
import Canon.Lemmas.Tangle.Ribbon.SlabClass
import Canon.Lemmas.Tangle.StrandLinking

/-!
# Braids that show the pictures of the crossing relation

The standard pictures of a positive crossing, a negative crossing and two parallel strands are
framed braids, members of the braiding of two upward points, of its inverse and of the identity.

## Main results

* `FurtherTheorems.SLnInjective.isStrandFamily_strands`: families of standard strands.
* `FurtherTheorems.SLnInjective.strand_eq`: the standard strands of the relations between webs.
-/

open scoped ContDiff
open Set Skein TangleB CategoryTheory MonoidalCategory Real

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {m : ℕ}

/-- Standard strands with pairwise different places at both sides are disjoint if any two of them
have different heights or the same order at both sides. -/
theorem isStrandFamily_strands {a b c : Fin m → ℝ} (ha : ∀ k, |a k| ≤ 1) (hb : ∀ k, |b k| ≤ 1)
    (hc : ∀ k, |c k| ≤ 1) (ha' : Function.Injective a) (hb' : Function.Injective b)
    (h : ∀ k l, k ≠ l → c k = c l → 0 < (a k - a l) * (b k - b l)) :
    IsStrandFamily (fun k t => a k + (b k - a k) * smoothTransition ((t + 1) / 2))
      (fun k t => c k * hill t) fun _ _ => 0 := by
  have hS (t : ℝ) : smoothTransition ((t + 1) / 2) ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hlow (t : ℝ) (ht : t ≤ -1) : smoothTransition ((t + 1) / 2) = 0 :=
    smoothTransition.zero_of_nonpos (by linarith)
  have hhigh (t : ℝ) (ht : 1 ≤ t) : smoothTransition ((t + 1) / 2) = 1 :=
    smoothTransition.one_of_one_le (by linarith)
  refine ⟨fun k => ⟨?_, contDiff_const.mul contDiff_hill, contDiff_const⟩, fun k t => ⟨?_, ?_⟩,
    fun k t ht => ⟨?_, ?_, sin_zero, cos_zero⟩, fun k t ht => ⟨?_, ?_, sin_zero, cos_zero⟩,
    fun k l t h1 h2 => ?_⟩
  · exact contDiff_const.add (contDiff_const.mul
      (smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)))
  · obtain ⟨h1, h2⟩ := hS t
    have h3 := abs_le.1 (ha k)
    have h4 := abs_le.1 (hb k)
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · rw [abs_mul, abs_of_nonneg (hill_nonneg t)]
    exact mul_le_one₀ (hc k) (hill_nonneg t) (hill_le_one t)
  · rw [hlow t ht, hlow (-1) le_rfl]
  · rw [hill_of_one_le (by rw [abs_of_nonpos (by linarith)]; linarith), mul_zero]
  · rw [hhigh t ht, hhigh 1 le_rfl]
  · rw [hill_of_one_le (ht.trans (le_abs_self t)), mul_zero]
  · by_contra hkl
    obtain ⟨h3, h4⟩ := hS t
    have h5 : a k - a l + (b k - b l - (a k - a l)) * smoothTransition ((t + 1) / 2) = 0 := by
      linarith
    by_cases ht : |t| < 1
    · have h6 := h k l hkl (mul_right_cancel₀ (hill_pos_iff.2 ht).ne' h2)
      obtain h7 | h7 := h3.eq_or_lt
      · rw [← h7, mul_zero, add_zero] at h5
        rw [h5, zero_mul] at h6
        exact lt_irrefl 0 h6
      · have h8 := mul_pos h6 h7
        have h9 := mul_nonneg (mul_self_nonneg (a k - a l)) (sub_nonneg.2 h4)
        have h10 := congrArg ((a k - a l) * ·) h5
        simp only [mul_zero] at h10
        linarith
    · obtain ht | ht := le_abs.1 (not_lt.1 ht)
      · rw [hhigh t ht] at h5
        exact hkl (hb' (by linarith))
      · rw [hlow t (by linarith)] at h5
        exact hkl (ha' (by linarith))

/-- A standard strand. -/
theorem strand_eq (a b h : ℝ) : WebPicture.strand a b h =
    strandPicture (fun t => a + (b - a) * smoothTransition ((t + 1) / 2)) (fun t => h * hill t)
      fun _ => 0 := by
  have e : (!₂[0, -sin 0, cos 0] : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp
  rw [strandPicture, e]
  rfl

/-- The strands of a crossing with the heights `c` and `-c`, and, for `c = 0`, the parallel strands
next to it. -/
theorem isStrandFamily_two {b c : ℝ} (h : |c| = 1 ∧ b = -1 / 2 ∨ c = 0 ∧ b = 1 / 2) :
    IsStrandFamily (fun k t => (![1 / 2, -1 / 2] : Fin 2 → ℝ) k +
      ((![b, -b] : Fin 2 → ℝ) k - (![1 / 2, -1 / 2] : Fin 2 → ℝ) k) *
        smoothTransition ((t + 1) / 2)) (fun k t => (![c, -c] : Fin 2 → ℝ) k * hill t)
      fun _ _ => 0 := by
  have hb : |b| = 1 / 2 := by
    obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := h <;> norm_num [abs_of_nonneg]
  have hb0 : b ≠ 0 := by
    rintro rfl
    norm_num at hb
  have hc : |c| ≤ 1 := by
    obtain ⟨h, -⟩ | ⟨rfl, -⟩ := h
    · exact h.le
    · norm_num
  refine isStrandFamily_strands (fun k => ?_) (fun k => ?_) (fun k => ?_) (fun k l => ?_)
    (fun k l => ?_) fun k l => ?_
  · fin_cases k <;> norm_num [abs_of_nonneg]
  · fin_cases k <;> simp [hb] <;> norm_num
  · fin_cases k <;> simpa using hc
  · fin_cases k <;> fin_cases l <;> norm_num
  · fin_cases k <;> fin_cases l <;> simp [eq_neg_iff_add_eq_zero, neg_eq_iff_add_eq_zero, hb0]
  · intro hkl hkl'
    obtain ⟨h, -⟩ | ⟨rfl, rfl⟩ := h
    · have h0 : c = 0 := by
        fin_cases k <;> fin_cases l <;> simp at hkl hkl'
        · linarith
        · linarith
      norm_num [h0] at h
    · fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | norm_num

/-- The word of the diagram of a braid of two graphs with one crossing. -/
theorem isMorseWord_of_two {W H : ℝ} {P : Fin 2 → ℝ → ℝ × ℝ} (h : IsGraphBraid W H P)
    (d : Fin 2 → Bool) {z₀ : ℝ} (hz₀ : z₀ ∈ Ioo 0 H)
    (hx : ∀ z ∈ Icc (0 : ℝ) H, (P 0 z).1 = (P 1 z).1 ↔ z = z₀)
    (hs : (deriv (P 1) z₀).1 < (deriv (P 0) z₀).1) :
    (h.tangle d).IsMorseWord
      [⟨[], .box (decide ((P 0 z₀).2 < (P 1 z₀).2), d 0, d 1), []⟩] := by
  have hz : z₀ ∈ Icc 0 H := Ioo_subset_Icc_self hz₀
  have h01 := (hx z₀ hz).2 rfl
  have hk (k : Fin 2) : (P k z₀).1 = (P 0 z₀).1 := by
    fin_cases k
    · rfl
    · exact h01.symm
  refine h.isMorseWord_tangle d [⟨z₀, 0, 1, [], []⟩] (List.pairwise_singleton _ _) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_
  all_goals simp only [List.mem_singleton, forall_eq]
  · exact hz₀
  · exact h01
  · exact fun e => absurd (h.inj 0 1 z₀ hz (Prod.ext h01 e)) (by simp)
  · intro k _
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact hs
  · exact ⟨List.Pairwise.nil, fun k => by simp [hk k]⟩
  · exact ⟨List.Pairwise.nil, fun k => by simp [hk k]⟩
  · intro z hz hne k l e
    have h2 : (P 0 z).1 ≠ (P 1 z).1 := fun e => hne ((hx z hz).1 e).symm
    fin_cases k <;> fin_cases l
    · rfl
    · exact absurd e h2
    · exact absurd e.symm h2
    · rfl

/-- The word of the diagram of the crossing. -/
theorem isMorseWord_crossing_braid {c : ℝ} (hc : |c| = 1) :
    (isStrandFamily_two (b := -1 / 2) (Or.inl ⟨hc, rfl⟩)).braid.toTangleB.IsMorseWord
      [⟨[], .box (decide (0 < c), false, false), []⟩] := by
  have H := isStrandFamily_two (b := -1 / 2) (Or.inl ⟨hc, rfl⟩)
  obtain ⟨r, hr, hS⟩ := Curve.exists_pos_hasDerivAt_smoothTransition (x := 1 / 2) (by norm_num)
    (by norm_num)
  have hS' : HasDerivAt (fun t : ℝ => smoothTransition ((t + 1) / 2)) (r * (1 / 2)) 0 := by
    refine HasDerivAt.comp (h₂ := smoothTransition) (h := fun t : ℝ => (t + 1) / 2) 0 ?_
      (((hasDerivAt_id (0 : ℝ)).add_const 1).div_const 2)
    norm_num at hS ⊢
    exact hS
  have h0 : smoothTransition ((8 * (1 / 2) - 4 + 1) / 2) = 1 / 2 := by
    have e : (8 * (1 / 2) - 4 + 1) / 2 = (1 / 2 : ℝ) := by norm_num
    rw [e, GaussLinking.smoothTransition_one_half]
  have h := isMorseWord_of_two H.isGraphBraid (fun _ => false) (z₀ := 1 / 2)
    ⟨by norm_num, by norm_num⟩ (fun z _ => ?_) ?_
  · have e : ((8 : ℝ) * (1 / 2) - 4) = 0 := by norm_num
    simp only [strandCurve, e, hill_zero, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have e' : (-c / 8 < - -c / 8) ↔ 0 < c := by
      constructor <;> intro h <;> linarith
    rwa [decide_eq_decide.2 e'] at h
  · simp only [strandCurve, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro e
      have := GaussLinking.eq_one_half_of_smoothTransition_eq (x := (8 * z - 4 + 1) / 2)
        (by linarith)
      linarith
    · rintro rfl
      rw [h0]
      norm_num
  · rw [(hasDerivAt_strandCurve (H.contDiff 0).1 (H.contDiff 0).2.1 _).deriv,
      (hasDerivAt_strandCurve (H.contDiff 1).1 (H.contDiff 1).2.1 _).deriv]
    have e : 8 * (1 / 2) - 4 = (0 : ℝ) := by norm_num
    rw [e]
    refine neg_lt_neg ?_
    rw [((hS'.const_mul _).const_add _).deriv, ((hS'.const_mul _).const_add _).deriv]
    norm_num
    linarith

/-- The crossing is a member of the class of the crossing. -/
theorem isClassOf_crossing_braid {c : ℝ} (hc : |c| = 1) :
    (FramedHom.crossing (decide (0 < c)) false false).IsClassOf
      (isStrandFamily_two (b := -1 / 2) (Or.inl ⟨hc, rfl⟩)).braid :=
  (FramedHom.isBlackboardOn_crossing _ false false).isClassOf fun _ hU bU =>
    FramedTangleB.freeEndIsotopic_of_isMorseWord_of_length_le_one bU
      (FramedTangleB.graphBraid_isBlackboard _ _) le_rfl
      (hU ▸ TangleB.isMorseWord_crossing _ false false) (isMorseWord_crossing_braid hc)
      fun h => absurd h (List.cons_ne_nil _ _)

/-- Strands that keep their order are a member of the identity. -/
theorem isClassOf_strands_of_lt {y h : Fin m → ℝ → ℝ} (H : IsStrandFamily y h fun _ _ => 0)
    (hy : ∀ k l t, k < l → y l t < y k t) :
    (FramedHom.strands (List.replicate m false)).IsClassOf H.braid := by
  have hlt (k l : Fin m) (z : ℝ) (hkl : k < l) :
      (strandCurve (y k) (h k) z).1 < (strandCurve (y l) (h l) z).1 := by
    have := hy k l (8 * z - 4) hkl
    simp only [strandCurve]
    linarith
  have hb : H.braid.toTangleB.botWord = List.replicate m false := by
    refine (H.isGraphBraid.botWord_tangle _ (σ := List.finRange m) ?_ List.mem_finRange).trans ?_
    · exact (List.pairwise_lt_finRange m).imp fun {k l} hkl => hlt k l 0 hkl
    · simp
  have hW : H.braid.toTangleB.IsMorseWord [] := by
    refine H.isGraphBraid.isMorseWord_tangle _ [] List.Pairwise.nil (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) fun z _ _ k l e => ?_
    by_contra hkl
    obtain hkl | hkl := lt_or_gt_of_ne hkl
    · exact (hlt k l z hkl).ne e
    · exact (hlt l k z hkl).ne' e
  exact hb ▸ FramedHom.isClassOf_strands_of_isMorseWord_nil
    (FramedTangleB.graphBraid_isBlackboard _ _) hW

/-- The union of the pictures of two standard strands. -/
theorem iUnion_two_strands (a b c : Fin 2 → ℝ) : ⋃ k : Fin 2,
    strandPicture (fun t => a k + (b k - a k) * smoothTransition ((t + 1) / 2))
      (fun t => c k * hill t) (fun _ => 0) =
    WebPicture.strand (a 0) (b 0) (c 0) ∪ WebPicture.strand (a 1) (b 1) (c 1) := by
  ext x
  simp only [mem_iUnion, Fin.exists_fin_two, ← strand_eq, mem_union]

/-- **Framed braids that show the pictures of the crossing relation.**  They are members of the
braiding of two upward points, of its inverse and of the identity. -/
theorem exists_crossing_pictures : ∃ T : Fin 3 → FramedTangleB 2 0,
    ShowsPictures middleBall T
      ![WebPicture.crossing 1, WebPicture.crossing (-1), WebPicture.parallel] ∧
    (∀ i, (T i).width = 1 ∧ (T i).height = 1 ∧ IsPlain (T i)) ∧
    ∀ i, FT.IsMember ((![(β_ (FT.of [false]) (FT.of [false])).hom,
      (β_ (FT.of [false]) (FT.of [false])).inv, 𝟙 (FT.of [false] ⊗ FT.of [false])] :
        Fin 3 → (FT.of [false] ⊗ FT.of [false] ⟶ FT.of [false] ⊗ FT.of [false])) i) (T i) := by
  have h1 : |(1 : ℝ)| = 1 := by norm_num
  have h2 : |(-1 : ℝ)| = 1 := by norm_num
  have h (i : Fin 3) : |(![1, -1, 0] : Fin 3 → ℝ) i| = 1 ∧
      (![-1 / 2, -1 / 2, 1 / 2] : Fin 3 → ℝ) i = -1 / 2 ∨ (![1, -1, 0] : Fin 3 → ℝ) i = 0 ∧
        (![-1 / 2, -1 / 2, 1 / 2] : Fin 3 → ℝ) i = 1 / 2 := by
    fin_cases i
    · exact Or.inl ⟨h1, rfl⟩
    · exact Or.inl ⟨h2, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hS0 : smoothTransition ((-1 + 1) / 2) = 0 :=
    smoothTransition.zero_of_nonpos (by norm_num)
  have hS1 : smoothTransition ((1 + 1) / 2) = 1 := smoothTransition.one_of_one_le (by norm_num)
  refine ⟨fun i => (isStrandFamily_two (h i)).braid, ?_,
    fun i => ⟨rfl, rfl, (isStrandFamily_two (h i)).isPlain⟩, fun i => ?_⟩
  · have h' := showsPictures_strands (fun i => isStrandFamily_two (h i)) ?_ ?_
    · convert h' using 1
      funext i
      rw [iUnion_two_strands]
      fin_cases i <;> simp [WebPicture.crossing, WebPicture.parallel, neg_div]
    · rintro i j _ ⟨k, rfl⟩
      exact ⟨k, by simp only [hS0, mul_zero]⟩
    · rintro i j _ ⟨k, rfl⟩
      simp only [hS1, mul_one, add_sub_cancel]
      have hb : (![-1 / 2, -1 / 2, 1 / 2] : Fin 3 → ℝ) i =
            (![-1 / 2, -1 / 2, 1 / 2] : Fin 3 → ℝ) j ∨
          (![-1 / 2, -1 / 2, 1 / 2] : Fin 3 → ℝ) i =
            -(![-1 / 2, -1 / 2, 1 / 2] : Fin 3 → ℝ) j := by
        fin_cases i <;> fin_cases j <;> norm_num
      obtain hb | hb := hb
      · exact ⟨k, by rw [hb]⟩
      · refine ⟨Equiv.swap 0 1 k, ?_⟩
        rw [hb]
        fin_cases k <;> simp
  · fin_cases i
    · refine (?_ : FT.IsMember (β_ (FT.of [false]) (FT.of [false])).hom _)
      rw [← Homfly.crossing_true_eq_braiding]
      have h3 := isClassOf_crossing_braid h1
      rwa [decide_eq_true one_pos] at h3
    · refine (?_ : FT.IsMember (β_ (FT.of [false]) (FT.of [false])).inv _)
      rw [← Homfly.crossing_false_eq_braiding]
      have h3 := isClassOf_crossing_braid h2
      rwa [decide_eq_false (by norm_num)] at h3
    · refine isClassOf_strands_of_lt (isStrandFamily_two (b := 1 / 2) (c := 0) (Or.inr ⟨rfl, rfl⟩))
        fun k l t hkl => ?_
      fin_cases k <;> fin_cases l <;> first | exact absurd hkl (by decide) | norm_num

end FurtherTheorems.SLnInjective
