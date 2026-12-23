/-
The order of the ends of crossing arcs from the signs of their crossings.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingBigon
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingTriangle
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingTurn
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingCircle

/-!
# The order of the ends of a bigon and of a triangle

The signs of the crossings of two arcs of a disc that cross twice, with the order of the
crossings, and those of three arcs that cross pairwise once tell the cyclic order of the ends.

## Main results

* `FloerLinks.MovePlacement.IsUnitArcs.bigon_sides`: the ends of two arcs that cross twice.
* `FloerLinks.MovePlacement.haveSameOrder_bigon`: the same order for two bigons.
* `FloerLinks.MovePlacement.haveSameOrder_triangle`: the same order for two triangles.
-/

open Set Metric Filter Topology Jordan FoamCat ComplexConjugate

noncomputable section

namespace FloerLinks.MovePlacement

variable {α : Fin 2 → ℝ → ℂ} {s s' t t' : ℝ} {P : Set ((Fin 2 × ℝ) × Fin 2 × ℝ)}

/-- Two arcs that cross twice with the second run backwards. -/
theorem IsUnitArcs.reverse (h : IsUnitArcs α P)
    (hP : P = {((0, s), 1, t), ((0, s'), 1, t')}) :
    IsUnitArcs ![α 0, fun u => α 1 (1 - u)] {((0, s), 1, 1 - t), ((0, s'), 1, 1 - t')} := by
  set g : Fin 2 → ℝ → ℝ := ![fun u => u, fun u => 1 - u] with hg
  have he : ∀ i u, ![α 0, fun u => α 1 (1 - u)] i u = α i (g i u) := fun i u => by
    fin_cases i <;> simp [g]
  have hmem : ∀ i u, u ∈ Icc (0 : ℝ) 1 → g i u ∈ Icc (0 : ℝ) 1 := fun i u hu => by
    fin_cases i <;> simp [g, hu.1, hu.2]
  have hgg : ∀ i u, g i (g i u) = u := fun i u => by fin_cases i <;> simp [g]
  have hmap : ∀ p ∈ ({((0, s), 1, 1 - t), ((0, s'), 1, 1 - t')} :
      Set ((Fin 2 × ℝ) × Fin 2 × ℝ)),
      ((p.1.1, g p.1.1 p.1.2), p.2.1, g p.2.1 p.2.2) ∈ P := by
    rintro p (rfl | rfl) <;> simp [g, hP]
  refine ⟨fun i => ?_, fun i => ?_, fun i u hu => ?_, fun i j u hu v hv hij hne => ?_,
    fun p hp => ?_, fun p hp => ?_⟩
  · fin_cases i
    · exact h.continuousOn 0
    · exact (h.continuousOn 1).comp (by fun_prop) fun u hu => by
        simp only [mem_Icc] at hu ⊢; constructor <;> linarith [hu.1, hu.2]
  · fin_cases i <;> simp [(h.norm_ends 0).1, (h.norm_ends 0).2, (h.norm_ends 1).1,
      (h.norm_ends 1).2]
  · rw [he]
    refine h.norm_lt i _ ?_
    fin_cases i <;> simp [g, hu.1, hu.2]
  · rw [he, he] at hij
    have key := h.meet i j _ (hmem i u hu) _ (hmem j v hv) hij fun e => hne (by
      obtain ⟨rfl, e'⟩ := Prod.mk.injEq _ _ _ _ ▸ e
      rw [← hgg i u, e', hgg])
    rw [hP] at key
    have back : ∀ {i j : Fin 2} {x y : ℝ},
        ((i, g i x), j, g j y) ∈ ({((0, s), 1, t), ((0, s'), 1, t')} :
          Set ((Fin 2 × ℝ) × Fin 2 × ℝ)) →
        ((i, x), j, y) ∈ ({((0, s), 1, 1 - t), ((0, s'), 1, 1 - t')} :
          Set ((Fin 2 × ℝ) × Fin 2 × ℝ)) := by
      intro i j x y hm
      simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hm ⊢
      rcases hm with ⟨⟨rfl, h₁⟩, rfl, h₂⟩ | ⟨⟨rfl, h₁⟩, rfl, h₂⟩
      · exact Or.inl ⟨⟨rfl, by simpa [g] using h₁⟩, rfl, by rw [← h₂]; simp [g]⟩
      · exact Or.inr ⟨⟨rfl, by simpa [g] using h₁⟩, rfl, by rw [← h₂]; simp [g]⟩
    exact key.imp back back
  · obtain ⟨h₁, h₂, hne, heq⟩ := h.mem _ (hmap p hp)
    rw [he, he]
    refine ⟨?_, ?_, ?_, heq⟩
    · rcases hp with rfl | rfl <;> simpa [g] using h₁
    · rcases hp with rfl | rfl <;> simpa [g, and_comm] using h₂
    · rcases hp with rfl | rfl <;> simp
  · obtain ⟨v, w, hvw, hd⟩ := h.cross _ (hmap p hp)
    refine ⟨v, -w, ?_, by rwa [neg_mul, Complex.neg_im, neg_ne_zero]⟩
    have hneg : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) :=
      continuous_neg.tendsto' 0 0 neg_zero
    filter_upwards [hvw, hneg.eventually hvw] with u hu hu'
    rcases hp with rfl | rfl <;>
      exact ⟨by simpa [g] using hu.1,
        by simpa [g, sub_add_eq_sub_sub, ← sub_eq_add_neg] using hu'.2⟩

/-- **The ends of two arcs that cross twice.**  The crossings in their order along the second arc:
its ends are on one side of the chord of the first, it crosses at the first crossing to the left
exactly if it starts to the right, and its ends come in the order told by that of the crossings. -/
theorem IsUnitArcs.bigon_sides (h : IsUnitArcs α P)
    (hP : P = {((0, s), 1, t), ((0, s'), 1, t')}) (ht : t < t') {v w : ℂ}
    (hvw : IsUnitStraight α ((0, s), 1, t) v w) (hd : (w * conj v).im ≠ 0) :
    (0 < chordSide (α 0 0) (α 0 1) (α 1 1) ↔ 0 < chordSide (α 0 0) (α 0 1) (α 1 0)) ∧
    (0 < chordSide (α 0 0) (α 1 0) (α 1 1) ↔
      (s' < s ↔ 0 < chordSide (α 0 0) (α 0 1) (α 1 0))) ∧
    (0 < (w * conj v).im ↔ ¬ 0 < chordSide (α 0 0) (α 0 1) (α 1 0)) := by
  have hinj := h.injOn_bigon hP
  obtain ⟨hs, htm, -, hst⟩ := h.mem ((0, s), 1, t) (by simp [hP])
  obtain ⟨hs', htm', -, hst'⟩ := h.mem ((0, s'), 1, t') (by simp [hP])
  dsimp only at hs htm hst hs' htm' hst'
  obtain ⟨J₁, J₂, hc, hJ⟩ : ∃ J₁ J₂, IsCut (sphere 0 1) J₁ J₂ (α 0 '' Icc 0 1) (α 0 0) (α 0 1) ∧
      α 1 0 ∈ J₁ := by
    have hc := h.isCut (hinj 0)
    rcases (hc.union_eq.symm ▸ mem_sphere_zero_iff_norm.2 (h.norm_ends 1).1 :
      α 1 0 ∈ _ ∪ _) with hm | hm
    exacts [⟨_, _, hc, hm⟩, ⟨_, _, hc.symm, hm⟩]
  obtain ⟨hH₀, hH₁, hmid⟩ := h.bigon_facts hP ht hc hJ
  have hb₀ : α 1 0 ∉ ({α 0 0, α 0 1} : Set ℂ) := fun hm => hm.elim hH₀.rim_ne.1 hH₀.rim_ne.2
  have hb₁ : α 1 1 ∉ ({α 0 0, α 0 1} : Set ℂ) := fun hm => hm.elim hH₁.rim_ne.1 hH₁.rim_ne.2
  obtain ⟨q, hq, hqpq⟩ := closure_nonempty_iff.1 ⟨α 0 0, hc.right.left_mem_closure_diff⟩
  obtain ⟨hS, -, hSq⟩ := chordSide_pos_iff_neg hc hJ hb₀ hq hqpq
  refine ⟨chordSide_pos_iff_pos hc hH₁.rim hb₁ hJ hb₀, ?_, ?_⟩
  · -- the order of the ends: the rim arc from the first end of the first arc to that of the second
    obtain ⟨Pa, Pb, ha, hb, hu, hi⟩ := hH₀.exists_split
    rw [← hH₀.mem_iff_of_disjoint hH₁ ha hb hu hi (h.disjoint_bigon hP ht)]
    have hPs : Pa ⊆ sphere 0 1 := (hu ▸ subset_union_left : Pa ⊆ J₁).trans hc.left_subset
    obtain ⟨Pc, hPc, hPu, hPi⟩ := (isJordanCurve_sphere one_pos).exists_arc_compl ha hPs
    have hn₀ := (h.norm_ends 0).1
    have hn₁ := (h.norm_ends 1).1
    have hcut : IsCut (sphere 0 1) Pa Pc (segment ℝ (α 0 0) (α 1 0)) (α 0 0) (α 1 0) :=
      ⟨isJordanCurve_sphere one_pos, ha, hPc, hPu, hPi, isArc_segment ha.ne,
        by rw [inside_sphere one_pos]; exact segment_subset_ball_union hn₀ hn₁ ha.ne⟩
    have hq' : α 0 1 ∉ ({α 0 0, α 1 0} : Set ℂ) := fun hm => hm.elim hc.arc.ne.symm
      hH₀.rim_ne.2.symm
    have hb₁' : α 1 1 ∉ ({α 0 0, α 1 0} : Set ℂ) := fun hm => hm.elim hH₁.rim_ne.1 fun he => by
      have := hinj 1 (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one) he
      norm_num at this
    have hqPc : α 0 1 ∈ Pc := by
      refine ((hPu.symm ▸ mem_sphere_zero_iff_norm.2 (h.norm_ends 0).2 :
        α 0 1 ∈ Pa ∪ Pc)).resolve_left fun hm => hq' (Or.inr ?_)
      exact hi.subset ⟨hm, hb.right_mem⟩
    have e0 : chordSide (α 0 0) (α 1 0) (α 0 1) = -chordSide (α 0 0) (α 0 1) (α 1 0) :=
      chordSide_swap_right _ _ _
    by_cases hm : α 1 1 ∈ Pa
    · obtain ⟨-, -, key⟩ := chordSide_pos_iff_neg hcut hm hb₁' hqPc hq'
      rw [e0, neg_neg_iff_pos] at key
      simp only [hm, key, true_iff]
    · have hm' : α 1 1 ∈ Pc := (hPu.symm ▸ mem_sphere_zero_iff_norm.2 (h.norm_ends 1).2 :
        α 1 1 ∈ Pa ∪ Pc).resolve_left hm
      rw [chordSide_pos_iff_pos hcut.symm hm' hb₁' hqPc hq', e0, neg_pos]
      simp only [hm, false_iff, not_lt]
      exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle hS⟩
  · -- go on from the middle piece across the second cell to the point `q`
    set y := (t + t') / 2 with hy
    have hy₀ : t < y := by rw [hy]; linarith
    have hy₁ : y < t' := by rw [hy]; linarith
    have hy01 : y ∈ Ioo (0 : ℝ) 1 := ⟨htm.1.trans hy₀, hy₁.trans htm'.2⟩
    have hm₂ : α 1 y ∈ inside (J₂ ∪ α 0 '' Icc 0 1) := hmid ⟨y, ⟨hy₀, hy₁⟩, rfl⟩
    have hMarc := isArc_image_uIcc (h.continuousOn 1) (hinj 1) (Ioo_subset_Icc_self htm)
      (Ioo_subset_Icc_self htm') ht.ne
    set M := α 1 '' uIcc t t' with hM
    have hz : ∀ {x u : ℝ}, u ∈ Ioo (0 : ℝ) 1 → α 0 u = α 1 x →
        α 1 x ∈ J₂ ∪ α 0 '' Icc 0 1 := fun hu he =>
      Or.inr (he ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hu))
    obtain ⟨K₁, K₂, hK₁, hK₂, hKu, hKi⟩ :=
      hc.isJordanCurve_right.exists_arcs (hz hs hst) (hz hs' hst') hMarc.1.ne
    have hMsub : M ⊆ inside (J₂ ∪ α 0 '' Icc 0 1) ∪ {α 1 t, α 1 t'} := fun z hz => by
      by_cases hz' : z ∈ ({α 1 t, α 1 t'} : Set ℂ)
      · exact Or.inr hz'
      · exact Or.inl (hmid (uIoo_of_lt ht ▸ hMarc.2.subset ⟨hz, hz'⟩))
    obtain ⟨K, K', hK, hqK⟩ : ∃ K K', IsCut (J₂ ∪ α 0 '' Icc 0 1) K K' M (α 1 t) (α 1 t') ∧
        q ∈ K := by
      have hcut : IsCut (J₂ ∪ α 0 '' Icc 0 1) K₁ K₂ M (α 1 t) (α 1 t') :=
        ⟨hc.isJordanCurve_right, hK₁, hK₂, hKu, hKi, hMarc.1, hMsub⟩
      rcases (hKu.symm ▸ Or.inl hq : q ∈ K₁ ∪ K₂) with hqK | hqK
      exacts [⟨_, _, hcut, hqK⟩, ⟨_, _, hcut.symm, hqK⟩]
    have hyM : α 1 y ∈ M := mem_image_of_mem _ (by rw [uIcc_of_le ht.le]; exact ⟨hy₀.le, hy₁.le⟩)
    have hyq : α 1 y ≠ q := fun he => disjoint_left.1 (Jordan.disjoint_inside _) hm₂
      (Or.inl (he ▸ hq))
    obtain ⟨E, ⟨e, hec, hei, rfl, he0, he1⟩, hEsub⟩ :=
      hK.isJordanCurve_left.exists_crosscut (Or.inr hyM) (Or.inl hqK) hyq
    have hEin : ∀ u ∈ Ioo (0 : ℝ) 1, e u ∈ inside (K ∪ M) := fun u hu =>
      (hEsub (mem_image_of_mem e (Ioo_subset_Icc_self hu))).resolve_right fun hm => by
        rcases hm with hm | hm
        · exact hu.1.ne' (hei (Ioo_subset_Icc_self hu) (left_mem_Icc.2 zero_le_one)
            (hm.trans he0.symm))
        · exact hu.2.ne (hei (Ioo_subset_Icc_self hu) (right_mem_Icc.2 zero_le_one)
            (hm.trans he1.symm))
    set β : Fin 2 → ℝ → ℂ :=
      ![α 0, fun u => if u ≤ y then α 1 u else e ((u - y) / (1 - y))] with hβ
    have hden : 0 < 1 - y := sub_pos.2 hy01.2
    have hpar : ∀ {u : ℝ}, u ∈ Icc y 1 → (u - y) / (1 - y) ∈ Icc (0 : ℝ) 1 := fun hu =>
      ⟨div_nonneg (sub_nonneg.2 hu.1) hden.le, (div_le_one hden).2 (by linarith [hu.2])⟩
    have hq1 : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 (hc.right_subset hq)
    have hlow : ∀ {u : ℝ}, u ≤ y → β 1 u = α 1 u := fun hu => if_pos hu
    have hhigh : ∀ {u : ℝ}, y < u → β 1 u = e ((u - y) / (1 - y)) := fun hu => if_neg hu.not_ge
    have hone : β 1 1 = q := by rw [hhigh hy01.2, div_self hden.ne', he1]
    have hnew : ∀ {u : ℝ}, y < u → u ≤ 1 →
        β 1 u ∈ inside (K ∪ M) ∨ (u = 1 ∧ β 1 u = q) := fun {u} hu hu1 => by
      rcases hu1.lt_or_eq with hlt | rfl
      · exact Or.inl (hhigh hu ▸ hEin _ ⟨div_pos (sub_pos.2 hu) hden,
          (div_lt_one hden).2 (by linarith)⟩)
      · exact Or.inr ⟨rfl, hone⟩
    have hfirst : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → u ≤ y → α 1 u ∉ inside (K ∪ M) ∧ α 1 u ≠ q := by
      intro u hu huy
      refine ⟨fun hm => ?_, fun he => ?_⟩
      · rcases le_or_gt t u with hle | hlt
        · exact hm.1 (Or.inr (mem_image_of_mem _
            (by rw [uIcc_of_le ht.le]; exact ⟨hle, huy.trans hy₁.le⟩)))
        have hin₂ := hK.inside_left_subset hm
        rcases hu.1.eq_or_lt with rfl | hpos
        · exact disjoint_left.1 (Jordan.disjoint_inside _) (hc.inside_right_subset hin₂)
            (hc.left_subset hJ)
        · exact disjoint_left.1 hc.disjoint_inside
            (hH₀.subset_inside (mem_image_of_mem _ (by rw [uIoo_of_lt htm.1]; exact ⟨hpos, hlt⟩)))
            hin₂
      · rcases hu.1.eq_or_lt with rfl | hpos
        · exact hb₀ (hc.inter_eq.subset ⟨hJ, he ▸ hq⟩)
        · exact (h.norm_lt 1 u ⟨hpos, huy.trans_lt hy01.2⟩).ne (he ▸ hq1)
    have hqA : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → α 0 u ≠ q := fun {u} hu he => by
      rcases h.eq_zero_or_one hu (he ▸ hq1) with rfl | rfl
      exacts [hqpq (Or.inl he.symm), hqpq (Or.inr he.symm)]
    have hcases : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 →
        ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → β 1 u = α 0 x → u = t ∧ x = s := by
      intro u hu x hx he
      rcases le_or_gt u y with hle | hgt
      · rw [hlow hle] at he
        rcases h.eq_or_eq_of_mem hP hu ⟨x, hx, he.symm⟩ with rfl | rfl
        · exact ⟨rfl, hinj 0 hx (Ioo_subset_Icc_self hs) (he.symm.trans hst.symm)⟩
        · exact absurd hle hy₁.not_ge
      · rcases hnew hgt hu.2 with hin | ⟨-, hq'⟩
        · exact absurd (Or.inr ⟨x, hx, he.symm⟩) (hK.inside_left_subset hin).1
        · exact absurd (he.symm.trans hq') (hqA hx)
    have hinj₁ : InjOn (β 1) (Icc 0 1) := by
      intro u hu u' hu' he
      rcases le_or_gt u y with hle | hgt <;> rcases le_or_gt u' y with hle' | hgt'
      · exact hinj 1 hu hu' (by rwa [hlow hle, hlow hle'] at he)
      · rw [hlow hle] at he
        rcases hnew hgt' hu'.2 with hin | ⟨-, hq'⟩
        exacts [absurd (he ▸ hin) (hfirst hu hle).1, absurd (he.trans hq') (hfirst hu hle).2]
      · rw [hlow hle'] at he
        rcases hnew hgt hu.2 with hin | ⟨-, hq'⟩
        exacts [absurd (he ▸ hin) (hfirst hu' hle').1,
          absurd (he.symm.trans hq') (hfirst hu' hle').2]
      · rw [hhigh hgt, hhigh hgt'] at he
        have := hei (hpar ⟨hgt.le, hu.2⟩) (hpar ⟨hgt'.le, hu'.2⟩) he
        rw [div_left_inj' hden.ne'] at this
        linarith
    have hβarcs : IsUnitArcs β {((0, s), 1, t)} := by
      refine ⟨fun i => ?_, fun i => ?_, fun i u hu => ?_, fun i j u hu x hx hij hne => ?_,
        fun p hp => ?_, fun p hp => ?_⟩
      · fin_cases i
        · exact h.continuousOn 0
        · show ContinuousOn (β 1) (Icc 0 1)
          rw [← Icc_union_Icc_eq_Icc hy01.1.le hy01.2.le]
          refine (((h.continuousOn 1).mono (Icc_subset_Icc le_rfl hy01.2.le)).congr
            fun u hu => hlow hu.2).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
          refine (hec.comp (by fun_prop) fun u hu => hpar hu).congr fun u hu => ?_
          rcases hu.1.eq_or_lt with rfl | hlt
          · simp [hlow le_rfl, he0]
          · exact hhigh hlt
      · fin_cases i
        · exact h.norm_ends 0
        · exact ⟨(hlow hy01.1.le).symm ▸ (h.norm_ends 1).1, hone.symm ▸ hq1⟩
      · fin_cases i
        · exact h.norm_lt 0 u hu
        · rcases le_or_gt u y with hle | hgt
          · exact (hlow hle).symm ▸ h.norm_lt 1 u hu
          · rcases hnew hgt hu.2.le with hin | ⟨hu1, -⟩
            · have := hc.inside_right_subset (hK.inside_left_subset hin)
              rwa [inside_sphere one_pos, mem_ball_zero_iff] at this
            · exact absurd hu1 hu.2.ne
      · fin_cases i <;> fin_cases j
        · exact absurd (congrArg _ (hinj 0 hu hx hij)) hne
        · obtain ⟨rfl, rfl⟩ := hcases hx hu hij.symm
          exact Or.inl rfl
        · obtain ⟨rfl, rfl⟩ := hcases hu hx hij
          exact Or.inr rfl
        · exact absurd (congrArg _ (hinj₁ hu hx hij)) hne
      · rw [mem_singleton_iff.1 hp]
        exact ⟨hs, htm, by simp, hst.trans (hlow hy₀.le).symm⟩
      · rw [mem_singleton_iff.1 hp]
        exact ⟨v, w, by
          filter_upwards [hvw, ((continuous_const_add t).tendsto' 0 t (add_zero t)).eventually
            (Iio_mem_nhds hy₀)] with u hu hu'
          exact ⟨hu.1, by
            show β 1 (t + u) = β 1 t + u • w
            rw [hlow (le_of_lt hu'), hlow hy₀.le]; exact hu.2⟩, hd⟩
    have hvw' : IsUnitStraight β ((0, s), 1, t) v w := by
      filter_upwards [hvw, ((continuous_const_add t).tendsto' 0 t (add_zero t)).eventually
        (Iio_mem_nhds hy₀)] with u hu hu'
      exact ⟨hu.1, by
        show β 1 (t + u) = β 1 t + u • w
        rw [hlow (le_of_lt hu'), hlow hy₀.le]; exact hu.2⟩
    obtain ⟨hturn, -, hopp⟩ := turn_iff_chordSide hβarcs rfl hvw' hd (T := Homeomorph.refl ℂ)
      (l := 1) (R := 0) one_pos (fun z _ => (one_smul ℝ z).symm) (by simp)
    simp only [Homeomorph.refl_apply, id] at hturn hopp
    rw [hone] at hturn hopp
    rw [hlow hy01.1.le] at hopp
    rw [hturn, hopp]
    exact ⟨fun h' => h'.not_gt, fun h' => (le_of_not_gt h').lt_of_ne hS⟩

/-- The ends of the arcs in the chart are distinct. -/
theorem IsArcs.injective_arcEnd {a : ℕ} {c : ℝ × ℝ} {r : ℝ} {γ : Fin a → ℝ → ℝ × ℝ}
    {P : Set ((Fin a × ℝ) × Fin a × ℝ)} (h : IsArcs c r γ P) :
    Function.Injective (arcEnd γ) := by
  rintro ⟨i, b⟩ ⟨j, b'⟩ he
  obtain ⟨rfl, hu⟩ := h.unitArcs.eq_of_end (i := i) (s := if b then 1 else 0)
    (t := if b' then 1 else 0) (by cases b <;> simp) (by cases b' <;> simp)
    (congrArg (unitChart c h.pos) he)
  cases b <;> cases b' <;> simp_all

/-- The ends lie on the circle. -/
theorem IsArcs.norm_arcEnd {a : ℕ} {c : ℝ × ℝ} {r : ℝ} {γ : Fin a → ℝ → ℝ × ℝ}
    {P : Set ((Fin a × ℝ) × Fin a × ℝ)} (h : IsArcs c r γ P) (x : Fin a × Bool) :
    ‖planeVector c (arcEnd γ x)‖ = r := by
  obtain ⟨i, _ | _⟩ := x
  exacts [(h.norm_ends i).1, (h.norm_ends i).2]

/-- The chord of two ends leaves every other end on a side. -/
theorem IsArcs.chordSide_arcEnd_ne {a : ℕ} {c : ℝ × ℝ} {r : ℝ} {γ : Fin a → ℝ → ℝ × ℝ}
    {P : Set ((Fin a × ℝ) × Fin a × ℝ)} (h : IsArcs c r γ P) {x y z : Fin a × Bool} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) :
    chordSide (unitChart c h.pos (arcEnd γ x)) (unitChart c h.pos (arcEnd γ y))
      (unitChart c h.pos (arcEnd γ z)) ≠ 0 := by
  have hn : ∀ x, ‖unitChart c h.pos (arcEnd γ x)‖ = 1 := fun x => by
    rw [norm_unitChart, h.norm_arcEnd, div_self h.pos.ne']
  have hi := (unitChart c h.pos).injective.comp h.injective_arcEnd
  exact chordSide_ne_zero (hn x) (hn y) (hn z) (hi.ne hxy) (hi.ne hxz) (hi.ne hyz)

/-- The sides at the ends of a bigon in the chart, from the sign at its first crossing along the
first arc and the order along the second. -/
theorem IsArcs.bigon_signs {c : ℝ × ℝ} {r : ℝ} {γ : Fin 2 → ℝ → ℝ × ℝ} {s₁ s₂ t₁ t₂ : ℝ}
    (hs : s₁ < s₂) (h : IsArcs c r γ {((0, s₁), 1, t₁), ((0, s₂), 1, t₂)}) :
    let z := fun i u => unitChart c h.pos (γ i u)
    (0 < chordSide (z 0 0) (z 0 1) (z 1 0) ↔ ¬ (IsLeftTurn γ ((0, s₁), 1, t₁) ↔ t₁ < t₂)) ∧
    (0 < chordSide (z 0 0) (z 0 1) (z 1 1) ↔ ¬ (IsLeftTurn γ ((0, s₁), 1, t₁) ↔ t₁ < t₂)) ∧
    (0 < chordSide (z 0 0) (z 1 0) (z 1 1) ↔ IsLeftTurn γ ((0, s₁), 1, t₁)) := by
  intro z
  have hz : IsUnitArcs z {((0, s₁), 1, t₁), ((0, s₂), 1, t₂)} := h.unitArcs
  obtain ⟨v, w, hvw, hd, hl⟩ := h.exists_unitStraight (p := ((0, s₁), 1, t₁)) (Or.inl rfl)
  obtain ⟨v', w', hvw', hd'⟩ := hz.cross ((0, s₂), 1, t₂) (Or.inr rfl)
  obtain ⟨hm₁, -, -, e₁⟩ := hz.mem ((0, s₁), 1, t₁) (Or.inl rfl)
  obtain ⟨hm₂, -, -, e₂⟩ := hz.mem ((0, s₂), 1, t₂) (Or.inr rfl)
  rw [hl]
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · obtain ⟨h₁, h₂, h₃⟩ := hz.bigon_sides rfl hlt hvw hd
    simp only [hlt, iff_true]
    refine ⟨by rw [h₃, not_not], by rw [h₁, h₃, not_not], ?_⟩
    rw [h₂, h₃]
    simp [hs.not_gt]
  · exact absurd (hz.injOn_bigon rfl 0 (Ioo_subset_Icc_self hm₁) (Ioo_subset_Icc_self hm₂)
      (e₁.trans ((congrArg (z 1) heq).trans e₂.symm))) hs.ne
  · obtain ⟨h₁, h₂, -⟩ := hz.bigon_sides (pair_comm _ _) hgt hvw' hd'
    have hr := hz.reverse rfl
    have hw : IsUnitStraight ![z 0, fun u => z 1 (1 - u)] ((0, s₁), 1, 1 - t₁) v (-w) := by
      have hneg : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) :=
        continuous_neg.tendsto' 0 0 neg_zero
      filter_upwards [hvw, hneg.eventually hvw] with u hu hu'
      exact ⟨hu.1, by simpa [sub_add_eq_sub_sub, ← sub_eq_add_neg] using hu'.2⟩
    obtain ⟨-, -, h₃⟩ := hr.bigon_sides rfl (sub_lt_sub_left hgt 1) hw
      (by rwa [neg_mul, Complex.neg_im, neg_ne_zero])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, neg_mul, Complex.neg_im,
      neg_pos, h₁] at h₃
    have hS : 0 < (w * conj v).im ↔ 0 < chordSide (z 0 0) (z 0 1) (z 1 0) := by
      constructor
      · exact fun hp => by_contra fun hn => hp.not_gt (h₃.2 hn)
      · exact fun hp => (le_of_not_gt fun hn => h₃.1 hn hp).lt_of_ne hd.symm
    simp only [hgt.not_gt, iff_false, not_not]
    refine ⟨hS.symm, h₁.trans hS.symm, ?_⟩
    rw [h₂, hS]
    simp [hs]

/-- **The order of the ends of two bigons.** -/
theorem haveSameOrder_bigon {c c' : ℝ × ℝ} {r r' : ℝ} {γ γ' : Fin 2 → ℝ → ℝ × ℝ}
    {s₁ s₂ t₁ t₂ s₁' s₂' t₁' t₂' : ℝ} (hs : s₁ < s₂) (hs' : s₁' < s₂')
    (hγ : IsArcs c r γ {((0, s₁), 1, t₁), ((0, s₂), 1, t₂)})
    (hγ' : IsArcs c' r' γ' {((0, s₁'), 1, t₁'), ((0, s₂'), 1, t₂')})
    (hturn : IsLeftTurn γ ((0, s₁), 1, t₁) ↔ IsLeftTurn γ' ((0, s₁'), 1, t₁'))
    (hord : t₁ < t₂ ↔ t₁' < t₂') :
    HaveSameOrder c c' r r' (arcEnd γ) (arcEnd γ') := by
  obtain ⟨a₁, a₂, a₃⟩ := hγ.bigon_signs hs
  obtain ⟨b₁, b₂, b₃⟩ := hγ'.bigon_signs hs'
  rw [← hturn, ← hord, ← a₁] at b₁
  rw [← hturn, ← hord, ← a₂] at b₂
  rw [← hturn, ← a₃] at b₃
  refine haveSameOrder_of_chordSide hγ.pos hγ'.pos hγ.norm_arcEnd hγ'.norm_arcEnd
    hγ.injective_arcEnd hγ'.injective_arcEnd (0, false) ?_
  let side : Fin 2 × Bool → Fin 2 × Bool → Prop := fun x y =>
    0 < chordSide (unitChart c hγ.pos (arcEnd γ (0, false))) (unitChart c hγ.pos (arcEnd γ x))
        (unitChart c hγ.pos (arcEnd γ y)) ↔
      0 < chordSide (unitChart c' hγ'.pos (arcEnd γ' (0, false)))
        (unitChart c' hγ'.pos (arcEnd γ' x)) (unitChart c' hγ'.pos (arcEnd γ' y))
  have flip : ∀ {a b z a' b' z' : ℂ}, chordSide a b z ≠ 0 → chordSide a' b' z' ≠ 0 →
      (0 < chordSide a b z ↔ 0 < chordSide a' b' z') →
      (0 < chordSide a z b ↔ 0 < chordSide a' z' b') := fun {a b z a' b' z'} h0 h0' he => by
    rw [chordSide_swap_right a b z, chordSide_swap_right a' b' z', neg_pos, neg_pos]
    exact ⟨fun hn => (le_of_not_gt fun hp => (he.2 hp).not_gt hn).lt_of_ne h0',
      fun hn => (le_of_not_gt fun hp => (he.1 hp).not_gt hn).lt_of_ne h0⟩
  have swap : ∀ {x y : Fin 2 × Bool}, x ≠ (0, false) → y ≠ (0, false) → x ≠ y → side x y →
      side y x := fun hx hy hxy => flip (hγ.chordSide_arcEnd_ne hx.symm hy.symm hxy)
    (hγ'.chordSide_arcEnd_ne hx.symm hy.symm hxy)
  have e₁ : side (0, true) (1, false) := b₁.symm
  have e₂ : side (0, true) (1, true) := b₂.symm
  have e₃ : side (1, false) (1, true) := b₃.symm
  rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ hx hy hxy <;> fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hx
    | exact absurd rfl hy
    | exact absurd rfl hxy
    | exact e₁
    | exact e₂
    | exact e₃
    | exact swap hy hx hxy.symm e₁
    | exact swap hy hx hxy.symm e₂
    | exact swap hy hx hxy.symm e₃

/-- Two arcs of a system that cross once, as a system of two arcs. -/
theorem IsUnitArcs.pair {a : ℕ} {α : Fin a → ℝ → ℂ} {P : Set ((Fin a × ℝ) × Fin a × ℝ)}
    (h : IsUnitArcs α P) {i j : Fin a} (hi : InjOn (α i) (Icc 0 1)) (hj : InjOn (α j) (Icc 0 1))
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (he : α i s = α j t)
    (honly : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, α i u = α j v → u = s ∧ v = t) {v w : ℂ}
    (hvw : IsUnitStraight α ((i, s), j, t) v w) (hd : (w * conj v).im ≠ 0) :
    IsUnitArcs ![α i, α j] {((0, s), 1, t)} := by
  refine ⟨fun k => ?_, fun k => ?_, fun k u hu => ?_, fun k l u hu x hx hkl hne => ?_,
    fun p hp => ?_, fun p hp => ?_⟩
  · fin_cases k <;> exact h.continuousOn _
  · fin_cases k <;> exact h.norm_ends _
  · fin_cases k <;> exact h.norm_lt _ u hu
  · fin_cases k <;> fin_cases l
    · exact absurd (congrArg _ (hi hu hx hkl)) hne
    · obtain ⟨rfl, rfl⟩ := honly u hu x hx hkl
      exact Or.inl rfl
    · obtain ⟨rfl, rfl⟩ := honly x hx u hu hkl.symm
      exact Or.inr rfl
    · exact absurd (congrArg _ (hj hu hx hkl)) hne
  · rw [mem_singleton_iff.1 hp]
    exact ⟨hs, ht, by simp, he⟩
  · rw [mem_singleton_iff.1 hp]
    exact ⟨v, w, hvw, hd⟩

/-- The sides of the ends of two arcs that cross once, of each from the chord of the other. -/
theorem IsUnitArcs.pair_sides {a : ℕ} {α : Fin a → ℝ → ℂ} {P : Set ((Fin a × ℝ) × Fin a × ℝ)}
    (h : IsUnitArcs α P) {i j : Fin a} (hi : InjOn (α i) (Icc 0 1)) (hj : InjOn (α j) (Icc 0 1))
    {s t : ℝ} (hp : ((i, s), j, t) ∈ P)
    (honly : ∀ {u v : ℝ}, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → α i u = α j v → u = s ∧ v = t)
    {v w : ℂ} (hvw : IsUnitStraight α ((i, s), j, t) v w) (hd : (w * conj v).im ≠ 0) :
    (0 < chordSide (α i 0) (α i 1) (α j 1) ↔ 0 < (w * conj v).im) ∧
    (0 < chordSide (α i 0) (α i 1) (α j 0) ↔ ¬ 0 < (w * conj v).im) ∧
    (0 < chordSide (α j 0) (α j 1) (α i 1) ↔ ¬ 0 < (w * conj v).im) ∧
    (0 < chordSide (α j 0) (α j 1) (α i 0) ↔ 0 < (w * conj v).im) := by
  obtain ⟨hs, ht, -, he⟩ := h.mem _ hp
  dsimp only at hs ht he
  have hsymm : (v * conj w).im = -(w * conj v).im := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hd' : (v * conj w).im ≠ 0 := by rwa [hsymm, neg_ne_zero]
  have hwv : IsUnitStraight α ((j, t), i, s) w v := hvw.mono fun u hu => ⟨hu.2, hu.1⟩
  have run : ∀ {i j : Fin a} {s t : ℝ} {v w : ℂ}, InjOn (α i) (Icc 0 1) → InjOn (α j) (Icc 0 1) →
      s ∈ Ioo (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 → α i s = α j t →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, α i u = α j v → u = s ∧ v = t) →
      IsUnitStraight α ((i, s), j, t) v w → (w * conj v).im ≠ 0 →
      (0 < chordSide (α i 0) (α i 1) (α j 1) ↔ 0 < (w * conj v).im) ∧
        (0 < chordSide (α i 0) (α i 1) (α j 0) ↔ ¬ 0 < (w * conj v).im) := by
    intro i j s t v w hi hj hs ht he honly hvw hd
    have hpair := h.pair hi hj hs ht he honly hvw hd
    have hvw' : IsUnitStraight ![α i, α j] ((0, s), 1, t) v w := hvw
    obtain ⟨h₁, h₂, h₃⟩ := turn_iff_chordSide hpair rfl hvw' hd (T := Homeomorph.refl ℂ) (l := 1)
      (R := 0) one_pos (fun z _ => (one_smul ℝ z).symm) (by simp)
    simp only [Homeomorph.refl_apply, id, Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂ h₃
    have h0 : chordSide (α i 0) (α i 1) (α j 0) ≠ 0 := by
      refine chordSide_ne_zero (h.norm_ends i).1 (h.norm_ends i).2 (h.norm_ends j).1
        (fun e => by simpa using hi (by simp) (by simp) e) (fun e => ?_) fun e => ?_
      · exact hs.1.ne (honly 0 (by simp) 0 (by simp) e).1
      · exact hs.2.ne (honly 1 (by simp) 0 (by simp) e).1.symm
    exact ⟨h₁.symm, fun hp hq => (h₃.1 (h₁.1 hq)).not_gt hp,
      fun hn => (le_of_not_gt fun hlt => hn (h₁.2 (h₃.2 hlt))).lt_of_ne h0.symm⟩
  obtain ⟨e₁, e₂⟩ := run hi hj hs ht he (fun u hu v hv => honly hu hv) hvw hd
  obtain ⟨e₃, e₄⟩ := run hj hi ht hs he.symm
    (fun u hu v hv e => (honly hv hu e.symm).symm) hwv hd'
  have hflip : 0 < (v * conj w).im ↔ ¬ 0 < (w * conj v).im := by
    rw [hsymm, neg_pos]
    exact ⟨fun h' => h'.not_gt, fun h' => (le_of_not_gt h').lt_of_ne hd⟩
  exact ⟨e₁, e₂, e₃.trans hflip, e₄.trans ((not_congr hflip).trans not_not)⟩

/-- The sides of the ends of a triangle in the chart, from the signs of its crossings. -/
theorem IsArcs.triangle_signs {c : ℝ × ℝ} {r : ℝ} {γ : Fin 3 → ℝ → ℝ × ℝ}
    {x₀ x₁ y₀ y₂ z₁ z₂ : ℝ}
    (h : IsArcs c r γ {((0, x₀), 1, x₁), ((0, y₀), 2, y₂), ((1, z₁), 2, z₂)}) {L₀₁ L₀₂ L₁₂ : Prop}
    (h₀₁ : IsLeftTurn γ ((0, x₀), 1, x₁) ↔ L₀₁) (h₀₂ : IsLeftTurn γ ((0, y₀), 2, y₂) ↔ L₀₂)
    (h₁₂ : IsLeftTurn γ ((1, z₁), 2, z₂) ↔ L₁₂) {i j : Fin 3} (hij : i ≠ j) (e : Bool) :
    0 < chordSide (unitChart c h.pos (arcEnd γ (i, false))) (unitChart c h.pos (arcEnd γ (i, true)))
        (unitChart c h.pos (arcEnd γ (j, e))) ↔
      (e = true ↔ ![![False, L₀₁, L₀₂], ![¬ L₀₁, False, L₁₂], ![¬ L₀₂, ¬ L₁₂, False]] i j) := by
  have hz := h.unitArcs
  have hinj := hz.injOn_triangle rfl
  obtain ⟨v, w, hvw, hd, hl⟩ := h.exists_unitStraight (p := ((0, x₀), 1, x₁)) (Or.inl rfl)
  obtain ⟨a₁, a₂, a₃, a₄⟩ := hz.pair_sides (hinj 0) (hinj 1) (Or.inl rfl) (hz.eq_meet₀₁ rfl) hvw hd
  rw [← hl, h₀₁] at a₁ a₂ a₃ a₄
  obtain ⟨v, w, hvw, hd, hl⟩ := h.exists_unitStraight (p := ((0, y₀), 2, y₂)) (Or.inr (Or.inl rfl))
  obtain ⟨b₁, b₂, b₃, b₄⟩ :=
    hz.pair_sides (hinj 0) (hinj 2) (Or.inr (Or.inl rfl)) (hz.eq_meet₀₂ rfl) hvw hd
  rw [← hl, h₀₂] at b₁ b₂ b₃ b₄
  obtain ⟨v, w, hvw, hd, hl⟩ := h.exists_unitStraight (p := ((1, z₁), 2, z₂)) (Or.inr (Or.inr rfl))
  obtain ⟨c₁, c₂, c₃, c₄⟩ :=
    hz.pair_sides (hinj 1) (hinj 2) (Or.inr (Or.inr rfl)) (hz.eq_meet₁₂ rfl) hvw hd
  rw [← hl, h₁₂] at c₁ c₂ c₃ c₄
  fin_cases i <;> fin_cases j <;> cases e <;> simp [arcEnd] at hij ⊢ <;>
    simp only [a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄, c₁, c₂, c₃, c₄]

/-- **The order of the ends of two triangles.** -/
theorem haveSameOrder_triangle {c c' : ℝ × ℝ} {r r' : ℝ} {γ γ' : Fin 3 → ℝ → ℝ × ℝ}
    {x₀ x₁ y₀ y₂ z₁ z₂ x₀' x₁' y₀' y₂' z₁' z₂' : ℝ}
    (hγ : IsArcs c r γ {((0, x₀), 1, x₁), ((0, y₀), 2, y₂), ((1, z₁), 2, z₂)})
    (hγ' : IsArcs c' r' γ' {((0, x₀'), 1, x₁'), ((0, y₀'), 2, y₂'), ((1, z₁'), 2, z₂')})
    (h₀₁ : IsLeftTurn γ ((0, x₀), 1, x₁) ↔ IsLeftTurn γ' ((0, x₀'), 1, x₁'))
    (h₀₂ : IsLeftTurn γ ((0, y₀), 2, y₂) ↔ IsLeftTurn γ' ((0, y₀'), 2, y₂'))
    (h₁₂ : IsLeftTurn γ ((1, z₁), 2, z₂) ↔ IsLeftTurn γ' ((1, z₁'), 2, z₂')) :
    HaveSameOrder c c' r r' (arcEnd γ) (arcEnd γ') := by
  refine haveSameOrder_of_chordSide hγ.pos hγ'.pos hγ.norm_arcEnd hγ'.norm_arcEnd
    hγ.injective_arcEnd hγ'.injective_arcEnd (0, false) ?_
  set z := fun x => unitChart c hγ.pos (arcEnd γ x) with hz
  set z' := fun x => unitChart c' hγ'.pos (arcEnd γ' x) with hz'
  have flip : ∀ {a b d a' b' d' : ℂ}, chordSide a b d ≠ 0 → chordSide a' b' d' ≠ 0 →
      (0 < chordSide a b d ↔ 0 < chordSide a' b' d') →
      (0 < -chordSide a b d ↔ 0 < -chordSide a' b' d') := fun {a b d a' b' d'} h0 h0' he => by
    rw [neg_pos, neg_pos]
    exact ⟨fun hn => (le_of_not_gt fun hp => (he.2 hp).not_gt hn).lt_of_ne h0',
      fun hn => (le_of_not_gt fun hp => (he.1 hp).not_gt hn).lt_of_ne h0⟩
  have hS := fun {i j : Fin 3} (hij : i ≠ j) (e : Bool) =>
    hγ.triangle_signs Iff.rfl Iff.rfl Iff.rfl hij e
  have hS' := fun {i j : Fin 3} (hij : i ≠ j) (e : Bool) =>
    hγ'.triangle_signs h₀₁.symm h₀₂.symm h₁₂.symm hij e
  have hK : ∀ {i j : Fin 3}, i ≠ j → ∀ e : Bool,
      (0 < chordSide (z (i, false)) (z (i, true)) (z (j, e)) ↔
        0 < chordSide (z' (i, false)) (z' (i, true)) (z' (j, e))) :=
    fun hij e => (hS hij e).trans (hS' hij e).symm
  have hn : ∀ x, ‖z x‖ = 1 ∧ ‖z' x‖ = 1 := fun x => by
    simp only [hz, hz', norm_unitChart, hγ.norm_arcEnd, hγ'.norm_arcEnd, div_self hγ.pos.ne',
      div_self hγ'.pos.ne', and_self]
  have hi : Function.Injective z := (unitChart c hγ.pos).injective.comp hγ.injective_arcEnd
  have hi' : Function.Injective z' := (unitChart c' hγ'.pos).injective.comp hγ'.injective_arcEnd
  rintro ⟨j, e⟩ ⟨k, f⟩ hx hy hxy
  show 0 < chordSide (z (0, false)) (z (j, e)) (z (k, f)) ↔
    0 < chordSide (z' (0, false)) (z' (j, e)) (z' (k, f))
  rcases eq_or_ne j k with rfl | hjk
  · -- two ends of one arc
    have hj : (0 : Fin 3) ≠ j := by
      rintro rfl
      cases e <;> cases f <;> simp at hx hy hxy
    cases e <;> cases f <;> simp at hxy
    · rw [← chordSide_rotate (z (0, false)), ← chordSide_rotate (z' (0, false))]
      exact hK hj.symm false
    · rw [chordSide_swap_right (z (0, false)) (z (j, false)),
        chordSide_swap_right (z' (0, false)) (z' (j, false))]
      refine flip (hγ.chordSide_arcEnd_ne hy.symm hx.symm (by simp))
        (hγ'.chordSide_arcEnd_ne hy.symm hx.symm (by simp)) ?_
      rw [← chordSide_rotate (z (0, false)), ← chordSide_rotate (z' (0, false))]
      exact hK hj.symm false
  by_cases hj : j = 0
  · subst hj
    cases e
    · exact absurd rfl hx
    exact hK hjk f
  by_cases hk : k = 0
  · subst hk
    cases f
    · exact absurd rfl hy
    rw [chordSide_swap_right (z (0, false)) (z (0, true)),
      chordSide_swap_right (z' (0, false)) (z' (0, true))]
    exact flip (hγ.chordSide_arcEnd_ne hy.symm hx.symm hxy.symm)
      (hγ'.chordSide_arcEnd_ne hy.symm hx.symm hxy.symm) (hK (Ne.symm hjk) e)
  -- two ends of two other arcs
  have hd : [((0 : Fin 3), false), (0, true), (j, e), (j, !e), (k, f)].Nodup := by
    simp [Ne.symm hj, Ne.symm hk, hjk]
  have hj0 := Ne.symm hj
  rw [chordSide_pos_iff_of_opposite (q := z (0, true)) (x' := z (j, !e)) (hn _).1 (hn _).1 (hn _).1
      (hn _).1 (hn _).1 (by simpa using hd.map hi)
      (by show 0 < chordSide (z (0, false)) (z (0, true)) (z (j, e)) ↔ _
          rw [hS hj0 e, hS hj0 (!e)]; cases e <;> simp),
    chordSide_pos_iff_of_opposite (q := z' (0, true)) (x' := z' (j, !e)) (hn _).2 (hn _).2 (hn _).2
      (hn _).2 (hn _).2 (by simpa using hd.map hi')
      (by show 0 < chordSide (z' (0, false)) (z' (0, true)) (z' (j, e)) ↔ _
          rw [hS' hj0 e, hS' hj0 (!e)]; cases e <;> simp),
    hK hj0 e, hK (Ne.symm hk) f]
  have hchord : 0 < chordSide (z (j, e)) (z (j, !e)) (z (k, f)) ↔
      0 < chordSide (z' (j, e)) (z' (j, !e)) (z' (k, f)) := by
    cases e
    · exact hK hjk f
    · rw [Bool.not_true, chordSide_swap (z (j, false)), chordSide_swap (z' (j, false))]
      exact flip (hγ.chordSide_arcEnd_ne (by simp) (by simp [hjk]) (by simp [hjk]))
        (hγ'.chordSide_arcEnd_ne (by simp) (by simp [hjk]) (by simp [hjk])) (hK hjk f)
  rw [hchord]

end FloerLinks.MovePlacement

end
