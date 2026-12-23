/-
The turning functions away from and beside the circles.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.TwistExtension

/-!
# The turning function beside the circles

Off the rectangles about its points the turning function of two tuples is continuous away from
the circles, and beside a circle it is a continuous function plus, on the positive side, the
passages between the two points.

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.Bands.continuousWithinAt_turn_level`
* `FloerAnalysis.SpinClass.LowerFlow.Bands.exists_square`: the squares beside a point of a circle.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow.Bands

open _root_.FloerAnalysis _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : Bands F L)

omit [CompactSpace M] in
/-- A smaller band is compact and its interior open. -/
theorem smallBand_spec (i : Fin g) {e : ℝ} (he0 : 0 < e) (he : e ≤ B.ε i) {θ η : ℝ} (hη0 : 0 < η)
    (hη : η < π) :
    IsCompact (F.band i (B.R i) e) ∧
      (∃ U, IsOpen U ∧ F.openRect i (B.R i) e θ η = U ∩ F.level) ∧
      ∃ U, IsOpen U ∧ F.openBand i (B.R i) e = U ∩ F.level := by
  obtain ⟨hc, -, hb, -, -, hU, -⟩ := F.exists_band_disc i (B.isRadius i) he0 (he.trans (B.ε_le i))
    (fun δ θ h => B.crossing i δ θ (h.trans he))
    (fun δ θ δ' θ' h h' => B.inj i δ θ δ' θ' (h.trans he) (h'.trans he)) (θ₀ := θ) hη0 hη
  exact ⟨hc, hU, hb⟩

/-- The step moved off the middle. -/
def clampedStep (ε e δ : ℝ) : ℝ := (δ / ε - max (-1) (min 1 (δ / e))) / 2

theorem clampedStep_eq {ε e δ : ℝ} (he : 0 < e) (h : e ≤ |δ|) :
    clampedStep ε e δ = bandStep ε δ := by
  rcases abs_choice δ with a | a <;> rw [a] at h
  · simp [clampedStep, bandStep, lt_of_lt_of_le he h, min_eq_left ((one_le_div he).2 h)]
  · have h' : δ / e ≤ -1 := by rw [div_le_iff₀ he]; linarith
    rw [clampedStep, bandStep, if_neg (by linarith), min_eq_right (by linarith), max_eq_left h']
    ring

omit [CompactSpace M] in
/-- Away from the circles and the rectangles the turning function is continuous. -/
theorem continuousOn_turn {η : ℝ} (hη0 : 0 < η) (hη : η < π) (θp θq : Fin g → ℝ) {e : Fin g → ℝ}
    (he0 : ∀ i, 0 < e i) (he : ∀ i, e i ≤ B.ε i) :
    ContinuousOn (B.turn θp θq) (F.level \ ⋃ i, (F.openBand i (B.R i) (e i) ∪
      (B.openRect i (θp i) η ∪ B.openRect i (θq i) η))) := by
  choose Ue hUe hUee using fun i => (B.smallBand_spec i (he0 i) (he i) (θ := 0) hη0 hη).2.2
  choose U hU hUE using fun i =>
    (B.smallBand_spec i (B.ε_pos i) le_rfl (θ := 0) hη0 hη).2.2
  choose Up hUp hUpe using fun i => (B.band_spec i (θ := θp i) hη0 hη).2.2.1
  choose Uq hUq hUqe using fun i => (B.band_spec i (θ := θq i) hη0 hη).2.2.1
  set S := F.level \ ⋃ i, (F.openBand i (B.R i) (e i) ∪
    (B.openRect i (θp i) η ∪ B.openRect i (θq i) η)) with hSdef
  have hS : IsClosed S := by
    rw [show S = F.level \ ⋃ i, (Ue i ∪ (Up i ∪ Uq i)) by
      ext q
      simp only [hSdef, Set.mem_sdiff, mem_iUnion, mem_union, hUee, hUpe, hUqe, mem_inter_iff]
      refine ⟨fun h => ⟨h.1, fun ⟨i, hi⟩ => h.2 ⟨i, ?_⟩⟩,
        fun h => ⟨h.1, fun ⟨i, hi⟩ => h.2 ⟨i, ?_⟩⟩⟩
      exacts [hi.imp (fun a => ⟨a, h.1⟩) (Or.imp (fun a => ⟨a, h.1⟩) fun a => ⟨a, h.1⟩),
        hi.imp (fun a => a.1) (Or.imp (fun a => a.1) fun a => a.1)]]
    exact F.isClosed_level.sdiff (isOpen_iUnion fun i => (hUe i).union ((hUp i).union (hUq i)))
  have hsmall : ∀ i, F.openBand i (B.R i) (B.ε i) ⊆ B.band i := fun i =>
    image_mono (Set.prod_mono Ioo_subset_Icc_self le_rfl)
  have hbc : ∀ i, IsClosed (B.band i) := fun i =>
    ((B.band_spec i (θ := 0) hη0 hη).1).isClosed
  refine ((locallyFinite_of_finite fun i : Option (Fin g) => i.elim (S \ ⋃ j, U j)
    fun j => S ∩ B.band j).continuousOn_iUnion (fun i => ?_) fun i => ?_).mono fun q hq => ?_
  · cases i with
    | none => exact hS.sdiff (isOpen_iUnion hU)
    | some j => exact hS.inter (hbc j)
  · cases i with
    | none =>
      exact (continuousOn_const (c := (0 : ℝ))).congr fun q hq =>
        B.turn_of_notMem_openBand θp θq fun i hi =>
          hq.2 (mem_iUnion.2 ⟨i, ((hUE i).le hi).1⟩)
    | some j =>
      set G : ℝ × ℝ → ℝ := fun p =>
        -((B.o j : ℝ) * (crossCount p.2 (θp j) (θq j) : ℝ) * clampedStep (B.ε j) (e j) p.1) with hG
      have hGp : ∀ δ, Periodic (fun θ => G (δ, θ)) (2 * π) := fun δ θ => by
        simp only [hG, crossCount_periodic (θp j) (θq j) θ]
      have hGe : ∀ p ∈ B.strip j, B.param j p ∈ S →
          G p = bandTurn (B.o j) (B.ε j) (θp j) (θq j) p := fun p hp hpS => by
        have : e j ≤ |p.1| := not_lt.1 fun h =>
          hpS.2 (mem_iUnion.2 ⟨j, Or.inl ⟨p, ⟨abs_lt.1 h, mem_univ _⟩, rfl⟩⟩)
        simp only [hG, bandTurn, clampedStep_eq (he0 j) this]
      refine ContinuousOn.congr (B.continuousOn_descend j hGp (hS.inter (hbc j))
        inter_subset_right ?_) fun q hq => ?_
      · refine B.continuousOn_of_cut j (a := θp j) (b := θq j) hη0 inter_subset_left
          (fun p hp h => hp.2.1.2 (mem_iUnion.2 ⟨j, Or.inr (Or.inl h)⟩))
          (fun p hp h => hp.2.1.2 (mem_iUnion.2 ⟨j, Or.inr (Or.inr h)⟩)) (fun p ha hb => ?_)
          (G₀ := fun _ => 0) continuous_const fun p hp => ?_
        · refine ContinuousAt.congr (f := fun q : ℝ × ℝ => -((B.o j : ℝ) *
            (crossCount p.2 (θp j) (θq j) : ℝ) * clampedStep (B.ε j) (e j) q.1))
            (by unfold clampedStep; fun_prop) ?_
          filter_upwards [continuous_snd.continuousAt.eventually (eventually_crossCount_eq ha hb)]
            with q hq
          simp only [hG, hq]
        · simp only [hG, clampedStep_eq (he0 j) (hp ▸ he j), bandStep_edge (B.ε_pos j) hp,
            mul_zero, neg_zero]
      · obtain ⟨p, hp, rfl⟩ := hq.2
        show B.turn θp θq (B.param j p) = B.descend j G (B.param j p)
        rw [B.turn_param j θp θq hp, B.descend_param j hGp hp, hGe p hp hq.1]
  · by_cases h : q ∈ ⋃ j, U j
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨some j, hq, hsmall j ((hUE j).ge ⟨hj, hq.1⟩)⟩
    · exact mem_iUnion.2 ⟨none, hq, h⟩

omit [CompactSpace M] in
/-- **Off the circles.** -/
theorem eventually_continuousWithinAt_turn {η : ℝ} (hη0 : 0 < η) (hη : η < π) (θp θq : Fin g → ℝ)
    {q : M} (hqc : ∀ i θ, B.param i (0, θ) ≠ q) :
    ContinuousWithinAt (B.turn θp θq)
      (F.level \ ⋃ i, (B.openRect i (θp i) η ∪ B.openRect i (θq i) η)) q := by
  by_cases hq : q ∈ closure (F.level \ ⋃ i, (B.openRect i (θp i) η ∪ B.openRect i (θq i) η))
  swap
  · exact continuousWithinAt_of_notMem_closure hq
  have hql : q ∈ F.level := F.isClosed_level.closure_subset (closure_mono sdiff_subset hq)
  have hsel : ∀ i, ∃ e, 0 < e ∧ e ≤ B.ε i ∧ q ∉ F.band i (B.R i) e := by
    intro i
    by_cases hb : q ∈ B.band i
    · obtain ⟨⟨δ, θ⟩, hp, rfl⟩ := hb
      have h0 : 0 < |δ| := abs_pos.2 fun e => hqc i θ (by rw [e]; rfl)
      have hδ : |δ| ≤ B.ε i := abs_le.2 hp.1
      refine ⟨|δ| / 2, by linarith, by linarith, ?_⟩
      rintro ⟨⟨a, b⟩, ⟨ha, -⟩, e⟩
      have hab : a = δ := (B.eq_of_param i
        (p := (a, b)) ⟨abs_le.1 ((abs_le.2 ha).trans (by linarith)), mem_univ _⟩ hp e).1
      have : |a| ≤ |δ| / 2 := abs_le.2 ha
      rw [hab] at this
      linarith
    · exact ⟨B.ε i, B.ε_pos i, le_rfl, hb⟩
  choose e he0 he heq using hsel
  have hcl : IsClosed (⋃ i, F.band i (B.R i) (e i)) := isClosed_iUnion_of_finite fun i =>
    ((B.smallBand_spec i (he0 i) (he i) (θ := 0) hη0 hη).1).isClosed
  have hn : (⋃ i, F.band i (B.R i) (e i))ᶜ ∈ 𝓝 q :=
    hcl.isOpen_compl.mem_nhds fun h => (mem_iUnion.1 h).elim heq
  have hqS : q ∈ F.level \ ⋃ i, (F.openBand i (B.R i) (e i) ∪
      (B.openRect i (θp i) η ∪ B.openRect i (θq i) η)) := by
    refine ⟨hql, fun h => ?_⟩
    obtain ⟨i, h | h⟩ := mem_iUnion.1 h
    · exact heq i (image_mono (Set.prod_mono Ioo_subset_Icc_self le_rfl) h)
    · obtain ⟨U, hU, hUe⟩ : ∃ U, IsOpen U ∧
          B.openRect i (θp i) η ∪ B.openRect i (θq i) η = U ∩ F.level := by
        obtain ⟨U, hU, e₁⟩ := (B.band_spec i (θ := θp i) hη0 hη).2.2.1
        obtain ⟨U', hU', e₂⟩ := (B.band_spec i (θ := θq i) hη0 hη).2.2.1
        exact ⟨U ∪ U', hU.union hU', by rw [e₁, e₂, union_inter_distrib_right]⟩
      obtain ⟨x, hxU, hx⟩ := mem_closure_iff.1 hq U hU (hUe.le h).1
      exact hx.2 (mem_iUnion.2 ⟨i, hUe.ge ⟨hxU, hx.1⟩⟩)
  refine ((B.continuousOn_turn hη0 hη θp θq he0 he).continuousWithinAt hqS).mono_of_mem_nhdsWithin
    ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with x hx hx'
  refine ⟨hx'.1, fun h => ?_⟩
  obtain ⟨i, h | h⟩ := mem_iUnion.1 h
  · exact hx (mem_iUnion.2 ⟨i, image_mono (Set.prod_mono Ioo_subset_Icc_self le_rfl) h⟩)
  · exact hx'.2 (mem_iUnion.2 ⟨i, h⟩)

/-- An angle which is not that of `a` keeps a distance from it. -/
theorem exists_gap {a θ : ℝ} (h : ¬IsAngle a θ) :
    ∃ η, 0 < η ∧ η < π ∧ ∀ n : ℤ, η < |θ - (a + n * (2 * π))| := by
  set x := (θ - a) / (2 * π)
  have h1 : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le _) (not_isInt_of_not_isAngle h _).symm
  have h2 := Int.lt_floor_add_one x
  refine ⟨min (x - ⌊x⌋) (⌊x⌋ + 1 - x) / 2, by
      have := lt_min (sub_pos.2 h1) (sub_pos.2 h2); linarith, ?_, fun n => ?_⟩
  · have := min_le_left (x - ⌊x⌋) (⌊x⌋ + 1 - x)
    linarith [Real.pi_gt_three]
  · have e : θ - (a + n * (2 * π)) = (x - n) * (2 * π) := by
      rw [sub_mul, div_mul_cancel₀ _ (by positivity)]
      ring
    have hm : min (x - ⌊x⌋) (⌊x⌋ + 1 - x) ≤ |x - n| := by
      rcases le_or_gt n ⌊x⌋ with hn | hn
      · have : (n : ℝ) ≤ ⌊x⌋ := by exact_mod_cast hn
        rw [abs_of_pos (by linarith)]
        exact (min_le_left _ _).trans (by linarith)
      · have : (⌊x⌋ : ℝ) + 1 ≤ n := by exact_mod_cast hn
        rw [abs_of_neg (by linarith)]
        exact (min_le_right _ _).trans (by linarith)
    rw [e, abs_mul, abs_of_pos Real.two_pi_pos]
    have := lt_min (sub_pos.2 h1) (sub_pos.2 h2)
    nlinarith [Real.pi_gt_three, abs_nonneg (x - (n : ℝ))]

omit [CompactSpace M] in
/-- **Off the circles, in the whole level.**  At a point off the circles which is on an edge or off
the angles of the two points the turning function is continuous along the level. -/
theorem continuousWithinAt_turn_level (θp θq : Fin g → ℝ) {q : M}
    (hqc : ∀ i θ, B.param i (0, θ) ≠ q)
    (hcut : ∀ i, ∀ p ∈ B.strip i, B.param i p = q →
      |p.1| = B.ε i ∨ (¬IsAngle (θp i) p.2 ∧ ¬IsAngle (θq i) p.2)) :
    ContinuousWithinAt (B.turn θp θq) F.level q := by
  have hπ : (1 : ℝ) < π := by linarith [Real.pi_gt_three]
  have hbc : ∀ i, IsClosed (B.band i) := fun i =>
    ((B.band_spec i (θ := 0) one_pos hπ).1).isClosed
  by_cases hq : q ∈ F.level
  swap
  · exact continuousWithinAt_of_notMem_closure fun h => hq (F.isClosed_level.closure_subset h)
  by_cases hb : ∃ i, q ∈ B.band i
  swap
  · simp only [not_exists] at hb
    refine continuousWithinAt_const.congr_of_eventuallyEq
      (f := fun _ => (0 : ℝ)) ?_ (B.turn_of_forall_notMem θp θq hb)
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((isClosed_iUnion_of_finite hbc).isOpen_compl.mem_nhds
      fun h => (mem_iUnion.1 h).elim hb)] with x hx
    exact B.turn_of_forall_notMem θp θq fun i hi => hx (mem_iUnion.2 ⟨i, hi⟩)
  obtain ⟨i, ⟨δ, θ⟩, hp, rfl⟩ := hb
  change ContinuousWithinAt (B.turn θp θq) F.level (B.param i (δ, θ))
  change ∀ i', ∀ p ∈ B.strip i', B.param i' p = B.param i (δ, θ) → _ at hcut
  have hothers : ∀ᶠ x in 𝓝[F.level] B.param i (δ, θ), ∀ j, x ∈ B.band j → j = i := by
    refine eventually_all.2 fun j => ?_
    by_cases e : j = i
    · exact Eventually.of_forall fun x _ => e
    · filter_upwards [mem_nhdsWithin_of_mem_nhds ((hbc j).isOpen_compl.mem_nhds
        (disjoint_right.1 (B.disjoint e) (mem_image_of_mem _ hp)))] with x hx hxb
      exact absurd hxb hx
  by_cases he : |δ| = B.ε i
  · -- on an edge
    set G : ℝ × ℝ → ℝ := fun p =>
      |(B.o i : ℝ)| * (|θq i - θp i| / (2 * π) + 2) * |clampedStep (B.ε i) (B.ε i / 2) p.1| with hG
    have hGc : ContinuousOn (B.descend i G) (B.band i) := B.continuousOn_descend i (fun _ _ => rfl)
      (hbc i) le_rfl (Continuous.continuousOn (by simp only [hG, clampedStep]; fun_prop))
    have hG0 : B.descend i G (B.param i (δ, θ)) = 0 := by
      rw [B.descend_param i (G := G) (fun _ _ => rfl) hp, hG]
      simp only
      rw [clampedStep_eq (half_pos (B.ε_pos i)) (by linarith [B.ε_pos i]),
        bandStep_edge (B.ε_pos i) he, abs_zero, mul_zero]
    have hT0 : B.turn θp θq (B.param i (δ, θ)) = 0 := by
      rw [B.turn_param i θp θq hp, bandTurn_edge _ _ _ _ (B.ε_pos i) he]
    rw [ContinuousWithinAt, hT0, Metric.tendsto_nhds]
    intro ρ hρ
    obtain ⟨V, hV, hqV, hVb⟩ := mem_nhdsWithin.1
      ((hGc _ (mem_image_of_mem _ hp)).preimage_mem_nhdsWithin
      (Metric.ball_mem_nhds _ hρ))
    obtain ⟨U, hU, hUe⟩ := (B.smallBand_spec i (half_pos (B.ε_pos i))
      (half_le_self (B.ε_pos i).le) (θ := 0) one_pos hπ).2.2
    have hin : IsClosed (F.band i (B.R i) (B.ε i / 2)) :=
      ((B.smallBand_spec i (half_pos (B.ε_pos i))
        (half_le_self (B.ε_pos i).le) (θ := 0) one_pos hπ).1).isClosed
    have hqin : B.param i (δ, θ) ∉ F.band i (B.R i) (B.ε i / 2) := by
      rintro ⟨⟨a, b⟩, ⟨ha, -⟩, e⟩
      have := (B.eq_of_param i (p := (a, b)) ⟨⟨by linarith [ha.1, B.ε_pos i],
        by linarith [ha.2, B.ε_pos i]⟩, mem_univ _⟩ hp e).1
      rw [show a = δ from this] at ha
      linarith [abs_le.2 ha, B.ε_pos i]
    filter_upwards [hothers, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hqV),
      mem_nhdsWithin_of_mem_nhds (hin.isOpen_compl.mem_nhds hqin)] with x hx hxV hxin
    rw [Real.dist_eq, sub_zero]
    by_cases hxb : x ∈ B.band i
    swap
    · rw [B.turn_of_forall_notMem θp θq fun j hj => hxb (hx j hj ▸ hj), abs_zero]
      exact hρ
    obtain ⟨p, hp', rfl⟩ := hxb
    have hmem := hVb ⟨hxV, mem_image_of_mem _ hp'⟩
    change B.descend i G (B.param i p) ∈ Metric.ball (B.descend i G (B.param i (δ, θ))) ρ at hmem
    rw [hG0, mem_ball_zero_iff] at hmem
    change ‖B.descend i G (B.param i p)‖ < ρ at hmem
    rw [B.descend_param i (G := G) (fun _ _ => rfl) hp'] at hmem
    change |B.turn θp θq (B.param i p)| < ρ
    rw [B.turn_param i θp θq hp']
    refine lt_of_le_of_lt ?_ ((Real.le_norm_self _).trans_lt hmem)
    have hpe : B.ε i / 2 ≤ |p.1| := not_lt.1 fun h =>
      hxin ⟨p, ⟨⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩, mem_univ _⟩, rfl⟩
    rw [bandTurn, abs_neg, abs_mul, abs_mul]
    simp only [hG, clampedStep_eq (half_pos (B.ε_pos i)) hpe]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_nonneg _)
    exact abs_crossCount_le _ _ _
  -- inside
  obtain ⟨ha, hb⟩ := (hcut i _ hp rfl).resolve_left he
  obtain ⟨η₁, h1, h1π, g1⟩ := exists_gap ha
  obtain ⟨η₂, h2, h2π, g2⟩ := exists_gap hb
  set η := min η₁ η₂
  have hη0 : 0 < η := lt_min h1 h2
  have hη : η < π := (min_le_left _ _).trans_lt h1π
  refine (B.eventually_continuousWithinAt_turn hη0 hη θp θq hqc).mono_of_mem_nhdsWithin ?_
  have hcl : ∀ a, IsClosed (F.rect i (B.R i) (B.ε i) a η) := fun a => by
    obtain ⟨-, -, -, -, -, -, ⟨hc, -⟩, -⟩ := F.exists_band_disc i (B.isRadius i) (B.ε_pos i)
      (B.ε_le i) (B.crossing i) (B.inj i) (θ₀ := a) hη0 hη
    exact hc.isClosed
  have hnot : ∀ a, (∀ n : ℤ, η < |θ - (a + n * (2 * π))|) →
      B.param i (δ, θ) ∉ F.rect i (B.R i) (B.ε i) a η := by
    rintro a ga ⟨⟨a', b'⟩, ⟨ha', hb'⟩, e⟩
    obtain ⟨-, n, hn⟩ := B.eq_of_param i (p := (a', b')) ⟨ha', mem_univ _⟩ hp e
    have := ga n
    simp only at hn
    rw [hn, lt_abs] at this
    rcases this with h | h <;> linarith [hb'.1, hb'.2]
  filter_upwards [hothers, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((hcl (θp i)).isOpen_compl.mem_nhds
      (hnot _ fun n => (min_le_left _ _).trans_lt (g1 n))),
    mem_nhdsWithin_of_mem_nhds ((hcl (θq i)).isOpen_compl.mem_nhds
      (hnot _ fun n => (min_le_right _ _).trans_lt (g2 n)))] with x hx hxl hx1 hx2
  refine ⟨hxl, fun h => ?_⟩
  obtain ⟨j, h⟩ := mem_iUnion.1 h
  have hsub : ∀ a, B.openRect j a η ⊆ F.rect j (B.R j) (B.ε j) a η := fun a =>
    image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hrb : ∀ a, B.openRect j a η ⊆ B.band j := fun a =>
    image_mono (Set.prod_mono Ioo_subset_Icc_self (subset_univ _))
  obtain rfl := hx j (h.elim (fun a => hrb _ a) fun a => hrb _ a)
  exact h.elim (fun a => hx1 (hsub _ a)) fun a => hx2 (hsub _ a)

omit [CompactSpace M] in
/-- Near a point of a circle outside its rectangles there are no points of half the rectangles. -/
theorem eventually_notMem_openRect {η : ℝ} (hη0 : 0 < η) (hη : η < π) (a : Fin g → ℝ) (i : Fin g)
    {θ : ℝ} (h : B.param i (0, θ) ∉ B.openRect i (a i) η) :
    ∀ᶠ x in 𝓝 (B.param i (0, θ)), ∀ j, x ∉ B.openRect j (a j) (η / 2) := by
  refine eventually_all.2 fun j => ?_
  obtain ⟨-, -, -, -, -, -, ⟨hc, -⟩, -⟩ := F.exists_band_disc j (B.isRadius j) (B.ε_pos j)
    (B.ε_le j) (B.crossing j) (B.inj j) (θ₀ := a j) (half_pos hη0) (by linarith)
  have hp : ((0, θ) : ℝ × ℝ) ∈ B.strip i := ⟨⟨by linarith [B.ε_pos i], (B.ε_pos i).le⟩, mem_univ _⟩
  have hn : B.param i (0, θ) ∉ F.rect j (B.R j) (B.ε j) (a j) (η / 2) := by
    rintro ⟨p', hp', e⟩
    by_cases e' : j = i
    · subst e'
      obtain ⟨e0, n, hn⟩ := B.eq_of_param j (p := p') ⟨hp'.1, mem_univ _⟩ hp e
      simp only at hn e0
      have hlt : |θ - (a j + n * (2 * π))| < η := by
        rw [hn, abs_lt]
        constructor <;> linarith [hp'.2.1, hp'.2.2]
      have h0 := B.abs_eq_of_notMem_openRect j hp n h hlt
      simp only [abs_zero] at h0
      linarith [B.ε_pos j]
    · exact disjoint_left.1 (B.disjoint e') (mem_image_of_mem _ ⟨hp'.1, mem_univ _⟩)
        (e ▸ mem_image_of_mem _ hp)
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hn] with x hx hxo
  exact hx (image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hxo)

/-- An open rectangle less its centre is preconnected. -/
theorem isPreconnected_punctured {e η θ : ℝ} (he : 0 < e) (hη : 0 < η) :
    IsPreconnected ((Ioo (-e) e ×ˢ Ioo (θ - η) (θ + η)) \ {((0 : ℝ), θ)}) := by
  set l := Ioo (-e) 0 ×ˢ Ioo (θ - η) (θ + η)
  set r := Ioo 0 e ×ˢ Ioo (θ - η) (θ + η)
  set u := Ioo (-e) e ×ˢ Ioo θ (θ + η)
  set d := Ioo (-e) e ×ˢ Ioo (θ - η) θ
  have hu : θ + η / 2 ∈ Ioo θ (θ + η) := ⟨by linarith, by linarith⟩
  have hd : θ - η / 2 ∈ Ioo (θ - η) θ := ⟨by linarith, by linarith⟩
  have hc : ∀ {A B : Set ℝ}, IsPreconnected A → IsPreconnected B → IsPreconnected (A ×ˢ B) :=
    fun hA hB => hA.prod hB
  have m1 : ((-(e / 2), θ + η / 2) : ℝ × ℝ) ∈ l ∩ u :=
    ⟨⟨⟨by linarith, by linarith⟩, by linarith [hu.1], hu.2⟩, ⟨by linarith, by linarith⟩, hu⟩
  have m2 : ((e / 2, θ + η / 2) : ℝ × ℝ) ∈ u ∩ r :=
    ⟨⟨⟨by linarith, by linarith⟩, hu⟩, ⟨by linarith, by linarith⟩, by linarith [hu.1], hu.2⟩
  have m3 : ((e / 2, θ - η / 2) : ℝ × ℝ) ∈ r ∩ d :=
    ⟨⟨⟨by linarith, by linarith⟩, hd.1, by linarith⟩, ⟨by linarith, by linarith⟩, hd⟩
  have h1 : IsPreconnected (l ∪ u) := (hc isPreconnected_Ioo isPreconnected_Ioo).union _ m1.1 m1.2
    (hc isPreconnected_Ioo isPreconnected_Ioo)
  have h2 : IsPreconnected (l ∪ u ∪ r) := h1.union _ (Or.inr m2.1) m2.2
    (hc isPreconnected_Ioo isPreconnected_Ioo)
  have h3 : IsPreconnected (l ∪ u ∪ r ∪ d) := h2.union _ (Or.inr m3.1) m3.2
    (hc isPreconnected_Ioo isPreconnected_Ioo)
  convert h3 using 1
  ext ⟨a, b⟩
  simp only [Set.mem_sdiff, mem_prod, mem_Ioo, mem_singleton_iff, mem_union,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨a1, a2⟩, b1, b2⟩, hne⟩
    rcases lt_trichotomy a 0 with h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨⟨a1, h⟩, b1, b2⟩))
    · rcases lt_trichotomy b θ with h' | h' | h'
      · exact Or.inr ⟨⟨a1, a2⟩, b1, h'⟩
      · exact absurd ⟨h, h'⟩ hne
      · exact Or.inl (Or.inl (Or.inr ⟨⟨a1, a2⟩, h', b2⟩))
    · exact Or.inl (Or.inr ⟨⟨h, a2⟩, b1, b2⟩)
  · rintro (((⟨⟨a1, a2⟩, b1, b2⟩ | ⟨⟨a1, a2⟩, b1, b2⟩) | ⟨⟨a1, a2⟩, b1, b2⟩) |
      ⟨⟨a1, a2⟩, b1, b2⟩) <;>
      exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
        fun h => by linarith [h.1, h.2]⟩

omit [CompactSpace M] in
/-- **Squares beside a circle.**  About a point of a circle off the angles of the two points there
is a small square with connected halves and connected punctured square, on which the turning
function is a continuous function, plus the passages on the positive half. -/
theorem exists_square (θp θq : Fin g → ℝ) (i : Fin g) {θ : ℝ} (ha : ¬IsAngle (θp i) θ)
    (hb : ¬IsAngle (θq i) θ) {W : Set M} (hW : IsOpen W) (hqW : B.param i (0, θ) ∈ W) :
    ∃ (U P N : Set M) (G : M → ℝ), IsOpen U ∧ B.param i (0, θ) ∈ U ∧ U ∩ F.level ⊆ W ∧
      IsPreconnected P ∧ IsPreconnected N ∧ Disjoint P N ∧
      IsPreconnected ((U ∩ F.level) \ {B.param i (0, θ)}) ∧
      P ∪ N = (U ∩ F.level) \ range (fun θ => B.param i (0, θ)) ∧
      (∀ᶠ t in 𝓝 θ, B.param i (0, t) ∈ U) ∧
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), B.param i (δ, θ) ∈ P ∧ B.param i (-δ, θ) ∈ N) ∧
      ContinuousOn G (U ∩ F.level) ∧
      (∀ x ∈ P, B.turn θp θq x =
        G x + ((B.o i * crossCount θ (θp i) (θq i) : ℤ) : ℝ)) ∧
      ∀ x ∈ (U ∩ F.level) \ P, B.turn θp θq x = G x := by
  have hc0 : ContinuousAt (B.param i) (0, θ) := (B.continuousOn_param i).continuousAt
    (prod_mem_nhds (Icc_mem_nhds (by linarith [B.ε_pos i]) (B.ε_pos i)) univ_mem)
  obtain ⟨r, hr, hrW⟩ := Metric.eventually_nhds_iff.1
    ((hc0.eventually_mem (hW.mem_nhds hqW)).and
      (continuous_snd.continuousAt.eventually (eventually_crossCount_eq ha hb)))
  set e := min (B.ε i / 2) (r / 4)
  set η := min 1 (r / 4)
  have he0 : 0 < e := lt_min (by linarith [B.ε_pos i]) (by linarith)
  have heε : e ≤ B.ε i := (min_le_left _ _).trans (by linarith [B.ε_pos i])
  have hη0 : 0 < η := lt_min one_pos (by linarith)
  have hη : η < π := (min_le_left _ _).trans_lt (by linarith [Real.pi_gt_three])
  obtain ⟨-, ⟨U, hU, hUe⟩, -⟩ := B.smallBand_spec i he0 heε (θ := θ) hη0 hη
  set K := Ioo (-e) e ×ˢ Ioo (θ - η) (θ + η)
  have hKs : K ⊆ B.strip i := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  have hnear : ∀ p ∈ K, dist p (0, θ) < r := fun p hp => by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_lt, abs_lt]
    have h1 := min_le_right (B.ε i / 2) (r / 4)
    have h2 := min_le_right 1 (r / 4)
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have himg : B.param i '' K = U ∩ F.level := hUe
  have hinj : InjOn (B.param i) K := fun p hp p' hp' he' => by
    obtain ⟨e₁, n, hn⟩ := B.eq_of_param i (hKs hp) (hKs hp') he'
    refine Prod.ext e₁ ?_
    have hlt : |(n : ℝ) * (2 * π)| < 2 * π := by
      rw [abs_lt]
      constructor <;> linarith [hp.2.1, hp.2.2, hp'.2.1, hp'.2.2]
    rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at hlt
    rw [hn, Int.abs_lt_one_iff.1 (show |n| < 1 by exact_mod_cast hlt)]
    simp
  have hθK : ((0, θ) : ℝ × ℝ) ∈ K := ⟨⟨by linarith, he0⟩, ⟨by linarith, by linarith⟩⟩
  have hKc : ContinuousOn (B.param i) K := (B.continuousOn_param i).mono hKs
  set G₀ : ℝ → ℝ := fun δ =>
    -((B.o i : ℝ) * (crossCount θ (θp i) (θq i) : ℝ) * ((δ / B.ε i + 1) / 2))
  set G : M → ℝ := fun x => B.descend i (fun p => G₀ p.1) x
  refine ⟨U, B.param i '' (Ioo 0 e ×ˢ Ioo (θ - η) (θ + η)),
    B.param i '' (Ioo (-e) 0 ×ˢ Ioo (θ - η) (θ + η)), G, hU, (himg.le (mem_image_of_mem _ hθK)).1,
    himg ▸ ?_, (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (hKc.mono ?_),
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (hKc.mono ?_), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hrW (hnear p hp)).1
  · exact Set.prod_mono (Ioo_subset_Ioo (by linarith) le_rfl) le_rfl
  · exact Set.prod_mono (Ioo_subset_Ioo le_rfl he0.le) le_rfl
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', e'⟩
    have := hinj ⟨⟨hp'.1.1, by linarith [hp'.1.2]⟩, hp'.2⟩
      ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩ e'
    rw [this] at hp'
    linarith [hp.1.1, hp'.1.2]
  · rw [← himg, ← image_singleton, ← hinj.image_sdiff_subset (singleton_subset_iff.2 hθK)]
    exact (isPreconnected_punctured he0 hη0).image _ (hKc.mono sdiff_subset)
  · rw [← himg]
    refine Subset.antisymm (union_subset ?_ ?_) ?_
    · rintro _ ⟨p, hp, rfl⟩
      have hpK : p ∈ K := ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩
      exact ⟨mem_image_of_mem _ hpK, fun ⟨t, ht⟩ => hp.1.1.ne
        (B.eq_of_param i (p := (0, t)) ⟨⟨by linarith [B.ε_pos i], (B.ε_pos i).le⟩, mem_univ _⟩
          (hKs hpK) ht).1⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hpK : p ∈ K := ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩
      exact ⟨mem_image_of_mem _ hpK, fun ⟨t, ht⟩ => hp.1.2.ne'
        (B.eq_of_param i (p := (0, t)) ⟨⟨by linarith [B.ε_pos i], (B.ε_pos i).le⟩, mem_univ _⟩
          (hKs hpK) ht).1⟩
    · rintro _ ⟨⟨⟨δ, t⟩, hp, rfl⟩, hne⟩
      rcases lt_trichotomy δ 0 with h | h | h
      · exact Or.inr ⟨(δ, t), ⟨⟨hp.1.1, h⟩, hp.2⟩, rfl⟩
      · exact absurd ⟨t, by rw [h]⟩ hne
      · exact Or.inl ⟨(δ, t), ⟨⟨h, hp.1.2⟩, hp.2⟩, rfl⟩
  · filter_upwards [Ioo_mem_nhds (show θ - η < θ by linarith) (show θ < θ + η by linarith)]
      with t ht
    exact (himg.le ⟨(0, t), ⟨⟨by linarith, he0⟩, ht⟩, rfl⟩).1
  · filter_upwards [Ioo_mem_nhdsGT he0] with δ hδ
    exact ⟨⟨(δ, θ), ⟨hδ, ⟨by linarith, by linarith⟩⟩, rfl⟩,
      ⟨(-δ, θ), ⟨⟨by linarith [hδ.2], by linarith [hδ.1]⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩⟩
  · refine (B.continuousOn_descend i (fun δ t => rfl) ((B.band_spec i (θ := 0) hη0 hη).1).isClosed
      le_rfl (Continuous.continuousOn (by fun_prop))).mono ?_
    rw [← himg]
    rintro _ ⟨p, hp, rfl⟩
    exact mem_image_of_mem _ (hKs hp)
  · rintro _ ⟨p, hp, rfl⟩
    have hpK : p ∈ K := ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩
    rw [B.turn_param i θp θq (hKs hpK)]
    show _ = B.descend i (fun p => G₀ p.1) (B.param i p) + _
    rw [B.descend_param i (fun δ t => rfl) (hKs hpK)]
    simp only [bandTurn, bandStep, G₀, (hrW (hnear p hpK)).2, if_pos hp.1.1]
    push_cast
    ring
  · rintro _ ⟨hx, hxP⟩
    rw [← himg] at hx
    obtain ⟨p, hpK, rfl⟩ := hx
    have hle : ¬0 < p.1 := fun h => hxP ⟨p, ⟨⟨h, hpK.1.2⟩, hpK.2⟩, rfl⟩
    rw [B.turn_param i θp θq (hKs hpK)]
    show _ = B.descend i (fun p => G₀ p.1) (B.param i p)
    rw [B.descend_param i (fun δ t => rfl) (hKs hpK)]
    simp only [bandTurn, bandStep, G₀, (hrW (hnear p hpK)).2, if_neg hle]

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow.Bands
