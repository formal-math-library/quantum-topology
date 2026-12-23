/-
The chords of a family of knots near a time at which chords are born or die.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.FoldChords
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearbyChords
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldChords

/-!
# The chords near a time at which chords are born or die

## Main results

* `KnotContact.HasSimpleFolds.eventually_exists_equiv`: near such a time the chords are those near
  the nondegenerate ones of that time, one by one, and pairs near the degenerate ones.
* `KnotContact.eventually_hasSimpleLines`: the lines of the flow stay simple.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (relDist)

section Fold

variable {L : ℝ → Set Phase} {t₀ b σ r ϱ ε δ : ℝ} {x₀ : Phase} {G : ℝ → LineFamily} {τ : ℝ → ℝ}
  {h : ℝ → ℝ → ℝ}

/-- The start and the length of the chord at `y` of a pair. -/
private def foldPlace (G : ℝ → LineFamily) (h : ℝ → ℝ → ℝ) (a y : ℝ) : Phase × ℝ :=
  ((G a).point (y, 0) 0 1, h a y)

namespace IsFoldFamily

/-- On one side of the time `t₀` the times near it belong to small pairs. -/
theorem eventually_exists_time (hG : IsFoldFamily L t₀ x₀ b G τ h σ r ϱ ε δ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝[{t | 0 < σ * (t - t₀)}] t₀, ∃ a ∈ Ioo 0 (min η δ), τ a = t := by
  have hm : 0 < min η δ := lt_min hη hG.pos
  have h1 : min η δ / 2 ∈ Icc 0 δ :=
    ⟨(half_pos hm).le, (half_le_self hm.le).trans (min_le_right _ _)⟩
  have hσ : σ ≠ 0 := fun h0 => by simpa [h0] using hG.abs_eq_one
  have h2 : σ * t₀ < σ * τ (min η δ / 2) := by
    rw [← hG.time_zero]
    exact hG.strictMonoOn_time ⟨le_rfl, hG.pos.le⟩ h1 (half_pos hm)
  have h3 : ∀ᶠ t in 𝓝 t₀, σ * t < σ * τ (min η δ / 2) :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt_const h2
  filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with t h4 h5
  have h6 : σ * t ∈ Ioo (σ * τ 0) (σ * τ (min η δ / 2)) := by
    rw [hG.time_zero]
    exact ⟨by linarith [show 0 < σ * (t - t₀) from h5, mul_sub σ t t₀], h4⟩
  obtain ⟨a, ha, h7⟩ := intermediate_value_Ioo (half_pos hm).le
    (continuousOn_const.mul (hG.continuousOn_time.mono (Icc_subset_Icc_right h1.2))) h6
  exact ⟨a, ⟨ha.1, ha.2.trans (half_lt_self hm)⟩, mul_left_cancel₀ hσ h7⟩

/-- The pairs at times near `t₀` are small. -/
theorem eventually_lt (hG : IsFoldFamily L t₀ x₀ b G τ h σ r ϱ ε δ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝 t₀, ∀ a ∈ Icc 0 δ, τ a = t → a < η := by
  have hm : min η δ ∈ Icc 0 δ := ⟨(lt_min hη hG.pos).le, min_le_right _ _⟩
  have h2 : σ * t₀ < σ * τ (min η δ) := by
    rw [← hG.time_zero]
    exact hG.strictMonoOn_time ⟨le_rfl, hG.pos.le⟩ hm (lt_min hη hG.pos)
  filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually_lt_const h2]
    with t ht a ha hat
  rw [← hat] at ht
  exact ((hG.strictMonoOn_time.lt_iff_lt ha hm).1 ht).trans_le (min_le_left _ _)

/-- The points on the lines depend continuously on all data. -/
theorem tendsto_point (hG : IsFoldFamily L t₀ x₀ b G τ h σ r ϱ ε δ) {ι : Type*} {l : Filter ι}
    {a z : ι → ℝ} {ζ : ι → ℂ × ℂ} {ζ₀ : ℂ × ℂ} {z₀ : ℝ} (ha : Tendsto a l (𝓝 0))
    (hζ : Tendsto ζ l (𝓝 ζ₀)) (hz : Tendsto z l (𝓝 z₀)) (hζ₀ : ζ₀ ∈ ball 0 (2 * r)) :
    Tendsto (fun i => (G (a i)).point (ζ i) (z i) 1) l (𝓝 ((G 0).point ζ₀ z₀ 1)) := by
  have h1 : (Ioo (-δ) (2 * δ) ×ˢ ball (0 : ℂ × ℂ) (2 * r)) ∈ 𝓝 ((0 : ℝ), ζ₀) :=
    (isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨⟨neg_lt_zero.2 hG.pos, by linarith [hG.pos]⟩, hζ₀⟩
  have h2 := (hG.contDiffOn.continuousOn.continuousAt h1).tendsto.comp (ha.prodMk_nhds hζ)
  have h3 : Tendsto (fun i => (G (a i)).base (ζ i)) l (𝓝 ((G 0).base ζ₀)) :=
    (continuous_fst.tendsto _).comp h2
  have h4 : Tendsto (fun i => (G (a i)).direction (ζ i)) l (𝓝 ((G 0).direction ζ₀)) :=
    (continuous_snd.tendsto _).comp h2
  exact (h3.add (hz.smul h4)).prodMk_nhds (tendsto_const_nhds.smul h4)

/-- Small pairs belong to times near `t₀`. -/
theorem tendsto_zero (hG : IsFoldFamily L t₀ x₀ b G τ h σ r ϱ ε δ) {ι : Type*} {l : Filter ι}
    {a t : ι → ℝ} (ht : Tendsto t l (𝓝 t₀)) (ha : ∀ᶠ i in l, a i ∈ Icc 0 δ ∧ τ (a i) = t i) :
    Tendsto a l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  filter_upwards [ha, ht.eventually (hG.eventually_lt hη)] with i hi h1
  rw [Real.dist_0_eq_abs, abs_of_nonneg hi.1.1]
  exact h1 _ hi.1 hi.2

/-- The segments of the flow near the chord at the time `t₀` are in the region. -/
private theorem eventually_mem_region (hG : IsFoldFamily L t₀ x₀ b G τ h σ r ϱ ε δ) {ι : Type*}
    {l : Filter ι} {a ℓ : ι → ℝ} {x : ι → Phase} (ha : ∀ᶠ i in l, a i ∈ Icc 0 δ)
    (hx : Tendsto x l (𝓝 x₀)) (hℓ : Tendsto ℓ l (𝓝 b)) :
    ∀ᶠ i in l, ∀ T ∈ Icc 0 (ℓ i), reebFlow T (x i) ∈ (G (a i)).region r b := by
  have hF := hG.isFold 0 ⟨le_rfl, hG.pos.le⟩
  have hb : 0 < b := by linarith [hF.pos, hF.lt_length]
  let f (y : Phase × ℝ) : ℝ := ‖y.1.1 - x₀.1‖ + y.2 * ‖y.1.2 - x₀.2‖ + |y.2 - b| * ‖x₀.2‖ +
    ‖x₀.2‖⁻¹ * ‖y.1.2 - x₀.2‖
  have hf : Continuous f := by fun_prop
  have hf0 : f (x₀, b) = 0 := by simp [f]
  filter_upwards [ha, ((hf.tendsto _).comp (hx.prodMk_nhds hℓ)).eventually_le_const
    (hf0.trans_lt hG.pos)] with i hi h1 T hT
  have h2 : |T - min T b| ≤ |ℓ i - b| := by
    rcases le_total T b with h | h
    · simp [min_eq_left h]
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (by linarith [hT.2])]
      linarith [hT.2]
  refine hG.mem_region (a i) hi (min T b) ⟨le_min hT.1 hb.le, min_le_right _ _⟩ _ (le_trans ?_ h1)
  rw [← zero_add (min T b), ← LineFamily.reebFlow_point, hG.point_zero]
  refine add_le_add (b := ‖(x i).1 - x₀.1‖ + ℓ i * ‖(x i).2 - x₀.2‖ + |ℓ i - b| * ‖x₀.2‖)
    ?_ le_rfl
  have h3 : (x i).1 + T • (x i).2 - (x₀.1 + min T b • x₀.2) =
      (x i).1 - x₀.1 + T • ((x i).2 - x₀.2) + (T - min T b) • x₀.2 := by module
  change ‖(x i).1 + T • (x i).2 - (x₀.1 + min T b • x₀.2)‖ ≤ _
  rw [h3]
  refine norm_add₃_le.trans (add_le_add_three le_rfl ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg hT.1]
    exact mul_le_mul_of_nonneg_right hT.2 (norm_nonneg _)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- **Chords near the given one** are those of the pair. -/
private theorem eventually_eq_foldPlace (hG : IsFoldFamily L t₀ x₀ b G τ h σ r ϱ ε δ) {ι : Type*}
    {l : Filter ι} {a ℓ : ι → ℝ} {x : ι → Phase} (ha : ∀ᶠ i in l, a i ∈ Icc 0 δ ∧
      x i ∈ L (τ (a i)) ∧ reebFlow (ℓ i) (x i) ∈ L (τ (a i))) (hx : Tendsto x l (𝓝 x₀))
    (hℓ : Tendsto ℓ l (𝓝 b)) (h1 : ∀ i, ‖(x i).2‖ = 1) (hpos : ∀ i, 0 < ℓ i) :
    ∀ᶠ i in l, ∃ y, |y| = a i ∧ (x i, ℓ i) = foldPlace G h (a i) y := by
  filter_upwards [ha, hG.eventually_mem_region (ha.mono fun i hi => hi.1) hx hℓ]
    with i ⟨ha, hs, ht⟩ h2
  obtain ⟨y, hy, h3, h4⟩ := (hG.isFold _ ha).exists_eq_point ⟨x i, ℓ i, hpos i, h1 i, hs, ht⟩ h2
  exact ⟨y, hy, Prod.ext h3 h4⟩

/-- The length of the chord at the time `t₀`. -/
private theorem length_eq (hG : IsFoldFamily L t₀ x₀ b G τ h σ r ϱ ε δ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hb : ℓ < b + r) (h1 : ‖x₀.2‖ = 1) (hs : x₀ ∈ L t₀) (ht : reebFlow ℓ x₀ ∈ L t₀) :
    ℓ = h 0 0 := by
  have hF := hG.isFold 0 ⟨le_rfl, hG.pos.le⟩
  have hr := hF.pos
  rw [← hG.time_zero] at hs ht
  obtain ⟨y, hy, -, h2⟩ := hF.exists_eq_point ⟨x₀, ℓ, hℓ, h1, hs, ht⟩ fun T hT =>
    ⟨0, mem_ball_self hr, T, ⟨by linarith [hT.1], hT.2.trans_lt hb⟩, 1, one_pos, by
      change reebFlow T x₀ = _
      rw [← hG.point_zero, LineFamily.reebFlow_point, zero_add]⟩
  exact h2.trans (by rw [abs_eq_zero.1 hy])

/-- The chords of small pairs are near that at the time `t₀`. -/
private theorem eq_of_tendsto_foldPlace (hG : IsFoldFamily L t₀ x₀ b G τ h σ r ϱ ε δ) {ι : Type*}
    {V : Ultrafilter ι} {a y : ι → ℝ} {x : Phase × ℝ}
    (ha : ∀ᶠ i in (V : Filter ι), a i ∈ Icc 0 δ ∧ |y i| = a i)
    (ha0 : Tendsto a V (𝓝 0)) (hx : Tendsto (fun i => foldPlace G h (a i) (y i)) V (𝓝 x))
    (hpos : 0 < x.2) (hmem : reebFlow x.2 x.1 ∈ L t₀) (hb : 0 < b) (hx₀ : ‖x₀.2‖ = 1)
    (hs : x₀ ∈ L t₀) (ht : reebFlow b x₀ ∈ L t₀) : x = (x₀, b) := by
  have hF := hG.isFold 0 ⟨le_rfl, hG.pos.le⟩
  have hr := hF.pos
  have hy : Tendsto y V (𝓝 0) := (tendsto_zero_iff_abs_tendsto_zero _).2
    (ha0.congr' (ha.mono fun i hi => hi.2.symm))
  have h1 : Tendsto (fun i => ((y i : ℂ), (0 : ℂ))) V (𝓝 0) :=
    ((Complex.continuous_ofReal.tendsto' 0 0 rfl).comp hy).prodMk_nhds tendsto_const_nhds
  have h2 : x.1 = x₀ := (tendsto_nhds_unique ((continuous_fst.tendsto _).comp hx)
    (hG.tendsto_point ha0 h1 tendsto_const_nhds (mem_ball_self (by linarith)))).trans hG.point_zero
  have h3 : x.2 ≤ b + r / 4 := by
    refine le_of_tendsto ((continuous_snd.tendsto _).comp hx) ?_
    filter_upwards [ha, hy.eventually (Ioo_mem_nhds (neg_lt_zero.2 hr) hr)] with i hi hi'
    have := (abs_lt.1 ((hG.isFold _ hi.1).abs_sub_lt _ hi')).2
    exact (by linarith : h (a i) (y i) ≤ b + r / 4)
  rw [h2] at hmem
  exact Prod.ext h2 ((hG.length_eq hpos (by linarith) hx₀ hs hmem).trans
    (hG.length_eq hb (by linarith) hx₀ hs ht).symm)

end IsFoldFamily

end Fold

private theorem tendsto_relDist {ι : Type*} {l : Filter ι} {x : ι → Phase} {x₀ : Phase}
    (hx : Tendsto x l (𝓝 x₀)) : Tendsto (fun i => relDist (x i) x₀) l (𝓝 0) := by
  have h : Continuous fun y : Phase => relDist y x₀ := by
    unfold relDist
    fun_prop
  exact (show relDist x₀ x₀ = 0 by simp [relDist]) ▸ (h.tendsto x₀).comp hx

section Chords

variable {K : SpaceKnot} {p : Space}

/-- Unit covectors are on the link if they are on the cone over it. -/
private theorem mem_cone_iff {y : Phase} (hy : ‖y.2‖ = 1) :
    y ∈ conormalCone K ∪ fibreCone p ↔ y ∈ unitConormal K ∪ unitFibre p := by
  have h0 : y.2 ≠ 0 := fun h0 => by simp [h0] at hy
  exact or_congr ⟨fun ⟨_, s, h1, h2⟩ => ⟨s, h1, hy, h2⟩, fun ⟨s, h1, _, h2⟩ => ⟨h0, s, h1, h2⟩⟩
    (and_congr_right' (iff_of_true h0 hy))

/-- The chords of a fold. -/
private theorem exists_place_eq {G : ℝ → LineFamily} {h : ℝ → ℝ → ℝ} {r b ϱ a ε y : ℝ}
    (hF : (G a).IsFold (conormalCone K ∪ fibreCone p) r b ϱ a ε (h a)) (hy : |y| = a) :
    ∃ c : LinkChord K p, c.place = foldPlace G h a y := by
  have hr := hF.pos
  have hb := hF.lt_length
  have hyr : |y| < r := hy.trans_lt hF.lt
  have h1 := abs_lt.1 (hF.abs_sub_lt y (abs_lt.1 hyr))
  have hζ : ((y : ℂ), (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) r := mem_ball_zero_iff.2 (by
    simpa [Prod.norm_def, hr] using hyr)
  have h2 : ‖((G a).point (y, 0) 0 1).2‖ = 1 := by
    rw [LineFamily.point, one_smul, hF.norm_direction _ hζ]
  have h3 : (G a).point (y, 0) 0 1 ∈ conormalCone K ∪ fibreCone p :=
    (hF.mem_iff _ hζ 0 ⟨by linarith, by linarith⟩ 1 one_pos).2
      (Or.inl ⟨Complex.ofReal_im y, rfl, rfl⟩)
  have h4 : (G a).point (y, 0) (0 + h a y) 1 ∈ conormalCone K ∪ fibreCone p := by
    refine (hF.mem_iff _ hζ _ ⟨by linarith, by linarith⟩ 1 one_pos).2 (Or.inr ⟨?_, ?_, ?_⟩)
    · simp [arcHeight, ← hy]
    · simp
    · simp
  rw [← LineFamily.reebFlow_point] at h4
  have h5 : ‖(reebFlow (h a y) ((G a).point (y, 0) 0 1)).2‖ = 1 := h2
  have h6 := (mem_cone_iff h2).1 h3
  have h7 := (mem_cone_iff h5).1 h4
  have h8 : 0 < h a y := by linarith
  exact ⟨⟨_, _, h8, h6, h7⟩, rfl⟩

end Chords

variable {F : ℝ → SpaceKnot} {P : ℝ → Space} {t₀ s : ℝ}

/-- The covector of a chord is a unit vector. -/
private theorem norm_start {K : SpaceKnot} {p : Space} (c : LinkChord K p) : ‖c.start.2‖ = 1 :=
  c.start_mem.elim (fun ⟨_, _, h, _⟩ => h) And.right

private theorem mem_cone {K : SpaceKnot} {p : Space} (c : LinkChord K p) :
    c.start ∈ conormalCone K ∪ fibreCone p ∧
      reebFlow c.length c.start ∈ conormalCone K ∪ fibreCone p :=
  ⟨(mem_cone_iff (norm_start c)).2 c.start_mem,
    (mem_cone_iff (y := reebFlow c.length c.start) (norm_start c)).2 c.finish_mem⟩

/-- Chords that converge to a degenerate chord are those of the pairs near it. -/
private theorem eventually_eq_pair {G : ℝ → LineFamily} {τ : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {σ r ε δ : ℝ}
    {c : LinkChord (F t₀) (P t₀)}
    (hG : IsFoldFamily (fun t => conormalCone (F t) ∪ fibreCone (P t)) t₀ c.start c.length G τ k σ r
      1 ε δ) (hs : |s| = 1) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[{t | 0 < s * (t - t₀)}] t₀))
    {V : Ultrafilter (Σ n, LinkChord (F (t n)) (P (t n)))}
    (hν : Tendsto (fun i : Σ n, LinkChord (F (t n)) (P (t n)) => i.1) V atTop)
    (hc : Tendsto (fun i : Σ n, LinkChord (F (t n)) (P (t n)) => i.2.place) V (𝓝 c.place)) :
    σ = s ∧ ∀ᶠ i in (V : Filter (Σ n, LinkChord (F (t n)) (P (t n)))), ∀ a ∈ Icc 0 δ, τ a = t i.1 →
      ∃ y, |y| = a ∧ i.2.place = foldPlace G k a y := by
  have hst : Tendsto (fun i : Σ n, LinkChord (F (t n)) (P (t n)) => i.2.start) V (𝓝 c.start) :=
    (continuous_fst.tendsto _).comp hc
  have hln : Tendsto (fun i : Σ n, LinkChord (F (t n)) (P (t n)) => i.2.length) V (𝓝 c.length) :=
    (continuous_snd.tendsto _).comp hc
  have htV : Tendsto (fun i : Σ n, LinkChord (F (t n)) (P (t n)) => t i.1) V
    (𝓝[{t | 0 < s * (t - t₀)}] t₀) := ht.comp hν
  have ht0 := htV.mono_right nhdsWithin_le_nhds
  constructor
  · refine (abs_eq_abs.1 (hG.abs_eq_one.trans hs.symm)).resolve_right fun h0 => ?_
    subst h0
    have h1 : Tendsto (fun i : Σ n, LinkChord (F (t n)) (P (t n)) => -s * (t₀ - t i.1)) V
        (𝓝 0) := by
      simpa using (ht0.const_sub t₀).const_mul (-s)
    obtain ⟨i, h2, h3, h4, h5⟩ := ((htV.eventually self_mem_nhdsWithin).and
      ((h1.eventually_lt_const hG.pos).and (((tendsto_relDist hst).eventually_le_const hG.pos).and
        (hln.eventually (closedBall_mem_nhds _ hG.pos))))).exists
    have h2 : 0 < s * (t i.1 - t₀) := h2
    exact hG.notMem (t i.1) (by linarith) h3 i.2.start (mem_cone i.2).1 (norm_start i.2) h4
      i.2.length h5 (mem_cone i.2).2
  · by_contra h1
    have h1 := Ultrafilter.eventually_not.2 h1
    push Not at h1
    obtain ⟨a, h1⟩ := h1.choice
    obtain ⟨i, ⟨-, -, h2⟩, y, hy, h3⟩ := (h1.and (hG.eventually_eq_foldPlace (h1.mono fun i hi =>
      ⟨hi.1, hi.2.1.symm ▸ mem_cone i.2⟩) hst hln (fun i => norm_start i.2)
        fun i => i.2.length_pos)).exists
    exact h2 y hy h3

/-- Near the time `t₀` all chords are near those of this time, and near a degenerate one they are
those of its pairs. -/
private theorem eventually_forall_exists_near (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2)
    (hP : ContDiff ℝ ∞ P) (h : HasSimpleFolds F P t₀)
    {G : {c : LinkChord (F t₀) (P t₀) // ¬ c.IsNondegenerate} → ℝ → LineFamily}
    {τ : {c : LinkChord (F t₀) (P t₀) // ¬ c.IsNondegenerate} → ℝ → ℝ}
    {k : {c : LinkChord (F t₀) (P t₀) // ¬ c.IsNondegenerate} → ℝ → ℝ → ℝ}
    {σ r ε δ : {c : LinkChord (F t₀) (P t₀) // ¬ c.IsNondegenerate} → ℝ}
    (hG : ∀ c, IsFoldFamily (fun t => conormalCone (F t) ∪ fibreCone (P t)) t₀ c.1.start c.1.length
      (G c) (τ c) (k c) (σ c) (r c) 1 (ε c) (δ c)) (hs : |s| = 1) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝[{t | 0 < s * (t - t₀)}] t₀)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∀ x : LinkChord (F (t n)) (P (t n)), ∃ c : LinkChord (F t₀) (P t₀),
      dist x.place c.place < ρ ∧ x.IsLike c ∧
      (∀ hc : ¬ c.IsNondegenerate, σ ⟨c, hc⟩ = s ∧
        ∀ a ∈ Icc 0 (δ ⟨c, hc⟩), τ ⟨c, hc⟩ a = t n →
          ∃ y, |y| = a ∧ x.place = foldPlace (G ⟨c, hc⟩) (k ⟨c, hc⟩) a y) ∧
      ∀ q, ∀ a ∈ Icc 0 (δ q), ∀ y, |y| = a → τ q a = t n →
        x.place = foldPlace (G q) (k q) a y → q.1 = c := by
  have := h.finite_linkChord hF hP
  have ht0 : Tendsto t atTop (𝓝 t₀) := ht.mono_right nhdsWithin_le_nhds
  refine eventually_forall_linkChord (knotTendsto_of_family hF ht0)
    (show Tendsto (fun n => P (t n)) atTop (𝓝 (P t₀)) from (hP.continuous.tendsto t₀).comp ht0)
    h.notMem fun c V hν hc hlike => ?_
  have h1 (q : {c : LinkChord (F t₀) (P t₀) // ¬ c.IsNondegenerate}) :
      ∀ᶠ i in (V : Filter (Σ n, LinkChord (F (t n)) (P (t n)))), ∀ a ∈ Icc 0 (δ q), ∀ y,
        |y| = a → τ q a = t i.1 → i.2.place = foldPlace (G q) (k q) a y → q.1 = c := by
    by_contra h2
    have h2 := Ultrafilter.eventually_not.2 h2
    push Not at h2
    obtain ⟨a, h2⟩ := h2.choice
    obtain ⟨y, h2⟩ := (h2.mono fun i hi => exists_and_left.2 hi).choice
    have h3 : c.place = q.1.place := (hG q).eq_of_tendsto_foldPlace
      (h2.mono fun i hi => ⟨hi.1, hi.2.1⟩)
      ((hG q).tendsto_zero (ht0.comp hν) (h2.mono fun i hi => ⟨hi.1, hi.2.2.1⟩))
      (hc.congr' (h2.mono fun i hi => hi.2.2.2.1)) c.length_pos (mem_cone c).2 q.1.length_pos
      (norm_start q.1) (mem_cone q.1).1 (mem_cone q.1).2
    obtain ⟨i, hi⟩ := h2.exists
    exact hi.2.2.2.2 (LinkChord.place_injective h3.symm)
  have h2 : ∀ᶠ i in (V : Filter (Σ n, LinkChord (F (t n)) (P (t n)))), ∀ hc : ¬ c.IsNondegenerate,
      σ ⟨c, hc⟩ = s ∧ ∀ a ∈ Icc 0 (δ ⟨c, hc⟩), τ ⟨c, hc⟩ a = t i.1 →
        ∃ y, |y| = a ∧ i.2.place = foldPlace (G ⟨c, hc⟩) (k ⟨c, hc⟩) a y := by
    by_cases hd : c.IsNondegenerate
    · exact .of_forall fun _ hc => (hc hd).elim
    · obtain ⟨h3, h4⟩ := eventually_eq_pair (hG ⟨c, hd⟩) hs ht hν hc
      exact h4.mono fun i hi _ => ⟨h3, hi⟩
  filter_upwards [hc.eventually (ball_mem_nhds _ hρ), hlike, h2, eventually_all.2 h1]
    with i h3 h4 h5 h6
  exact ⟨c, h3, h4, h5, h6⟩

/-- The two chords of a pair are different. -/
private theorem foldPlace_ne {L : Set Phase} {G : ℝ → LineFamily} {h : ℝ → ℝ → ℝ} {r b ϱ a ε : ℝ}
    (hF : (G a).IsFold L r b ϱ a ε (h a)) (ha : 0 < a) :
    foldPlace G h a a ≠ foldPlace G h a (-a) := by
  intro he
  have h1 {y : ℝ} (hy : |y| = a) :
      (((y : ℂ), (0 : ℂ)), (0 : ℝ)) ∈ ball (0 : ℂ × ℂ) r ×ˢ Ioo (-r) (b + r) := by
    have h2 := hF.pos
    have h3 := hF.lt_length
    refine ⟨mem_ball_zero_iff.2 ?_, neg_lt_zero.2 h2, show 0 < b + r by linarith⟩
    simpa [Prod.norm_def, h2, hy] using hF.lt
  have h2 := hF.injOn (h1 (abs_of_pos ha)) (h1 ((abs_neg a).trans (abs_of_pos ha)))
    (congrArg Prod.fst he)
  have h3 : a = -a := Complex.ofReal_injective (congrArg (fun x => x.1.1) h2)
  linarith

/-- **The chords near a fold.**  Let `G c` be coordinates of the lines near each degenerate chord
`c` at the time `t₀`.  On the side `s` of this time there are two chords near `c` if `σ c = s`, and
none otherwise, and one chord near each nondegenerate one. -/
theorem HasSimpleFolds.eventually_exists_equiv (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2)
    (hP : ContDiff ℝ ∞ P) (h : HasSimpleFolds F P t₀)
    {G : {c : LinkChord (F t₀) (P t₀) // ¬ c.IsNondegenerate} → ℝ → LineFamily}
    {τ : {c : LinkChord (F t₀) (P t₀) // ¬ c.IsNondegenerate} → ℝ → ℝ}
    {k : {c : LinkChord (F t₀) (P t₀) // ¬ c.IsNondegenerate} → ℝ → ℝ → ℝ}
    {σ r ε δ : {c : LinkChord (F t₀) (P t₀) // ¬ c.IsNondegenerate} → ℝ}
    (hG : ∀ c, IsFoldFamily (fun t => conormalCone (F t) ∪ fibreCone (P t)) t₀ c.1.start c.1.length
      (G c) (τ c) (k c) (σ c) (r c) 1 (ε c) (δ c)) {s η : ℝ} (hs : |s| = 1) (hη : 0 < η) :
    ∀ᶠ t in 𝓝[{t | 0 < s * (t - t₀)}] t₀,
      ∃ e : {c : LinkChord (F t₀) (P t₀) // c.IsNondegenerate} ⊕ {c // σ c = s} ⊕ {c // σ c = s} ≃
          LinkChord (F t) (P t),
        (∀ a, let c := Sum.elim Subtype.val (Sum.elim (fun q => q.1.1) fun q => q.1.1) a
          ‖(e a).start - c.start‖ < η ∧ |(e a).length - c.length| < η ∧
            ((e a).IsPure ↔ c.IsPure) ∧ ((e a).IsToKnot ↔ c.IsToKnot) ∧
              ((e a).IsFromKnot ↔ c.IsFromKnot)) ∧
        (∀ c, (e (.inl c)).degree = c.1.degree) ∧
        ∀ q, ∃ a ∈ Ioo 0 (min η (δ q.1)), τ q.1 a = t ∧
          (e (.inr (.inl q))).start = (G q.1 a).point (a, 0) 0 1 ∧
          (e (.inr (.inl q))).length = k q.1 a a ∧
          (e (.inr (.inr q))).start = (G q.1 a).point (-a, 0) 0 1 ∧
          (e (.inr (.inr q))).length = k q.1 a (-a) := by
  have := h.finite_linkChord hF hP
  refine eventually_iff_seq_eventually.2 fun t ht => ?_
  have ht0 : Tendsto t atTop (𝓝 t₀) := ht.mono_right nhdsWithin_le_nhds
  have h1 (c : LinkChord (F t₀) (P t₀)) : ∃ δ > 0, c.IsNondegenerate → ∀ ε > 0, ∀ᶠ n in atTop,
      (∃ x : LinkChord (F (t n)) (P (t n)), dist x.place c.place < ε) ∧
        (∀ x y : LinkChord (F (t n)) (P (t n)), dist x.place c.place < δ →
          dist y.place c.place < δ → x = y) ∧
        ∀ x : LinkChord (F (t n)) (P (t n)), dist x.place c.place < δ →
          x.IsNondegenerate ∧ x.degree = c.degree ∧ x.IsLike c := by
    by_cases hc : c.IsNondegenerate
    · obtain ⟨δ, hδ, h1⟩ := hc.eventually_existsUnique (knotTendsto_of_family hF ht0)
        ((hP.continuous.tendsto t₀).comp ht0) h.notMem
      exact ⟨δ, hδ, fun _ => h1⟩
    · exact ⟨1, one_pos, fun h => (hc h).elim⟩
  choose δ' hδ' h1 using h1
  obtain ⟨ρ, hρ, hρη, hρδ, hu⟩ := exists_forall_eq_of_dist_lt LinkChord.place_injective hδ' hη
  have h3 : ∀ᶠ n in atTop, ∀ q : {c // σ c = s}, ∃ a ∈ Ioo 0 (min η (δ q.1)), τ q.1 a = t n :=
    eventually_all.2 fun q => ht.eventually (q.2 ▸ (hG q.1).eventually_exists_time hη)
  filter_upwards [eventually_all.2 fun c : {c : LinkChord (F t₀) (P t₀) // c.IsNondegenerate} =>
    h1 c.1 c.2 ρ hρ, eventually_forall_exists_near hF hP h hG hs ht hρ, h3] with n h4 h5 h6
  choose e₀ he₀ using fun c => (h4 c).1
  choose a ha hat using h6
  have ha' (q : {c // σ c = s}) : a q ∈ Icc 0 (δ q.1) :=
    ⟨(ha q).1.le, ((ha q).2.trans_le (min_le_right _ _)).le⟩
  have hfold (q : {c // σ c = s}) := hat q ▸ (hG q.1).isFold (a q) (ha' q)
  have ha₁ q := abs_of_pos (ha q).1
  have ha₂ q := (abs_neg (a q)).trans (ha₁ q)
  choose e₁ he₁ using fun q => exists_place_eq (hfold q) (ha₁ q)
  choose e₂ he₂ using fun q => exists_place_eq (hfold q) (ha₂ q)
  have hnear (q : {c // σ c = s}) {y : ℝ} (hy : |y| = a q)
      {x : LinkChord (F (t n)) (P (t n))} (hx : x.place = foldPlace (G q.1) (k q.1) (a q) y) :
      dist x.place q.1.1.place < ρ ∧ x.IsLike q.1.1 := by
    obtain ⟨c, h7, h8, -, h9⟩ := h5 x
    obtain rfl := h9 q.1 (a q) (ha' q) y hy (hat q) hx
    exact ⟨h7, h8⟩
  have h₀ c := (h4 c).2.2 (e₀ c) ((he₀ c).trans_le (hρδ c))
  have h₁ q := hnear q (ha₁ q) (he₁ q)
  have h₂ q := hnear q (ha₂ q) (he₂ q)
  have hne (q q' : {c // σ c = s}) : e₁ q ≠ e₂ q' := fun he => by
    obtain rfl : q = q' := Subtype.ext (Subtype.ext (hu _ _ _ (h₁ q).1 (he ▸ (h₂ q').1)))
    exact foldPlace_ne (hfold q) (ha q).1 ((he₁ q).symm.trans ((congrArg _ he).trans (he₂ q)))
  have hi : Function.Injective (Sum.elim e₀ (Sum.elim e₁ e₂)) := by
    refine .sumElim (fun c c' he => Subtype.ext (hu _ _ _ (he₀ c) (he ▸ he₀ c')))
      (.sumElim (fun q q' he => Subtype.ext (Subtype.ext (hu _ _ _ (h₁ q).1 (he ▸ (h₁ q').1))))
        (fun q q' he => Subtype.ext (Subtype.ext (hu _ _ _ (h₂ q).1 (he ▸ (h₂ q').1)))) hne) ?_
    rintro c (q | q) he
    · exact q.1.2 (hu _ _ _ (he₀ c) ((show e₀ c = e₁ q from he) ▸ (h₁ q).1) ▸ c.2)
    · exact q.1.2 (hu _ _ _ (he₀ c) ((show e₀ c = e₂ q from he) ▸ (h₂ q).1) ▸ c.2)
  have hsurj : Function.Surjective (Sum.elim e₀ (Sum.elim e₁ e₂)) := fun x => by
    obtain ⟨c, h7, -, h8, -⟩ := h5 x
    by_cases hc : c.IsNondegenerate
    · exact ⟨.inl ⟨c, hc⟩, (h4 ⟨c, hc⟩).2.1 _ _ ((he₀ ⟨c, hc⟩).trans_le (hρδ c))
        (h7.trans_le (hρδ c))⟩
    · obtain ⟨h9, h10⟩ := h8 hc
      obtain ⟨y, hy, h11⟩ := h10 _ (ha' ⟨⟨c, hc⟩, h9⟩) (hat ⟨⟨c, hc⟩, h9⟩)
      rcases eq_or_eq_neg_of_abs_eq hy with rfl | rfl
      · exact ⟨.inr (.inl ⟨⟨c, hc⟩, h9⟩), LinkChord.place_injective ((he₁ _).trans h11.symm)⟩
      · exact ⟨.inr (.inr ⟨⟨c, hc⟩, h9⟩), LinkChord.place_injective ((he₂ _).trans h11.symm)⟩
  have hdist {x : LinkChord (F (t n)) (P (t n))} {c : LinkChord (F t₀) (P t₀)}
      (hx : dist x.place c.place < ρ) : ‖x.start - c.start‖ < η ∧ |x.length - c.length| < η := by
    have h7 := hx.trans_le hρη
    rwa [Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq] at h7
  refine ⟨.ofBijective _ ⟨hi, hsurj⟩, ?_, fun c => (h₀ c).2.1, fun q => ⟨a q, ha q, hat q,
    congrArg Prod.fst (he₁ q), congrArg Prod.snd (he₁ q), ?_, congrArg Prod.snd (he₂ q)⟩⟩
  · rintro (c | q | q)
    · exact ⟨(hdist (he₀ c)).1, (hdist (he₀ c)).2, (h₀ c).2.2⟩
    · exact ⟨(hdist (h₁ q).1).1, (hdist (h₁ q).1).2, (h₁ q).2⟩
    · exact ⟨(hdist (h₂ q).1).1, (hdist (h₂ q).1).2, (h₂ q).2⟩
  · refine (congrArg Prod.fst (he₂ q)).trans ?_
    simp [foldPlace]

/-- The lines of the flow are simple if no chord begins where another one ends. -/
theorem hasSimpleLines_iff {K : SpaceKnot} {p : Space} :
    HasSimpleLines (unitConormal K ∪ unitFibre p) ↔ ∀ x y : LinkChord K p, y.start ≠ x.finish := by
  have h1 (a b : ℝ) (x : Phase) : reebFlow a (reebFlow b x) = reebFlow (b + a) x := by
    simp only [reebFlow, add_smul, add_assoc]
  constructor
  · intro h x y hxy
    have h2 := y.finish_mem
    rw [hxy, LinkChord.finish, h1] at h2
    linarith [h _ x.start_mem _ _ x.length_pos (add_pos x.length_pos y.length_pos) x.finish_mem h2,
      y.length_pos]
  · intro h x hx σ τ hσ hτ h2 h3
    by_contra hne
    wlog hlt : σ < τ generalizing σ τ
    · exact this τ σ hτ hσ h3 h2 (Ne.symm hne) ((not_lt.1 hlt).lt_of_ne' hne)
    exact h ⟨x, σ, hσ, hx, h2⟩ ⟨reebFlow σ x, τ - σ, sub_pos.2 hlt, h2, by
      rwa [h1, add_sub_cancel]⟩ rfl

/-- The lines of the flow that meet the links of a family twice at most do so at all near times. -/
theorem eventually_hasSimpleLines (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2)
    (hP : ContDiff ℝ ∞ P) (hne : ∀ s, F t₀ 0 s ≠ P t₀)
    (h : HasSimpleLines (unitConormal (F t₀) ∪ unitFibre (P t₀))) :
    ∀ᶠ t in 𝓝 t₀, HasSimpleLines (unitConormal (F t) ∪ unitFibre (P t)) := by
  simp only [hasSimpleLines_iff] at h ⊢
  refine eventually_iff_seq_eventually.2 fun t ht => ?_
  have hK := knotTendsto_of_family hF ht
  have hp : Tendsto (fun n => P (t n)) atTop (𝓝 (P t₀)) := (hP.continuous.tendsto t₀).comp ht
  let I := Σ n, LinkChord (F (t n)) (P (t n)) × LinkChord (F (t n)) (P (t n))
  suffices h : ∀ᶠ i : I in comap Sigma.fst atTop, i.2.2.start ≠ i.2.1.finish from
    (eventually_comap.1 h).mono fun n hn x y => hn ⟨n, x, y⟩ rfl
  refine mem_iff_ultrafilter.2 fun V hV => ?_
  have hν : Tendsto (fun i : I => i.1) V atTop := tendsto_iff_comap.2 hV
  obtain ⟨c, hc, -⟩ := exists_tendsto_place hK hp hne hν fun i => i.2.1
  obtain ⟨c', hc', -⟩ := exists_tendsto_place hK hp hne hν fun i => i.2.2
  have h1 : Continuous fun x : Phase × ℝ => reebFlow x.2 x.1 := by
    unfold reebFlow
    fun_prop
  by_contra h2
  have h2 := Ultrafilter.eventually_not.2 h2
  exact h c c' (tendsto_nhds_unique_of_eventuallyEq ((continuous_fst.tendsto _).comp hc')
    ((h1.tendsto _).comp hc) (h2.mono fun i hi => not_not.1 hi))

end KnotContact
