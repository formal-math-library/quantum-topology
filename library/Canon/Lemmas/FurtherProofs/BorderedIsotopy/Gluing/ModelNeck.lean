/-
The neck between the models of two stories that meet at a generator.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.ModelNeck
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.CrossingCoefficient
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.Stories
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.Model

/-!
# The neck between two stories

The models of two stories that end and begin at one generator read near the punctures there in the
same flat charts at the crossings, along constants, and over the neck the twists agree.  So far out
both have the same coefficients, which do not depend on the time: one neck joins the two stories.

## Main results

* `BorderedFloer.Isotopy.TwoStories.eventually_agree`: the twists agree over the neck.
* `BorderedFloer.Isotopy.CurveModel.lead_eq_of_agree`: the coefficients of two models agree far out.
* `BorderedFloer.Isotopy.exists_modelNeck`: **the neck**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover BorderedFloer.Strips

noncomputable section

namespace BorderedFloer.Isotopy

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- Far up a twist agrees with itself up to translations upwards. -/
theorem Twist.eventually_agree {H : AnalyticBorderedDiagram Z} (T : Twist H) {z w : ℂ}
    (hre : w.re = z.re) (hz : T.height < z.im) (hw : T.height < w.im) :
    ∀ᶠ y in 𝓝 z, T (y + (w - z)) = T y := by
  have hc : Tendsto (fun y : ℂ => (y + (w - z)).im) (𝓝 z) (𝓝 w.im) :=
    (by fun_prop : Continuous fun y : ℂ => (y + (w - z)).im).tendsto' z _ (by simp)
  filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz),
    hc.eventually (lt_mem_nhds hw)] with y hy hy'
  exact T.apply_eq_of_re_eq (by simp [hre]) (.inl ⟨hy'.le, hy.le⟩)

/-- **Over the neck** the twists of the two stories agree. -/
theorem TwoStories.eventually_agree (S : TwoStories Z) {z w : ℂ} (hre : w.re = z.re)
    (hz : S.firstTwist.height < z.im) (hw : w.im < -S.secondTwist.height) :
    ∀ᶠ y in 𝓝 z, S.secondTwist (y + (w - z)) = S.firstTwist y := by
  have hc : Tendsto (fun y : ℂ => (y + (w - z)).im) (𝓝 z) (𝓝 w.im) :=
    (by fun_prop : Continuous fun y : ℂ => (y + (w - z)).im).tendsto' z _ (by simp)
  filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz),
    hc.eventually (gt_mem_nhds hw)] with y hy hy'
  refine funext fun a => ?_
  rw [S.firstTwist.apply_eq_top hy.le, S.secondTwist.apply_eq_bot hy'.le, S.top_eq_bot]
  simp [Twist.bot, Twist.slice, hre]

section Models

variable {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [ChartedSpace (EuclideanHalfSpace 2) X₁] [ChartedSpace (EuclideanHalfSpace 2) X₂]
  {P₁ P₂ : Type} [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [NormedAddCommGroup P₂]
  [NormedSpace ℝ P₂] {U₁ : Set P₁} {U₂ : Set P₂} {p₁ : P₁} {p₂ : P₂} {v₁ : X₁ → ℂ}
  {Pm₁ Pp₁ E₁ : Set X₁} {v₂ : X₂ → ℂ} {Pm₂ Pp₂ E₂ : Set X₂} {ι₁ κ₁ ι₂ κ₂ : Type} [Fintype ι₁]
  [Fintype κ₁] [Fintype ι₂] [Fintype κ₂]

section
variable {H₀ : AnalyticBorderedDiagram Z} {T T' : Twist H₀}
  {hT : IsConnected (H₀.alphaSet ∪ T.support)ᶜ ∧
    IsConnected ({H₀.puncture} ∪ H₀.betaSet ∪ T.support)ᶜ}
  {hf : ∀ a ∈ H₀.alphaSet, a ∈ T.bot 0 '' H₀.betaSet → a ∉ T.support}
  {hT' : IsConnected (H₀.alphaSet ∪ T'.support)ᶜ ∧
    IsConnected ({H₀.puncture} ∪ H₀.betaSet ∪ T'.support)ᶜ}
  {hf' : ∀ a ∈ H₀.alphaSet, a ∈ T'.bot 0 '' H₀.betaSet → a ∉ T'.support}
  {V : Set H₀.Surface} {J : EndomorphismPath 𝓘(ℝ, ℂ) H₀.Surface} {u₁ : X₁ → H₀.Surface}
  {u₂ : X₂ → H₀.Surface}

/-- **The coefficients of two models agree** where both read along the constant zero in one chart
and the twists agree. -/
theorem CurveModel.lead_eq_of_agree
    (M₁ : CurveModel ⟨H₀, T, hT, hf⟩ V (fun _ : P₁ => J) U₁ p₁ u₁ v₁ Pm₁ Pp₁ E₁ ι₁ κ₁)
    (M₂ : CurveModel ⟨H₀, T', hT', hf'⟩ V (fun _ : P₂ => J) U₂ p₂ u₂ v₂ Pm₂ Pp₂ E₂ ι₂ κ₂)
    {i : Fin M₁.cover.size} {j : Fin M₂.cover.size} (hi : Disjoint (M₁.cover.nbhd i) E₁)
    (hj : Disjoint (M₂.cover.nbhd j) E₂) (hc : M₂.cover.readingChart j = M₁.cover.readingChart i)
    {x x' : ℝ × ℝ} (hx : x ∈ strip ∩ chartPart (M₁.cover.chart i))
    (hx' : x' ∈ strip ∩ chartPart (M₂.cover.chart j)) (hxx : x'.1 = x.1)
    (hR : M₁.height < |x.2|) (hR' : M₂.height < |x'.2|)
    (hagree : ∀ᶠ y in 𝓝 (toC x), T' (y + (toC x' - toC x)) = T y)
    (hmap : ∀ᶠ y in 𝓝[strip ∩ chartPart (M₁.cover.chart i)] x, M₁.map i y = 0)
    (hmap' : ∀ᶠ y in 𝓝[strip ∩ chartPart (M₂.cover.chart j)] x', M₂.map j y = 0)
    (hcut : M₁.cutoff i x = 1) (hcut' : M₂.cutoff j x' = 1) {r : ℝ} (hr : r ≤ M₁.radius)
    (hr' : r ≤ M₂.radius) (hE : EqOn (M₁.expMap i 0) (M₂.expMap j 0) (ball 0 r))
    {q : P₁ × M₁.data.Parameter} (hq : q ∈ M₁.domain) {q' : P₂ × M₂.data.Parameter}
    (hq' : q' ∈ M₂.domain) {w : Fin 1 → ℂ} (hw : w ∈ ball 0 r) :
    M₂.lead j x' (q', w) = M₁.lead i x (q, w) ∧ M₂.zero j x' (q', w) = M₁.zero i x (q, w) := by
  have h₁ := M₁.twist_data i hi
  have h₂ := M₂.twist_data j hj
  simp only [Strips.CurveModel.map_eq] at hmap hmap'
  simp only [lead, zero, if_pos hi, if_pos hj, Strips.CurveModel.map_eq]
  rw [hc] at h₂ hmap' ⊢
  exact h₁.static_eq h₂ hx hx' hxx hR hR' hagree hmap hmap' hcut hcut' hr hr'
    (fun y hy => (hE hy).symm) hq.2 hq'.2 rfl hw

end

variable [BorderedRiemannSurface X₁] [BorderedRiemannSurface X₂] {S : TwoStories Z}
  {V : Set S.Surface} {J : EndomorphismPath 𝓘(ℝ, ℂ) S.Surface} {u₁ : X₁ → S.Surface}
  {u₂ : X₂ → S.Surface}

/-- **The neck between two stories.**  The models of two stories that end and begin at the
generator `z`, with one flat system and the flat charts of the crossings, have charts at the
punctures there, matched by the crossings, and one neck: coefficients that do not depend on the
time and are those of both models far out, on the smaller ball. -/
theorem exists_modelNeck
    (M₁ : CurveModel S.first V (fun _ : P₁ => J) U₁ p₁ u₁ v₁ Pm₁ Pp₁ E₁ ι₁ κ₁)
    (M₂ : CurveModel S.second V (fun _ : P₂ => J) U₂ p₂ u₂ v₂ Pm₂ Pp₂ E₂ ι₂ κ₂)
    (hv₁ : IsStripMap v₁ Pm₁ Pp₁) (hv₂ : IsStripMap v₂ Pm₂ Pp₂)
    (hd₁ : Disjoint (Pm₁ ∪ Pp₁) E₁) (hd₂ : Disjoint (Pm₂ ∪ Pp₂) E₂) {z : S.Generator}
    (hz₁ : InjOn u₁ Pp₁ ∧ u₁ '' Pp₁ = z.1) (hz₂ : InjOn u₂ Pm₂ ∧ u₂ '' Pm₂ = z.1)
    (hne : ∀ q ∈ Pp₁, u₁ q ≠ S.puncture) (hsys : M₁.system = M₂.system)
    (hread₁ : ∀ i, ∀ q ∈ Pp₁ ∩ M₁.cover.nbhd i,
      M₁.cover.readingChart i = flatChartAt S.toAnalyticBorderedDiagram (u₁ q))
    (hread₂ : ∀ i, ∀ q ∈ Pm₂ ∩ M₂.cover.nbhd i,
      M₂.cover.readingChart i = flatChartAt S.toAnalyticBorderedDiagram (u₂ q)) :
    ∃ (ch : Pp₁ ↪ Fin M₁.cover.size) (ch' : Pp₁ ↪ Fin M₂.cover.size)
      (a₀ : Pp₁ → TR.LeadCoeff 1 NeckParam) (b₀ : Pp₁ → TR.ZeroCoeff 1 NeckParam),
      (∀ m, (m : X₁) ∈ M₁.cover.nbhd (ch m)) ∧
      (∀ m, ∃ q ∈ Pm₂ ∩ M₂.cover.nbhd (ch' m), u₂ q = u₁ m) ∧
      (∀ m, TR.IsSmoothStripCoeff (univ : Set NeckParam) (min M₁.radius M₂.radius) 0 (a₀ m)
        (b₀ m)) ∧
      (∀ m, ∀ x ∈ strip, ∀ c, ∀ w ∈ ball (0 : Fin 1 → ℂ) (min M₁.radius M₂.radius),
        a₀ m (GLUA.timeShift c x) (0, w) = a₀ m x (0, w) ∧
          b₀ m (GLUA.timeShift c x) (0, w) = b₀ m x (0, w)) ∧
      ∀ᶠ r₀ in atTop,
        (∀ m, ∀ x ∈ strip, x.2 ∈ Ici r₀ → ∀ q ∈ M₁.domain,
          ∀ w ∈ ball (0 : Fin 1 → ℂ) (min M₁.radius M₂.radius),
            M₁.lead (ch m) x (q, w) = a₀ m x (0, w) ∧ M₁.zero (ch m) x (q, w) = b₀ m x (0, w)) ∧
        ∀ m, ∀ x ∈ strip, x.2 ∈ Iic (-r₀) → ∀ q ∈ M₂.domain,
          ∀ w ∈ ball (0 : Fin 1 → ℂ) (min M₁.radius M₂.radius),
            M₂.lead (ch' m) x (q, w) = a₀ m x (0, w) ∧
              M₂.zero (ch' m) x (q, w) = b₀ m x (0, w) := by
  have hfin : Finite Pp₁ := (hv₁.finite.subset subset_union_right).to_subtype
  choose i hi using fun m : Pp₁ =>
    mem_iUnion.1 (M₁.cover.covers.symm.subset (mem_univ (m : X₁)))
  choose g hg hug using fun m : Pp₁ =>
    (mem_image _ _ _).1 (hz₂.2.symm.subset (hz₁.2.subset (mem_image_of_mem u₁ m.2)))
  choose j hj using fun m : Pp₁ => mem_iUnion.1 (M₂.cover.covers.symm.subset (mem_univ (g m)))
  have hi_inj : Function.Injective i := fun m m' e => Subtype.ext
    (M₁.cover.puncture_single (i m) ⟨.inl (.inr m.2), hi m⟩ ⟨.inl (.inr m'.2), e ▸ hi m'⟩)
  have hj_inj : Function.Injective j := fun m m' e => by
    have hgg : g m = g m' :=
      M₂.cover.puncture_single (j m) ⟨.inl (.inl (hg m)), hj m⟩ ⟨.inl (.inl (hg m')), e ▸ hj m'⟩
    exact Subtype.ext (hz₁.1 m.2 m'.2 (by rw [← hug m, ← hug m', hgg]))
  have hhigh₁ : ∀ m : Pp₁, ∀ N ∈ 𝓝 (m : X₁), ∃ R : ℝ, ∀ w ∈ closedStrip, R < 1 * w.im →
      w ∈ (M₁.cover.chart (i m)).target ∧ (M₁.cover.chart (i m)).invFun w ∈ N := fun m N hN => by
    simpa only [one_mul] using exists_high_top hv₁ m.2 _
      (M₁.cover.insert_source_mem_nhds (.inr m.2) (hi m))
      (M₁.cover.coord_eq (i m) ⟨m, hi m, hv₁.subset_boundary (.inr m.2)⟩) hN
  have hhigh₂ : ∀ m : Pp₁, ∀ N ∈ 𝓝 (g m), ∃ R : ℝ, ∀ w ∈ closedStrip, R < (-1) * w.im →
      w ∈ (M₂.cover.chart (j m)).target ∧ (M₂.cover.chart (j m)).invFun w ∈ N := fun m N hN => by
    obtain ⟨R, hR⟩ := exists_high_bot hv₂ (hg m) _
      (M₂.cover.insert_source_mem_nhds (.inl (hg m)) (hj m))
      (M₂.cover.coord_eq (j m) ⟨g m, hj m, hv₂.subset_boundary (.inl (hg m))⟩) hN
    exact ⟨-R, fun w hw hlt => hR w hw (by linarith)⟩
  set c := fun m : Pp₁ => flatChartAt S.toAnalyticBorderedDiagram (u₁ m)
  have hc₁ : ∀ m, M₁.cover.readingChart (i m) = c m := fun m => hread₁ (i m) m ⟨m.2, hi m⟩
  have hc₂ : ∀ m, M₂.cover.readingChart (j m) = c m := fun m =>
    (hread₂ (j m) (g m) ⟨hg m, hj m⟩).trans (congrArg _ (hug m))
  have hzero : ∀ m : Pp₁, u₁ m ∈ (c m).source ∧ IsFlatChart S.toAnalyticBorderedDiagram (c m) ∧
      c m (u₁ m) = 0 := fun m =>
    flatChartAt_crossing (hz₁.2.subset (mem_image_of_mem u₁ m.2)) (hne m m.2)
  set r := min M₁.radius M₂.radius
  have hEE : ∀ m, EqOn (M₁.expMap (i m) 0) (M₂.expMap (j m) 0) (ball 0 r) := fun m =>
    expMap_eqOn_crossing M₁.toCurveModel M₂.toCurveModel hv₁ hv₂ hd₁ hd₂ hsys ⟨m.2, hi m⟩
      ⟨hg m, hj m⟩ (hug m) (hc₁ m) (hc₂ m) (hzero m).2.1 (hzero m).1 (hzero m).2.2
  have hdis₁ : ∀ m, Disjoint (M₁.cover.nbhd (i m)) E₁ := fun m =>
    M₁.toCurveModel.disjoint_east_of_puncture hd₁ (.inr m.2) (hi m)
  have hdis₂ : ∀ m, Disjoint (M₂.cover.nbhd (j m)) E₂ := fun m =>
    M₂.toCurveModel.disjoint_east_of_puncture hd₂ (.inl (hg m)) (hj m)
  choose R₁ hh₁ hR₁ using fun m : Pp₁ => M₁.toCurveModel.exists_static_end (.inr m.2) (hi m)
    (hhigh₁ m) ((hc₁ m).symm ▸ (hzero m).2.2)
  choose R₂ hh₂ hR₂ using fun m : Pp₁ => M₂.toCurveModel.exists_static_end (.inl (hg m)) (hj m)
    (hhigh₂ m) ((hc₂ m).symm ▸ (hug m).symm ▸ (hzero m).2.2)
  set t : Pp₁ → ℝ := fun m => R₁ m + 1
  have him : ∀ x : ℝ × ℝ, (toC x).re = x.1 ∧ (toC x).im = x.2 := fun x => by
    simp [Complex.equivRealProdCLM_symm_apply]
  have ht : ∀ m, M₁.height < t m := fun m => by simp only [t]; linarith [hh₁ m]
  have hlow₁ : ∀ m, S.firstTwist.height ≤ M₁.height := fun m =>
    (M₁.twist_data (i m) (hdis₁ m)).height_le
  have hlow₂ : ∀ m, S.secondTwist.height ≤ M₂.height := fun m =>
    (M₂.twist_data (j m) (hdis₂ m)).height_le
  have hst : ∀ m, ∀ x ∈ strip, (x.1, t m) ∈ strip := fun m x hx => ⟨hx.1, trivial⟩
  refine ⟨⟨i, hi_inj⟩, ⟨j, hj_inj⟩, fun m x z => M₁.lead (i m) (x.1, t m) (M₁.base, z.2),
    fun m x z => M₁.zero (i m) (x.1, t m) (M₁.base, z.2), hi, fun m => ⟨g m, ⟨hg m, hj m⟩, hug m⟩,
    fun m => ?_, fun m x hx t w hw => ⟨rfl, rfl⟩, ?_⟩
  · have h := M₁.isSmoothStripCoeff (i m)
    have hfun : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × NeckParam × (Fin 1 → ℂ) =>
        ((q.1.1, t m), (M₁.base, q.2.2)) := by fun_prop
    have hmaps : MapsTo (fun q : (ℝ × ℝ) × NeckParam × (Fin 1 → ℂ) =>
        ((q.1.1, t m), (M₁.base, q.2.2))) (strip ×ˢ univ ×ˢ ball 0 r)
        (strip ×ˢ M₁.domain ×ˢ ball 0 M₁.radius) := fun q hq =>
      ⟨hst m _ hq.1, M₁.isOpen_domain.2, ball_subset_ball (min_le_left _ _) hq.2.2⟩
    exact ⟨isOpen_univ, lt_min M₁.radius_pos M₂.radius_pos,
      h.contDiffOn_lead.comp hfun.contDiffOn hmaps, h.contDiffOn_zero.comp hfun.contDiffOn hmaps,
      fun s hs t ht z hz => ⟨rfl, rfl⟩, fun s hs t ht z hz => ⟨rfl, rfl⟩,
      fun x hx _ q _ => h.end_zero _ (hst m x hx) (by
        have := hh₁ m
        exact (show M₁.height + 1 ≤ t m by simp only [t]; linarith).trans (le_abs_self _)) _
          M₁.isOpen_domain.2⟩
  · filter_upwards [eventually_all.2 fun m => eventually_ge_atTop (R₁ m),
      eventually_all.2 fun m => eventually_ge_atTop (R₂ m)] with r₀ h₁ h₂
    refine ⟨fun m x hx hxr q hq w hw => ?_, fun m x hx hxr q hq w hw => ?_⟩
    · have hle : R₁ m ≤ 1 * x.2 := by rw [one_mul]; exact (h₁ m).trans hxr
      obtain ⟨⟨hx₁, -, -⟩, hmap, hcut⟩ := hR₁ m x hx hle
      obtain ⟨⟨hx₂, -, -⟩, hmap', hcut'⟩ := hR₁ m (x.1, t m) (hst m x hx)
        (by simp only [t]; linarith)
      have hx2 : M₁.height < x.2 := by linarith [hh₁ m]
      exact M₁.lead_eq_of_agree M₁ (hdis₁ m) (hdis₁ m) rfl hx₂ hx₁ rfl
        ((ht m).trans_le (le_abs_self _)) (hx2.trans_le (le_abs_self _))
        (S.firstTwist.eventually_agree (by simp only [him]) (by
          rw [(him _).2]; exact (hlow₁ m).trans_lt (ht m)) (by
          rw [(him _).2]; exact (hlow₁ m).trans_lt hx2)) hmap' hmap hcut' hcut (min_le_left _ _)
        (min_le_left _ _) (fun _ _ => rfl) M₁.isOpen_domain.2 hq hw
    · obtain ⟨⟨hx₁, -, -⟩, hmap, hcut⟩ := hR₂ m x hx (by linarith [h₂ m, mem_Iic.1 hxr])
      obtain ⟨⟨hx₂, -, -⟩, hmap', hcut'⟩ := hR₁ m (x.1, t m) (hst m x hx)
        (by simp only [t]; linarith)
      have hx2 : x.2 < -M₂.height := by linarith [hh₂ m, h₂ m, mem_Iic.1 hxr]
      exact M₁.lead_eq_of_agree M₂ (hdis₁ m) (hdis₂ m) ((hc₂ m).trans (hc₁ m).symm) hx₂ hx₁ rfl
        ((ht m).trans_le (le_abs_self _)) (by linarith [neg_abs_le x.2])
        (S.eventually_agree (by simp only [him]) (by
          rw [(him _).2]; exact (hlow₁ m).trans_lt (ht m)) (by
          rw [(him _).2]; exact hx2.trans_le (neg_le_neg (hlow₂ m)))) hmap' hmap hcut' hcut
        (min_le_left _ _) (min_le_right _ _) (hEE m) M₁.isOpen_domain.2 hq hw

end Models

end BorderedFloer.Isotopy
