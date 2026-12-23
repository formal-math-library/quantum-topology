/-
Changes of the times of a framed arc with given germs at the two ends.
-/
import Canon.Lemmas.Analysis.ReparamGluing
import Canon.Lemmas.FurtherTheorems.SLnInjective.Germs
import Canon.Lemmas.FurtherTheorems.SLnInjective.UpCurve
import Canon.Lemmas.Skein.SLnCut.Reframe

/-!
# Framed arcs with given germs at their ends

An arc of a piece is run through at other times and gets another framing with the same oriented
framed points, so that near each of its ends it is literally the arc of a star there.

## Main results

* `FurtherTheorems.SLnInjective.exists_retime_of_lt`, `exists_retime`: increasing changes of the times
  `[0, 1]` which are given near `0` and `1`.
* `FurtherTheorems.SLnInjective.isFramedCurve_retime`: framed curves, run through at other times.
* `FurtherTheorems.SLnInjective.IsPieceArc.exists_eq_arm`: the arc of the piece.
-/

open Set Filter Skein
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- An increasing change of the times `[0, 1]` which is given near both ends. -/
theorem exists_retime_of_lt {φ₀ φ₁ : ℝ → ℝ} {δ₀ δ₁ a b : ℝ} (ha : 0 < a) (haδ : a < δ₀)
    (hab : a < b) (hbδ : 1 - δ₁ < b) (hb : b < 1) (hφ₀ : ContDiffOn ℝ ∞ φ₀ (Icc 0 δ₀))
    (hφ₁ : ContDiffOn ℝ ∞ φ₁ (Icc (1 - δ₁) 1))
    (hd₀ : ∀ t ∈ Icc 0 δ₀, 0 < derivWithin φ₀ (Icc 0 δ₀) t)
    (hd₁ : ∀ t ∈ Icc (1 - δ₁) 1, 0 < derivWithin φ₁ (Icc (1 - δ₁) 1) t) (hlt : φ₀ a < φ₁ b) :
    ∃ g : ℝ → ℝ, EqOn g φ₀ (Icc 0 a) ∧ EqOn g φ₁ (Icc b 1) ∧ ContDiffOn ℝ ∞ g (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin g (Icc 0 1) t := by
  have hn₀ : ∀ t, 0 < t → t < δ₀ → Icc 0 δ₀ ∈ 𝓝 t := fun t => Icc_mem_nhds
  have hn₁ : ∀ t, 1 - δ₁ < t → t < 1 → Icc (1 - δ₁) 1 ∈ 𝓝 t := fun t => Icc_mem_nhds
  obtain ⟨φ, hφ, hφd, hφa, hφb⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between hab
    (by
      filter_upwards [Ioo_mem_nhds ha haδ] with t ht
      exact (hφ₀ t (Ioo_subset_Icc_self ht)).contDiffAt (hn₀ t ht.1 ht.2))
    (by
      filter_upwards [Ioo_mem_nhds hbδ hb] with t ht
      exact (hφ₁ t (Ioo_subset_Icc_self ht)).contDiffAt (hn₁ t ht.1 ht.2))
    hlt
    (by rw [← derivWithin_of_mem_nhds (hn₀ a ha haδ)]; exact hd₀ a ⟨ha.le, haδ.le⟩)
    (by rw [← derivWithin_of_mem_nhds (hn₁ b hbδ hb)]; exact hd₁ b ⟨hbδ.le, hb.le⟩)
  set g : ℝ → ℝ := fun t => if t ≤ a then φ₀ t else if t ≤ b then φ t else φ₁ t with hg
  have hg₀ : ∀ t ≤ a, g t = φ₀ t := fun t ht => if_pos ht
  have hgφ : ∀ t, a < t → t ≤ b → g t = φ t := fun t h1 h2 => by
    simp only [hg, if_neg (not_le.2 h1), if_pos h2]
  have hg₁ : ∀ t, b ≤ t → g t = φ₁ t := fun t ht => by
    rcases eq_or_lt_of_le ht with rfl | h1
    · rw [hgφ b hab le_rfl]
      exact hφb.self_of_nhds
    · simp only [hg, if_neg (not_le.2 (hab.trans h1)), if_neg (not_le.2 h1)]
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1, (t < a ∧ g =ᶠ[𝓝 t] φ₀) ∨ g =ᶠ[𝓝 t] φ ∨
      (b < t ∧ g =ᶠ[𝓝 t] φ₁) := by
    intro t _
    rcases lt_trichotomy t a with h | rfl | h
    · exact Or.inl ⟨h, eventually_of_mem (Iio_mem_nhds h) fun r hr => hg₀ r (le_of_lt hr)⟩
    · right; left
      filter_upwards [hφa, Iio_mem_nhds hab] with r hr hrb
      by_cases h1 : r ≤ t
      · rw [hg₀ r h1, hr]
      · exact hgφ r (not_le.1 h1) (le_of_lt hrb)
    rcases lt_trichotomy t b with h1 | rfl | h1
    · right; left
      filter_upwards [Ioo_mem_nhds h h1] with r hr
      exact hgφ r hr.1 hr.2.le
    · right; left
      filter_upwards [hφb, Ioi_mem_nhds hab] with r hr hra
      by_cases h1 : r ≤ t
      · exact hgφ r hra h1
      · rw [hg₁ r (le_of_lt (not_le.1 h1)), hr]
    · exact Or.inr (Or.inr ⟨h1, eventually_of_mem (Ioi_mem_nhds h1) fun r hr => hg₁ r hr.le⟩)
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffWithinAt ℝ ∞ g (Icc 0 1) t ∧
      0 < derivWithin g (Icc 0 1) t := by
    intro t ht
    have hu := uniqueDiffOn_Icc_zero_one t ht
    rcases hloc t ht with ⟨h1, h2⟩ | h2 | ⟨h1, h2⟩
    · have h3 : Icc 0 δ₀ ∈ 𝓝[Icc 0 1] t := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (h1.trans haδ))] with r hr hr'
        exact ⟨hr.1, le_of_lt hr'⟩
      have h4 : t ∈ Icc 0 δ₀ := ⟨ht.1, (h1.trans haδ).le⟩
      refine ⟨((hφ₀ t h4).mono_of_mem_nhdsWithin h3).congr_of_eventuallyEq
        (h2.filter_mono nhdsWithin_le_nhds) h2.self_of_nhds, ?_⟩
      rw [(h2.filter_mono nhdsWithin_le_nhds).derivWithin_eq h2.self_of_nhds,
        derivWithin_of_mem_nhdsWithin h3 hu (hφ₀.differentiableOn (by simp) t h4)]
      exact hd₀ t h4
    · refine ⟨(hφ.contDiffAt.congr_of_eventuallyEq h2).contDiffWithinAt, ?_⟩
      rw [(h2.filter_mono nhdsWithin_le_nhds).derivWithin_eq h2.self_of_nhds,
        (hφ.differentiable (by simp) t).derivWithin hu]
      exact hφd t
    · have h3 : Icc (1 - δ₁) 1 ∈ 𝓝[Icc 0 1] t := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (hbδ.trans h1))] with r hr hr'
        exact ⟨le_of_lt hr', hr.2⟩
      have h4 : t ∈ Icc (1 - δ₁) 1 := ⟨(hbδ.trans h1).le, ht.2⟩
      refine ⟨((hφ₁ t h4).mono_of_mem_nhdsWithin h3).congr_of_eventuallyEq
        (h2.filter_mono nhdsWithin_le_nhds) h2.self_of_nhds, ?_⟩
      rw [(h2.filter_mono nhdsWithin_le_nhds).derivWithin_eq h2.self_of_nhds,
        derivWithin_of_mem_nhdsWithin h3 hu (hφ₁.differentiableOn (by simp) t h4)]
      exact hd₁ t h4
  exact ⟨g, fun t ht => hg₀ t ht.2, fun t ht => hg₁ t ht.1, fun t ht => (key t ht).1,
    fun t ht => (key t ht).2⟩

/-- An increasing change of the times `[0, 1]` with given germs at `0` and at `1`. -/
theorem exists_retime {φ₀ φ₁ : ℝ → ℝ} {δ₀ δ₁ : ℝ} (h₀ : 0 < δ₀) (h₁ : 0 < δ₁)
    (hφ₀ : ContDiffOn ℝ ∞ φ₀ (Icc 0 δ₀)) (hφ₁ : ContDiffOn ℝ ∞ φ₁ (Icc (1 - δ₁) 1))
    (hd₀ : ∀ t ∈ Icc 0 δ₀, 0 < derivWithin φ₀ (Icc 0 δ₀) t)
    (hd₁ : ∀ t ∈ Icc (1 - δ₁) 1, 0 < derivWithin φ₁ (Icc (1 - δ₁) 1) t)
    (h00 : φ₀ 0 = 0) (h11 : φ₁ 1 = 1) :
    ∃ (g : ℝ → ℝ) (a b : ℝ), 0 < a ∧ a < b ∧ b < 1 ∧ a ≤ δ₀ ∧ 1 - δ₁ ≤ b ∧
      EqOn g φ₀ (Icc 0 a) ∧ EqOn g φ₁ (Icc b 1) ∧
      ContDiffOn ℝ ∞ g (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin g (Icc 0 1) t := by
  obtain ⟨a, ha, ha1, haδ, haφ⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 / 2 ∧ a < δ₀ ∧ φ₀ a < 1 / 2 := by
    have h2 : ∀ᶠ t in 𝓝[Icc 0 δ₀] (0 : ℝ), φ₀ t < 1 / 2 :=
      (hφ₀.continuousOn 0 ⟨le_rfl, h₀.le⟩) (Iio_mem_nhds (by rw [h00]; norm_num))
    have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ₀ t < 1 / 2 := by
      refine h2.filter_mono ?_
      rw [← nhdsWithin_Ioo_eq_nhdsGT h₀]
      exact nhdsWithin_mono _ Ioo_subset_Icc_self
    obtain ⟨a, ha⟩ :=
      (h3.and (Ioo_mem_nhdsGT (lt_min h₀ (show (0 : ℝ) < 1 / 2 by norm_num)))).exists
    exact ⟨a, ha.2.1, ha.2.2.trans_le (min_le_right _ _), ha.2.2.trans_le (min_le_left _ _), ha.1⟩
  obtain ⟨b, hb, hb1, hbδ, hbφ⟩ : ∃ b : ℝ, b < 1 ∧ 1 / 2 < b ∧ 1 - δ₁ < b ∧ 1 / 2 < φ₁ b := by
    have h2 : ∀ᶠ t in 𝓝[Icc (1 - δ₁) 1] (1 : ℝ), 1 / 2 < φ₁ t :=
      (hφ₁.continuousOn 1 ⟨by linarith, le_rfl⟩) (Ioi_mem_nhds (by rw [h11]; norm_num))
    have h3 : ∀ᶠ t in 𝓝[<] (1 : ℝ), 1 / 2 < φ₁ t := by
      refine h2.filter_mono ?_
      rw [← nhdsWithin_Ioo_eq_nhdsLT (show 1 - δ₁ < 1 by linarith)]
      exact nhdsWithin_mono _ Ioo_subset_Icc_self
    obtain ⟨b, hb⟩ := (h3.and (Ioo_mem_nhdsLT (max_lt (show 1 - δ₁ < 1 by linarith)
      (show (1 : ℝ) / 2 < 1 by norm_num)))).exists
    exact ⟨b, hb.2.2, (le_max_right _ _).trans_lt hb.2.1, (le_max_left _ _).trans_lt hb.2.1, hb.1⟩
  have hab : a < b := ha1.trans hb1
  obtain ⟨g, hg⟩ := exists_retime_of_lt ha haδ hab hbδ hb hφ₀ hφ₁ hd₀ hd₁ (haφ.trans hbφ)
  exact ⟨g, a, b, ha, hab, hb, haδ.le, hbδ.le, hg⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {A : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))} {Q C : Set (S × ℝ)}
  {γ : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {g : ℝ → ℝ}

/-- An increasing change of the times `[0, 1]` is a bijection of the open interval. -/
theorem image_Ioo_of_retime (hg : ContinuousOn g (Icc 0 1)) (hm : StrictMonoOn g (Icc 0 1))
    (h0 : g 0 = 0) (h1 : g 1 = 1) : g '' Ioo 0 1 = Ioo 0 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    have ht' := Ioo_subset_Icc_self ht
    exact ⟨h0 ▸ hm (by simp) ht' ht.1, h1 ▸ hm ht' (by simp) ht.2⟩
  · have := intermediate_value_Ioo zero_le_one hg
    rwa [h0, h1] at this

/-- An increasing change of the times `[0, 1]` is a bijection of the closed interval. -/
theorem image_Icc_of_retime (hg : ContinuousOn g (Icc 0 1)) (hm : StrictMonoOn g (Icc 0 1))
    (h0 : g 0 = 0) (h1 : g 1 = 1) : g '' Icc 0 1 = Icc 0 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨h0 ▸ hm.monotoneOn (by simp) ht ht.1, h1 ▸ hm.monotoneOn ht (by simp) ht.2⟩
  · have := intermediate_value_Icc zero_le_one hg
    rwa [h0, h1] at this

/-- A function with positive derivative increases. -/
theorem strictMonoOn_of_retime {T : ℝ} (hg : ContDiffOn ℝ ∞ g (Icc 0 T))
    (hpos : ∀ t ∈ Icc 0 T, 0 < derivWithin g (Icc 0 T) t) : StrictMonoOn g (Icc 0 T) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) hg.continuousOn fun t ht => by
    rw [interior_Icc] at ht
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact hpos t (Ioo_subset_Icc_self ht)

/-- The velocity of a curve that is run through at other times. -/
theorem curveVelocity_retime (hγ : IsFramedCurve γ (Icc 0 1)) (hg : ContDiffOn ℝ ∞ g (Icc 0 1))
    (hmaps : MapsTo g (Icc 0 1) (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    @Eq (E × ℝ) (curveVelocity (fun t => γ (g t)) (Icc 0 1) t)
      (derivWithin g (Icc 0 1) t • (show E × ℝ from curveVelocity γ (Icc 0 1) (g t))) :=
  curveVelocity_eq_smul (uniqueDiffOn_Icc_zero_one t ht) ht
    ((hγ.1 _ (hmaps ht)).mdifferentiableWithinAt (by simp))
    (hg.differentiableOn (by simp) t ht) hmaps fun _ _ => rfl

/-- A framed curve that is run through at other times is one. -/
theorem isFramedCurve_retime (hγ : IsFramedCurve γ (Icc 0 1)) (hg : ContDiffOn ℝ ∞ g (Icc 0 1))
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin g (Icc 0 1) t)
    (hmaps : MapsTo g (Icc 0 1) (Icc 0 1)) : IsFramedCurve (fun t => γ (g t)) (Icc 0 1) := by
  refine ⟨hγ.1.comp hg.contMDiffOn hmaps, hγ.2.1.comp hg.continuousOn hmaps, fun t ht => ?_⟩
  have h2 := hγ.2.2 _ (hmaps ht)
  rw [LinearIndependent.pair_iff] at h2 ⊢
  intro a b hab
  have h4 := h2 (a * derivWithin g (Icc 0 1) t) b
    ((congrArg (fun v : E × ℝ => v + b • (show E × ℝ from (γ (g t)).2))
      (mul_smul a _ (show E × ℝ from curveVelocity γ (Icc 0 1) (g t)))).trans
      ((congrArg (fun v : E × ℝ => a • v + b • (show E × ℝ from (γ (g t)).2))
        (curveVelocity_retime hγ hg hmaps ht)).symm.trans hab))
  exact ⟨(mul_eq_zero.1 h4.1).resolve_right (hpos t ht).ne', h4.2⟩

/-- The oriented framed points of a curve that is run through at other times. -/
theorem framedPoints_retime (hγ : IsFramedCurve γ (Icc 0 1)) (hg : ContDiffOn ℝ ∞ g (Icc 0 1))
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin g (Icc 0 1) t)
    (him : g '' Icc 0 1 = Icc 0 1) :
    framedPoints (fun t => γ (g t)) (Icc 0 1) = framedPoints γ (Icc 0 1) :=
  framedPoints_eq_of_reparam uniqueDiffOn_Icc_zero_one
    (fun t ht => (hγ.1 t ht).mdifferentiableWithinAt (by simp)) (hg.differentiableOn (by simp)) hpos
    him (fun _ _ => rfl) fun t _ => ⟨1, one_pos, (one_smul ℝ (show E × ℝ from (γ (g t)).2)).symm⟩

/-- An arc of a piece, run through at other times, is one. -/
theorem IsPieceArc.comp (hγ : IsPieceArc A Q C γ) (hg : ContDiffOn ℝ ∞ g (Icc 0 1))
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin g (Icc 0 1) t) (h0 : g 0 = 0) (h1 : g 1 = 1) :
    IsPieceArc A Q C fun t => γ (g t) := by
  have hm := strictMonoOn_of_retime hg hpos
  have him := image_Icc_of_retime hg.continuousOn hm h0 h1
  have hmaps : MapsTo g (Icc 0 1) (Icc 0 1) := fun t ht => him ▸ mem_image_of_mem g ht
  have hfr := framedPoints_retime hγ.framed hg hpos him
  refine ⟨isFramedCurve_retime hγ.framed hg hpos hmaps, hγ.injOn.comp hm.injOn hmaps,
    hfr ▸ hγ.subset, hfr ▸ hγ.mem_framedPoints, fun b => ?_, ?_⟩
  · cases b
    · exact (congrArg (fun t => (γ t).proj) h0 : _) ▸ hγ.mem_end false
    · exact (congrArg (fun t => (γ t).proj) h1 : _) ▸ hγ.mem_end true
  · rw [← hγ.image_eq]
    conv_rhs => rw [← image_Ioo_of_retime hg.continuousOn hm h0 h1]
    rw [image_image]

/-- An arc of a piece with another framing with the same framed points is one. -/
theorem IsPieceArc.reframe (hγ : IsPieceArc A Q C γ) {w m : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    (hw0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < w t) (hm : ContinuousOn m (Icc 0 1)) :
    IsPieceArc A Q C (Skein.reframe γ w m) := by
  have hfr := framedPoints_reframe (F := γ) (m := m) hw0
  exact ⟨hγ.framed.reframe hw hw0 hm, hγ.injOn, hfr.symm ▸ hγ.subset,
    hfr.symm ▸ hγ.mem_framedPoints, hγ.mem_end, hγ.image_eq⟩

variable [T2Space S]

/-- **An arc of a piece with given germs**: the arc can be chosen to have at its ends the points
of the arcs of stars that begin there, and their framing. -/
theorem IsPieceArc.exists_eq_arm (hγ : IsPieceArc A Q C γ) (hCQ : Disjoint C Q)
    {p : Bool → S × ℝ} (hp : ∀ b, p b ∈ Q) (s : ∀ b, Star A (p b)) (k : ∀ b, Fin (s b).num)
    (hk : ∀ b, (s b).side (k b) = b) (hg : ∀ b, IsGerm (s b) (k b) C) :
    ∃ γ', IsPieceArc A Q C γ' ∧ ∀ b, γ' (endTime b) = (s b).arm (k b) (endTime b) ∧
      ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ ∀ t ∈ Icc (endLo b ε) (endHi b ε),
        (γ' t).proj = ((s b).arm (k b) t).proj := by
  have hl := fun b => (hg b).exists_lift hγ (hp b) hCQ
  simp only [hk] at hl
  choose δ φ hδ hδ1 hφs hφm hφ0 hφ hφd using hl
  obtain ⟨g, a, b, ha, hab, hb, haδ, hbδ, hga, hgb, hgs, hgd⟩ :=
    exists_retime (hδ false) (hδ true) (hφs false) (hφs true) (hφd false) (hφd true) (hφ0 false)
      (hφ0 true)
  have hg0 : g 0 = 0 := (hga ⟨le_rfl, ha.le⟩).trans (hφ0 false)
  have hg1 : g 1 = 1 := (hgb ⟨hb.le, le_rfl⟩).trans (hφ0 true)
  set F := fun t => γ (g t) with hF
  have hFp : IsPieceArc A Q C F := hγ.comp hgs hgd hg0 hg1
  have hproj : ∀ b, ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ ∀ t ∈ Icc (endLo b ε) (endHi b ε),
      (F t).proj = ((s b).arm (k b) t).proj := by
    rintro (_ | _)
    · refine ⟨a, ha, (hab.trans hb).le, fun t ht => ?_⟩
      have ht' : t ∈ Icc 0 a := ht
      show (γ (g t)).proj = _
      rw [hga ht']
      exact (hφ false t ⟨ht'.1, ht'.2.trans haδ⟩).2
    · refine ⟨1 - b, sub_pos.2 hb, by linarith, fun t ht => ?_⟩
      have ht' : t ∈ Icc b 1 := by
        have : t ∈ Icc (1 - (1 - b)) 1 := ht
        rwa [sub_sub_cancel] at this
      show (γ (g t)).proj = _
      rw [hgb ht']
      exact (hφ true t ⟨hbδ.trans ht'.1, ht'.2⟩).2
  have hfr : ∀ b, ∃ w m : ℝ, 0 < w ∧ @Eq (E × ℝ) ((s b).arm (k b) (endTime b)).2
      (w • ((show E × ℝ from (F (endTime b)).2) +
        m • (show E × ℝ from curveVelocity F (Icc 0 1) (endTime b)))) := by
    intro b
    obtain ⟨ε, hε, -, hpr⟩ := hproj b
    have hend : (F (endTime b)).proj = p b := by
      rw [hpr _ (endTime_mem_Icc_endLo_endHi hε.le)]
      have := (s b).proj_end (k b)
      rwa [hk] at this
    have hx := hFp.subset (self_mem_framedPoints F (endTime_mem_Icc b))
    obtain ⟨k', t, ht, α, β, c, hα, hβ, he⟩ := mem_iUnion.1
      (((s b).near.self_of_nhds _ hend).1 hx)
    have ht' := (s b).eq_endTime k' ht ((congrArg Sigma.fst he).symm.trans hend)
    subst ht'
    have h1 := (s b).arm_end (k b) k'
    rw [hk] at h1
    have hv : @Eq (E × ℝ) (curveVelocity F (Icc 0 1) (endTime b)) (α • (show E × ℝ from
        curveVelocity ((s b).arm k') (Icc 0 1) (endTime ((s b).side k')))) :=
      congrArg (fun x : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (show E × ℝ from x.2.1)) he
    have hf : @Eq (E × ℝ) (F (endTime b)).2 (β • (show E × ℝ from
        ((s b).arm k' (endTime ((s b).side k'))).2) + c • (show E × ℝ from
        curveVelocity ((s b).arm k') (Icc 0 1) (endTime ((s b).side k')))) :=
      congrArg (fun x : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (show E × ℝ from x.2.2)) he
    have key : ∀ f v f' v' : E × ℝ, v = α • v' → f = β • f' + c • v' →
        f' = β⁻¹ • (f + (-(c / α)) • v) := by
      rintro f v f' v' rfl rfl
      rw [smul_smul, neg_mul, div_mul_cancel₀ c hα.ne', neg_smul, add_neg_cancel_right, smul_smul,
        inv_mul_cancel₀ hβ.ne', one_smul]
    exact ⟨β⁻¹, -(c / α), inv_pos.2 hβ, (congrArg
      (fun x : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (show E × ℝ from x.2)) h1).trans
      (key _ _ _ _ hv hf)⟩
  choose w m hw hwm using hfr
  refine ⟨Skein.reframe F (fun t => (1 - t) * w false + t * w true)
    (fun t => (1 - t) * m false + t * m true), hFp.reframe (by fun_prop) (fun t ht => ?_)
    (by fun_prop), fun b => ⟨?_, hproj b⟩⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | h2
    · simpa using hw false
    · have := mul_pos h2 (hw true)
      have h3 := mul_nonneg (sub_nonneg.2 ht.2) (hw false).le
      linarith
  · obtain ⟨ε, hε, -, hpr⟩ := hproj b
    refine tangentBundle_ext (hpr _ (endTime_mem_Icc_endLo_endHi hε.le)) ?_
    refine Eq.trans ?_ (hwm b).symm
    have key : ∀ w w' m m' : ℝ, w = w' → m = m' → ∀ f v : E × ℝ,
        w • (f + m • v) = w' • (f + m' • v) := by
      rintro w _ m _ rfl rfl f v
      rfl
    exact key _ _ _ _ (by cases b <;> simp [endTime]) (by cases b <;> simp [endTime]) _ _

end FurtherTheorems.SLnInjective
