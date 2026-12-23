/-
The lens window between two strands of a step.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepLens
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepTemplateSeam

/-!
# The lens window of a step

Two strands of a step that cross twice bound a lens in the band of the meridian.  Beside the lens
the other strands keep a margin.  So in the coordinates with the first strand as the axis, turned
by half a turn where the second lies below it, the two families of waves are the axis and a graph
that rises at one crossing and falls back at the other: a lens window.

## Main results

* `KnotFloer.SurgeryFormula.IsStepSystem.exists_lensWindow`: the window.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.HS HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (wave abs_wave_le)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- A function that vanishes at both ends of an interval and is positive inside does not fall at
the left end and does not rise at the right one. -/
theorem deriv_nonneg_nonpos_of_pos {f : ℝ → ℝ} (hf : Differentiable ℝ f) {c₁ c₂ : ℝ}
    (hc : c₁ < c₂) (h₁ : f c₁ = 0) (h₂ : f c₂ = 0) (hpos : ∀ s ∈ Ioo c₁ c₂, 0 < f s) :
    0 ≤ deriv f c₁ ∧ deriv f c₂ ≤ 0 := by
  constructor
  · refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 (hf c₁).hasDerivAt).mono_left
      (nhdsGT_le_nhdsNE c₁)) ?_
    filter_upwards [Ioo_mem_nhdsGT hc] with s hs
    rw [slope_def_field, h₁, sub_zero]
    exact (div_pos (hpos s hs) (sub_pos.2 hs.1)).le
  · refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 (hf c₂).hasDerivAt).mono_left
      (nhdsLT_le_nhdsNE c₂)) ?_
    filter_upwards [Ioo_mem_nhdsLT hc] with s hs
    rw [slope_def_field, h₂, sub_zero]
    exact (div_neg_of_pos_of_neg (hpos s hs) (sub_neg.2 hs.2)).le

variable {q : ℕ} {N : ℤ} {ε b' b : ℝ} {L' L : ℤ → ℝ → ℝ} {d r : ℤ} {l₁ h₁ l₂ h₂ : ℝ}

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : WindingFrame S (t + 1)}

/-- In the band of the meridian the circles of a family of waves are the curve at the meridian. -/
theorem band_mem_circleSet_waveFamily_iff {u : ℝ × ℝ} (hu : |u.1| + |u.2| ≤ 1 / 4)
    {δ : Circle → S} {p : ℝ × ℝ} (hp : |p.2| < 1) :
    F.band F.μ p ∈ circleSet (waveFamily F u δ) ↔ F.band F.μ p ∈ range δ := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨F.μ, by rwa [waveFamily_self]⟩⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  rcases eq_or_ne j F.μ with rfl | hj'
  · rwa [waveFamily_self] at hj
  · obtain ⟨x, hx⟩ := hj
    obtain ⟨s, rfl⟩ := Circle.exp_surjective x
    rw [waveFamily_exp u δ hj'] at hx
    exact absurd (F.band_disjoint j F.μ _ _
      (((abs_wave_le u s).trans hu).trans_lt (by norm_num)) hp hx) hj'

variable [RiemannSurface S]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {η : ℝ}
  {v' v : ℝ × ℝ} {γ' γ : Circle → S}

/-- **The lens window.**  From the crossing `ta` to the crossing `tb` of two strands, on the side
given by `ta - tb`, the two families of waves are the axis and a graph about a lens, which lies
between the strands. -/
theorem IsStepSystem.exists_lensWindow [Nonempty S]
    (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂) {p₀ : S}
    (hp₀ : p₀ ∉ circleSet (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ))
    {i : ℤ} {θ₁ θ₂ ta tb : ℝ} (hθ₁ : θ₁ ∈ Ioo l₁ h₁) (hθ₂ : θ₂ ∈ Ioo l₂ h₂)
    (he₁ : L' (i + d) θ₁ = L i θ₁) (he₂ : L' (i + d) θ₂ = L i θ₂)
    (htab : ({ta, tb} : Set ℝ) = {θ₁, θ₂})
    (hsign : ∀ θ ∈ Ioo θ₁ θ₂, 0 < (ta - tb) * (L i θ - L' (i + d) θ)) :
    ∃ (G : ℝ × ℝ → S) (lo hi ρ s₁ s₂ : ℝ) (hh : ℝ → ℝ),
      IsLensWindow (D.isMovePair.diagram hp₀) G lo hi ρ s₁ s₂ hh F.μ F.μ ∧
      G (s₁, 0) = F.band F.μ (L i ta, ta) ∧ G (s₂, 0) = F.band F.μ (L i tb, tb) ∧
      G '' lensSet s₁ s₂ hh ⊆
        F.band F.μ '' {p | p.2 ∈ Ioo θ₁ θ₂ ∧ p.1 ∈ uIcc (L' (i + d) p.2) (L i p.2)} := by
  have W := D.upper.frame
  have hι := D.upper.injective
  have hL' := D.upper.strands
  have hL := D.lower.strands
  have hz₁ := abs_lt.1 (D.zone θ₁ (Or.inl hθ₁)).2
  have hz₂ := abs_lt.1 (D.zone θ₂ (Or.inr hθ₂)).2
  have h12 : θ₁ < θ₂ := (hθ₁.2.trans_le D.zone_le).trans hθ₂.1
  -- the half turn
  obtain ⟨κ, hκ, hta, htb⟩ : ∃ κ : ℝ,
      (κ = 1 ∨ κ = -1) ∧ (κ = 1 → ta = θ₂ ∧ tb = θ₁) ∧ (κ = -1 → ta = θ₁ ∧ tb = θ₂) := by
    rcases Set.pair_eq_pair_iff.1 htab with ⟨ea, eb⟩ | ⟨ea, eb⟩
    · exact ⟨-1, Or.inr rfl, fun h => absurd h (by norm_num), fun _ => ⟨ea, eb⟩⟩
    · exact ⟨1, Or.inl rfl, fun _ => ⟨ea, eb⟩, fun h => absurd h (by norm_num)⟩
  have hκ0 : κ ≠ 0 := by rcases hκ with rfl | rfl <;> norm_num
  have hκ2 : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
  set s₁ := -(κ * ta) with hs₁
  set s₂ := -(κ * tb) with hs₂
  have hlt : s₁ < s₂ := by
    rcases hκ with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := hta rfl
      simp only [hs₁, hs₂]; linarith
    · obtain ⟨rfl, rfl⟩ := htb rfl
      simp only [hs₁, hs₂]; linarith
  have hmap : ∀ c, ∀ s ∈ Icc (s₁ - c) (s₂ + c), -(κ * s) ∈ Icc (θ₁ - c) (θ₂ + c) := by
    intro c s hs
    rcases hκ with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := hta rfl
      simp only [hs₁, hs₂, one_mul] at hs ⊢
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · obtain ⟨rfl, rfl⟩ := htb rfl
      simp only [hs₁, hs₂, neg_mul, one_mul, neg_neg] at hs ⊢
      exact hs
  have hmap₀ : ∀ s ∈ Ioo s₁ s₂, -(κ * s) ∈ Ioo θ₁ θ₂ := by
    intro s hs
    rcases hκ with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := hta rfl
      simp only [hs₁, hs₂, one_mul] at hs ⊢
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · obtain ⟨rfl, rfl⟩ := htb rfl
      simp only [hs₁, hs₂, neg_mul, one_mul, neg_neg] at hs ⊢
      exact hs
  -- the margin
  set c := min (θ₁ + 3 / 4) (3 / 4 - θ₂) / 2 with hc
  have hc0 : 0 < c := half_pos (lt_min (by linarith) (by linarith))
  have hcw : -(3 / 4) < θ₁ - c ∧ θ₂ + c < 3 / 4 :=
    ⟨by linarith [min_le_left (θ₁ + 3 / 4) (3 / 4 - θ₂)],
      by linarith [min_le_right (θ₁ + 3 / 4) (3 / 4 - θ₂)]⟩
  obtain ⟨e, he0, hm⟩ := exists_strands_margin D.pair hL' hL he₁
    (show θ₁ - c ≤ θ₂ + c by linarith)
  have hwin : ∀ s ∈ Ioo (s₁ - c) (s₂ + c),
      -(κ * s) ∈ Icc (θ₁ - c) (θ₂ + c) ∧ |κ * s| < 3 / 4 := fun s hs => by
    have h := hmap c s (Ioo_subset_Icc_self hs)
    exact ⟨h, abs_lt.2 ⟨by linarith [h.2, hcw.2], by linarith [h.1, hcw.1]⟩⟩
  have hA := hL'.contDiff (i + d)
  have hB := hL.contDiff i
  set A := L' (i + d) with hAd
  set B := L i with hBd
  set w := e / 2 with hwd
  have hw : 0 < w := half_pos he0
  set h := meridianHeight A B w with hh
  have hhs : ContDiff ℝ ∞ h := contDiff_meridianHeight hw hA hB
  set G : ℝ × ℝ → S := fun p => F.band F.μ (meridianCoord A B w (κ • p)) with hG
  set hk : ℝ → ℝ := fun s => κ * h (κ * s) with hkd
  have hks : ContDiff ℝ ∞ hk := contDiff_const.mul (hhs.comp (contDiff_const.mul contDiff_id))
  have hG0 : ∀ s, G (s, 0) = F.band F.μ (A (-(κ * s)), -(κ * s)) := fun s => by
    simp [hG, meridianCoord_zero hw]
  have hGk : ∀ s, G (s, hk s) = F.band F.μ (B (-(κ * s)), -(κ * s)) := fun s => by
    simp only [hG, hkd, Prod.smul_mk, smul_eq_mul, ← mul_assoc, hκ2, one_mul, hh,
      meridianCoord_height hw]
  have hlow : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (s₁ - c) (s₂ + c) →
      (G p ∈ circleSet (waveFamily F v' γ') ↔ p.2 = 0) := by
    intro p hp
    obtain ⟨hθ, hy⟩ := hwin _ hp
    have h1 : |(meridianCoord A B w (κ • p)).2| ≤ 3 / 4 := by
      simpa [meridianCoord] using hy.le
    rw [hG, band_mem_circleSet_waveFamily_iff D.waves.small' (h1.trans_lt (by norm_num)),
      D.upper.curve.band_mem_middle_iff hL' W hι h1]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨m1, m2⟩ := meridianCoord_mem (A := A) (B := B) hw (κ • p)
      obtain ⟨⟨n1, n2⟩, -⟩ := hm _ hθ
      simp only [meridianCoord, Prod.smul_fst, smul_eq_mul] at hj m1 m2
      obtain rfl : j = i + d := eq_of_between_neighbours (hL'.strictMono (-(κ * p.1)))
        (by linarith) (by linarith)
      refine (mul_eq_zero.1 (?_ : κ * p.2 = 0)).resolve_left hκ0
      refine (strictMono_meridianCoord (A := A) (B := B) hw (κ * p.1)).injective ?_
      simp only [meridianCoord_zero hw]
      simpa [meridianCoord, hAd, Prod.smul_def] using hj
    · intro h0
      refine ⟨i + d, ?_⟩
      rw [show κ • p = (κ * p.1, 0) from Prod.ext rfl (by simp [h0]), meridianCoord_zero hw]
  have hupp : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (s₁ - c) (s₂ + c) →
      (G p ∈ circleSet (waveFamily F v γ) ↔ p.2 = hk p.1) := by
    intro p hp
    obtain ⟨hθ, hy⟩ := hwin _ hp
    have h1 : |(meridianCoord A B w (κ • p)).2| ≤ 3 / 4 := by
      simpa [meridianCoord] using hy.le
    rw [hG, band_mem_circleSet_waveFamily_iff D.waves.small (h1.trans_lt (by norm_num)),
      D.lower.curve.band_mem_middle_iff hL W hι h1]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨m1, m2⟩ := meridianCoord_mem (A := A) (B := B) hw (κ • p)
      obtain ⟨-, n1, n2⟩ := hm _ hθ
      simp only [meridianCoord, Prod.smul_fst, smul_eq_mul] at hj m1 m2
      obtain rfl : j = i := eq_of_between_neighbours (hL.strictMono (-(κ * p.1)))
        (by linarith) (by linarith)
      have : κ * p.2 = h (κ * p.1) := by
        refine (strictMono_meridianCoord (A := A) (B := B) hw (κ * p.1)).injective ?_
        simp only [hh, meridianCoord_height hw]
        simpa [meridianCoord, hBd, Prod.smul_def] using hj
      simp only [hkd]
      rw [← this, ← mul_assoc, hκ2, one_mul]
    · intro h0
      refine ⟨i, ?_⟩
      rw [show κ • p = (κ * p.1, h (κ * p.1)) from Prod.ext rfl
          (by simp [h0, hkd, ← mul_assoc, hκ2]), hh, meridianCoord_height hw]
  have hzero : ∀ τ, A τ = B τ → hk (-(κ * τ)) = 0 := fun τ hτ => by
    have : h (-τ) = 0 := (meridianHeight_eq_zero_iff hw _).2 (by rw [neg_neg, hτ])
    simp [hkd, ← mul_assoc, hκ2, this]
  have hAB : A ta = B ta ∧ A tb = B tb := by
    rcases hκ with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := hta rfl; exact ⟨he₂, he₁⟩
    · obtain ⟨rfl, rfl⟩ := htb rfl; exact ⟨he₁, he₂⟩
  have hz : hk s₁ = 0 ∧ hk s₂ = 0 := ⟨hzero ta hAB.1, hzero tb hAB.2⟩
  have hpos : ∀ s ∈ Ioo s₁ s₂, 0 < hk s := fun s hs => by
    have hθ := hmap₀ s hs
    have hsg := hsign _ hθ
    rcases hκ with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := hta rfl
      simp only [one_mul] at hsg hθ
      simp only [hkd, one_mul]
      exact (meridianHeight_pos_iff hw s).2 (sub_pos.1 (pos_of_mul_pos_right hsg (by linarith)))
    · obtain ⟨rfl, rfl⟩ := htb rfl
      simp only [neg_mul, one_mul, neg_neg] at hsg hθ
      simp only [hkd, neg_mul, one_mul, neg_pos]
      refine lt_of_le_of_ne (not_lt.1 fun hc' => ?_) fun hc' => ?_
      · have := (meridianHeight_pos_iff hw (-s)).1 hc'
        rw [neg_neg] at this
        nlinarith
      · have := (meridianHeight_eq_zero_iff hw (-s)).1 hc'
        rw [neg_neg] at this
        simp [this] at hsg
  have hder : ∀ τ, A τ = B τ → deriv hk (-(κ * τ)) ≠ 0 := fun τ hτ => by
    have h1 : HasDerivAt (fun x => κ * x) κ (-(κ * τ)) := by
      simpa using (hasDerivAt_id' (-(κ * τ))).const_mul κ
    have hd : HasDerivAt hk (κ * (deriv h (κ * -(κ * τ)) * κ)) (-(κ * τ)) :=
      (((hhs.differentiable (by simp) _).hasDerivAt).comp _ h1).const_mul κ
    rw [hd.deriv, show κ * -(κ * τ) = -τ by linear_combination -τ * hκ2]
    exact mul_ne_zero hκ0 (mul_ne_zero
      (deriv_meridianHeight_ne_zero hw hA hB hτ (D.pair.deriv_ne _ _ _ hτ)) hκ0)
  obtain ⟨hr, hf⟩ := deriv_nonneg_nonpos_of_pos (hks.differentiable (by simp)) hlt hz.1 hz.2 hpos
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := s₁) (b := s₂)).exists_bound_of_continuousOn
    hks.continuous.continuousOn
  have hinj : InjOn G (Ioo (s₁ - c) (s₂ + c) ×ˢ Ioo (-(|C| + 1)) (|C| + 1)) := by
    intro p hp p' hp' heq
    obtain ⟨hθ, hy⟩ := hwin _ hp.1
    obtain ⟨-, hy'⟩ := hwin _ hp'.1
    obtain ⟨e2, k, hk'⟩ := (F.isBand F.μ).injective _ _
      (by simpa [meridianCoord] using hy.trans (by norm_num))
      (by simpa [meridianCoord] using hy'.trans (by norm_num)) heq
    simp only [meridianCoord, Prod.smul_fst, smul_eq_mul, neg_inj] at e2 hk'
    obtain ⟨a1, a2⟩ := meridianCoord_mem (A := A) (B := B) hw (κ • p)
    obtain ⟨b1, b2⟩ := meridianCoord_mem (A := A) (B := B) hw (κ • p')
    simp only [Prod.smul_fst, smul_eq_mul] at a1 a2 b1 b2
    rw [← e2] at b1 b2
    obtain ⟨⟨-, n2⟩, -, n4⟩ := hm _ hθ
    simp only [meridianCoord, Prod.smul_fst, smul_eq_mul] at a1 a2 b1 b2
    have hq : (1 : ℤ) ≤ q := by exact_mod_cast hL.pos
    have hwidth : max (A (-(κ * p.1))) (B (-(κ * p.1))) + e <
        min (A (-(κ * p.1))) (B (-(κ * p.1))) + 2 * π := by
      have h3 : L' (i + d + 1) (-(κ * p.1)) ≤ A (-(κ * p.1)) + 2 * π := by
        rw [hAd, ← hL'.add_q]; exact (hL'.strictMono _).monotone (by omega)
      have h4 : L (i + 1) (-(κ * p.1)) ≤ B (-(κ * p.1)) + 2 * π := by
        rw [hBd, ← hL.add_q]; exact (hL.strictMono _).monotone (by omega)
      rcases le_total (A (-(κ * p.1))) (B (-(κ * p.1))) with hab | hab
      · rw [min_eq_left hab]; linarith
      · rw [min_eq_right hab]; linarith
    obtain rfl : k = 0 := int_eq_zero_of_abs_lt_turn (abs_lt.2 ⟨by linarith, by linarith⟩)
    refine Prod.ext (mul_left_cancel₀ hκ0 e2) (mul_left_cancel₀ hκ0
      ((strictMono_meridianCoord (A := A) (B := B) hw (κ * p.1)).injective ?_))
    obtain ⟨y, z⟩ := p'
    simp only at e2
    simp only [meridianCoord, Prod.smul_mk, smul_eq_mul, ← e2] at hk' ⊢
    simpa [sub_eq_zero, Prod.smul_def] using hk'
  have hcoord : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (s₁ - c) (s₂ + c) →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G p ∧ 0 < bandArea G (G p) p := fun p hp => by
    obtain ⟨h1, h2⟩ := meridianCoord_coordinates (F := F) (A := A) (B := B) hw hA hB (p := κ • p)
      (by simpa using (hwin _ hp).2.trans (by norm_num))
    exact scaled_coordinates hκ0 h1 h2
  refine ⟨G, s₁ - c, s₂ + c, |C| + 1, s₁, s₂, hk,
    { loc := fun p hp => (hcoord p hp.1).1
      inj := hinj
      pos := fun p hp => (hcoord p hp.1).2
      lo_lt := by linarith
      lt := hlt
      lt_hi := by linarith
      smooth := hks
      zero_left := hz.1
      zero_right := hz.2
      rise := lt_of_le_of_ne hr (hder ta hAB.1).symm
      fall := lt_of_le_of_ne hf (hder tb hAB.2)
      sign := hpos
      small := fun s hs => by
        linarith [le_abs_self (hk s), (Real.norm_eq_abs _ ▸ hC s hs), le_abs_self C]
      lower := fun p hp => hlow p hp.1
      upper := fun p hp => hupp p hp.1
      axis := fun s hs => ?_
      graph := fun s hs => ?_ }, ?_, ?_, ?_⟩
  · show G (s, 0) ∈ range (waveFamily F v' γ' F.μ)
    rw [waveFamily_self, hG0]
    exact (D.upper.curve.band_mem_middle_iff hL' W hι (by
      rw [abs_neg]; exact (hwin s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.le)).2 ⟨_, rfl⟩
  · show G (s, hk s) ∈ range (waveFamily F v γ F.μ)
    rw [waveFamily_self, hGk]
    exact (D.lower.curve.band_mem_middle_iff hL W hι (by
      rw [abs_neg]; exact (hwin s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.le)).2 ⟨_, rfl⟩
  · rw [hG0, hs₁, show -(κ * -(κ * ta)) = ta by linear_combination ta * hκ2, hAB.1]
  · rw [hG0, hs₂, show -(κ * -(κ * tb)) = tb by linear_combination tb * hκ2, hAB.2]
  · rintro _ ⟨⟨s, u⟩, ⟨hs, hu0, hu⟩, rfl⟩
    refine ⟨meridianCoord A B w (κ * s, κ * u), ⟨hmap₀ s hs, ?_⟩, rfl⟩
    have hmono := (strictMono_meridianCoord (A := A) (B := B) hw (κ * s)).monotone
    have hu' : κ * u ∈ uIcc 0 (h (κ * s)) := by
      simp only [hkd] at hu hu0
      rcases hκ with rfl | rfl
      · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
      · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
    have := hmono.image_uIcc_subset (mem_image_of_mem _ hu')
    simp only [hh, meridianCoord_zero hw, meridianCoord_height hw] at this
    exact this

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
