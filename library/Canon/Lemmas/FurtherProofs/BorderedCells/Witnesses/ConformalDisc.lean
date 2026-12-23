/-
A closed disc embedded in a Riemann surface is conformally the closed unit disc.
-/
import Canon.Lemmas.FurtherProofs.BorderedCells.Witnesses.BoundaryModel
import Canon.Lemmas.FloerAnalysis.NICE.Reflection

/-!
# The conformal map of an embedded closed disc

A plane-like relatively compact domain of a connected Riemann surface which near each boundary
point is the interior of an embedded closed disc has closure homeomorphic to the closed unit disc by
a map that is biholomorphic inside; in particular this holds for an embedded closed disc with open
interior which is not the whole surface.  The boundary charts give the barriers, and, by
reflection, the behaviour of the Riemann map at the boundary.
-/

open Complex InnerProductSpace Metric Topology Filter Set
open scoped Manifold ComplexConjugate

open FloerAnalysis

namespace FurtherProofs.BorderedCells

/-- The Cayley transformation sends the upper half plane into the disc: the modulus of
`(1 + iz) / (1 - iz)` is compared with one by the sign of the imaginary part. -/
theorem norm_cayley {z : ℂ} (hz : ‖z‖ < 1) :
    1 - I * z ≠ 0 ∧ (‖(1 + I * z) / (1 - I * z)‖ < 1 ↔ 0 < z.im) ∧
      (‖(1 + I * z) / (1 - I * z)‖ ≤ 1 ↔ 0 ≤ z.im) := by
  have hne : 1 - I * z ≠ 0 := fun h => by
    have h1 : ‖I * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    simp at h1; linarith
  have hp : (0 : ℝ) < ‖1 - I * z‖ := norm_pos_iff.2 hne
  have hsq : ‖1 - I * z‖ ^ 2 - ‖1 + I * z‖ ^ 2 = 4 * z.im := by
    simp [Complex.sq_norm, Complex.normSq_apply]; ring
  refine ⟨hne, ?_, ?_⟩
  · rw [norm_div, div_lt_one hp]
    constructor <;> intro h
    · nlinarith [norm_nonneg (1 + I * z)]
    · nlinarith [norm_nonneg (1 + I * z)]
  · rw [norm_div, div_le_one hp]
    constructor <;> intro h
    · nlinarith [norm_nonneg (1 + I * z)]
    · nlinarith [norm_nonneg (1 + I * z)]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {e : ℂ → S}

/-- Bookkeeping for this folder: near each boundary point the set `W` is the interior of an
embedded closed disc, with the circle in the boundary of `W`. -/
def HasBoundaryDiscs (W : Set S) : Prop :=
  ∀ z ∈ frontier W, ∃ (e : ℂ → S) (a : ℂ), ContinuousOn e (closedBall 0 1) ∧
    InjOn e (closedBall 0 1) ∧ IsOpen (e '' ball 0 1) ∧ a ∈ sphere (0 : ℂ) 1 ∧ e a = z ∧
    e '' ball 0 1 ⊆ W ∧ (∀ᶠ x in 𝓝 z, x ∈ W → x ∈ e '' ball 0 1) ∧
    ∀ᶠ x in 𝓝 z, x ∈ e '' sphere 0 1 → x ∈ frontier W

variable {W : Set S}

/-- A boundary point of a set near which it is the interior of an embedded closed disc has a
barrier. -/
theorem exists_barrier (he : ContinuousOn e (closedBall 0 1))
    (hinj : InjOn e (closedBall 0 1)) (ho : IsOpen (e '' ball 0 1)) {a : ℂ}
    (ha : a ∈ sphere (0 : ℂ) 1) (hnear : ∀ᶠ x in 𝓝 (e a), x ∈ W → x ∈ e '' ball 0 1) :
    ∃ b : S → ℝ, ContinuousOn b W ∧ (∀ x ∈ W, 0 < b x) ∧
      SupportedAbove W b ∧ Tendsto b (𝓝[W] e a) (𝓝 0) := by
  classical
  obtain ⟨N, V, Ψ, P, b, hb, hN, hV, hVU, -, -, hUV, -, hΨc, hPΨ, -, -, hΨlt, -, hΨa, haN,
    hΨd, -⟩ := exists_boundary_model he hinj ho ha
  have hWV : ∀ᶠ x in 𝓝 (e a), x ∈ W → x ∈ V := by
    filter_upwards [hnear, hUV] with x h1 h2 h3 using h2 (h1 h3)
  have hcb : conj b * b = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hb]; simp
  set b₀ : S → ℝ := fun x => 1 - (conj b * Ψ x).re
  have hb₀c : ContinuousOn b₀ N :=
    continuousOn_const.sub (continuous_re.comp_continuousOn (continuousOn_const.mul hΨc))
  have hle : ∀ x ∈ N, (conj b * Ψ x).re ≤ ‖Ψ x‖ := fun x _ =>
    (Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj, hb, one_mul])
  have hb₀pos : ∀ x ∈ N, x ≠ e a → 0 < b₀ x := by
    intro x hx hxa
    refine sub_pos.2 (lt_of_le_of_ne ((hle x hx).trans (hPΨ x hx).1) fun h => hxa ?_)
    have h1 : ‖conj b * Ψ x‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj, hb, one_mul]; exact (hPΨ x hx).1
    have h2 : conj b * Ψ x = 1 := by
      have e1 := Complex.sq_norm (conj b * Ψ x)
      rw [Complex.normSq_apply, h] at e1
      have : (conj b * Ψ x).im = 0 := by nlinarith [norm_nonneg (conj b * Ψ x)]
      exact Complex.ext (by simp [h]) (by simp [this])
    have h3 : Ψ x = b := by
      calc Ψ x = (conj b * b) * Ψ x := by rw [hcb, one_mul]
        _ = b * (conj b * Ψ x) := by ring
        _ = b := by rw [h2, mul_one]
    rw [← (hPΨ x hx).2, h3, ← hΨa, (hPΨ _ haN).2]
  obtain ⟨O, hO, hOo, haO⟩ := _root_.eventually_nhds_iff.1 hWV
  have hK : IsCompact (N \ O) := hN.diff hOo
  obtain ⟨κ, hκ, hκb⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ N \ O, 1 ≤ κ * b₀ x := by
    rcases (N \ O).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => absurd (h ▸ hx) (notMem_empty x)⟩
    · obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn h (hb₀c.mono sdiff_subset)
      have hpos := hb₀pos m hm.1 fun h' => hm.2 (h' ▸ haO)
      exact ⟨(b₀ m)⁻¹, inv_pos.2 hpos, fun x hx =>
        by rw [← div_eq_inv_mul, le_div_iff₀ hpos, one_mul]; exact hmin hx⟩
  set f := fun x => min 1 (κ * b₀ x)
  have hfc : ContinuousOn f N := continuousOn_const.inf (continuousOn_const.mul hb₀c)
  have hVN : closure V ⊆ N := closure_minimal (fun x hx => (hVU hx).2) hN.isClosed
  have hVne : ∀ x ∈ V, x ≠ e a := fun x hx h => by
    obtain ⟨z, hz, hzx⟩ := (hVU hx).1
    rw [hinj (ball_subset_closedBall hz) (sphere_subset_closedBall ha) (hzx.trans h)] at hz
    rw [mem_sphere_zero_iff_norm] at ha
    rw [mem_ball_zero_iff] at hz
    linarith
  refine ⟨V.piecewise f (fun _ => 1), ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · refine ContinuousOn.piecewise (fun x hx => ?_) (hfc.mono (inter_subset_right.trans hVN))
      continuousOn_const
    rw [hV.frontier_eq] at hx
    exact min_eq_left (hκb x ⟨hVN hx.2.1, fun h => hx.2.2 (hO x h hx.1)⟩)
  · by_cases hxV : x ∈ V
    · rw [piecewise_eq_of_mem _ _ _ hxV]
      exact lt_min one_pos (mul_pos hκ (hb₀pos x (hVU hxV).2 (hVne x hxV)))
    · rw [piecewise_eq_of_notMem _ _ _ hxV]; exact one_pos
  · by_cases h1 : V.piecewise f (fun _ => (1 : ℝ)) x = 1
    · refine ⟨fun _ => 1, Eventually.of_forall fun _ => harmonicInCharts_const 1,
        Eventually.of_forall fun y => ?_, h1⟩
      by_cases hyV : y ∈ V
      · rw [piecewise_eq_of_mem _ _ _ hyV]; exact min_le_left _ _
      · rw [piecewise_eq_of_notMem _ _ _ hyV]
    · have hxV : x ∈ V := by_contra fun h => h1 (piecewise_eq_of_notMem _ _ _ h)
      rw [piecewise_eq_of_mem _ _ _ hxV] at h1
      have hd : HarmonicInCharts (fun y => κ * b₀ y) V := by
        refine HarmonicInCharts.const_mul (fun y hy => ?_) κ
        exact (harmonicAt_const (1 : ℝ)).sub
          (analyticAt_chartAt (mdifferentiableOn_const.mul hΨd) hV hy).harmonicAt_re
      refine ⟨fun y => κ * b₀ y, Filter.eventually_of_mem (hV.mem_nhds hxV) fun y hy =>
        hd.mono (singleton_subset_iff.2 hy), ?_, ?_⟩
      · filter_upwards [hV.mem_nhds hxV] with y hy
        rw [piecewise_eq_of_mem _ _ _ hy]; exact min_le_right _ _
      · rw [piecewise_eq_of_mem _ _ _ hxV]
        exact min_eq_right (le_of_not_ge fun h => h1 (min_eq_left h))
  · have hmem : ∀ᶠ x in 𝓝[W] e a, x ∈ V := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hWV] with x hx hxV using hxV hx
    have hle' : 𝓝[W] e a ≤ 𝓝[N] e a := nhdsWithin_le_iff.2 (hmem.mono fun x hx => (hVU hx).2)
    have hf0 : f (e a) = 0 := by
      show min 1 (κ * (1 - (conj b * Ψ (e a)).re)) = 0
      rw [hΨa, hcb]; simp
    have := ((hfc _ haN).tendsto.mono_left hle')
    rw [hf0] at this
    exact this.congr' (hmem.mono fun x hx => (piecewise_eq_of_mem _ _ _ hx).symm)

/-- **Behaviour at a boundary point** of a biholomorphism of a domain onto the open unit disc
whose modulus tends to one at the boundary, near which the domain is the interior of an embedded
closed disc: it has a limit of modulus one, and near the boundary point it takes every value of the
disc near that limit. -/
theorem exists_boundary_value (he : ContinuousOn e (closedBall 0 1))
    (hinj : InjOn e (closedBall 0 1)) (ho : IsOpen (e '' ball 0 1)) {a : ℂ}
    (ha : a ∈ sphere (0 : ℂ) 1) (hsub : e '' ball 0 1 ⊆ W)
    (hnear : ∀ᶠ x in 𝓝 (e a), x ∈ W → x ∈ e '' ball 0 1)
    (hfr : ∀ᶠ x in 𝓝 (e a), x ∈ e '' sphere 0 1 → x ∈ frontier W) {F : S → ℂ}
    (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F W) (hFlt : ∀ x ∈ W, ‖F x‖ < 1)
    (hFlim : ∀ ζ ∈ frontier W, Tendsto (fun x => ‖F x‖) (𝓝[W] ζ) (𝓝 1)) :
    ∃ L : ℂ, ‖L‖ = 1 ∧ Tendsto F (𝓝[W] e a) (𝓝 L) ∧
      ∀ O ∈ 𝓝 (e a), ∀ᶠ w in 𝓝[ball 0 1] L, w ∈ F '' (W ∩ O) := by
  obtain ⟨N, V, Ψ, P, b, hb, hN, hV, hVU, -, -, hUV, hNV, hΨc, hPΨ, hPc, hΨP, hΨlt, hΨone, hΨa,
    haN, -, hPd⟩ := exists_boundary_model he hinj ho ha
  have hWV : ∀ᶠ x in 𝓝 (e a), x ∈ W → x ∈ V := by
    filter_upwards [hnear, hUV] with x h1 h2 h3 using h2 (h1 h3)
  have hNW : ∀ᶠ x in 𝓝 (e a), x ∈ N → x ∉ V → x ∈ frontier W := by
    filter_upwards [hNV, hfr] with x h1 h2 h3 h4 using h2 (h1 h3 h4)
  have hVW : V ⊆ W := fun x hx => hsub (hVU hx).1
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  set M : ℂ → ℂ := fun z => b * ((1 + I * z) / (1 - I * z))
  have hMn : ∀ z, ‖M z‖ = ‖(1 + I * z) / (1 - I * z)‖ := fun z => by rw [norm_mul, hb, one_mul]
  have hMd : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ M z := fun z hz =>
    (DifferentiableAt.div (c := fun z => 1 + I * z) (d := fun z => 1 - I * z) (by fun_prop)
      (by fun_prop) (norm_cayley (mem_ball_zero_iff.1 hz)).1).const_mul b
  have hMlt : ∀ z ∈ ball (0 : ℂ) 1, (‖M z‖ < 1 ↔ 0 < z.im) := fun z hz => by
    rw [hMn]; exact (norm_cayley (mem_ball_zero_iff.1 hz)).2.1
  have hMle : ∀ z ∈ ball (0 : ℂ) 1, (‖M z‖ ≤ 1 ↔ 0 ≤ z.im) := fun z hz => by
    rw [hMn]; exact (norm_cayley (mem_ball_zero_iff.1 hz)).2.2
  set H₀ := ball (0 : ℂ) 1 ∩ {z | 0 ≤ z.im}
  have hMm : MapsTo M H₀ (closedBall 0 1) := fun z hz =>
    mem_closedBall_zero_iff.2 ((hMle z hz.1).2 hz.2)
  have hΓc : ContinuousOn (fun z => P (M z)) H₀ :=
    hPc.comp (fun z hz => (hMd z hz.1).continuousAt.continuousWithinAt) hMm
  have hΓ0 : P (M 0) = e a := by
    simp only [M, mul_zero, add_zero, sub_zero, div_one, mul_one]
    rw [← hΨa, (hPΨ _ haN).2]
  have hΓV : ∀ z ∈ ball (0 : ℂ) 1, 0 < z.im → P (M z) ∈ V := fun z hz him => by
    obtain ⟨h1, h2⟩ := hΨP (M z) (hMm ⟨hz, him.le⟩)
    by_contra h
    have := hΨone _ h1 h
    rw [h2] at this
    exact (((hMlt z hz).2 him).ne this)
  have h0H : (0 : ℂ) ∈ H₀ := ⟨mem_ball_self one_pos, le_refl (0 : ℝ)⟩
  obtain ⟨R, hR, hRN⟩ := Metric.mem_nhdsWithin_iff.1
    ((hΓc 0 h0H).preimage_mem_nhdsWithin (t := {x | x ∈ N → x ∉ V → x ∈ frontier W})
      (by rw [hΓ0]; exact hNW))
  set R' := min R 1
  have hR'1 : ball (0 : ℂ) R' ⊆ ball 0 1 := ball_subset_ball (min_le_right _ _)
  have hreal : ∀ z ∈ ball (0 : ℂ) R', z.im = 0 → P (M z) ∈ frontier W := by
    intro z hz him
    have hzH : z ∈ H₀ := ⟨hR'1 hz, him.ge⟩
    obtain ⟨h1, h2⟩ := hΨP (M z) (hMm hzH)
    refine hRN ⟨ball_subset_ball (min_le_left _ _) hz, hzH⟩ h1 fun h => ?_
    have := hΨlt _ h
    rw [h2] at this
    exact absurd ((hMlt z (hR'1 hz)).1 this) (by simp [him])
  set f : ℂ → ℂ := fun z => F (P (M z))
  obtain ⟨ρ, G, hρ, hρR, hG, hG0, hGf, hGlt, hGo⟩ := exists_reflection (f := f) (R := R')
    (lt_min hR one_pos)
    (fun z hz => by
      have h1 := hΓV z (hR'1 hz.1) hz.2
      have e1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) P (M z) :=
        (hPd (M z) (mem_ball_zero_iff.2 ((hMlt z (hR'1 hz.1)).2 hz.2))).mdifferentiableAt
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ((hMlt z (hR'1 hz.1)).2 hz.2)))
      have e2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (P (M z)) :=
        (hF.mono hsub _ (hVU h1).1).mdifferentiableAt (ho.mem_nhds (hVU h1).1)
      exact (mdifferentiableAt_iff_differentiableAt.1 (e2.comp z (e1.comp z
        (mdifferentiableAt_iff_differentiableAt.2 (hMd z (hR'1 hz.1)))))).differentiableWithinAt)
    (fun z hz him => hFlt _ (hVW (hΓV z (hR'1 hz) him)))
    (fun z hz him => (hFlim _ (hreal z hz him)).comp (tendsto_nhdsWithin_iff.2
      ⟨(hΓc z ⟨hR'1 hz, him.ge⟩).mono
        (fun w hw => ⟨hR'1 hw.1, (show 0 < w.im from hw.2).le⟩),
       eventually_nhdsWithin_of_forall fun w hw => hVW (hΓV w (hR'1 hw.1) hw.2)⟩))
  have hρ1 : ball (0 : ℂ) ρ ⊆ ball 0 1 := (ball_subset_ball hρR).trans hR'1
  refine ⟨G 0, hG0, ?_, fun O hO => ?_⟩
  · have hmem : ∀ᶠ x in 𝓝[W] e a, x ∈ V := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hWV] with x hx hxV using hxV hx
    have hle' : 𝓝[W] e a ≤ 𝓝[N] e a := nhdsWithin_le_iff.2 (hmem.mono fun x hx => (hVU hx).2)
    have hΨt : Tendsto Ψ (𝓝[W] e a) (𝓝 b) := hΨa ▸ (hΨc _ haN).tendsto.mono_left hle'
    set T : ℂ → ℂ := fun w => -I * ((w - b) / (w + b))
    have hbb : b + b ≠ 0 := by simpa [← two_mul] using hb0
    have hTc : ContinuousAt T b := continuousAt_const.mul
      ((continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) hbb)
    have hTΨ : Tendsto (fun x => T (Ψ x)) (𝓝[W] e a) (𝓝 0) := by
      have := hTc.tendsto.comp hΨt
      simpa [Function.comp_def, T] using this
    refine ((hG 0 (mem_ball_self hρ)).continuousAt.tendsto.comp hTΨ).congr' ?_
    filter_upwards [hmem, hTΨ.eventually (ball_mem_nhds 0 hρ)] with x hx hxρ
    have hwb : Ψ x + b ≠ 0 := fun h => by
      have := hΨlt x hx
      rw [eq_neg_of_add_eq_zero_left h, norm_neg, hb] at this
      exact lt_irrefl _ this
    have hMT : M (T (Ψ x)) = Ψ x := by
      have e1 : I * T (Ψ x) = (Ψ x - b) / (Ψ x + b) := by simp [T, ← mul_assoc]
      simp only [M, e1]
      rw [one_add_div hwb, one_sub_div hwb, div_div_div_cancel_right₀ hwb,
        show Ψ x + b + (Ψ x - b) = 2 * Ψ x by ring, show Ψ x + b - (Ψ x - b) = 2 * b by ring,
        mul_div_mul_left _ _ two_ne_zero, mul_div_cancel₀ _ hb0]
    have him : 0 < (T (Ψ x)).im := (hMlt _ (hρ1 hxρ)).1 (by rw [hMT]; exact hΨlt x hx)
    show G (T (Ψ x)) = F x
    rw [hGf _ hxρ him]
    show F (P (M (T (Ψ x)))) = F x
    rw [hMT, (hPΨ x (hVU hx).2).2]
  · obtain ⟨δ, hδ, hδO⟩ := Metric.mem_nhdsWithin_iff.1
      ((hΓc 0 h0H).preimage_mem_nhdsWithin (t := O) (by rw [hΓ0]; exact hO))
    have hA : G '' (ball 0 (min δ ρ)) ∈ 𝓝 (G 0) :=
      hGo (Filter.image_mem_map (ball_mem_nhds 0 (lt_min hδ hρ)))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hA] with w hw hwA
    obtain ⟨z, hz, rfl⟩ := hwA
    have hzρ := ball_subset_ball (min_le_right δ ρ) hz
    have him := hGlt z hzρ (mem_ball_zero_iff.1 hw)
    exact ⟨P (M z), ⟨hVW (hΓV z (hρ1 hzρ) him),
      hδO ⟨ball_subset_ball (min_le_left δ ρ) hz, hρ1 hzρ, him.le⟩⟩, (hGf z hzρ him).symm⟩

variable [PreconnectedSpace S]

/-- **The conformal map of the closure of a domain**: a plane-like relatively compact domain with
boundary discs has a map, continuous on the closure, which sends the closure, the domain and the
boundary bijectively to the closed unit disc, the open disc and the circle, and is holomorphic
inside. -/
theorem exists_conformal_closure {ψ : ℂ → S} (hψ : IsOpenEmbedding ψ) (hψW : range ψ = W)
    (hWc : IsCompact (closure W)) (hne : closure W ≠ univ) (hloc : HasBoundaryDiscs W) :
    ∃ F : S → ℂ, ContinuousOn F (closure W) ∧ BijOn F (closure W) (closedBall 0 1) ∧
      BijOn F W (ball 0 1) ∧ BijOn F (frontier W) (sphere 0 1) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F W := by
  classical
  obtain ⟨F, hFd, hFb, hFl⟩ := exists_biholomorphic_ball hψ (by rwa [hψW]) (by rwa [hψW]) (by
    rw [hψW]
    intro z hz
    obtain ⟨e, a, he, hinj, ho, ha, rfl, -, hnear, -⟩ := hloc z hz
    exact exists_barrier he hinj ho ha hnear)
  rw [hψW] at hFd hFb hFl
  have hbd : ∀ z ∈ frontier W, ∃ L : ℂ, ‖L‖ = 1 ∧ Tendsto F (𝓝[W] z) (𝓝 L) ∧
      ∀ O ∈ 𝓝 z, ∀ᶠ w in 𝓝[ball 0 1] L, w ∈ F '' (W ∩ O) := by
    intro z hz
    obtain ⟨e, a, he, hinj, ho, ha, rfl, hsub, hnear, hfr⟩ := hloc z hz
    exact exists_boundary_value he hinj ho ha hsub hnear hfr hFd
      (fun x hx => mem_ball_zero_iff.1 (hFb.mapsTo hx)) hFl
  set F' := extendFrom W F
  have hin : ∀ x ∈ W, Tendsto F (𝓝[W] x) (𝓝 (F x)) := fun x hx =>
    (hFd.continuousOn x hx).tendsto
  have hFW : EqOn F' F W := fun x hx => extendFrom_eq (subset_closure hx) (hin x hx)
  have hcl : closure W = W ∪ frontier W := closure_eq_self_union_frontier W
  have hFc : ContinuousOn F' (closure W) := by
    refine continuousOn_extendFrom subset_rfl ?_
    rw [hcl]
    rintro x (hx | hx)
    · exact ⟨_, hin x hx⟩
    · obtain ⟨L, -, hL, -⟩ := hbd x hx; exact ⟨L, hL⟩
  have hbdv : ∀ z ∈ frontier W, ‖F' z‖ = 1 ∧
      ∀ O ∈ 𝓝 z, ∀ᶠ w in 𝓝[ball 0 1] F' z, w ∈ F '' (W ∩ O) := by
    intro z hz
    obtain ⟨L, hL1, hLt, hLo⟩ := hbd z hz
    rw [show F' z = L from extendFrom_eq (frontier_subset_closure hz) hLt]
    exact ⟨hL1, hLo⟩
  have hball : BijOn F' W (ball 0 1) := hFb.congr hFW.symm
  have hmaps : MapsTo F' (frontier W) (sphere 0 1) := fun z hz =>
    mem_sphere_zero_iff_norm.2 (hbdv z hz).1
  have hinjs : InjOn F' (frontier W) := by
    intro x hx y hy heq
    by_contra hne'
    obtain ⟨O, O', hO, hO', hxO, hyO', hdisj⟩ := t2_separation hne'
    have : (𝓝[ball (0 : ℂ) 1] F' x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_ball _ one_ne_zero]
      exact sphere_subset_closedBall (hmaps hx))
    obtain ⟨w, ⟨p, ⟨hpW, hpO⟩, hpw⟩, q, ⟨hqW, hqO⟩, hqw⟩ :=
      (((hbdv x hx).2 O (hO.mem_nhds hxO)).and
        (heq ▸ (hbdv y hy).2 O' (hO'.mem_nhds hyO'))).exists
    exact hdisj.ne_of_mem hpO hqO (hFb.injOn hpW hqW (hpw.trans hqw.symm))
  have hsurj : SurjOn F' (closure W) (closedBall 0 1) := by
    rw [SurjOn, ← closure_ball (0 : ℂ) one_ne_zero]
    exact closure_minimal (hball.surjOn.trans (image_mono subset_closure))
      (hWc.image_of_continuousOn hFc).isClosed
  have hsep : ∀ x ∈ W, ∀ y ∈ frontier W, F' x ≠ F' y := fun x hx y hy h => by
    have h1 := mem_ball_zero_iff.1 (hball.mapsTo hx)
    rw [h, mem_sphere_zero_iff_norm.1 (hmaps hy)] at h1
    exact lt_irrefl _ h1
  have hsph : BijOn F' (frontier W) (sphere 0 1) := by
    refine ⟨hmaps, hinjs, fun w hw => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hsurj (sphere_subset_closedBall hw)
    rcases hcl ▸ hx with hx | hx
    · have h1 := mem_ball_zero_iff.1 (hball.mapsTo hx)
      rw [mem_sphere_zero_iff_norm.1 hw] at h1
      exact absurd h1 (lt_irrefl _)
    · exact ⟨x, hx, rfl⟩
  refine ⟨F', hFc, ?_, hball, hsph, hFd.congr hFW⟩
  rw [hcl, ← ball_union_sphere]
  refine hball.union hsph ?_
  rintro x (hx | hx) y (hy | hy) h
  · exact hball.injOn hx hy h
  · exact absurd h (hsep x hx y hy)
  · exact absurd h.symm (hsep y hy x hx)
  · exact hsph.injOn hx hy h

omit [PreconnectedSpace S] in
/-- An embedded closed disc with open interior: the interior is the image of the plane by an open
embedding and has boundary discs, and its closure and boundary are the images of the closed disc
and the circle. -/
theorem exists_isOpenEmbedding_of_disc (he : ContinuousOn e (closedBall 0 1))
    (hinj : InjOn e (closedBall 0 1)) (ho : IsOpen (e '' ball 0 1)) :
    ∃ ψ : ℂ → S, IsOpenEmbedding ψ ∧ range ψ = e '' ball 0 1 ∧
      closure (e '' ball 0 1) = e '' closedBall 0 1 ∧
      frontier (e '' ball 0 1) = e '' sphere 0 1 ∧ HasBoundaryDiscs (e '' ball 0 1) := by
  set U := e '' ball 0 1
  set ψ : ℂ → S := fun z => e (Homeomorph.unitBall z : ball (0 : ℂ) 1)
  have hψU : range ψ = U := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨_, (Homeomorph.unitBall z).2, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨Homeomorph.unitBall.symm ⟨w, hw⟩, by simp [ψ]⟩
  have hψ : IsOpenEmbedding ψ := by
    refine .of_continuous_injective_isOpenMap
      (he.comp_continuous (continuous_subtype_val.comp Homeomorph.unitBall.continuous)
        fun z => ball_subset_closedBall (Homeomorph.unitBall z).2)
      (fun z w h => Homeomorph.unitBall.injective (Subtype.ext (hinj
        (ball_subset_closedBall (Homeomorph.unitBall z).2)
        (ball_subset_closedBall (Homeomorph.unitBall w).2) h))) fun W hW => ?_
    set W' := Subtype.val '' (Homeomorph.unitBall '' W : Set (ball (0 : ℂ) 1))
    have hW' : IsOpen W' :=
      isOpen_ball.isOpenMap_subtype_val _ (Homeomorph.unitBall.isOpenMap _ hW)
    have hW's : W' ⊆ ball 0 1 := by rintro _ ⟨y, -, rfl⟩; exact y.2
    have hc : IsClosed (e '' (closedBall 0 1 \ W')) :=
      (((isCompact_closedBall (0 : ℂ) 1).diff hW').image_of_continuousOn
        (he.mono sdiff_subset)).isClosed
    have : ψ '' W = U \ e '' (closedBall 0 1 \ W') := by
      rw [show ψ '' W = e '' W' by simp [ψ, W', image_image]]
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨⟨z, hW's hz, rfl⟩, ?_⟩
        rintro ⟨w, ⟨hw, hwW⟩, hwz⟩
        exact hwW (hinj hw (ball_subset_closedBall (hW's hz)) hwz ▸ hz)
      · rintro ⟨⟨z, hz, rfl⟩, hzn⟩
        exact ⟨z, by_contra fun h => hzn ⟨z, ⟨ball_subset_closedBall hz, h⟩, rfl⟩, rfl⟩
    rw [this]
    exact ho.sdiff hc
  have hKc : IsCompact (e '' closedBall 0 1) :=
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn he
  have hcl : closure U = e '' closedBall 0 1 := by
    refine (closure_minimal (image_mono ball_subset_closedBall) hKc.isClosed).antisymm ?_
    rw [← closure_ball (0 : ℂ) one_ne_zero] at he ⊢
    exact he.image_closure
  have hfr : frontier U = e '' sphere 0 1 := by
    rw [ho.frontier_eq, hcl, ← ball_union_sphere, image_union]
    refine union_sdiff_cancel_left ?_
    rintro _ ⟨⟨z, hz, rfl⟩, w, hw, hwz⟩
    rw [hinj (sphere_subset_closedBall hw) (ball_subset_closedBall hz) hwz] at hw
    rw [mem_sphere_zero_iff_norm] at hw
    rw [mem_ball_zero_iff] at hz
    linarith
  refine ⟨ψ, hψ, hψU, hcl, hfr, fun z hz => ?_⟩
  rw [hfr] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  exact ⟨e, a, he, hinj, ho, ha, rfl, subset_rfl, Eventually.of_forall fun x hx => hx,
    Eventually.of_forall fun x hx => hfr ▸ hx⟩

end FurtherProofs.BorderedCells
