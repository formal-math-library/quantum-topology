/-
The triangle of three waves of a band as the region of a small translate.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandTriangle
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.INV.CrossingSlide
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductBands

/-!
# The triangle of three waves

Three waves with independent differences bound a triangle in their band with its vertices at the
top crossings of the three pairs, whatever the orientation of the differences.  In the band in
which the first is the core and the second a multiple of the sine it is the triangle of the band
model, so it is a region of a small translate for the three graphs.

## Main results

* `FloerAnalysis.HS.IsTranslateRegion.of_edgeTurns`: a triangle whose first side is all there is
  of the first family is a region of a translate.
* `KnotFloer.SurgeryFormula.exists_waveEdgeRegion`: the triangle of three waves with straight sides.
* `KnotFloer.SurgeryFormula.exists_waveRegion`: it is the region of a translate.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold Manifold3 HeegaardFloer FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.HS FloerAnalysis.Isotopy

noncomputable section

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

namespace FurtherProofs.RationalSurgery

omit [RiemannSurface S] in
/-- **A triangle with directions is the region of a translate** if the first family meets it only
in the curve of its first side. -/
theorem FloerAnalysis.HS.IsTranslateRegion.of_edgeTurns [T2Space S] {A : Set S}
    {α β γ : Circle → S} {K : Set S} {Φ : S → ℂ} {Ψ : ℂ → S}
    {φ : OpenPartialHomeomorph S ℂ} {σa σb σc : ℝ → Circle} {La Lb Lc : ℝ → ℝ}
    (hK : IsTriangleRegion K A (range β ∪ range γ) Φ Ψ)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hsrc : K ⊆ φ.source) (hα : Continuous α)
    (hA : A ∩ K ⊆ range α) (hAα : range α ⊆ A)
    (he : IsEdgeTurns φ Ψ α β γ σa σb σc La Lb Lc) :
    IsTranslateRegion A α β γ K (range α ∩ K) Φ Ψ φ where
  region :=
    { hK with side_right := fun p hp hpE => hK.side_right p hp (hAα hpE.1) }
  isCompact_side := (isCompact_range hα).inter_right (hK.image_eq ▸
    ((ProperSpace.isCompact_closedBall 0 1).image_of_continuousOn hK.inv_continuousOn).isClosed)
  side_subset := Subset.rfl
  vertex_mem := by
    refine ⟨⟨σa (-(π / 2)), ?_⟩, hK.inv_mapsTo (by simp)⟩
    rw [he.param_a _ ⟨le_rfl, by linarith [Real.pi_pos]⟩]
    congr 1
    rw [Complex.exp_mul_I]
    simp
  isClosed_rest := by
    have e : (A ∩ K) \ (range α ∩ K) = ∅ := sdiff_eq_empty.2 fun p hp => ⟨hA hp, hp.2⟩
    rw [e]
    exact isClosed_empty
  mem_maximalAtlas := hφ
  subset_source := hsrc
  directions := ⟨σa, σb, σc, fun t => La t + π, Lb, Lc, he.param_a, he.param_c, he.param_b,
    he.cont_a.add continuousOn_const, he.cont_c, he.cont_b, fun t ht => by
      rw [he.turn_a t ht, show ((2 * (La t + π) : ℝ) : ℂ) * Complex.I =
        ((2 * La t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring, Complex.exp_add,
        Complex.exp_two_pi_mul_I, mul_one],
    he.turn_c, he.turn_b, by rw [sub_add_eq_sub_sub, sub_add_cancel]; exact he.vertex_x,
    he.vertex_y, by rw [sub_add_eq_sub_sub, sub_add_cancel]; exact he.vertex_v⟩

end FurtherProofs.RationalSurgery

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {G : ℝ × ℝ → S}

omit [RiemannSurface S] in
/-- Where two waves agree and the second rises above the first is their top crossing. -/
theorem band_eq_waveArg (hG : IsBand G) {v v' : ℝ × ℝ} {s : ℝ} (h : wave v' s = wave v s)
    (hd : 0 < wave (-v'.2, v'.1) s - wave (-v.2, v.1) s) :
    G (s, wave v s) = G (waveArg v v', wave v (waveArg v v')) := by
  have e := wave_sub_eq_sin v v' s
  rw [h, sub_self] at e
  have hd' : wave (-v'.2, v'.1) s - wave (-v.2, v.1) s =
      waveNorm v v' * Real.cos (s - waveArg v v') :=
    ((hasDerivAt_wave v' s).sub (hasDerivAt_wave v s)).unique
      (((((hasDerivAt_id' s).sub_const _).sin).const_mul _).congr_deriv (by simp)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun t => wave_sub_eq_sin v v' t))
  have hne : v ≠ v' := fun e' => by simp [e'] at hd
  have hsin : Real.sin (s - waveArg v v') = 0 :=
    (mul_eq_zero.1 e.symm).resolve_left (waveNorm_pos hne).ne'
  have hcos : Real.cos (s - waveArg v v') = 1 := (Real.sin_eq_zero_iff_cos_eq.1 hsin).resolve_right
    fun hc => by rw [hd', hc] at hd; linarith [waveNorm_pos hne]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hcos
  rw [show s = waveArg v v' + k * (2 * π) by linarith, hG.periodic_int,
    (periodic_wave v).int_mul k]

/-- The coefficients of a wave with the angle moved by `φ`. -/
theorem wave_add_angle (d : ℝ × ℝ) (φ t : ℝ) : wave d (t + φ) =
    wave (d.1 * Real.cos φ - d.2 * Real.sin φ, d.1 * Real.sin φ + d.2 * Real.cos φ) t := by
  simp only [wave, Real.sin_add, Real.cos_add]
  ring

variable [PreconnectedSpace S]

/-- **The triangle of three waves with straight sides.**  Three small waves with independent
differences bound in a positive band a triangle with its vertices at the three top crossings,
below the height `1 / 4` and between the second wave and each of the two others; the last two
waves meet on it only at their vertex. -/
theorem exists_waveEdgeRegion (hG : IsBand G) (hpos : IsPositiveAt G 0) {va vb vc : ℝ × ℝ}
    (hva : |va.1| + |va.2| ≤ 1 / 4) (hvb : |vb.1| + |vb.2| ≤ 1 / 4)
    (hab : waveNorm va vb < 1 / 2) (hac : |(vc - va).1| + |(vc - va).2| < 1 / 3)
    (hind : (vb - va).1 * (vc - va).2 - (vb - va).2 * (vc - va).1 ≠ 0) :
    ∃ (K : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ)
      (σa σb σc : ℝ → Circle) (La Lb Lc : ℝ → ℝ),
      IsTriangleRegion K (range (graphCircle G (wave va)))
        (range (graphCircle G (wave vb)) ∪ range (graphCircle G (wave vc))) Φ Ψ ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧ K ⊆ φ.source ∧
      IsEdgeTurns φ Ψ (graphCircle G (wave va)) (graphCircle G (wave vb)) (graphCircle G (wave vc))
        σa σb σc La Lb Lc ∧
      K ⊆ G '' {p | |p.2| ≤ 1 / 4 ∧ p.2 ∈ uIcc (wave va p.1) (wave vb p.1) ∧
        p.2 ∈ uIcc (wave vb p.1) (wave vc p.1)} ∧
      Ψ (-Complex.I) = G (waveArg va vb, wave va (waveArg va vb)) ∧
      Ψ (-1) = G (waveArg vb vc, wave vb (waveArg vb vc)) ∧
      Ψ Complex.I = G (waveArg va vc, wave va (waveArg va vc)) ∧
      ∀ p ∈ K, p ∈ range (graphCircle G (wave vb)) → p ∈ range (graphCircle G (wave vc)) →
        p = Ψ (-1) := by
  have hne : va ≠ vb := fun e => hind (by simp [e])
  set φ₀ := waveArg va vb with hφ₀
  set N := waveNorm va vb
  have hN : 0 < N := waveNorm_pos hne
  set rot : ℝ × ℝ → ℝ × ℝ := fun d => (2 * (d.1 * Real.cos φ₀ - d.2 * Real.sin φ₀),
    2 * (d.1 * Real.sin φ₀ + d.2 * Real.cos φ₀)) with hrot
  have hwave : ∀ d t, wave (rot d) t = 2 * wave d (t + φ₀) := fun d t => by
    rw [wave_add_angle]
    simp only [hrot, wave]
    ring
  have hbound : ∀ d : ℝ × ℝ, |(rot d).1| + |(rot d).2| ≤ 3 * (|d.1| + |d.2|) := fun d => by
    have h1 := Real.sin_sq_add_cos_sq φ₀
    have h2 : |Real.cos φ₀| + |Real.sin φ₀| ≤ 3 / 2 := by
      nlinarith [sq_abs (Real.cos φ₀), sq_abs (Real.sin φ₀),
        sq_nonneg (|Real.cos φ₀| - |Real.sin φ₀|), abs_nonneg (Real.cos φ₀),
        abs_nonneg (Real.sin φ₀)]
    simp only [hrot, abs_mul, abs_two]
    have h3 := abs_sub (d.1 * Real.cos φ₀) (d.2 * Real.sin φ₀)
    have h4 := abs_add_le (d.1 * Real.sin φ₀) (d.2 * Real.cos φ₀)
    rw [abs_mul, abs_mul] at h3 h4
    nlinarith [mul_le_mul_of_nonneg_left h2 (add_nonneg (abs_nonneg d.1) (abs_nonneg d.2))]
  -- the second wave is a multiple of the sine
  have hsub : ∀ v t, wave (rot (v - va)) t = 2 * (wave v (t + φ₀) - wave va (t + φ₀)) :=
    fun v t => by rw [hwave, wave_sub]
  set r := 2 * N with hr
  have hwb : ∀ t, wave (rot (vb - va)) t = wave (r, 0) t := fun t => by
    rw [hsub, wave_sub_eq_sin, ← hφ₀, add_sub_cancel_right, wave, hr]
    ring
  have hrb : rot (vb - va) = (r, 0) := by
    have e0 := hwb 0
    have e1 := hwb (π / 2)
    simp only [wave, Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two,
      Real.cos_pi_div_two] at e0 e1
    exact Prod.ext (by linarith) (by linarith)
  set u := rot (vc - va) with hu
  have hu2 : u.2 ≠ 0 := fun h0 => hind (by
    have hdet : (rot (vb - va)).1 * (rot (vc - va)).2 - (rot (vb - va)).2 * (rot (vc - va)).1 =
        4 * ((vb - va).1 * (vc - va).2 - (vb - va).2 * (vc - va).1) := by
      simp only [hrot]
      linear_combination (4 * ((vb - va).1 * (vc - va).2 - (vb - va).2 * (vc - va).1)) *
        Real.sin_sq_add_cos_sq φ₀
    rw [hrb, ← hu, h0] at hdet
    linarith)
  have hr1 : r < 1 := by linarith
  -- the band in which the first is the core
  have hva' : ∀ s, |wave va s| + 1 / 2 ≤ 1 := fun s => by linarith [abs_wave_le va s]
  set G₁ : ℝ × ℝ → S := fun p => G (p.1, wave va p.1 + 1 / 2 * p.2) with hG₁
  have hB₁ : IsBand G₁ := hG.shear (contDiff_wave va) (periodic_wave va) (by norm_num) hva'
  have hp₁ : IsPositiveAt G₁ 0 := hG.isPositiveAt_shear hpos (contDiff_wave va) (by norm_num) hva'
  set G₂ : ℝ × ℝ → S := fun p => G₁ (p.1 + φ₀, p.2) with hG₂
  have hB₂ : IsBand G₂ := INV.isBand_shift hB₁ φ₀
  have hp₂ : IsPositiveAt G₂ 0 := (hB₁.isPositiveAt_comp (A := fun p : ℝ × ℝ => (p.1 + φ₀, p.2))
    (by fun_prop) (by simp) (by
      have h : HasFDerivAt (fun p : ℝ × ℝ => (p.1 + φ₀, p.2))
          (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (0, 0) := by
        simpa using ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).add_const φ₀).prodMk
          (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ))))
      rw [h.fderiv]
      simp)).2 (hB₁.bandArea_pos_iff (by simp) |>.2 hp₁)
  obtain ⟨G₃, ε, hε, hB₃, hp₃, hG₃, hneg, hu3⟩ : ∃ (G₃ : ℝ × ℝ → S) (ε : ℝ), ε * ε = 1 ∧
      IsBand G₃ ∧ IsPositiveAt G₃ 0 ∧ (∀ p, G₃ p = G₂ (ε * p.1, ε * p.2)) ∧ ε * u.2 < 0 ∧
      |ε * u.2| = |u.2| := by
    rcases lt_or_gt_of_ne hu2 with h | h
    · exact ⟨G₂, 1, one_mul 1, hB₂, hp₂, by simp, by simpa using h, by simp⟩
    · exact ⟨reverseBand G₂, -1, by norm_num, hB₂.reverseBand,
        hB₂.isPositive_reverseBand.2 hp₂,
        fun p => congrArg G₂ (Prod.ext (by simp) (by simp)), by simpa using h, by simp⟩
  set u' : ℝ × ℝ := (u.1, ε * u.2)
  have hpt : ∀ p, G₃ p = G (ε * p.1 + φ₀, wave va (ε * p.1 + φ₀) + 1 / 2 * (ε * p.2)) :=
    fun p => by rw [hG₃]
  have hflip : ∀ (v : ℝ × ℝ) t, ε * wave (v.1, ε * v.2) t = wave v (ε * t) := fun v t => by
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simp [wave, add_comm]
  have hgraph : ∀ v t, G₃ (t, wave ((rot (v - va)).1, ε * (rot (v - va)).2) t) =
      G (ε * t + φ₀, wave v (ε * t + φ₀)) := fun v t => by
    rw [hpt, hflip, hsub]
    congr 2
    ring
  have hcurve : ∀ v t, graphCircle G (wave v) (Circle.exp (ε * t + φ₀)) =
      G₃ (t, wave ((rot (v - va)).1, ε * (rot (v - va)).2) t) := fun v t => by
    rw [hgraph, graphCircle, Manifold.circleDescent_exp (hG.periodic_graph (periodic_wave v))]
  have h0 : ((rot (va - va)).1, ε * (rot (va - va)).2) = (0 : ℝ × ℝ) := by
    simp [hrot, Prod.ext_iff]
  have hb : ((rot (vb - va)).1, ε * (rot (vb - va)).2) = (r, (0 : ℝ)) := by simp [hrb]
  have hw0 : ∀ t, wave (0 : ℝ × ℝ) t = 0 := fun t => by simp [wave]
  have hrange : ∀ v (p : ℝ × ℝ), |v.1| + |v.2| < 1 → |p.2| < 1 →
      G₃ p ∈ range (graphCircle G (wave v)) →
        p.2 = wave ((rot (v - va)).1, ε * (rot (v - va)).2) p.1 := fun v p hv hp hmem => by
    rw [hpt] at hmem
    have hp' : |ε * p.2| < 1 := by
      rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simpa using hp
    have := (hG.mem_range_graphCircle_iff (periodic_wave v)
      (fun s => (abs_wave_le v s).trans_lt hv)
      (Isotopy.IsBand.abs_shear_lt (by norm_num) hva' (p := (ε * p.1 + φ₀, ε * p.2)) hp')).1 hmem
    simp only at this
    have h1 := hsub v (ε * p.1)
    rw [← hflip] at h1
    have h2 : ε * (ε * p.2 - wave ((rot (v - va)).1, ε * (rot (v - va)).2) p.1 * ε) = 0 := by
      rw [show ε * p.2 = 2 * (wave v (ε * p.1 + φ₀) - wave va (ε * p.1 + φ₀)) by linarith,
        show wave ((rot (v - va)).1, ε * (rot (v - va)).2) p.1 * ε =
          2 * (wave v (ε * p.1 + φ₀) - wave va (ε * p.1 + φ₀)) by linarith, sub_self, mul_zero]
    linear_combination h2 + (wave ((rot (v - va)).1, ε * (rot (v - va)).2) p.1 - p.2) * hε
  have hvc : |vc.1| + |vc.2| < 1 := by
    have h1 := abs_add_le (vc - va).1 va.1
    have h2 := abs_add_le (vc - va).2 va.2
    simp only [Prod.fst_sub, Prod.snd_sub, sub_add_cancel] at h1 h2 hac
    linarith
  obtain ⟨Φ, Ψ, φ, σa, σb, σc, La, Lb, Lc, hreg, hφ, hsrc, hvx, hvv, hvy, hedge⟩ :=
    hB₃.exists_waveTriangle hp₃ (r := r) (u := u') (by positivity) hr1 hneg
      (by
        show |u.1| + |ε * u.2| < 1
        rw [hu3]
        linarith [hbound (vc - va)])
      (A := range (graphCircle G (wave va)))
      (B := range (graphCircle G (wave vb)) ∪ range (graphCircle G (wave vc)))
      (fun p hp hpA => by
        have := hrange va p (by linarith) hp hpA
        rwa [h0, hw0] at this)
      (fun p hp hB => hB.imp
        (fun h => by simpa only [hb] using hrange vb p (by linarith) hp h)
        (fun h => hrange vc p hvc hp h))
      (ca := graphCircle G (wave va)) (cb := graphCircle G (wave vb))
      (cc := graphCircle G (wave vc)) (σ := ε) (b := φ₀) hε
      (fun t => by rw [hcurve, h0, hw0])
      (fun t => by rw [hcurve, hb])
      (fun t => hcurve vc t)
  set K := G₃ '' waveTriangle r u'
  have hKsub : K ⊆ G '' {p | |p.2| ≤ 1 / 4 ∧ p.2 ∈ uIcc (wave va p.1) (wave vb p.1) ∧
      p.2 ∈ uIcc (wave vb p.1) (wave vc p.1)} := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨-, hlo, hhi⟩ := hp
    refine ⟨(ε * p.1 + φ₀, wave va (ε * p.1 + φ₀) + 1 / 2 * (ε * p.2)), ?_, (hpt p).symm⟩
    have h1 : 0 ≤ p.2 := (le_max_left _ _).trans hlo
    have hb' : ε * wave (r, 0) p.1 = 2 * (wave vb (ε * p.1 + φ₀) - wave va (ε * p.1 + φ₀)) := by
      rw [← hsub, ← hflip, hb]
    have ha4 := abs_le.1 ((abs_wave_le va (ε * p.1 + φ₀)).trans hva)
    have hb4 := abs_le.1 ((abs_wave_le vb (ε * p.1 + φ₀)).trans hvb)
    have hc' : ε * wave u' p.1 = 2 * (wave vc (ε * p.1 + φ₀) - wave va (ε * p.1 + φ₀)) := by
      rw [← hsub, ← hflip]
    have h2 : wave u' p.1 ≤ p.2 := (le_max_right _ _).trans hlo
    show |wave va (ε * p.1 + φ₀) + 1 / 2 * (ε * p.2)| ≤ 1 / 4 ∧ _ ∈ uIcc _ _ ∧ _ ∈ uIcc _ _
    rcases mul_self_eq_one_iff.1 hε with e | e <;> rw [e] at hb' hc' ha4 hb4 ⊢
    · refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [uIcc_of_le (by linarith)]
        exact ⟨by linarith, by linarith⟩
      · rw [uIcc_of_ge (by linarith)]
        exact ⟨by linarith, by linarith⟩
    · refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [uIcc_of_ge (by linarith)]
        exact ⟨by linarith, by linarith⟩
      · rw [uIcc_of_le (by linarith)]
        exact ⟨by linarith, by linarith⟩
  refine ⟨K, Φ, Ψ, φ, σa, σb, σc, La, Lb, Lc, hreg, hφ, hsrc, hedge, hKsub, ?_, ?_, ?_, ?_⟩
  · rw [hvx, hpt]
    simp
  · rw [hvy]
    set τ := waveArg (r, 0) u'
    rw [show wave (r, 0) τ = wave ((rot (vb - va)).1, ε * (rot (vb - va)).2) τ by rw [hb], hgraph]
    have e := wave_waveArg (r, (0 : ℝ)) u'
    have hs := slope_waveArg (r, (0 : ℝ)) u'
    have hneg' : u' ≠ (r, 0) := fun h =>
      hneg.ne (show u'.2 = 0 by rw [h])
    refine band_eq_waveArg hG ?_ ?_
    · have h1 : wave (rot (vc - va)) (ε * τ) = wave (rot (vb - va)) (ε * τ) := by
        rw [← hflip, ← hflip, hb]
        exact congrArg (ε * ·) e
      rw [hsub, hsub] at h1
      linarith
    · have hd : ∀ v : ℝ × ℝ, HasDerivAt (fun t => ε * (2 * (wave v (ε * t + φ₀) -
          wave va (ε * t + φ₀)))) (2 * (wave (-v.2, v.1) (ε * τ + φ₀) -
          wave (-va.2, va.1) (ε * τ + φ₀))) τ := fun v => by
        have hlin := ((hasDerivAt_id' τ).const_mul ε).add_const φ₀
        refine (((((hasDerivAt_wave v _).comp τ hlin).sub
          ((hasDerivAt_wave va _).comp τ hlin)).const_mul 2).const_mul ε).congr_deriv ?_
        linear_combination (2 * (wave (-v.2, v.1) (ε * τ + φ₀) -
          wave (-va.2, va.1) (ε * τ + φ₀))) * hε
      have hw : ∀ (v : ℝ × ℝ) t, ε * (2 * (wave v (ε * t + φ₀) - wave va (ε * t + φ₀))) =
          wave ((rot (v - va)).1, ε * (rot (v - va)).2) t := fun v t => by
        rw [← hsub, ← hflip, ← mul_assoc, hε, one_mul]
      have hbd := (hasDerivAt_wave (r, (0 : ℝ)) τ).unique
        ((hd vb).congr_of_eventuallyEq (Eventually.of_forall fun t => by simp only [hw, hb]))
      have hcd := (hasDerivAt_wave u' τ).unique
        ((hd vc).congr_of_eventuallyEq (Eventually.of_forall fun t => (hw vc t).symm))
      have := waveNorm_pos hneg'.symm
      linarith
  · rw [hvv]
    set m := waveArg 0 u'
    rw [show (0 : ℝ) = wave ((rot (va - va)).1, ε * (rot (va - va)).2) m by rw [h0, hw0], hgraph]
    have e := wave_waveArg (0 : ℝ × ℝ) u'
    have hs := slope_waveArg (0 : ℝ × ℝ) u'
    have hneg' : u' ≠ 0 := fun h => hneg.ne (show u'.2 = 0 by rw [h]; rfl)
    refine band_eq_waveArg hG ?_ ?_
    · rw [hw0] at e
      have h1 : wave (rot (vc - va)) (ε * m) = 0 := by rw [← hflip, e, mul_zero]
      rw [hsub] at h1
      linarith
    · have hlin := ((hasDerivAt_id' m).const_mul ε).add_const φ₀
      have hd : HasDerivAt (fun t => ε * (2 * (wave vc (ε * t + φ₀) -
          wave va (ε * t + φ₀)))) (2 * (wave (-vc.2, vc.1) (ε * m + φ₀) -
          wave (-va.2, va.1) (ε * m + φ₀))) m := by
        refine (((((hasDerivAt_wave vc _).comp m hlin).sub
          ((hasDerivAt_wave va _).comp m hlin)).const_mul 2).const_mul ε).congr_deriv ?_
        linear_combination (2 * (wave (-vc.2, vc.1) (ε * m + φ₀) -
          wave (-va.2, va.1) (ε * m + φ₀))) * hε
      have hcd := (hasDerivAt_wave u' m).unique (hd.congr_of_eventuallyEq
        (Eventually.of_forall fun t => by
          simp only
          rw [← hsub, ← hflip, ← mul_assoc, hε, one_mul]))
      have := waveNorm_pos hneg'.symm
      simp only [Prod.fst_zero, Prod.snd_zero, neg_zero, wave, zero_mul, add_zero,
        sub_zero] at hs hcd ⊢
      linarith
  · rintro _ ⟨p, hp, rfl⟩ hpb hpc
    rw [hvy]
    obtain ⟨hpπ, hpr, hp1, -⟩ := mem_waveTriangle_spec (by positivity) hr1 hneg hp
    have e₁ : p.2 = wave (r, 0) p.1 := by simpa only [hb] using hrange vb p (by linarith) hp1 hpb
    have e₂ : p.2 = wave u' p.1 := hrange vc p hvc hp1 hpc
    obtain ⟨-, -, -, -, hlt⟩ := waveTriangle_spec (r := r) (u := u') (by positivity) hneg
    have hτ : p.1 = waveArg (r, 0) u' := by
      obtain ⟨⟨h1, h2⟩, -, -⟩ := hp
      refine le_antisymm h2 (not_lt.1 fun hlt' => ?_)
      rcases eq_or_lt_of_le h1 with h1' | h1'
      · rw [← h1'] at e₁ e₂
        simp only [wave, Real.sin_zero, Real.cos_zero, mul_zero, mul_one, zero_add,
          add_zero] at e₁ e₂
        linarith
      · exact (hlt p.1 ⟨h1', hlt'⟩).not_ge (e₁.symm.trans e₂ |>.le.trans (le_max_right _ _))
    exact congrArg G₃ (Prod.ext hτ (e₁.trans (by rw [hτ])))

/-- **The triangle of three waves.**  It is the region of a translate with its vertices at the
three top crossings if the first family is there only the first wave. -/
theorem exists_waveRegion (hG : IsBand G) (hpos : IsPositiveAt G 0) {A : Set S}
    {va vb vc : ℝ × ℝ} (hva : |va.1| + |va.2| ≤ 1 / 4) (hvb : |vb.1| + |vb.2| ≤ 1 / 4)
    (hab : |(vb - va).1| + |(vb - va).2| < 1 / 3) (hac : |(vc - va).1| + |(vc - va).2| < 1 / 3)
    (hind : (vb - va).1 * (vc - va).2 - (vb - va).2 * (vc - va).1 ≠ 0)
    (hA : ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 4 → G p ∈ A → p.2 = wave va p.1)
    (hAα : range (graphCircle G (wave va)) ⊆ A) :
    ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
      IsTranslateRegion A (graphCircle G (wave va)) (graphCircle G (wave vb))
        (graphCircle G (wave vc)) K E Φ Ψ φ ∧
      K ⊆ G '' {p | |p.2| ≤ 1 / 4 ∧ p.2 ∈ uIcc (wave va p.1) (wave vb p.1) ∧
        p.2 ∈ uIcc (wave vb p.1) (wave vc p.1)} ∧
      Ψ (-Complex.I) = G (waveArg va vb, wave va (waveArg va vb)) ∧
      Ψ (-1) = G (waveArg vb vc, wave vb (waveArg vb vc)) ∧
      Ψ Complex.I = G (waveArg va vc, wave va (waveArg va vc)) := by
  obtain ⟨K, Φ, Ψ, φ, σa, σb, σc, La, Lb, Lc, hreg, hφ, hsrc, hedge, hKsub, hm, h1, hI, -⟩ :=
    exists_waveEdgeRegion hG hpos hva hvb ((Complex.norm_le_abs_re_add_abs_im _).trans_lt
      (by simpa [abs_sub_comm va.2] using hab.trans (by norm_num : (1 / 3 : ℝ) < 1 / 2))) hac hind
  have hα : ∀ p ∈ K, p ∈ A → p ∈ range (graphCircle G (wave va)) := fun p hp hpA => by
    obtain ⟨x, hx, rfl⟩ := hKsub hp
    exact ⟨Circle.exp x.1, by
      rw [graphCircle, Manifold.circleDescent_exp (hG.periodic_graph (periodic_wave va)),
        ← hA x hx.1 hpA]⟩
  exact ⟨K, range (graphCircle G (wave va)) ∩ K, Φ, Ψ, φ,
    .of_edgeTurns { hreg with side_right := fun p hp hpA => hreg.side_right p hp (hα p hp hpA) }
      hφ hsrc (hG.isSmoothEmbedding_graph (contDiff_wave va) (periodic_wave va)
        fun s => (abs_wave_le va s).trans_lt (by linarith)).isEmbedding.continuous
      (fun p hp => hα p hp.2 hp.1) hAα hedge, hKsub, hm, h1, hI⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
