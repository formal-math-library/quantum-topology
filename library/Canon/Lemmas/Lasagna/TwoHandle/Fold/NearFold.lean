/-
The positions of the cocores near an isolated fold over a generic segment.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Separated

/-!
# Near an isolated fold

Over a generic segment let `x₀` be the one point of the surface over `q₀` where it is not
transverse.  Then at all nearby positions on the segment other than `q₀` the surface is
transverse, and at `x₀` the coordinates along the segment are critical and nondegenerate in the
form used by the chart of a fold.

## Main results

* `Lasagna.IsNondegenerateAt.fold_data`: the fold in coordinates centred at `q₀`.
* `Lasagna.HandleChart.exists_transverseAt_near_fold`: transversality nearby.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

open GenericShear

/-- A nondegenerate critical point of a map over a segment, in coordinates centred at its
position `q₀`. -/
theorem IsNondegenerateAt.fold_data {a b q₀ : ℂ} {O : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℂ × ℂ}
    {p : ℝ × ℝ} (hab : a ≠ b) (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hp : p ∈ O)
    (h : IsNondegenerateAt a b f p) (hq₀ : q₀ ∈ segment ℝ a b)
    (hcrit : ¬Surjective fun v : ℝ × ℝ => (fderiv ℝ f p v).1) :
    fderiv ℝ (fun p => (((f p).1 - q₀) / (b - a)).re) p
        (kernelVector (fderiv ℝ (fun p => (((f p).1 - q₀) / (b - a)).im) p)) = 0 ∧
      ¬Degenerate (fun p => (((f p).1 - q₀) / (b - a)).re)
        (fun p => (((f p).1 - q₀) / (b - a)).im) (fun p => (f p).2.re) (fun p => (f p).2.im) 0 p := by
  set d : ℂ := b - a
  have hd : d ≠ 0 := sub_ne_zero.2 hab.symm
  set u : ℝ × ℝ → ℝ := fun p => (((f p).1 - q₀) / d).re with hu
  set v : ℝ × ℝ → ℝ := fun p => (((f p).1 - q₀) / d).im with hv
  -- the coordinate of the segment differs by a real constant
  obtain ⟨θ, -, hθ⟩ := segment_eq_image' ℝ a b ▸ hq₀
  have hseg : ∀ w, segCoord a b w = (w - q₀) / d + (θ : ℂ) := fun w => by
    simp only [segCoord, ← hθ, Complex.real_smul]
    show d⁻¹ * (w - a) = (w - (a + (θ : ℂ) * d)) / d + (θ : ℂ)
    field_simp
    ring
  have eu : (fun p => (segCoord a b (f p).1).re) = fun p => u p + θ := funext fun p => by
    simp [hseg, hu]
  have ev : (fun p => (segCoord a b (f p).1).im) = v := funext fun p => by simp [hseg, hv]
  have hdu : ∀ p', fderiv ℝ (fun p => u p + θ) p' = fderiv ℝ u p' := fun p' =>
    fderiv_add_const θ
  refine ⟨?_, fun hdeg => h ?_⟩
  · by_contra hl
    refine hcrit ?_
    set D : ℝ × ℝ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (fderiv ℝ f p) with hD
    have hfd : HasFDerivAt (fun p => ((f p).1 - q₀) / d) (d⁻¹ • D) p := by
      simp only [div_eq_inv_mul]
      exact (((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp p
        ((hf.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt).sub_const
          q₀).const_mul _
    have e1 : fderiv ℝ u p = Complex.reCLM.comp (d⁻¹ • D) :=
      (Complex.reCLM.hasFDerivAt.comp p hfd).fderiv
    have e2 : fderiv ℝ v p = Complex.imCLM.comp (d⁻¹ • D) :=
      (Complex.imCLM.hasFDerivAt.comp p hfd).fderiv
    have hk0 : fderiv ℝ v p ≠ 0 := fun h0 => hl (by
      simp [kernelVector, h0, Prod.mk_zero_zero])
    let A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (fderiv ℝ u p : ℝ × ℝ →ₗ[ℝ] ℝ).prod (fderiv ℝ v p)
    have hinj : Injective A := by
      refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun k hk => ?_)
      obtain ⟨hk1, hk2⟩ := Prod.ext_iff.1 (hk : A k = 0)
      change fderiv ℝ u p k = 0 at hk1
      change fderiv ℝ v p k = 0 at hk2
      obtain ⟨c, rfl⟩ := exists_eq_smul_kernelVector hk0 hk2
      rw [map_smul, smul_eq_mul] at hk1
      rw [(mul_eq_zero.1 hk1).resolve_right hl, zero_smul]
    intro w
    obtain ⟨k, hk⟩ := LinearMap.surjective_of_injective hinj ((d⁻¹ * w).re, (d⁻¹ * w).im)
    refine ⟨k, mul_left_cancel₀ (inv_ne_zero hd) ?_⟩
    obtain ⟨hk1, hk2⟩ := Prod.ext_iff.1 hk
    change fderiv ℝ u p k = _ at hk1
    change fderiv ℝ v p k = _ at hk2
    rw [e1] at hk1
    rw [e2] at hk2
    exact Complex.ext (by simpa [hD] using hk1) (by simpa [hD] using hk2)
  · rw [eu, ev]
    have hlev : ∀ μ l : ℝ × ℝ,
        levelDeriv (fun p => u p + θ) v (fun p => (f p).2.re) (fun p => (f p).2.im) μ l =
          levelDeriv u v (fun p => (f p).2.re) (fun p => (f p).2.im) μ l := fun μ l =>
      funext fun p' => by simp only [levelDeriv, hdu]
    simpa only [Degenerate, hlev] using hdeg

namespace HandleChart

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}
  {ι : Type} [Finite ι] {Ls : ι → SphereLink}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} {i : Fin m} {a b : ℂ}

/-- **Near an isolated fold** the surface is transverse at the other positions on the segment. -/
theorem exists_transverseAt_near_fold
    (hg : IsOpen (g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hab : a ≠ b) (ha1 : ‖a‖ < 1)
    (hb1 : ‖b‖ < 1)
    (hgen : H.IsGenericOver i a b F.surface) {q₀ z₀ : ℂ}
    (honly : ∀ z : ℂ, ‖z‖ < 1 → z ≠ z₀ → H.TransversePoint i (q₀, z) F.surface.frames) :
    ∃ ε > 0, ∀ w ∈ segment ℝ a b, ‖w - q₀‖ ≤ ε → w ≠ q₀ →
      H.TransverseAt i w F.surface.frames := by
  let Good : ℂ × ℂ → Prop := fun x => H.TransversePoint i x F.surface.frames
  set C : Set (ℂ × ℂ) := segment ℝ a b ×ˢ ball (0 : ℂ) 1 ∩ H.handlePart i F.surface.carrier
    with hC
  have hdom : segment ℝ a b ×ˢ ball (0 : ℂ) 1 ⊆ handleDomain :=
    (segment_prod_subset ha1 hb1).trans ball_prod_subset
  have key : ∀ᶠ e : ℝ in 𝓝 0, ∀ x ∈ C, ‖x.1 - q₀‖ ≤ e → x ≠ (q₀, z₀) → Good x := by
    -- near each point of the compact set
    have hloc : ∀ x ∈ C, ∃ U ∈ 𝓝 x, ∀ᶠ e : ℝ in 𝓝 0, ∀ y ∈ U, y ∈ C →
        ‖y.1 - q₀‖ ≤ e → y ≠ (q₀, z₀) → Good y := by
      rintro x ⟨hxS, hxd, hxc⟩
      rcases eq_or_ne x.1 q₀ with hx1 | hx1
      · obtain ⟨O, f, p, hf, hp, rfl, hnd⟩ := hgen x hxS hxc
        have hev : ∀ᶠ p' in 𝓝 p, (f p').1 ∈ segment ℝ a b → f p' ≠ (q₀, z₀) →
            Surjective fun v : ℝ × ℝ => (fderiv ℝ f p' v).1 := by
          by_cases hs : Surjective fun v : ℝ × ℝ => (fderiv ℝ f p v).1
          · have hD : ∀ᶠ p' in 𝓝 p, Surjective
                ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (fderiv ℝ f p')) :=
              ((continuousAt_const (y := ContinuousLinearMap.fst ℝ ℂ ℂ)).clm_comp
                ((hf.contDiffOn.continuousOn_fderiv_of_isOpen hf.isOpen (by simp)).continuousAt
                  (hf.isOpen.mem_nhds hp))).eventually (eventually_surjective_of_surjective hs)
            exact hD.mono fun p' h _ _ => h
          · have hpne : f p = (q₀, z₀) := by
              by_contra hne
              refine hs ((hf.transversePoint_iff hp).1 ?_)
              have e : f p = (q₀, (f p).2) := Prod.ext hx1 rfl
              rw [e]
              exact honly (f p).2 (mem_ball_zero_iff.1 (hf.mapsTo hp).2)
                fun h => hne (e.trans (by rw [h]))
            filter_upwards [eventually_nhdsWithin_iff.1
              (eventually_not_critical hab hf.isOpen hf.contDiffOn hp hnd hxS.1 hs)]
              with p' hp' hseg hne
            exact hp' (fun e => hne (by rw [show p' = p from e]; exact hpne)) (segCoord_im_eq_zero hab hseg)
        rw [_root_.eventually_nhds_iff] at hev
        obtain ⟨V, hV, hVo, hpV⟩ := hev
        obtain ⟨Ω, hΩ, hΩe⟩ := hf.exists_open (V ∩ O) inter_subset_right (hVo.inter hf.isOpen)
        refine ⟨Ω, hΩ.mem_nhds (hΩe.subset (mem_image_of_mem f ⟨hpV, hp⟩)).1,
          Eventually.of_forall fun e y hyΩ hyC _ hne Q hQ hQy => ?_⟩
        obtain ⟨p', ⟨hp'V, hp'O⟩, rfl⟩ := hΩe.superset ⟨hyΩ, hyC.2⟩
        exact (hf.span_sup_eq_top_iff hQ hp'O hQy).2 (hV p' hp'V hyC.1.1 hne)
      · have hpos : 0 < ‖x.1 - q₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hx1)
        refine ⟨{y | ‖x.1 - q₀‖ / 2 < ‖y.1 - q₀‖}, ?_, ?_⟩
        · exact (isOpen_lt continuous_const (continuous_fst.sub continuous_const).norm).mem_nhds
            (half_lt_self hpos)
        · filter_upwards [Iio_mem_nhds (half_pos hpos)] with e he y hy _ hle
          exact absurd hle (not_le.2 (lt_trans he hy))
    choose! U hU hev using hloc
    obtain ⟨t, htC, ht⟩ := (isCompact_segment_handlePart hg F i ha1 hb1).elim_nhds_subcover U hU
    filter_upwards [t.finite_toSet.eventually_all.2 fun x hx => hev x (htC x hx)]
      with e he x hx hle hne
    obtain ⟨x', hx', hxU⟩ := mem_iUnion₂.1 (ht hx)
    exact he x' hx' x hxU hx hle hne
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨δ / 2, half_pos hδ, fun w hw hle hne Q hQ z hz hQp => ?_⟩
  have hwz : ((w, z) : ℂ × ℂ) ∈ segment ℝ a b ×ˢ ball (0 : ℂ) 1 := ⟨hw, mem_ball_zero_iff.2 hz⟩
  refine hball (show dist (δ / 2) 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    (w, z) ⟨hwz, hdom hwz, hQp ▸ (F.surface.proj_mem_carrier_of_mem_frames hQ).1⟩ hle
    (fun e => hne (congrArg Prod.fst e)) Q hQ hQp

end HandleChart

end Lasagna

end
