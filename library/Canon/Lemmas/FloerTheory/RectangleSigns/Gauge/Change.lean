/-
Framed strips in a changed frame.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.ScaledStrip
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedChartFamilies
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEndCalculus
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEndFields
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFrameGauge

/-!
# Changes of frame of framed strips

A change on the strip without finitely many punctures is a smooth field of invertible complex
linear maps that is the identity on the edges and tends to it with vanishing derivative in every
end.  It carries a framed strip `(K, B)` to the framed strip of the structures `M⁻¹ K M` and the
term `M⁻¹ (∂_s M + K ∂_t M + B M)`, with the same ends, and it changes frames of sections.

## Main definitions

* `FloerTheory.RectangleSigns.IsStripChange`: the changes.

## Main results

* `FloerTheory.RectangleSigns.IsStripChange.isFramedStrip`: changed framed strips are framed strips.
* `FloerTheory.RectangleSigns.IsStripChange.isScaledGauge`: changes act on sections.
-/

open Complex (equivRealProdCLM)
open Set Filter HeegaardFloer FloerAnalysis
open scoped Real ContDiff Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {C : Finset ℝ} {l : Filter ℝ} {M : ℝ × ℝ → RealLinearMaps d}

/-- The field tends in the end to the identity and its derivative to zero. -/
def IsChangeEnd (l : Filter ℝ) (M : ℝ × ℝ → RealLinearMaps d) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, Tendsto M ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 1) ∧
    Tendsto (fderivWithin ℝ M strip) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0)

/-- A change of frame on the strip without the punctures `C`: a smooth field of invertible complex
linear maps, the identity on the edges and in the limit in each end. -/
structure IsStripChange (C : Finset ℝ) (M : ℝ × ℝ → RealLinearMaps d) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ M (Punctured.puncturedStrip C)
  commute : ∀ x ∈ Punctured.puncturedStrip C, IsUnit (M x) ∧ Commute (M x) (Gauge.mulI d)
  edge : ∀ x ∈ Punctured.puncturedStrip C, x.1 = 0 ∨ x.1 = 1 → M x = 1
  top : IsChangeEnd atTop M
  bot : IsChangeEnd atBot M
  corner : ∀ c ∈ C, IsChangeEnd atBot fun w => M (holoMap (cornerInv c) w)

/-- Beyond a height, and below a depth in the coordinate at each puncture, one is on the strip
without the punctures. -/
theorem exists_puncturedStrip_far (hC : IsSpaced C) :
    ∃ R : ℝ, ∀ w ∈ strip, (R < |w.2| → w ∈ Punctured.puncturedStrip C) ∧
      ∀ c ∈ C, w.2 < -R → holoMap (cornerInv c) w ∈ Punctured.puncturedStrip C ∧
        HasFDerivAt (holoMap (cornerInv c))
          (planeMul (cornerDeriv c (equivRealProdCLM.symm (holoMap (cornerInv c) w)))⁻¹) w := by
  obtain ⟨R₀, -, hR₀⟩ := Punctured.exists_heightBound C
  obtain ⟨R₁, hR₁⟩ := Punctured.exists_depth (ε := (1 / 24 : ℝ)) (by norm_num)
  refine ⟨max (max R₀ (-R₁)) 0, fun w hw => ⟨fun h => ⟨hw, fun c hc e => ?_⟩, fun c hc h => ?_⟩⟩
  · exact absurd (Punctured.abs_le_of_cornerSize_lt (hR₀ c hc) (by rw [e]; norm_num))
      (not_le.2 (((le_max_left _ _).trans (le_max_left _ _)).trans_lt h))
  · have h1 : w.2 < R₁ := by
      have := (le_max_right R₀ (-R₁)).trans (le_max_left _ (0 : ℝ))
      linarith
    have h0 : w.2 < 0 := by
      have := le_max_right (max R₀ (-R₁)) (0 : ℝ)
      linarith
    exact ⟨(Punctured.cornerInv_closed_point hC ⟨c, hc⟩ hw.1
      ((hR₁ _ h1).trans_lt (by norm_num))).1,
      (Punctured.cornerInv_below c hw.1 h0).2.2.2.2.2⟩

/-- In an end a field on a part of the strip that is given by a smooth coordinate is differentiable
with the derivative of the composite. -/
theorem fderivWithin_endField {U : Set ℝ} (hU : IsOpen U) {W : ℝ × ℝ → ℝ × ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} {w : ℝ × ℝ} (hw : w ∈ Icc (0 : ℝ) 1 ×ˢ U) (hL : HasFDerivAt W L w)
    (hW : MapsTo W (Icc (0 : ℝ) 1 ×ˢ U) (Punctured.puncturedStrip C))
    (hM : ContDiffOn ℝ ∞ M (Punctured.puncturedStrip C)) :
    DifferentiableWithinAt ℝ (fun w => M (W w)) strip w ∧
      fderivWithin ℝ (fun w => M (W w)) strip w = (fderivWithin ℝ M strip (W w)).comp L := by
  have hN : Icc (0 : ℝ) 1 ×ˢ U ∈ 𝓝[strip] w := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((hU.preimage continuous_snd).mem_nhds hw.2)] with y hy hy'
    exact ⟨hy.1, hy'⟩
  have hd : DifferentiableWithinAt ℝ M strip (W w) :=
    ((hM _ (hW hw)).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (Punctured.puncturedStrip_mem_nhdsWithin (hW hw))
  have h1 := (hd.hasFDerivWithinAt.comp w hL.hasFDerivWithinAt
    fun y hy => (hW hy).1).mono_of_mem_nhdsWithin hN
  exact ⟨h1.differentiableWithinAt,
    h1.fderivWithin (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) w ⟨hw.1, trivial⟩)⟩

/-- The conjugation of a structure by an invertible map is smooth in both. -/
theorem contDiffAt_sandwich {a m : RealLinearMaps d} (hm : IsUnit m) :
    ContDiffAt ℝ 1 (fun p : RealLinearMaps d × RealLinearMaps d =>
      Ring.inverse p.2 * p.1 * p.2) (a, m) := by
  obtain ⟨u, rfl⟩ := hm
  exact (((contDiffAt_ringInverse ℝ u).comp ((a, (u : RealLinearMaps d)))
    contDiffAt_snd).mul contDiffAt_fst).mul contDiffAt_snd

/-- **A turned end in a changed frame** is turned in the same way. -/
theorem IsChangeEnd.isTurnedEnd {φ : Fin d → ℝ} {F F' : ℝ × ℝ × ℝ → RealLinearMaps d}
    {A A' : ℝ × ℝ → RealLinearMaps d} {Jl : ℝ × ℝ → RealLinearMaps d}
    (hM : IsChangeEnd l M) (H : Punctured.IsTurnedEnd l φ F A Jl) {U : Set ℝ} (hU : U ∈ l)
    (hUo : IsOpen U) (hMd : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, DifferentiableWithinAt ℝ M strip w)
    (hMu : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, IsUnit (M w))
    (hF : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ U,
      DifferentiableWithinAt ℝ F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) q)
    (hF' : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ U,
      F' q = Ring.inverse (M q.2) * F q * M q.2)
    (hA' : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, A' w = Ring.inverse (M w) *
      (fderivWithin ℝ M strip w (1, 0) + F (1, w) * fderivWithin ℝ M strip w (0, 1) +
        A w * M w)) :
    Punctured.IsTurnedEnd l φ F' A' Jl := by
  set D := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  set μ := fun p : RealLinearMaps d × RealLinearMaps d => Ring.inverse p.2 * p.1 * p.2 with hμ
  have hμ1 : ∀ a, μ (a, 1) = a := fun a => by simp [hμ]
  have hM₂ : ∀ τ, ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto (fun q : ℝ × ℝ × ℝ => M q.2) (Gauge.endFilter τ s l) (𝓝 1) ∧
        Tendsto (fun q : ℝ × ℝ × ℝ => fderivWithin ℝ M strip q.2) (Gauge.endFilter τ s l)
          (𝓝 0) :=
    fun τ s hs => ⟨(hM s hs).1.comp tendsto_snd, (hM s hs).2.comp tendsto_snd⟩
  refine { H with
    tendsto := fun τ hτ s hs => ?_
    tendsto_fderiv := fun τ hτ s hs => ?_
    tendsto_term := fun s hs => ?_ }
  · have h := (contDiffAt_sandwich (a := Jl (τ, s)) isUnit_one).continuousAt.tendsto.comp
      ((H.tendsto τ hτ s hs).prodMk_nhds (hM₂ τ s hs).1)
    rw [show Ring.inverse ((Jl (τ, s), (1 : RealLinearMaps d)).2) * Jl (τ, s) *
      ((Jl (τ, s), (1 : RealLinearMaps d)).2) = Jl (τ, s) from hμ1 _] at h
    exact h.congr' ((Punctured.eventually_end hU).mono fun q hq => (hF' q hq).symm)
  · have hz : ((τ, s, 0) : ℝ × ℝ × ℝ) ∈ D := ⟨hτ, hs, trivial⟩
    have hJd : HasFDerivWithinAt (fun q : ℝ × ℝ × ℝ => Jl (q.1, q.2.1)) _ D (τ, s, 0) :=
      ((H.smooth _ hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hμd : ∀ {a m : RealLinearMaps d}, IsUnit m → HasFDerivAt μ (fderiv ℝ μ (a, m)) (a, m) :=
      fun hm => ((contDiffAt_sandwich hm).differentiableAt one_ne_zero).hasFDerivAt
    have hlim : (fderiv ℝ μ (Jl (τ, s), 1)).comp
        ((fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => Jl (q.1, q.2.1)) D (τ, s, 0)).prod 0) =
        fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => Jl (q.1, q.2.1)) D (τ, s, 0) := by
      refine Eq.symm (HasFDerivWithinAt.fderivWithin ?_
        (Gauge.uniqueDiffOn_domain _ hz))
      refine ((hμd (a := Jl (τ, s)) isUnit_one).comp_hasFDerivWithinAt
        (f := fun q : ℝ × ℝ × ℝ => (Jl (q.1, q.2.1), (1 : RealLinearMaps d))) _
        (hJd.prodMk (hasFDerivWithinAt_const (1 : RealLinearMaps d) _ _))).congr
        (fun q _ => (hμ1 _).symm) (hμ1 _).symm
    rw [← hlim]
    refine (Gauge.tendsto_clm_comp (((contDiffAt_sandwich (a := Jl (τ, s))
        isUnit_one).continuousAt_fderiv one_ne_zero).tendsto.comp
        ((H.tendsto τ hτ s hs).prodMk_nhds (hM₂ τ s hs).1))
      (Gauge.tendsto_clm_prod (H.tendsto_fderiv τ hτ s hs)
        (Gauge.tendsto_clm_comp (hM₂ τ s hs).2 (tendsto_const_nhds
          (x := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))).congr' ?_ |>.trans_eq ?_
    · filter_upwards [Punctured.eventually_end hU] with q hq
      have hqD : q ∈ D := ⟨hq.1, hq.2.1, trivial⟩
      have hN : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ U ∈ 𝓝[D] q := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          ((hUo.preimage (continuous_snd.comp continuous_snd)).mem_nhds hq.2.2)] with y hy hy'
        exact ⟨hy.1, hy.2.1, hy'⟩
      have h2 : HasFDerivWithinAt (fun q : ℝ × ℝ × ℝ => M q.2)
          ((fderivWithin ℝ M strip q.2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) D q :=
        (hMd q.2 hq.2).hasFDerivWithinAt.comp q hasFDerivWithinAt_snd
          fun y hy => ⟨hy.2.1, trivial⟩
      refine (HasFDerivWithinAt.fderivWithin ?_ (Gauge.uniqueDiffOn_domain _ hqD)).symm
      have h3 : HasFDerivWithinAt (fun y : ℝ × ℝ × ℝ => μ (F y, M y.2)) _ D q :=
        (hμd (hMu q.2 hq.2)).comp_hasFDerivWithinAt (f := fun y : ℝ × ℝ × ℝ => (F y, M y.2)) q
          ((hF q hq).hasFDerivWithinAt.prodMk h2)
      exact h3.congr_of_eventuallyEq
        (eventually_of_mem hN fun y hy => hF' y hy) (hF' q hq)
    · simp [μ, D]
  · have h1 : Tendsto (fun w : ℝ × ℝ => ((1 : ℝ), w)) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l)
        (Gauge.endFilter 1 s l) :=
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds,
        Eventually.of_forall fun _ => right_mem_Icc.2 zero_le_one⟩).prodMk tendsto_id
    obtain ⟨hM0, hM1⟩ := hM s hs
    have hi : Tendsto (fun w => Ring.inverse (M w)) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 1) := by
      have := (NormedRing.inverse_continuousAt (1 : (RealLinearMaps d)ˣ)).tendsto.comp hM0
      simpa [Function.comp_def] using this
    have hd : ∀ v : ℝ × ℝ, Tendsto (fun w => fderivWithin ℝ M strip w v)
        ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0) := fun v => by
      simpa [Function.comp_def] using
        ((ContinuousLinearMap.apply ℝ (RealLinearMaps d) v).continuous.tendsto 0).comp hM1
    have h := hi.mul (((hd (1, 0)).add
      (((H.tendsto 1 (right_mem_Icc.2 zero_le_one) s hs).comp h1).mul (hd (0, 1)))).add
        ((H.tendsto_term s hs).mul hM0))
    simp only [one_mul, mul_one, mul_zero, zero_add, add_zero] at h
    refine h.congr' ?_
    filter_upwards [prod_mem_prod self_mem_nhdsWithin hU] with w hw
    exact (hA' w ⟨hw.1, hw.2⟩).symm

/-- **A framed strip in a changed frame** is a framed strip with the same ends. -/
theorem IsStripChange.isFramedStrip {K K' : ℝ × ℝ × ℝ → RealLinearMaps d}
    {B B' : ℝ × ℝ → RealLinearMaps d} {φp φm : Fin d → ℝ} {ψ : C → Fin d → ℝ}
    (hM : IsStripChange C M) (hC : IsSpaced C)
    (H : Punctured.IsFramedStrip C K B φp φm ψ) (h0 : ∀ x, K' (0, x) = Gauge.mulI d)
    (hK' : ∀ τ, ∀ x ∈ Punctured.puncturedStrip C,
      K' (τ, x) = Ring.inverse (M x) * K (τ, x) * M x)
    (hB' : ∀ x ∈ Punctured.puncturedStrip C, B' x = Ring.inverse (M x) *
      (fderivWithin ℝ M strip x (1, 0) + K (1, x) * fderivWithin ℝ M strip x (0, 1) +
        B x * M x)) :
    Punctured.IsFramedStrip C K' B' φp φm ψ := by
  set D := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  obtain ⟨R, hR⟩ := exists_puncturedStrip_far hC
  have hcancel : ∀ {x}, x ∈ Punctured.puncturedStrip C → ∀ u, M x (Ring.inverse (M x) u) = u :=
    fun hx u => DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hM.commute _ hx).1) u
  -- the ends
  have hend : ∀ (U : Set ℝ) (l : Filter ℝ), U ∈ l → IsOpen U →
      MapsTo id (Icc (0 : ℝ) 1 ×ˢ U) (Punctured.puncturedStrip C) → IsChangeEnd l M →
      ∀ φ, (∃ Jl, Punctured.IsTurnedEnd l φ K B Jl) →
        ∃ Jl, Punctured.IsTurnedEnd l φ K' B' Jl :=
    fun U l hU hUo hm hMl φ ⟨Jl, hJ⟩ => ⟨Jl, hMl.isTurnedEnd hJ hU hUo
      (fun w hw => (fderivWithin_endField hUo hw (hasFDerivAt_id w) hm hM.contDiffOn).1)
      (fun w hw => (hM.commute _ (hm hw)).1)
      (fun q hq => ((H.contDiffOn q ⟨hq.1, hm hq.2⟩).differentiableWithinAt
        (by simp)).mono_of_mem_nhdsWithin (by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
            ((hUo.preimage (continuous_snd.comp continuous_snd)).mem_nhds hq.2.2)] with y hy hy'
          exact ⟨hy.1, hm ⟨hy.2.1, hy'⟩⟩))
      (fun q hq => hK' q.1 q.2 (hm hq.2)) fun w hw => hB' w (hm hw)⟩
  refine
    { sq := fun τ hτ x hx v => ?_
      start := h0
      tamed := fun τ hτ x hx => ?_
      contDiffOn := ?_
      continuousOn_term := ?_
      top := hend (Ioi (max R 0)) atTop (Ioi_mem_atTop _) isOpen_Ioi
        (fun w hw => (hR w ⟨hw.1, trivial⟩).1
          ((le_max_left R 0).trans_lt (lt_of_lt_of_le hw.2 (le_abs_self _)))) hM.top _ H.top
      bot := hend (Iio (-max R 0)) atBot (Iio_mem_atBot _) isOpen_Iio
        (fun w hw => (hR w ⟨hw.1, trivial⟩).1
          ((le_max_left R 0).trans_lt (lt_of_lt_of_le (lt_neg.1 hw.2) (neg_le_abs _))))
        hM.bot _ H.bot
      corner := fun c => ?_ }
  · rw [hK' τ x hx]
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hcancel hx,
      H.sq τ hτ x hx, map_neg]
    exact congrArg Neg.neg (DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hM.commute x hx).1) v)
  · obtain ⟨b, hb, hbe⟩ := H.tamed τ hτ x hx
    refine ⟨b.bilinearComp (M x) (M x), fun v hv => ?_, fun he u w hu hw => ?_⟩
    · have hv' : M x v ≠ 0 := fun e => hv
        ((ContinuousLinearMap.isUnit_iff_bijective.1 (hM.commute x hx).1).1
          (e.trans (map_zero _).symm))
      have hI : M x (Complex.I • v) = Complex.I • M x v :=
        DFunLike.congr_fun (hM.commute x hx).2 v
      simpa [hI, hK' τ x hx, hcancel hx] using hb _ hv'
    · simpa [hM.edge x hx he] using hbe he u w hu hw
  · exact (((IndexBridge.contDiffOn_ringInverse hM.contDiffOn fun x hx =>
      (hM.commute x hx).1).comp contDiffOn_snd fun q hq => hq.2).mul H.contDiffOn).mul
        (hM.contDiffOn.comp contDiffOn_snd fun q hq => hq.2) |>.congr fun q hq => hK' q.1 q.2 hq.2
  · have hdM := hM.contDiffOn.continuousOn_fderivWithin
      (Punctured.uniqueDiffOn_puncturedStrip C) (by simp)
    refine ((IndexBridge.contDiffOn_ringInverse hM.contDiffOn fun x hx =>
      (hM.commute x hx).1).continuousOn.mul (((hdM.clm_apply
        (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).add
      ((H.contDiffOn.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx => ⟨right_mem_Icc.2 zero_le_one, hx⟩).mul
          (hdM.clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))))).add
        (H.continuousOn_term.mul hM.contDiffOn.continuousOn))).congr fun x hx => ?_
    rw [hB' x hx, fderivWithin_of_mem_nhdsWithin
      (show Punctured.puncturedStrip C ∈ 𝓝[strip] x from Punctured.puncturedStrip_mem_nhdsWithin hx)
      (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) x ⟨hx.1.1, trivial⟩)
      ((hM.contDiffOn x hx).differentiableWithinAt (by simp))]
    rfl
  · obtain ⟨Jl, hJ⟩ := H.corner c
    set W := holoMap (cornerInv (c : ℝ)) with hW
    have hm : MapsTo W (Icc (0 : ℝ) 1 ×ˢ Iio (-R)) (Punctured.puncturedStrip C) := fun w hw =>
      ((hR w ⟨hw.1, trivial⟩).2 c c.2 hw.2).1
    have hL := fun w (hw : w ∈ Icc (0 : ℝ) 1 ×ˢ Iio (-R)) =>
      ((hR w ⟨hw.1, trivial⟩).2 c c.2 hw.2).2
    refine ⟨Jl, (hM.corner c c.2).isTurnedEnd hJ (Iio_mem_atBot _) isOpen_Iio
      (fun w hw => (fderivWithin_endField isOpen_Iio hw (hL w hw) hm hM.contDiffOn).1)
      (fun w hw => (hM.commute _ (hm hw)).1) (fun q hq => ?_)
      (fun q hq => hK' q.1 _ (hm hq.2)) fun w hw => ?_⟩
    · have hN : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Iio (-R) ∈ 𝓝[D] q := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          ((isOpen_Iio.preimage (continuous_snd.comp continuous_snd)).mem_nhds hq.2.2)]
          with y hy hy'
        exact ⟨hy.1, hy.2.1, hy'⟩
      exact (DifferentiableWithinAt.comp (g := K) (f := fun q : ℝ × ℝ × ℝ => (q.1, W q.2))
        (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Iio (-R))
        (t := Icc (0 : ℝ) 1 ×ˢ Punctured.puncturedStrip C) q
        ((H.contDiffOn (q.1, W q.2) ⟨hq.1, hm hq.2⟩).differentiableWithinAt (by simp))
        (differentiableWithinAt_fst.prodMk ((hL q.2 hq.2).differentiableAt.comp q
          differentiableAt_snd).differentiableWithinAt)
        fun y hy => ⟨hy.1, hm hy.2⟩).mono_of_mem_nhdsWithin hN
    · have hx := hm hw
      set k := (cornerDeriv (c : ℝ) (equivRealProdCLM.symm (W w)))⁻¹
      obtain ⟨-, hD⟩ := fderivWithin_endField isOpen_Iio hw (hL w hw) hm hM.contDiffOn
      set Y := fderivWithin ℝ M strip (W w)
      have hsplit : ∀ p q : ℝ, Y (p, q) = p • Y (1, 0) + q • Y (0, 1) := fun p q => by
        rw [← map_smul, ← map_smul, ← map_add]; simp
      have hd1 : fderivWithin ℝ (fun w => M (W w)) strip w (1, 0) =
          k.re • Y (1, 0) + k.im • Y (0, 1) := by
        rw [hD, ← hsplit]
        simp [Y, k, W]
      have hd2 : fderivWithin ℝ (fun w => M (W w)) strip w (0, 1) =
          k.re • Y (0, 1) - k.im • Y (1, 0) := by
        rw [hD, ContinuousLinearMap.comp_apply]
        refine Eq.trans ?_ ((hsplit (-k.im) k.re).trans ?_)
        · simp [Y, k, W]
        · module
      show (Punctured.cornerFactor (K' (1, W w)) k).comp (B' (W w)) = _
      rw [hB' _ hx, hK' 1 _ hx, ← ContinuousLinearMap.mul_def,
        cornerFactor_conj (hM.commute _ hx).1, hd1, hd2, mul_add,
        cornerFactor_mul_add (H.sq 1 (right_mem_Icc.2 zero_le_one) _ hx), ← mul_assoc
          (Punctured.cornerFactor (K (1, W w)) k)]
      rfl

/-- **A change and its inverse change frames of sections.** -/
theorem IsStripChange.isScaledGauge (hM : IsStripChange C M) (hC : IsSpaced C) :
    Punctured.IsScaledGauge C M ∧ Punctured.IsScaledGauge C fun x => Ring.inverse (M x) := by
  obtain ⟨R, hR⟩ := exists_puncturedStrip_far hC
  have key : ∀ {N : ℝ × ℝ → RealLinearMaps d} {l : Filter ℝ} {U : Set ℝ}, IsChangeEnd l N →
      U ∈ l → (∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, DifferentiableWithinAt ℝ N strip w) →
      Punctured.HasFrameLimits l N := fun {N} {l} {U} hN hU hd =>
    ⟨fun s hs => eventually_of_mem (prod_mem_prod self_mem_nhdsWithin hU)
        fun w hw => ⟨⟨hw.1, trivial⟩, hd w hw⟩,
      fun s hs => ⟨1, isUnit_one, (hN s hs).1⟩, fun s hs => ⟨0, (hN s hs).2⟩⟩
  have hmain : ∀ {U : Set ℝ}, IsOpen U →
      MapsTo id (Icc (0 : ℝ) 1 ×ˢ U) (Punctured.puncturedStrip C) →
      ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, DifferentiableWithinAt ℝ M strip w := fun hUo hm w hw =>
    (fderivWithin_endField hUo hw (hasFDerivAt_id w) hm hM.contDiffOn).1
  refine Punctured.isScaledGauge_of_frameLimits hM.contDiffOn (fun x hx => (hM.commute x hx).1)
    (fun x hx he v => by simp [hM.edge x hx he])
    (key hM.top (Ioi_mem_atTop (max R 0)) (hmain isOpen_Ioi fun w hw => (hR w ⟨hw.1, trivial⟩).1
      ((le_max_left R 0).trans_lt (lt_of_lt_of_le hw.2 (le_abs_self _)))))
    (key hM.bot (Iio_mem_atBot (-max R 0)) (hmain isOpen_Iio fun w hw => (hR w ⟨hw.1, trivial⟩).1
      ((le_max_left R 0).trans_lt (lt_of_lt_of_le (lt_neg.1 hw.2) (neg_le_abs _)))))
    fun c hc => key (hM.corner c hc) (Iio_mem_atBot (-R)) fun w hw => (fderivWithin_endField
      isOpen_Iio hw ((hR w ⟨hw.1, trivial⟩).2 c hc hw.2).2
      (fun y hy => ((hR y ⟨hy.1, trivial⟩).2 c hc hy.2).1) hM.contDiffOn).1

end FloerTheory.RectangleSigns

end
