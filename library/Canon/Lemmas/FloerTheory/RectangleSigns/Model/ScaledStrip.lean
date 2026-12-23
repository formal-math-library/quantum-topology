/-
A framed strip scaled towards the constant structure.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEnds
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFramedIndex

/-!
# Scaling a framed strip

A framed strip `(K, B)` is joined to one with the structure `i` by the families `K (τ σ, ·)`.
Near a puncture the term of order zero is changed along the path so that, read in the coordinate
there, it stays that of `(K, B)`; so every member is a framed strip with the same ends.

## Main definitions

* `FloerTheory.RectangleSigns.scaledFamily`: the family scaled by `τ`.
* `FloerTheory.RectangleSigns.scaledTerm`: the term of order zero along the path.

## Main results

* `FloerTheory.RectangleSigns.scaledTerm_one`: at `τ = 1` it is the given term.
* `FloerTheory.RectangleSigns.isFramedStrip_scaled`: the members are framed strips.
-/

open Complex Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Gauge
open FloerAnalysis.TR
open scoped Real ContDiff Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {C : Finset ℝ}

/-- The map `(σ, x) ↦ (τ σ, x)`. -/
def scaleParam (τ : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (τ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The family `K` scaled by `τ`. -/
def scaledFamily (K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (τ : ℝ) (q : ℝ × ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  K (τ * q.1, q.2)

/-- At the puncture `c` this carries the term for the structure `K (1, ·)` to the one for
`K (τ, ·)` with the same term in the coordinate there. -/
def cornerShift (c : ℝ) (K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (τ : ℝ) (x : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (cornerFactor (K (τ, x)) (cornerDeriv c (equivRealProdCLM.symm x))).comp
    (cornerFactor (K (1, x)) (cornerDeriv c (equivRealProdCLM.symm x))⁻¹)

/-- The term of order zero along the scaling. -/
def scaledTerm (C : Finset ℝ) (K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (τ : ℝ) (x : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  mainCut core₀ C x • B x + ∑ c ∈ C, punctureCut core₀ c x • (cornerShift c K τ x).comp (B x)

/-- A point in the unit interval scaled by one stays there. -/
theorem scaleParam_mem {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    τ * σ ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hτ.1 hσ.1, mul_le_one₀ hτ.2 hσ.1 hσ.2⟩

/-- The scaling of the parameter respects the ends. -/
theorem tendsto_scaleParam {τ σ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (s : ℝ) (l : Filter ℝ) :
    Tendsto (scaleParam τ) (endFilter σ s l) (endFilter (τ * σ) s l) := by
  have h : Tendsto (fun a : ℝ => τ * a) (𝓝[Icc (0 : ℝ) 1] σ) (𝓝[Icc (0 : ℝ) 1] (τ * σ)) :=
    (continuous_const_mul τ).continuousWithinAt.tendsto_nhdsWithin fun a ha => scaleParam_mem hτ ha
  exact (h.comp tendsto_fst).prodMk tendsto_snd

/-- **A turned end stays turned under scaling** if the family is differentiable near the end. -/
theorem isTurnedEnd_scaled {l : Filter ℝ} {φ : Fin d → ℝ}
    {F : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {A A' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Jl : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsTurnedEnd l φ F A Jl) {U : Set ℝ}
    (hU : U ∈ l)
    (hF : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ U,
      DifferentiableWithinAt ℝ F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) q)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hA : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ U, A' x = A x) :
    IsTurnedEnd l φ (fun q => F (τ * q.1, q.2)) A' fun a => Jl (τ * a.1, a.2) := by
  set D := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  have hmap : MapsTo (scaleParam τ) D D := fun q hq => ⟨scaleParam_mem hτ hq.1, hq.2⟩
  have hchain : ∀ {G : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {q : ℝ × ℝ × ℝ}, q ∈ D →
      DifferentiableWithinAt ℝ G D (scaleParam τ q) →
      fderivWithin ℝ (fun z => G (τ * z.1, z.2)) D q =
        (fderivWithin ℝ G D (scaleParam τ q)).comp (scaleParam τ) := fun {G} {q} hq hG => by
    refine (fderivWithin_comp q hG (scaleParam τ).differentiableAt.differentiableWithinAt hmap
      (uniqueDiffOn_domain q hq)).trans ?_
    rw [ContinuousLinearMap.fderivWithin _ (uniqueDiffOn_domain q hq)]
  refine ⟨⟨fun σ hσ s hs t v => h.tamed.sq _ (scaleParam_mem hτ hσ) s hs t v,
    fun s hs t v => ?_, fun σ hσ s hs t => h.tamed.tamed _ (scaleParam_mem hτ hσ) s hs t⟩,
    h.smooth.comp (scaleParam τ).contDiff.contDiffOn hmap,
    fun σ hσ => h.turned _ (scaleParam_mem hτ hσ),
    fun σ hσ s hs => (h.tendsto _ (scaleParam_mem hτ hσ) s hs).comp (tendsto_scaleParam hτ s l),
    fun σ hσ s hs => ?_, fun s hs => (h.tendsto_term s hs).congr' ?_⟩
  · show Jl (τ * 0, s) v = _
    rw [mul_zero]
    exact h.tamed.start s hs t v
  · rw [hchain (G := fun q => Jl (q.1, q.2.1)) (q := (σ, s, 0)) ⟨hσ, hs, trivial⟩
      (h.smooth.differentiableOn (by simp) _ ⟨scaleParam_mem hτ hσ, hs, trivial⟩)]
    refine (tendsto_clm_comp ((h.tendsto_fderiv _ (scaleParam_mem hτ hσ) s hs).comp
      (tendsto_scaleParam hτ s l)) tendsto_const_nhds).congr' ?_
    filter_upwards [eventually_end hU] with q hq
    exact (hchain ⟨hq.1, hq.2.1, trivial⟩ (hF _ ⟨scaleParam_mem hτ hq.1, hq.2⟩)).symm
  · filter_upwards [prod_mem_prod self_mem_nhdsWithin hU] with x hx
    exact (hA x ⟨hx.1, hx.2⟩).symm

/-- The derivative of the coordinate at a puncture is not zero on the punctured strip. -/
theorem cornerDeriv_ne_zero {c : ℝ} (hc : c ∈ C) {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C) :
    cornerDeriv c (equivRealProdCLM.symm x) ≠ 0 :=
  div_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.2 fun e => hx.2 c hc (by simp [cornerSize, ← e]))

/-- The derivative of the coordinate at a puncture is continuous on the punctured strip. -/
theorem continuousOn_cornerDeriv {c : ℝ} (hc : c ∈ C) :
    ContinuousOn (fun x => cornerDeriv c (equivRealProdCLM.symm x)) (puncturedStrip C) := by
  have hE : Continuous fun x : ℝ × ℝ => cornerExp c (equivRealProdCLM.symm x) := by
    simp only [cornerExp]
    fun_prop
  exact hE.continuousOn.div (continuousOn_const.sub hE.continuousOn) fun x hx =>
    sub_ne_zero.2 fun e => hx.2 c hc (by simp [cornerSize, ← e])

variable {K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {φp φm : Fin d → ℝ} {ψ : C → Fin d → ℝ}
  (hK : IsFramedStrip C K B φp φm ψ)
include hK

/-- At parameter one nothing is changed at a puncture. -/
theorem cornerShift_one {c : ℝ} (hc : c ∈ C) {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C) :
    cornerShift c K 1 x = ContinuousLinearMap.id ℝ (Fin d → ℂ) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [cornerShift, ContinuousLinearMap.comp_apply,
    cornerFactor_cornerFactor (hK.sq 1 (right_mem_Icc.2 zero_le_one) x hx),
    mul_inv_cancel₀ (cornerDeriv_ne_zero hc hx)]
  simp [cornerFactor_apply]

/-- **At parameter one the term is the given one.** -/
theorem scaledTerm_one {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C) :
    scaledTerm C K B 1 x = B x := by
  rw [scaledTerm, Finset.sum_congr rfl fun c hc => by rw [cornerShift_one hK hc hx]]
  simp only [ContinuousLinearMap.id_comp]
  rw [← Finset.sum_smul]
  refine (add_smul (mainCut core₀ C x) _ (B x)).symm.trans ?_
  rw [mainCut, sub_add_cancel]
  exact one_smul ℝ (B x)

/-- The structure is continuous on the punctured strip at every parameter. -/
theorem continuousOn_slice {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun x => K (τ, x)) (puncturedStrip C) :=
  hK.contDiffOn.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨hτ, hx⟩

/-- The terms along the scaling are continuous up to the edges. -/
theorem continuousOn_scaledTerm {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (scaledTerm C K B τ) (puncturedStrip C) := by
  have hfac : ∀ {σ : ℝ}, σ ∈ Icc (0 : ℝ) 1 → ∀ {k : ℝ × ℝ → ℂ},
      ContinuousOn k (puncturedStrip C) →
      ContinuousOn (fun x => cornerFactor (K (σ, x)) (k x)) (puncturedStrip C) :=
    fun {σ} hσ {k} hk => by
      simp only [cornerFactor]
      exact ((continuous_re.comp_continuousOn hk).smul continuousOn_const).sub
        ((continuous_im.comp_continuousOn hk).smul (continuousOn_slice hK hσ))
  refine ((contDiff_mainCut (contDiff_profile _ _) C).continuous.continuousOn.smul
    hK.continuousOn_term).add (continuousOn_finsetSum C fun c hc => ?_)
  have hd := continuousOn_cornerDeriv (C := C) hc
  exact (contDiff_punctureCut (contDiff_profile _ _) c).continuous.continuousOn.smul
    (((hfac hτ hd).clm_comp (hfac (right_mem_Icc.2 zero_le_one)
      (hd.inv₀ fun x hx => cornerDeriv_ne_zero hc hx))).clm_comp hK.continuousOn_term)

omit hK in
/-- Away from the punctures the term is not changed. -/
theorem scaledTerm_of_far {τ : ℝ} {x : ℝ × ℝ}
    (hx : ∀ c ∈ C, 1 / 256 ≤ cornerSize c (equivRealProdCLM.symm x)) :
    scaledTerm C K B τ x = B x := by
  have h0 : ∀ c ∈ C, punctureCut core₀ c x = 0 := fun c hc =>
    profile_of_ge (by norm_num) (hx c hc)
  rw [scaledTerm, mainCut_core₀ hx, one_smul, Finset.sum_eq_zero fun c hc => by
    rw [h0 c hc]; exact zero_smul ℝ ((cornerShift c K τ x).comp (B x)), add_zero]

omit hK in
/-- Near the puncture `c` the term is the changed one there. -/
theorem scaledTerm_of_near (hC : IsSpaced C) {c : ℝ} (hc : c ∈ C) (τ : ℝ) {x : ℝ × ℝ}
    (hx : cornerSize c (equivRealProdCLM.symm x) < 1 / 256) :
    scaledTerm C K B τ x =
      mainCut core₀ C x • B x + punctureCut core₀ c x • (cornerShift c K τ x).comp (B x) := by
  rw [scaledTerm, Finset.sum_eq_single_of_mem c hc]
  intro e he hne
  rw [show punctureCut core₀ e x = 0 from profile_of_ge (by norm_num)
    (le_trans (by norm_num) (hC.le_cornerSize hc he hne.symm (hx.trans (by norm_num))))]
  exact zero_smul ℝ ((cornerShift e K τ x).comp (B x))

/-- Deep at a puncture the term read in the coordinate there is not changed. -/
theorem cornerPullTerm_scaled (hC : IsSpaced C) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {c : ℝ}
    (hc : c ∈ C) {w : ℝ × ℝ} (hw : w.1 ∈ Icc (0 : ℝ) 1)
    (he : Real.exp (2 * π * w.2) < 1 / 512) :
    cornerPullTerm c (scaledFamily K τ) (scaledTerm C K B τ) w = cornerPullTerm c K B w := by
  have hneg : w.2 < 0 := by
    have h := he.trans (by norm_num : (1 / 512 : ℝ) < 1)
    rw [Real.exp_lt_one_iff] at h
    nlinarith [Real.pi_pos]
  obtain ⟨-, -, hsz, -⟩ := cornerInv_below c hw hneg
  have hx := cornerInv_mem_puncturedStrip hC hc hw (he.trans (by norm_num))
  have hsum := hC.sum_punctureCut (P := core₀) (b := 1 / 256) (by norm_num)
    (fun y hy => profile_of_ge (by norm_num) hy) hc
    (x := holoMap (cornerInv c) w) (by rw [hsz]; exact he.trans (by norm_num))
  have hone : punctureCut core₀ c (holoMap (cornerInv c) w) = 1 :=
    profile_of_le (by norm_num) (by rw [hsz]; exact he.le)
  have hτx := hK.sq τ hτ _ hx
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [cornerPullTerm, ContinuousLinearMap.comp_apply, scaledFamily, mul_one]
  rw [scaledTerm_of_near hC hc τ (by rw [hsz]; exact he.trans (by norm_num)), mainCut, hsum,
    hone, sub_self]
  simp only [add_apply, smul_apply, zero_smul, one_smul, zero_add, cornerShift,
    ContinuousLinearMap.comp_apply]
  rw [cornerFactor_cornerFactor hτx, inv_mul_cancel₀ (cornerDeriv_ne_zero hc hx)]
  simp [cornerFactor_apply]

/-- The family is differentiable on the strip at the points of the punctured strip. -/
theorem differentiableWithinAt_family {q : ℝ × ℝ × ℝ} (hq : q.1 ∈ Icc (0 : ℝ) 1)
    (hx : q.2 ∈ puncturedStrip C) :
    DifferentiableWithinAt ℝ K (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) q :=
  ((hK.contDiffOn _ ⟨hq, hx⟩).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin (by
    rw [show q = (q.1, q.2) from rfl, nhdsWithin_prod_eq]
    exact prod_mem_prod self_mem_nhdsWithin (Punctured.puncturedStrip_mem_nhdsWithin hx))

/-- **The scaled framed strips.** -/
theorem isFramedStrip_scaled (hC : IsSpaced C) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsFramedStrip C (scaledFamily K τ) (scaledTerm C K B τ) φp φm ψ := by
  obtain ⟨R, hR⟩ := exists_far C
  obtain ⟨R', hR'1, hR'⟩ := exists_heightBound C
  have hfar : ∀ x : ℝ × ℝ, R' < |x.2| → scaledTerm C K B τ x = B x := fun x hx =>
    scaledTerm_of_far fun c hc => le_trans (by norm_num : (1 / 256 : ℝ) ≤ 1 / 4)
      (not_lt.1 fun h => hx.not_ge (abs_le_of_cornerSize_lt (hR' c hc) h))
  refine ⟨fun σ hσ => hK.sq _ (scaleParam_mem hτ hσ), fun x => ?_,
    fun σ hσ => hK.tamed _ (scaleParam_mem hτ hσ), ?_, continuousOn_scaledTerm hK hτ, ?_, ?_,
    fun c => ?_⟩
  · show K (τ * 0, x) = _
    rw [mul_zero, hK.start]
  · exact hK.contDiffOn.comp (scaleParam τ).contDiff.contDiffOn
      fun q hq => ⟨scaleParam_mem hτ hq.1, hq.2⟩
  · obtain ⟨Jl, hJ⟩ := hK.top
    refine ⟨_, isTurnedEnd_scaled hJ (U := Ioi (max R R')) (Ioi_mem_atTop _) (fun q hq => ?_) hτ
      fun x hx => hfar x ?_⟩
    · exact differentiableWithinAt_family hK hq.1
        (hR _ hq.2.1 (((le_max_left _ _).trans_lt hq.2.2).trans_le (le_abs_self _))).1
    · exact ((le_max_right _ _).trans_lt hx.2).trans_le (le_abs_self _)
  · obtain ⟨Jl, hJ⟩ := hK.bot
    refine ⟨_, isTurnedEnd_scaled hJ (U := Iio (-(max R R'))) (Iio_mem_atBot _) (fun q hq => ?_) hτ
      fun x hx => hfar x ?_⟩
    · exact differentiableWithinAt_family hK hq.1
        (hR _ hq.2.1 (((le_max_left _ _).trans_lt (lt_neg.1 hq.2.2)).trans_le (neg_le_abs _))).1
    · exact ((le_max_right _ _).trans_lt (lt_neg.1 hx.2)).trans_le (neg_le_abs _)
  · obtain ⟨Jl, hJ⟩ := hK.corner c
    obtain ⟨D, hD⟩ := exists_depth (ε := 1 / 1024) (by norm_num)
    refine ⟨_, isTurnedEnd_scaled (A' := cornerPullTerm c (scaledFamily K τ) (scaledTerm C K B τ))
      hJ (U := Iio D) (Iio_mem_atBot _) (fun q hq => ?_) hτ fun x hx =>
        cornerPullTerm_scaled hK hC hτ c.2 hx.1 ((hD _ hx.2).trans_lt (by norm_num))⟩
    have he := (hD _ hq.2.2).trans_lt (by norm_num : (1 / 1024 : ℝ) < 1 / 12)
    have hneg : q.2.2 < 0 := by
      have h := he.trans (by norm_num : (1 / 12 : ℝ) < 1)
      rw [Real.exp_lt_one_iff] at h
      nlinarith [Real.pi_pos]
    obtain ⟨-, -, -, -, hd, -⟩ := cornerInv_below (c : ℝ) hq.2.1 hneg
    have hmem : holoMap (cornerInv (c : ℝ)) q.2 ∈ puncturedStrip C :=
      cornerInv_mem_puncturedStrip hC c.2 hq.2.1 he
    have hKd : DifferentiableWithinAt ℝ K (Icc (0 : ℝ) 1 ×ˢ puncturedStrip C)
        (q.1, holoMap (cornerInv (c : ℝ)) q.2) :=
      (hK.contDiffOn (q.1, holoMap (cornerInv (c : ℝ)) q.2)
        ⟨hq.1, hmem⟩).differentiableWithinAt (by simp)
    refine DifferentiableWithinAt.comp (g := K)
      (f := fun z : ℝ × ℝ × ℝ => (z.1, holoMap (cornerInv (c : ℝ)) z.2))
      (t := Icc (0 : ℝ) 1 ×ˢ puncturedStrip C) q
      hKd
      (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ {t | Real.exp (2 * π * t) < 1 / 12})
      (differentiableWithinAt_fst.prodMk (((hd.differentiableAt (by simp)).comp q
        differentiableAt_snd).differentiableWithinAt)) ?_ |>.mono_of_mem_nhdsWithin ?_
    · exact fun z hz => ⟨hz.1, cornerInv_mem_puncturedStrip hC c.2 hz.2.1 hz.2.2⟩
    · filter_upwards [inter_mem_nhdsWithin (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ)
        ((isOpen_lt (by fun_prop) continuous_const :
          IsOpen {z : ℝ × ℝ × ℝ | Real.exp (2 * π * z.2.2) < 1 / 12}).mem_nhds he)] with z hz
      exact ⟨hz.1.1, hz.1.2.1, hz.2⟩

end FloerTheory.RectangleSigns
