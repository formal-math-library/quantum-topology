/-
The points of the band at the dual height that follow a band at a height under the turn.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.ColumnIdentity
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Shift

/-!
# The turn between two bands

The band at the height `k` with the translation `τ`, turned, is the band at the dual height with
the translation `δ τ = dualHeight (k + τ) - dualHeight k`: a point `z` of the first goes to a point
`θ (τ, z)` of the second, conformally up to the two speeds.  At `τ = 0` this point is the turned
point and its velocity is the derivative of the turn at the displacement `turnShift`.

## Main definitions

* `FloerTheory.RectangleSigns.turnedTranslation`: the translation at the dual height.
* `FloerTheory.RectangleSigns.turnedBandPoint`: the point of the band at the height, turned.

## Main results

* `FloerTheory.RectangleSigns.exists_turnBandPath`: **the points and their properties**.
-/

open Complex Set Filter HeegaardFloer FloerAnalysis
open FloerAnalysis.Punctured (openStrip_subset_puncturedStrip)
open scoped Real Topology ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

/-- The translation at the dual height. -/
def turnedTranslation (k τ : ℝ) : ℝ :=
  dualHeight (k + τ) - dualHeight k

/-- The point `z` of the band at the height `k` with the translation `τ`, turned. -/
def turnedBandPoint (k : ℝ) (q : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  holoMap (turnStrip k) (bandPoint k q.1 q.2 + (0, -q.1))

variable {k : ℝ} {x : ℝ × ℝ}

/-- No translation goes to none. -/
@[simp]
theorem turnedTranslation_zero : turnedTranslation k 0 = 0 := by simp [turnedTranslation]

/-- Its rate. -/
theorem hasDerivAt_turnedTranslation (hk : 0 < k) :
    HasDerivAt (turnedTranslation k) (-turnRate k) 0 := by
  unfold turnedTranslation
  simpa using
    (((add_zero k).symm ▸ hasDerivAt_dualHeight hk : HasDerivAt dualHeight (-turnRate k) (k + 0)
      ).comp_const_add k 0).sub_const (dualHeight k)

/-- The translation is smooth. -/
theorem contDiffAt_turnedTranslation (hk : 0 < k) : ContDiffAt ℝ ∞ (turnedTranslation k) 0 :=
  ((contDiffOn_dualHeight.contDiffAt (Ioi_mem_nhds (by simpa using hk))).comp 0
    (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const

/-- The moved point keeps the open strip. -/
theorem add_bandPoint_mem {z : ℝ × ℝ} (hz : z ∈ openStrip) (τ : ℝ) :
    bandPoint k τ z + (0, -τ) ∈ openStrip := by
  obtain ⟨h1, -⟩ := hz
  exact ⟨by simpa [bandPoint] using h1, mem_univ _⟩

/-- The turn keeps the open strip. -/
theorem holoMap_turnStrip_mem {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    holoMap (turnStrip k) z ∈ openStrip := by
  have h : equivRealProdCLM.symm z ∈ complexStrip := by
    simpa [complexStrip, equivRealProdCLM_symm_apply, openStrip] using hz.1
  have h' := mapsTo_turnStrip (k := k) h
  exact ⟨by simpa [holoMap, complexStrip, equivRealProdCLM_apply] using h', mem_univ _⟩

/-- The turn is smooth inside. -/
theorem contDiffAt_holoMap_turnStrip {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    ContDiffAt ℝ ∞ (holoMap (turnStrip k)) z := by
  have hs : equivRealProdCLM.symm z ∈ complexStrip := by
    simpa [complexStrip, equivRealProdCLM_symm_apply, openStrip] using hz.1
  have h : ContDiffAt ℂ ∞ (turnStrip k) (equivRealProdCLM.symm z) :=
    (DifferentiableOn.contDiffOn (fun w hw =>
      (hasDerivAt_turnStrip hw).differentiableAt.differentiableWithinAt)
      isOpen_complexStrip).contDiffAt (isOpen_complexStrip.mem_nhds hs)
  exact equivRealProdCLM.contDiff.contDiffAt.comp z
    ((h.restrict_scalars ℝ).comp z equivRealProdCLM.symm.contDiff.contDiffAt)

/-- The turned point is smooth. -/
theorem contDiffAt_turnedBandPoint {q : ℝ × (ℝ × ℝ)} (hq : q.2 ∈ openStrip) :
    ContDiffAt ℝ ∞ (turnedBandPoint k) q := by
  have h : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => bandPoint k q.1 q.2 + (0, -q.1) :=
    (contDiff_bandPoint k).add (contDiff_const.prodMk contDiff_fst.neg)
  exact (contDiffAt_holoMap_turnStrip (add_bandPoint_mem hq q.1)).comp q h.contDiffAt

/-- The derivatives of the moved point and of its turn. -/
theorem hasFDerivAt_turnedBandPoint {z : ℝ × ℝ} (hz : z ∈ openStrip) (τ : ℝ) :
    HasFDerivAt (fun z => turnedBandPoint k (τ, z))
      ((planeMul (turnDeriv k (equivRealProdCLM.symm (bandPoint k τ z + (0, -τ))))).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (bandSpeed k τ z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ))) z := by
  have hs : equivRealProdCLM.symm (bandPoint k τ z + (0, -τ)) ∈ complexStrip := by
    simpa [complexStrip, equivRealProdCLM_symm_apply, openStrip] using
      (add_bandPoint_mem (k := k) hz τ).1
  have hw : HasDerivAt (rectangleBandWeight k) (deriv (rectangleBandWeight k) z.2) z.2 :=
    (contDiff_bandWeight.differentiable (by simp) z.2).hasDerivAt
  have h : HasFDerivAt (fun z : ℝ × ℝ => bandPoint k τ z + (0, -τ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (bandSpeed k τ z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
    have hc : HasFDerivAt (fun z : ℝ × ℝ => rectangleBandWeight k z.2) _ z :=
      HasDerivAt.comp_hasFDerivAt (f := Prod.snd) (f' := ContinuousLinearMap.snd ℝ ℝ ℝ) z hw
        hasFDerivAt_snd
    refine (((hasFDerivAt_fst (p := z)).prodMk
      ((hasFDerivAt_snd (p := z)).add (hc.const_mul τ))).add_const (((0 : ℝ), -τ))).congr_fderiv ?_
    ext <;> simp [bandSpeed]
  exact (hasFDerivAt_holoMap (hasDerivAt_turnStrip hs)).comp z h

/-- Translations in the height move along the turn. -/
theorem holoMap_turnStrip_add {z : ℝ × ℝ} (τ : ℝ) :
    holoMap (turnStrip (k + τ)) z = holoMap (turnStrip k) (z + (0, -τ)) := by
  simp only [holoMap, turnStrip]
  refine congrArg (fun w => equivRealProdCLM (cornerInv 0 w)) ?_
  simp [equivRealProdCLM_symm_apply]
  ring

/-- **The points of the band at the dual height that follow the turned band.** -/
theorem exists_turnBandPath (hk : 0 < k) (hx : x ∈ openStrip) :
    ∃ θ : ℝ × (ℝ × ℝ) → ℝ × ℝ, ContDiffAt ℝ ∞ θ (0, x) ∧
      (∀ᶠ z in 𝓝 x, θ (0, z) = holoMap (turnStrip k) z ∧
        HasDerivAt (fun τ => θ (τ, z))
          (planeMul (turnDeriv k (equivRealProdCLM.symm z)) (turnShift k z)) 0) ∧
      (∀ᶠ q in 𝓝 ((0 : ℝ), x), IsBandMove (bandSpeed k q.1 q.2.2)
          (bandSpeed (dualHeight k) (turnedTranslation k q.1) (θ q).2)
          (turnDeriv k (equivRealProdCLM.symm (bandPoint k q.1 q.2 + (0, -q.1))))
          (fderiv ℝ (fun z => θ (q.1, z)) q.2)) ∧
      ∀ᶠ q in 𝓝 ((0 : ℝ), x), ∀ {α : Type*} (J : ℝ × ℂ → α),
        turnedFamily J (rectanglePoint k q.1 q.2) =
          J (rectanglePoint (dualHeight k) (turnedTranslation k q.1) (θ q)) := by
  set h := dualHeight k
  set y := holoMap (turnStrip k) x with hy_def
  set Θ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun q => (q.1, bandPoint h q.1 q.2) with hΘ
  have hΘc : ContDiff ℝ ∞ Θ := contDiff_fst.prodMk (contDiff_bandPoint h)
  set w₀ := rectangleBandWeight h y.2
  let e : (ℝ × (ℝ × ℝ)) ≃L[ℝ] ℝ × (ℝ × ℝ) := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) +
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight ((0 : ℝ), w₀)))
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) -
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight ((0 : ℝ), w₀)))
    (fun q => by simp) (fun q => by simp)
  have he : HasFDerivAt Θ (e : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × (ℝ × ℝ)) (0, y) := by
    have hw : HasDerivAt (rectangleBandWeight h) (deriv (rectangleBandWeight h) y.2) y.2 :=
      (contDiff_bandWeight.differentiable (by simp) y.2).hasDerivAt
    have hc : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => rectangleBandWeight h q.2.2) _ ((0 : ℝ), y) :=
      HasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × (ℝ × ℝ) => q.2.2) ((0 : ℝ), y) hw
        ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := ((0 : ℝ), y))).snd)
    refine ((hasFDerivAt_fst (p := ((0 : ℝ), y))).prodMk
      (((hasFDerivAt_snd (p := ((0 : ℝ), y))).fst).prodMk
        (((hasFDerivAt_snd (p := ((0 : ℝ), y))).snd).add
          ((hasFDerivAt_fst (p := ((0 : ℝ), y))).mul hc)))).congr_fderiv ?_
    ext <;> simp [e, w₀]
  have hΘat : ContDiffAt ℝ ∞ Θ (0, y) := hΘc.contDiffAt
  set inv := hΘat.localInverse he (by simp) with hinv
  have hinvc : ContDiffAt ℝ ∞ inv (0, y) := by
    have := hΘat.to_localInverse he (by simp)
    simpa [hΘ, bandPoint] using this
  have hinv0 : inv (0, y) = (0, y) := by
    have := hΘat.localInverse_apply_image he (by simp)
    simpa [hΘ, bandPoint, inv] using this
  have hright : ∀ᶠ q in 𝓝 ((0 : ℝ), y), Θ (inv q) = q := by
    have h := (hΘat.hasStrictFDerivAt' he (by simp)).eventually_right_inverse
    simpa [hΘ, bandPoint, hinv, ContDiffAt.localInverse] using h
  set ι : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) :=
    fun q => (turnedTranslation k q.1, turnedBandPoint k q) with hι
  have hι0 : ι (0, x) = (0, y) := by simp [hι, turnedBandPoint, hy_def, bandPoint]
  have hιc : ContDiffAt ℝ ∞ ι (0, x) :=
    ((contDiffAt_turnedTranslation hk).comp (f := Prod.fst) ((0 : ℝ), x) contDiffAt_fst).prodMk
      (contDiffAt_turnedBandPoint hx)
  set θ : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q => (inv (ι q)).2 with hθdef
  have hθc : ContDiffAt ℝ ∞ θ (0, x) :=
    contDiffAt_snd.comp ((0 : ℝ), x) ((hι0.symm ▸ hinvc).comp ((0 : ℝ), x) hιc)
  have hkey : ∀ᶠ q in 𝓝 ((0 : ℝ), x), q.2 ∈ openStrip ∧ DifferentiableAt ℝ θ q ∧
      bandPoint h (turnedTranslation k q.1) (θ q) = turnedBandPoint k q := by
    filter_upwards [continuousAt_snd.eventually_mem (isOpen_openStrip.mem_nhds hx),
      (hθc.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)).eventually (by decide),
      hιc.continuousAt.eventually (hι0.symm ▸ hright)] with q h₁ h₂ h₃
    have h4 : (inv (ι q)).1 = turnedTranslation k q.1 := congrArg Prod.fst h₃
    refine ⟨h₁, h₂.differentiableAt one_ne_zero, ?_⟩
    rw [← h4]
    exact congrArg Prod.snd h₃
  have htoz : Tendsto (fun z : ℝ × ℝ => ((0 : ℝ), z)) (𝓝 x) (𝓝 (0, x)) :=
    (Continuous.prodMk_right (0 : ℝ)).tendsto x
  have hfst : ∀ {δ : ℝ} {p : ℝ × ℝ}, (bandPoint h δ p).1 = p.1 := fun {_ _} => rfl
  refine ⟨θ, hθc, ?_, ?_, ?_⟩
  · filter_upwards [htoz.eventually hkey, htoz.eventually hkey.eventually_nhds]
      with z ⟨hz, hd, hb⟩ hev
    have h0 : θ (0, z) = holoMap (turnStrip k) z := by
      simpa [turnedBandPoint, bandPoint, Prod.mk_zero_zero] using hb
    refine ⟨h0, ?_⟩
    have hdθ := (HasFDerivAt.comp_hasDerivAt (l := θ) (f := fun τ : ℝ => (τ, z)) 0 hd.hasFDerivAt
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z)))
    set v := fderiv ℝ θ (0, z) ((1 : ℝ), (0 : ℝ × ℝ))
    change HasDerivAt (fun τ => θ (τ, z)) v 0 at hdθ
    have hs : equivRealProdCLM.symm z ∈ complexStrip := by
      simpa [complexStrip, equivRealProdCLM_symm_apply, openStrip] using hz.1
    have hw : HasDerivAt (rectangleBandWeight h)
        (deriv (rectangleBandWeight h) (θ (0, z)).2) (θ (0, z)).2 :=
      (contDiff_bandWeight.differentiable (by simp) _).hasDerivAt
    have hl : HasDerivAt (fun τ => bandPoint h (turnedTranslation k τ) (θ (τ, z)))
        (v + (0, -turnRate k * rectangleBandWeight h (θ (0, z)).2)) 0 := by
      have h₁ : HasDerivAt (fun τ => (θ (τ, z)).1) v.1 0 :=
        HasFDerivAt.comp_hasDerivAt (l := Prod.fst) 0
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)) hdθ
      have h₂ : HasDerivAt (fun τ => (θ (τ, z)).2) v.2 0 :=
        HasFDerivAt.comp_hasDerivAt (l := Prod.snd) 0
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)) hdθ
      refine (h₁.prodMk (h₂.add ((hasDerivAt_turnedTranslation hk).mul
        (hw.comp_of_eq 0 h₂ rfl)))).congr_deriv ?_
      ext <;> simp
    have hr : HasDerivAt (fun τ => turnedBandPoint k (τ, z))
        (planeMul (turnDeriv k (equivRealProdCLM.symm z))
          (0, rectangleBandWeight k z.2 - 1)) 0 := by
      have hm : HasDerivAt (fun τ : ℝ => bandPoint k τ z + (0, -τ))
          ((0 : ℝ), rectangleBandWeight k z.2 - 1) 0 := by
        refine (((hasDerivAt_const (0 : ℝ) z.1).prodMk
          (((hasDerivAt_id (0 : ℝ)).mul_const (rectangleBandWeight k z.2)).const_add z.2)).add
            ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)).neg)).congr_deriv ?_
        ext <;> simp; ring
      exact (hasFDerivAt_holoMap (hasDerivAt_turnStrip hs)).comp_hasDerivAt_of_eq 0 hm
        (by simp [bandPoint])
    have heq := (hl.congr_of_eventuallyEq
      (((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).eventually hev |>.mono
        fun τ hτ => hτ.2.2.symm)).unique hr
    have hv : v = planeMul (turnDeriv k (equivRealProdCLM.symm z)) (turnShift k z) := by
      have hE : cornerExp k (equivRealProdCLM.symm z) ≠ 1 :=
        sub_ne_zero.1 (cornerExp_sub_one_ne_zero hs)
      have hne : turnDeriv k (equivRealProdCLM.symm z) ≠ 0 := by
        rw [turnDeriv_eq_inv hE]
        exact inv_ne_zero (sub_ne_zero.2 hE)
      have hmul : ∀ u : ℝ × ℝ, planeMul (turnDeriv k (equivRealProdCLM.symm z))
          (planeMul (turnDeriv k (equivRealProdCLM.symm z))⁻¹ u) = u := fun u => by
        refine equivRealProdCLM.symm.injective ?_
        simp only [planeMul, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.symm_apply_apply]
        rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply,
          smul_eq_mul, smul_eq_mul, inv_mul_cancel_right₀ hne]
      rw [turnShift_eq hE, map_add, map_smul, hmul, ← heq, h0]
      ext <;> simp [h]
    exact hv ▸ hdθ
  · filter_upwards [hkey, hkey.eventually_nhds,
      continuousAt_fst.eventually ((hasDerivAt_turnedTranslation hk).continuousAt.eventually_mem
        ((isOpen_Ioo (a := -bandRadius h) (b := bandRadius h)).mem_nhds
          (by simp [bandRadius_pos (dualHeight_pos hk), h])))]
      with ⟨τ, x⟩ ⟨hz, hd, _⟩ hev hδ
    have hsp : bandSpeed h (turnedTranslation k τ) (θ (τ, x)).2 ≠ 0 :=
      (show (0 : ℝ) < _ from lt_of_lt_of_le (by norm_num)
        (half_le_bandSpeed (dualHeight_pos hk) (abs_lt.2 hδ) _)).ne'
    have hdθ : HasFDerivAt (fun z => θ (τ, z)) (fderiv ℝ (fun z => θ (τ, z)) x) x :=
      (DifferentiableAt.comp (g := θ) (f := fun z : ℝ × ℝ => (τ, z)) x hd
        ((differentiableAt_const τ).prodMk differentiableAt_id)).hasFDerivAt
    set M := fderiv ℝ (fun z => θ (τ, z)) x
    set δ := turnedTranslation k τ
    set s := bandSpeed h δ (θ (τ, x)).2 with hs
    have hw : HasDerivAt (rectangleBandWeight h)
        (deriv (rectangleBandWeight h) (θ (τ, x)).2) (θ (τ, x)).2 :=
      (contDiff_bandWeight.differentiable (by simp) _).hasDerivAt
    have hl : HasFDerivAt (fun z => bandPoint h δ (θ (τ, z)))
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (s • ContinuousLinearMap.snd ℝ ℝ ℝ)).comp M) x := by
      refine (hdθ.fst.prodMk (hdθ.snd.add
        ((HasDerivAt.comp_hasFDerivAt (f := fun z => (θ (τ, z)).2) x hw hdθ.snd).const_mul δ))
          ).congr_fderiv ?_
      ext <;> simp [hs, bandSpeed] <;> ring
    have heq := (hl.congr_of_eventuallyEq
      (((Continuous.prodMk_right τ).tendsto x).eventually hev |>.mono
        fun z hz => hz.2.2.symm)).unique (hasFDerivAt_turnedBandPoint hz τ)
    have hM : ∀ v, ((M v).1, s * (M v).2) = planeMul (turnDeriv k (equivRealProdCLM.symm
        (bandPoint k τ x + (0, -τ)))) (v.1, bandSpeed k τ x.2 * v.2) := fun v => by
      simpa using congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ × ℝ => T v) heq
    have h₁ := hM (1, 0)
    have h₂ := hM (0, 1)
    simp only [planeMul_apply, Prod.mk.injEq, mul_zero, mul_one, one_mul, zero_mul, sub_zero,
      zero_sub, add_zero, zero_add] at h₁ h₂
    refine ⟨Prod.ext h₁.1 ?_, Prod.ext (h₂.1.trans (by ring)) ?_⟩
    · show _ = s⁻¹ * _
      rw [← h₁.2, inv_mul_cancel_left₀ hsp]
    · show _ = bandSpeed k τ x.2 * (s⁻¹ * _)
      rw [← inv_mul_cancel_left₀ hsp (M (0, 1)).2, h₂.2]
      ring
  · filter_upwards [hkey,
      (continuous_const.add continuous_fst).continuousAt.eventually_mem
        (Ioi_mem_nhds (by simpa using hk) : Ioi (0 : ℝ) ∈ 𝓝 (k + 0))] with ⟨τ, x⟩ ⟨hz, _, hb⟩ hτ α J
    replace hτ : 0 < k + τ := hτ
    have hm : bandPoint k τ x ∈ Punctured.puncturedStrip ({0, k + τ} : Finset ℝ) :=
      openStrip_subset_puncturedStrip ⟨by simpa [bandPoint] using hz.1, mem_univ _⟩
    show J (dualHeight (k + τ), rectangleTurn (k + τ) (trianglePoint (bandPoint k τ x))) = _
    rw [rectanglePoint, ← trianglePoint_turnStrip hτ hm, hb, turnedBandPoint,
      holoMap_turnStrip_add, turnedTranslation, add_sub_cancel]

end FloerTheory.RectangleSigns

end
