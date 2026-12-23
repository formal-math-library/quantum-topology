/-
There are no eigenlines over the covering which are turned by the translation.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverExistence
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverGrowth
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Proofs.CurveConnected

/-!
# Eigenlines over all of the covering

Over every ordinary point of the covering there is one holomorphic section of the eigenline with a
given limit on the left.  Its degree is constant, since the ordinary points are connected, and a
change of the signs of the roots which exchanges the eigenlines changes its sign.  So it is zero.
The limit on the right is a holomorphic function on the covering.  It changes its sign under the
translation, so it tends to zero over one of the branch points.  The same holds on the other sheet,
but the product of the two limits is constant.

## Main results

* `FurtherProofs.PropertyP.IsCoverLineField.isCoverSection_add_I`: the translation.
* `FurtherProofs.PropertyP.IsCoverLineField.eq_one`: the translation does not change the sheet.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold Filter
open FloerAnalysis.Diag.Hyperelliptic
open Complex (I)

noncomputable section

namespace FurtherProofs.PropertyP

variable {a : Fin 2 → ℤˣ} {l : Fin 3} {σ : ℤˣ} {α β x y : ℂ × curveRoots.Cover → ℍ[ℝ]}
  {p : curveRoots.Cover} {s : ℂ → ℍ[ℝ]} {v w : ℍ[ℝ]}

/-- **The translation by `i`** changes the sign of the limit on the right. -/
theorem IsCoverLineField.isCoverSection_add_I (h : IsCoverLineField a l σ α β x y)
    (hp : curveRoots.proj p ∈ ordinary 2) (hs : IsCoverSection a α β x y p 0 s v w) :
    IsCoverSection a α β x y (a • p) 0 (fun z => s (z - I)) v (-w) := by
  have h1 : ∀ z, α (z, a • p) = α (z - I, p) ∧ β (z, a • p) = β (z - I, p) ∧
      x (z, a • p) = x (z - I, p) ∧ y (z, a • p) = y (z - I, p) := fun z => by
    have h2 := h.add_I hp (z - I)
    rwa [sub_add_cancel] at h2
  have h2 : ∀ {F : Filter ℝ}, Tendsto (fun z => z - I) (comap Complex.re F) (comap Complex.re F) :=
    fun {F} => tendsto_comap_iff.2 (tendsto_comap.congr fun z => by simp)
  refine ⟨hs.contDiff.comp (contDiff_id.sub contDiff_const), fun z => ?_, fun z => hs.ne_zero _,
    fun z => ?_, fun z => ?_, hs.tendsto_left.comp h2,
    (hs.tendsto_right.neg.comp h2).congr fun z => ?_⟩
  · rw [add_sub_right_comm, hs.add]
  · rw [(h1 z).2.2.1, (h1 z).2.2.2, hs.lineEnd_eq]
  · have h3 := hs.lineDbar_eq (z - I)
    rw [lineDbar] at h3 ⊢
    rw [(h1 z).1, (h1 z).2.1, fderiv_comp_sub]
    exact h3
  · have h3 := rightGauge_add_one a (z - I).im p
    rw [Complex.sub_im, Complex.I_im, sub_add_cancel] at h3
    simp [h3]

/-- The eigenvectors of a unit quaternion. -/
theorem exists_mul_eq_mul_I {x : ℍ[ℝ]} (hx : x * x = -1) : ∃ v ≠ 0, x * v = v * (I : ℂ) := by
  have h0 := coeComplex_I_mul_self
  have h1 : ∀ q : ℍ[ℝ], x * (q - x * q * (I : ℂ)) = (q - x * q * (I : ℂ)) * (I : ℂ) := fun q => by
    linear_combination (norm := noncomm_ring) -hx * q * (I : ℂ) + x * q * h0
  by_contra! h2
  have h3 := fun q => not_imp_not.1 (h2 (q - x * q * (I : ℂ))) (h1 q)
  have h4 : x = -(I : ℂ) := by
    linear_combination (norm := noncomm_ring) h3 1 * (I : ℂ) + x * h0
  have h5 := congrArg (fun q : ℍ[ℝ] => q.imJ) (h3 unitJ)
  rw [h4] at h5
  simp only [Quaternion.imJ_sub, Quaternion.imJ_mul, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imK_mul] at h5
  simp [unitJ] at h5

/-- **Such endomorphisms do not exist** if the translation by `i` changes the sheet. -/
theorem IsCoverLineField.eq_one (h : IsCoverLineField a l σ α β x y) : a = 1 := by
  by_contra ha
  obtain ⟨v, hv, hvI⟩ := exists_mul_eq_mul_I (partUnit_mul_self l)
  obtain ⟨v₁, hv₁, hv₁I⟩ : ∃ v ≠ 0, (σ : ℤ) • partUnit l * v = v * (I : ℂ) :=
    exists_mul_eq_mul_I (by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [partUnit_mul_self])
  have hcv : ∀ {c : ℂ}, c ≠ 0 → v₁ * (c : ℍ[ℝ]) ≠ 0 := fun hc =>
    mul_ne_zero hv₁ (coeComplex_ne_zero hc)
  have hn : ∀ c : ℂ, ‖v₁ * (c : ℍ[ℝ])‖ = ‖v₁‖ * ‖c‖ := fun c => by
    rw [norm_mul, norm_coeComplex]
  choose! D S c hc hS using fun p (hp : p ∈ curveRoots.proj ⁻¹' ordinary 2) =>
    h.exists_isCoverSection hp hv hvI hv₁ hv₁I
  have hu : ∀ q ∈ curveRoots.proj ⁻¹' ordinary 2, ∀ d t w, w ≠ 0 →
      IsCoverSection a α β x y q d t v (v₁ * (w : ℂ)) → D q = d ∧ c q = w :=
    fun q hq d t w hw ht => by
      obtain ⟨rfl, rfl⟩ := h.eq_of_isCoverSection hq hv (hcv (hc q hq)) (hcv hw) (hS q hq) ht
      have : (comap Complex.re atTop).NeBot :=
        Filter.atTop_neBot.comap_of_surj Complex.re_surjective
      have h1 := mul_left_cancel₀ hv₁ (tendsto_nhds_unique (hS q hq).tendsto_right ht.tendsto_right)
      exact ⟨rfl, by rw [← planePart_coe (c q), h1, planePart_coe]⟩
  -- the sections depend holomorphically on the line
  have hW : ∀ p ∈ curveRoots.proj ⁻¹' ordinary 2, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c p ∧
      ∀ᶠ q in 𝓝 p, D q = D p := fun p hp => by
    obtain ⟨W, hW⟩ := h.exists_mdifferentiableAt hp hvI hv₁I (hc p hp) (hS p hp)
    have h1 : ∀ᶠ q in 𝓝 p, D q = D p ∧ c q = W q := by
      filter_upwards [hW, ((isOpen_ordinary 2).preimage RootData.continuous_proj).mem_nhds hp]
        with q ⟨_, h2, t, h3⟩ hq
      exact hu q hq _ _ _ h2 h3
    exact ⟨hW.self_of_nhds.1.congr_of_eventuallyEq (h1.mono fun q hq => hq.2),
      h1.mono fun q hq => hq.1⟩
  -- the degree is zero
  obtain ⟨b, hb⟩ : ∃ b : Fin 2 → ℤˣ, quaternionSign b l = -1 := by
    fin_cases l
    exacts [⟨![1, -1], rfl⟩, ⟨![-1, 1], rfl⟩, ⟨![1, -1], rfl⟩]
  have hbp := fun p (hp : p ∈ curveRoots.proj ⁻¹' ordinary 2) =>
    h.eq_neg_of_isCoverSection hp hb hv (hcv (hc p hp)) (hcv (hc (b • p) hp)) (hS p hp)
      (hS (b • p) hp)
  have hD : ∀ p ∈ curveRoots.proj ⁻¹' ordinary 2, D p = 0 := fun p hp => by
    have h1 := isPreconnected_preimage_ordinary.constant (f := D) (x := p) (y := b • p)
      (fun q hq =>
        (continuousAt_const.congr ((hW q hq).2.mono fun _ => Eq.symm)).continuousWithinAt) hp hp
    have h2 := (hbp p hp).1
    omega
  -- the limits
  have hca : ∀ p ∈ curveRoots.proj ⁻¹' ordinary 2, c (a • p) = -c p := fun p hp => by
    have h1 := hS p hp
    rw [hD p hp] at h1
    refine (hu (a • p) hp 0 (fun z => S p (z - I)) (-c p) (neg_ne_zero.2 (hc p hp)) ?_).2
    have h2 := h.isCoverSection_add_I hp h1
    rwa [← mul_neg, ← coeCLM_apply, ← map_neg] at h2
  have hcb : ∀ p₀, ∃ C, ∀ᶠ p in 𝓝 p₀, curveRoots.proj p ∈ ordinary 2 → ∀ r, IsCoverLift p r →
      ‖r (l + 1).castSucc * r (l + 2).castSucc‖ * ‖c p‖ ≤ C * liftSize r := fun p₀ => by
    obtain ⟨C, hC⟩ := h.exists_norm_mul_le hv (fun {q} hq => ⟨_, _, _, hcv (hc q hq), hS q hq⟩) p₀
    refine ⟨C / ‖v₁‖, hC.mono fun p h1 hp r hr => ?_⟩
    have h2 := hS p hp
    rw [hD p hp] at h2
    have h3 := h1 hp r hr _ _ h2 (hcv (hc p hp))
    rw [hn] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.2 hv₁)]
    linarith
  have h0 := fun {p} => tendsto_zero_of_smul_eq_neg (p₀ := p) h.quaternionSign_eq ha
    (fun p hp => (hW p hp).1) hca hcb
  obtain ⟨p, hp⟩ := exists_isCoverLift_eq_zero l
  have hpb : ∀ r, IsCoverLift (b • p) r → r l.castSucc = 0 := fun r hr => by
    have h1 := hr.smul b
    rw [smul_smul, show b * b = 1 from funext fun i => Int.units_mul_self (b i), one_smul] at h1
    rw [← norm_eq_zero, ← norm_scaleLift_one b, hp _ h1, norm_zero]
  have h1 := (h0 hpb).comp ((mdifferentiableAt_smul_cover b
    p).continuousAt.continuousWithinAt.tendsto_nhdsWithin fun p hp => hp)
  have h2 : Tendsto (fun _ => ‖v‖ ^ 2) (𝓝[{p | curveRoots.proj p ∈ ordinary 2}] p) (𝓝 0) := by
    have h3 := ((h0 hp).norm.const_mul ‖v₁‖).mul (h1.norm.const_mul ‖v₁‖)
    rw [norm_zero, mul_zero, mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    rw [← (hbp p hp).2, hn, hn]
    rfl
  have : (𝓝[{p | curveRoots.proj p ∈ ordinary 2}] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    ((dense_ordinary 2).preimage RootData.isLocalHomeomorph_proj.isOpenMap p)
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 hv) (tendsto_nhds_unique tendsto_const_nhds h2)

end FurtherProofs.PropertyP
