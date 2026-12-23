/-
The scalar of a framed diagram after a slide in a ring.
-/
import Canon.Lemmas.Hennings.SignOrder.Slide
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseElement
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Isotopy.MovingScalar
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.StripTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.SlidPicture
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.SameScalar

/-!
# Loose scalars after a slide

In a ring of the surface one upper circle is slid over another one. If the same framing is loosely
presented by the new circles, then with the same scalar.

## Main results

* `IsLooseElement.slide`: the scalar stays.
-/

open Set Filter Metric CategoryTheory MonoidalCategory Kuperberg Manifold
open AdditionalLemmas.SignOrder (hasSmoothCode_of_isReading pairSign_slide)
open scoped Manifold ContDiff Topology Real

universe v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L} {M : Type} [TopologicalSpace M]
  [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {g : ℕ}
  {α β : Fin g → Circle → M} {γ : Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M} {κ : ℂ → M}
  {m j : Fin g} {z : End (𝟙_ C)} {y : ℝ → ℝ} {τ₀ τ₁ : ℝ}

/-- The ring in logarithmic coordinates. -/
theorem exp_I_mul_mem_slideRing {w : ℂ} (hw : w.im ∈ Ioo (-Real.log 5) (Real.log (3 / 2))) :
    Complex.exp (Complex.I * w) ∈ slideRing ∧ 2 / 3 < ‖Complex.exp (Complex.I * w)‖ ∧
      ‖Complex.exp (Complex.I * w)‖ < 5 := by
  have h1 : ‖Complex.exp (Complex.I * w)‖ = Real.exp (-w.im) := by
    rw [Complex.norm_exp]
    simp
  have h2 : Real.exp (-w.im) < 5 := by
    rw [← Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [hw.1]
  have h3 : 2 / 3 < Real.exp (-w.im) := by
    rw [← Real.log_lt_iff_lt_exp (by norm_num), ← inv_div, Real.log_inv]
    linarith [hw.2]
  rw [← h1] at h2 h3
  exact ⟨⟨by linarith, by linarith⟩, h3, h2⟩

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The chart in logarithmic coordinates is an immersion. -/
theorem injective_mfderiv_polarMap {w : ℂ}
    (hκ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ κ (Complex.exp (Complex.I * w)))
    (hκ' : Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) κ (Complex.exp (Complex.I * w)))) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (polarMap κ) w ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (polarMap κ) w) := by
  have h1 : ContDiff ℝ ∞ fun w : ℂ => Complex.exp (Complex.I * w) := by fun_prop
  refine ⟨hκ.comp w h1.contMDiff.contMDiffAt, ?_⟩
  have h2 : HasFDerivAt (fun w : ℂ => Complex.exp (Complex.I * w))
      ((Complex.exp (Complex.I * w) * Complex.I) • (1 : ℂ →L[ℝ] ℂ)) w := by
    have h3 := (((hasDerivAt_id w).const_mul Complex.I).cexp).complexToReal_fderiv
    simpa using h3
  have h3 := (hκ.mdifferentiableAt (by simp)).hasMFDerivAt.comp w
    (hasMFDerivAt_iff_hasFDerivAt.2 h2)
  rw [show polarMap κ = κ ∘ fun w => Complex.exp (Complex.I * w) from rfl, h3.mfderiv]
  have h4 : Function.Injective ((Complex.exp (Complex.I * w) * Complex.I) • (1 : ℂ →L[ℝ] ℂ)) :=
    fun a b hab => mul_left_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero) hab
  exact hκ'.comp h4

/-- **The loose scalar stays after a slide.** -/
theorem IsLooseElement.slide (hz : IsLooseElement P o F h α β χ z)
    (hP : IsSlidePicture α β γ m j κ) (hmj : m ≠ j) (hγ : IsBasedCircle (𝓡 3) γ)
    (hκ : ∀ v ∈ slideRing, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ κ v ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) κ v) ∧ h (κ v) = 0)
    (hpos : ∀ w : ℂ, w.im ∈ Ioo (-Real.log 5) (Real.log (3 / 2)) → 0 < normalDet F h (polarMap κ) w)
    (hbase : ∀ v, 2 / 3 < ‖v‖ → ‖v‖ < 5 → (∀ i, κ v ≠ α i 1) ∧ κ v ≠ β j 1 ∧
      ∀ x, ‖x‖ ≤ 1 → κ v ≠ χ x)
    (h₀ : 0 < τ₀) (h₀₁ : τ₀ < τ₁) (h₁ : τ₁ < 2 * π) (hy₀ : y τ₀ = -4) (hy₁ : y τ₁ = 4)
    (hy : ∀ τ ∈ Icc τ₀ τ₁, DifferentiableAt ℝ y τ ∧ 0 < deriv y τ)
    (hyb : ∀ᶠ τ in 𝓝ˢ (Icc τ₀ τ₁), β j (Circle.exp τ) = κ ⟨2, -y τ⟩ ∧
      γ (Circle.exp τ) = κ ⟨slideProfile (y τ), -y τ⟩)
    (hout : ∀ τ ∈ Icc 0 (2 * π), τ ∉ Ioo τ₀ τ₁ →
      (fun s : ℝ => γ (Circle.exp s)) =ᶠ[𝓝 τ] fun s => β j (Circle.exp s))
    (hoff : ∀ x, ‖x‖ ≤ 1 → ∀ w, χ x ≠ γ w)
    (hD : Manifold3.IsHeegaardDiagram g {p | h p ≤ 0} {p | 0 ≤ h p} α (Function.update β j γ))
    (hfan : HasLooseFan o h 1 (Function.update β j γ) χ F) :
    IsLooseElement P o F h α (Function.update β j γ) χ z := by
  obtain ⟨hF, θl, ϑl, ψl, θu, ϑu, ψu, hc, hv⟩ := hz
  have hlog2 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hlog5 : -Real.log 5 < 0 := neg_neg_of_pos (Real.log_pos (by norm_num))
  have hup := hc.isHeegaardDiagram.upper_isEmbedding
  have hdis := hc.isHeegaardDiagram.upper_disjoint
  have hβ : ∀ l z l' z', β l z = β l' z' → l = l' ∧ z = z' := fun l z l' z' h => by
    obtain rfl : l = l' := by_contra fun hl =>
      disjoint_left.1 (hdis hl) (mem_range_self z) (h ▸ mem_range_self z')
    exact ⟨rfl, (hup l).injective h⟩
  choose ψu₀ hψu₀ hu using hc.upper
  choose ψl₀ hψl₀ hl using hc.lower
  obtain ⟨k₀, hk₀⟩ := (hu m).2.1
  have hG : ∀ w : ℂ, w.im ∈ Ioo (-Real.log 5) (Real.log (3 / 2)) →
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (polarMap κ) w ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (polarMap κ) w) := fun w hw => by
    obtain ⟨h1, h2, -⟩ := hκ _ (exp_I_mul_mem_slideRing hw).1
    exact injective_mfderiv_polarMap h1 h2
  have hzero : ∀ w : ℂ, w.im ∈ Ioo (-Real.log 5) (Real.log (3 / 2)) →
      IsCombingZero F h (polarMap κ w) → ∃ n : ℤ, w = (2 * π * n : ℝ) := fun w hw h0 => by
    obtain ⟨h1, h2⟩ := exp_I_mul_mem_slideRing hw
    have h3 := (hκ _ h1).2.2
    obtain ⟨h4, h5, h6⟩ := hbase _ h2.1 h2.2
    rcases hF.mem_of_isCombingZero h3 (hc.regular _ h3) h0 with ⟨i, h7⟩ | ⟨l, h7⟩ | ⟨v, hv, h7⟩
    · exact absurd h7 (h4 i)
    · rcases eq_or_ne l m with rfl | hlm
      · have h8 := hP.circle 0
        rw [Circle.exp_zero, Complex.ofReal_zero] at h8
        have h9 := exp_I_mul_mem_slideRing (w := 0) ⟨hlog5, hlog2⟩
        have h10 := hP.injOn h1 h9.1 (h7.trans h8)
        rw [mul_zero, Complex.exp_zero, Complex.exp_eq_one_iff] at h10
        obtain ⟨n, hn⟩ := h10
        refine ⟨n, mul_left_cancel₀ Complex.I_ne_zero (hn.trans ?_)⟩
        push_cast
        ring
      · rcases eq_or_ne l j with rfl | hlj
        · exact absurd h7 h5
        · exact absurd ⟨1, h7.symm⟩ (hP.disjoint l hlm hlj _ h1)
    · exact absurd h7.symm (h6 v hv)
  have hper' : ∀ w, polarMap κ (w + (2 * π : ℝ)) = polarMap κ w := fun w => by
    rw [polarMap, polarMap, mul_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      mul_comm Complex.I (2 * π), Complex.exp_periodic]
  obtain ⟨Λ, Ψ, hΛ, hΨ, hper, hm⟩ := exists_ringTurn hF.upper hc.contMDiff hF.chart.1.continuous
    (fun v hv => (hF.off v hv m 1).2) (hu m) (G := polarMap κ) hlog5 hlog2
    (fun w hw => ⟨(hG w hw).1, (hκ _ (exp_I_mul_mem_slideRing hw).1).2.2, hpos w hw, hzero w hw⟩)
    hper' fun x => (hP.circle x).symm
  rw [hk₀] at hper
  have hper'' : ∀ w : ℂ, w.im ∈ Ioo (-Real.log 5) 0 →
      (∀ φ, Λ (w + (2 * π : ℝ)) φ = Λ w φ + (k₀ + 1)) ∧ Ψ (w + (2 * π : ℝ)) = Ψ w + k₀ :=
    fun w hw => by
      obtain ⟨h2, h3⟩ := hper w hw
      refine ⟨fun φ => (h2 φ).trans (by ring), h3.trans (by ring)⟩
  obtain ⟨ϑ, ψ, h2, h3⟩ := hP.exists_reading hmj hβ hγ
    (fun i => isBasedCircle_of_isCircleRotation (hc.isHeegaardDiagram.lower_isEmbedding i) (hl i).1)
    (fun i v hv hv5 => (hbase v hv hv5).1 i) (fun w => Iff.rfl) (fun w hw => hG w hw.1) hΛ hΨ
    hper'' hk₀.symm hl (hu j) hm h₀ h₀₁ h₁ hy₀ hy₁ hy hyb hout hv
  have hc' : IsCombed o F {p | h p ≤ 0} {p | 0 ≤ h p} α (Function.update β j γ) h θl ϑl ψl
      (Function.update θu j (θu j + k₀)) (Function.update ϑu j ϑ) (Function.update ψu j ψ) := by
    refine ⟨hc.isFraming, hD, hc.contMDiff, hc.eq_lower, hc.eq_upper, hc.regular, hc.lower,
      fun l => ?_⟩
    rcases eq_or_ne l j with rfl | hlj
    · simp only [Function.update_self]
      exact ⟨_, hψu₀ l, h2⟩
    · simp only [Function.update_of_ne hlj]
      exact ⟨_, hψu₀ l, hu l⟩
  have hF' : IsLooselyPresented o F h α (Function.update β j γ) χ := by
    refine ⟨hF.chart, fun v hv i w => ⟨(hF.off v hv i w).1, ?_⟩, hF.lower, hfan⟩
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self]
      exact hoff v hv w
    · rw [Function.update_of_ne hij]
      exact (hF.off v hv i w).2
  obtain ⟨_, _, _, _, _, hread, -⟩ := id hv
  obtain ⟨_, _, _, _, _, hread', -⟩ := id h3
  have hym : StrictMonoOn y (Icc τ₀ τ₁) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun τ hτ => (hy τ hτ).1.continuousAt.continuousWithinAt)
    fun τ hτ => (hy τ (interior_subset hτ)).2
  have hs := pairSign_slide hmj.symm (hasSmoothCode_of_isReading hF hc hread)
    (hasSmoothCode_of_isReading hF' hc' hread')
    (fun v hv => (hκ v hv).1.continuousAt.continuousWithinAt)
    (fun v hv => ⟨(hκ v hv).2.2.le, (hκ v hv).2.2.ge⟩)
    (fun t => (hP.circle t).trans (by rw [polarMap, Circle.coe_exp, mul_comm]))
    hγ.isEmbedding.continuous
    (fun w => by simpa using hD.upper_subset j (mem_range_self w)) h₀.le h₀₁.le h₁.le
    (fun τ hτ => (hy τ hτ).1.continuousAt.continuousWithinAt) hy₀ hy₁ (fun τ hτ => abs_le.2
      ⟨hy₀ ▸ hym.monotoneOn ⟨le_rfl, h₀₁.le⟩ hτ hτ.1,
        hy₁ ▸ hym.monotoneOn hτ ⟨h₀₁.le, le_rfl⟩ hτ.2⟩)
    (fun τ hτ => (hyb.self_of_nhdsSet τ hτ).1) (fun τ hτ => (hyb.self_of_nhdsSet τ hτ).2)
    fun τ hτ hτ' => (hout τ hτ hτ').self_of_nhds
  exact ⟨hF', θl, ϑl, ψl, _, _, _, hc', hs ▸ h3⟩

end FurtherProofs.KuperbergFramed
