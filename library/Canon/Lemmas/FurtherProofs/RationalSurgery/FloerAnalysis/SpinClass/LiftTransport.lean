/-
Lifts transported along a homotopy and over discs, and functions drawn to the rims of discs.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LogBeside
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SideTurns

/-!
# Transporting lifts

A homotopy of maps without zeros carries lifts on two compact sets back to lifts whose factor on
a common part differs from that of the given ones by an exponential.  Round a disc the turns of a
transported factor are the differences of those against lifts on the disc.  A function without
zeros off finitely many discs of a surface is drawn to a function off their centres.

## Main results

* `FloerAnalysis.SpinClass.exists_transported_lifts`
* `FloerAnalysis.SpinClass.winds_factor_transport`
* `FloerAnalysis.SpinClass.exists_punctured_extension`
-/

open scoped Topology Real
open Set Filter Metric Function PoleDegree EulerVect

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis.SpinClass

/-- A factor to a lift is not zero. -/
theorem spinorFactor_ne_zero {v : ℝ × ℂ} {s s' : ℂ × ℂ} (hv : v ≠ 0) (h : IsSpinor v s) (hs : s ≠ 0)
    (h' : IsSpinor v s') (hs' : s' ≠ 0) : spinorFactor s s' ≠ 0 := fun e =>
  hs' (by rw [eq_spinorFactor hv h hs h', e]; simp)

/-- Factors compose. -/
theorem spinorFactor_trans {v : ℝ × ℂ} {s₁ s₂ s₃ : ℂ × ℂ} (hv : v ≠ 0) (h₁ : IsSpinor v s₁)
    (h₁0 : s₁ ≠ 0) (h₂ : IsSpinor v s₂) (h₂0 : s₂ ≠ 0) (h₃ : IsSpinor v s₃) :
    spinorFactor s₁ s₂ * spinorFactor s₂ s₃ = spinorFactor s₁ s₃ := by
  have e₂ := eq_spinorFactor hv h₁ h₁0 h₂
  have e₃ := eq_spinorFactor hv h₂ h₂0 h₃
  set c := spinorFactor s₁ s₂
  set d := spinorFactor s₂ s₃
  have e : s₃ = (c * d * s₁.1, c * d * s₁.2) := by
    rw [e₃, e₂]
    exact Prod.ext (by ring) (by ring)
  rw [e, spinorFactor_mul h₁0]

variable {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]

/-- **Transported lifts.** -/
theorem exists_transported_lifts {A K₁ K₂ : Set X} (hA : IsCompact A) (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) (hAK₁ : A ⊆ K₁) (hAK₂ : A ⊆ K₂) {f : ℝ × X → ℝ × ℂ}
    (hf : ContinuousOn f (Icc 0 1 ×ˢ (K₁ ∪ K₂)))
    (h0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (K₁ ∪ K₂), f p ≠ 0) {t₁ t₂ : X → ℂ × ℂ}
    (ht₁ : ContinuousOn t₁ K₁) (ht₁p : ∀ q ∈ K₁, IsSpinor (f (1, q)) (t₁ q) ∧ t₁ q ≠ 0)
    (ht₂ : ContinuousOn t₂ K₂) (ht₂p : ∀ q ∈ K₂, IsSpinor (f (1, q)) (t₂ q) ∧ t₂ q ≠ 0) :
    ∃ (s₁ s₂ : X → ℂ × ℂ) (ℓ : X → ℂ), ContinuousOn s₁ K₁ ∧
      (∀ q ∈ K₁, IsSpinor (f (0, q)) (s₁ q) ∧ s₁ q ≠ 0) ∧ ContinuousOn s₂ K₂ ∧
      (∀ q ∈ K₂, IsSpinor (f (0, q)) (s₂ q) ∧ s₂ q ≠ 0) ∧ ContinuousOn ℓ A ∧
      ∀ q ∈ A, spinorFactor (t₁ q) (t₂ q) = spinorFactor (s₁ q) (s₂ q) * Complex.exp (ℓ q) := by
  let : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  have fam : ∀ {K : Set X}, IsCompact K → K ⊆ K₁ ∪ K₂ → ∀ {t : X → ℂ × ℂ}, ContinuousOn t K →
      (∀ q ∈ K, IsSpinor (f (1, q)) (t q) ∧ t q ≠ 0) →
      ∃ T : ℝ × X → ℂ × ℂ, ContinuousOn T (Icc 0 1 ×ˢ K) ∧
        (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ K, IsSpinor (f p) (T p) ∧ T p ≠ 0) ∧ ∀ q ∈ K, T (1, q) = t q := by
    intro K hK hsub t ht htp
    have hk : ∀ x ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, τ + x * (1 - τ) ∈ Icc (0 : ℝ) 1 :=
      fun x hx τ hτ => ⟨by nlinarith [hx.1, hτ.1, hτ.2], by nlinarith [hx.2, hτ.2]⟩
    obtain ⟨T, hT, hTp, hrel⟩ := exists_lift_rel (isCompact_Icc.prod hK)
      (f := fun p : ℝ × ℝ × X => f (p.2.1 + p.1 * (1 - p.2.1), p.2.2))
      (hf.comp (f := fun p : ℝ × ℝ × X => (p.2.1 + p.1 * (1 - p.2.1), p.2.2))
        (by fun_prop) fun p hp => ⟨hk _ hp.1 _ hp.2.1, hsub hp.2.2⟩)
      (fun p hp => h0 _ ⟨hk _ hp.1 _ hp.2.1, hsub hp.2.2⟩)
      (s₁ := fun p => t p.2) (ht.comp continuous_snd.continuousOn fun p hp => hp.2)
      fun p hp => by simpa using htp p.2 hp.2
    exact ⟨T, hT, fun p hp => by simpa using hTp p hp, fun q hq =>
      hrel (1, q) ⟨right_mem_Icc.2 zero_le_one, hq⟩ fun x _ => by simp⟩
  obtain ⟨T₁, hT₁, hT₁p, hT₁1⟩ := fam hK₁ subset_union_left ht₁ ht₁p
  obtain ⟨T₂, hT₂, hT₂p, hT₂1⟩ := fam hK₂ subset_union_right ht₂ ht₂p
  have h0' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨ψ, hψ, hψe⟩ := ContinuousLog.exists_log_of_homotopy hA
    (fun p : X × ℝ => spinorFactor (T₁ (p.2, p.1)) (T₂ (p.2, p.1)))
    (continuousOn_spinorFactor
      (hT₁.comp (f := fun p : X × ℝ => (p.2, p.1)) (by fun_prop) fun p hp => ⟨hp.2, hAK₁ hp.1⟩)
      (hT₂.comp (f := fun p : X × ℝ => (p.2, p.1)) (by fun_prop) fun p hp => ⟨hp.2, hAK₂ hp.1⟩)
      fun p hp => (hT₁p _ ⟨hp.2, hAK₁ hp.1⟩).2)
    fun p hp => spinorFactor_ne_zero (h0 _ ⟨hp.2, Or.inl (hAK₁ hp.1)⟩)
      (hT₁p _ ⟨hp.2, hAK₁ hp.1⟩).1 (hT₁p _ ⟨hp.2, hAK₁ hp.1⟩).2 (hT₂p _ ⟨hp.2, hAK₂ hp.1⟩).1
      (hT₂p _ ⟨hp.2, hAK₂ hp.1⟩).2
  refine ⟨fun q => T₁ (0, q), fun q => T₂ (0, q), ψ,
    hT₁.comp (by fun_prop) fun q hq => ⟨h0', hq⟩, fun q hq => hT₁p _ ⟨h0', hq⟩,
    hT₂.comp (by fun_prop) fun q hq => ⟨h0', hq⟩, fun q hq => hT₂p _ ⟨h0', hq⟩, hψ,
    fun q hq => ?_⟩
  have e := hψe q hq
  simp only [hT₁1 q (hAK₁ hq), hT₂1 q (hAK₂ hq)] at e
  exact e

omit [TopologicalSpace.PseudoMetrizableSpace X] in
/-- **Lifts on discs.** -/
theorem exists_lift_disc [T2Space X] {j : ℂ → X} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hj : ContinuousOn j (closedBall c ρ)) (hji : InjOn j (closedBall c ρ)) {n : X → ℝ × ℂ}
    (hn : ContinuousOn n (j '' closedBall c ρ)) (h0 : ∀ q ∈ j '' closedBall c ρ, n q ≠ 0) :
    ∃ r : X → ℂ × ℂ, ContinuousOn r (j '' closedBall c ρ) ∧
      ∀ q ∈ j '' closedBall c ρ, IsSpinor (n q) (r q) ∧ r q ≠ 0 := by
  have hmem : ∀ ζ ∈ closedBall (0 : ℂ) 1, c + ρ * ζ ∈ closedBall c ρ := fun ζ hζ => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.1 hζ)
  obtain ⟨s, hs, hsp⟩ := exists_hasPoleDegree_lift (f := fun ζ : ℂ => n (j (c + ρ * ζ)))
    (hn.comp (hj.comp (f := fun ζ : ℂ => c + ρ * ζ) (by fun_prop) hmem)
      fun ζ hζ => mem_image_of_mem _ (hmem ζ hζ))
    fun ζ hζ => h0 _ (mem_image_of_mem _ (hmem ζ hζ))
  have hback : ∀ u ∈ closedBall c ρ, (u - c) / ρ ∈ closedBall (0 : ℂ) 1 := fun u hu => by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      div_le_one hρ]
    exact mem_closedBall_iff_norm.1 hu
  set back : X → ℂ := invFunOn j (closedBall c ρ)
  have hbj : ∀ u ∈ closedBall c ρ, back (j u) = u := fun u hu => hji.leftInvOn_invFunOn hu
  refine ⟨fun q => s ((back q - c) / ρ),
    continuousOn_image_of_comp (isCompact_closedBall _ _) hj
      ((hs.comp (f := fun u : ℂ => (u - c) / ρ) (by fun_prop) hback).congr fun u hu => by
        simp only [comp_apply, hbj u hu]), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  simp only [hbj u hu]
  have := hsp _ (hback u hu)
  rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hρ.ne'), add_sub_cancel] at this

/-- **Turns round a disc.**  The transported factor turns the difference of the turns against
lifts on the disc. -/
theorem winds_factor_transport [T2Space X] {j : ℂ → X} {c : ℂ} {ρ : ℝ}
    (hj : ContinuousOn j (closedBall c ρ)) {a b : X → ℝ × ℂ} {P : Set X}
    (ha : ContinuousOn a (j '' closedBall c ρ)) (hb : ContinuousOn b (j '' closedBall c ρ))
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ P ∪ j '' closedBall c ρ, segmentAt τ (a q) (b q) ≠ 0)
    (hρ : 0 ≤ ρ) (hP : ∀ θ, j (c + ρ * rim θ) ∈ P) {S : ℝ × X → ℂ × ℂ}
    (hS : ContinuousOn S (Icc 0 1 ×ˢ P))
    (hSp : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ P, IsSpinor (segmentAt τ (a q) (b q)) (S (τ, q)) ∧
      S (τ, q) ≠ 0)
    {t : X → ℂ × ℂ} (ht : ContinuousOn t P) (htp : ∀ q ∈ P, IsSpinor (b q) (t q) ∧ t q ≠ 0)
    {r r' : X → ℂ × ℂ} (hr : ContinuousOn r (j '' closedBall c ρ))
    (hrp : ∀ q ∈ j '' closedBall c ρ, IsSpinor (a q) (r q) ∧ r q ≠ 0)
    (hr' : ContinuousOn r' (j '' closedBall c ρ))
    (hr'p : ∀ q ∈ j '' closedBall c ρ, IsSpinor (b q) (r' q) ∧ r' q ≠ 0) {m n : ℤ}
    (hm : Winds (fun θ => spinorFactor (r (j (c + ρ * rim θ))) (S (0, j (c + ρ * rim θ)))) m)
    (hn : Winds (fun θ => spinorFactor (r' (j (c + ρ * rim θ))) (t (j (c + ρ * rim θ)))) n) :
    Winds (fun θ => spinorFactor (t (j (c + ρ * rim θ))) (S (1, j (c + ρ * rim θ)))) (m - n) := by
  set D := j '' closedBall c ρ
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨R, hR, hRp, hR0⟩ := exists_lift_path ((isCompact_closedBall c ρ).image_of_continuousOn hj)
    ha hb (fun τ hτ q hq => hseg τ hτ q (Or.inr hq)) hr hrp
  have hcirc : ∀ θ, c + (ρ : ℂ) * rim θ ∈ closedBall c ρ := fun θ => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, norm_rim, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hρ]
  set η : ℝ → X := fun θ => j (c + ρ * rim θ)
  have hηD : ∀ θ, η θ ∈ D := fun θ => mem_image_of_mem _ (hcirc θ)
  have hηc : Continuous η :=
    hj.comp_continuous (continuous_const.add (continuous_const.mul continuous_rim)) hcirc
  have hηp : Periodic η (2 * π) := fun θ => by simp only [η, periodic_rim θ]
  have hb' : ∀ q, segmentAt 1 (a q) (b q) = b q := fun q => by simp [segmentAt]
  -- the homotopy of factors
  have hW := winds_of_homotopy (G := fun τ θ => spinorFactor (R (τ, η θ)) (S (τ, η θ)))
    (continuousOn_spinorFactor
      (hR.comp (f := fun p : ℝ × ℝ => (p.1, η p.2))
        (continuous_fst.prodMk (hηc.comp continuous_snd)).continuousOn fun p hp => ⟨hp.1, hηD p.2⟩)
      (hS.comp (f := fun p : ℝ × ℝ => (p.1, η p.2))
        (continuous_fst.prodMk (hηc.comp continuous_snd)).continuousOn fun p hp => ⟨hp.1, hP p.2⟩)
      fun p hp => (hRp p.1 hp.1 _ (hηD p.2)).2)
    (fun τ hτ θ => spinorFactor_ne_zero (hseg τ hτ _ (Or.inl (hP θ))) (hRp τ hτ _ (hηD θ)).1
      (hRp τ hτ _ (hηD θ)).2 (hSp τ hτ _ (hP θ)).1 (hSp τ hτ _ (hP θ)).2)
    (fun τ _ θ => by simp only [hηp θ])
    ((congrArg (Winds · m) (funext fun θ => by rw [hR0 _ (hηD θ)])).mpr hm)
  have hbD : ∀ q ∈ D, b q ≠ 0 := fun q hq => hb' q ▸ hseg 1 h1 q (Or.inr hq)
  have hR1 : ∀ q ∈ D, IsSpinor (b q) (R (1, q)) ∧ R (1, q) ≠ 0 := fun q hq =>
    hb' q ▸ hRp 1 h1 q hq
  have hdisc : Winds (fun θ => spinorFactor (r' (η θ)) (R (1, η θ))) 0 :=
    winds_zero_of_convex (μ := fun u => spinorFactor (r' (j u)) (R (1, j u)))
      (η := fun θ => c + ρ * rim θ) (convex_closedBall c ρ)
      (continuousOn_spinorFactor (hr'.comp hj (mapsTo_image _ _))
        (hR.comp (f := fun u => ((1 : ℝ), j u)) (continuousOn_const.prodMk hj)
          fun u hu => ⟨h1, mem_image_of_mem _ hu⟩)
        fun u hu => (hr'p _ (mem_image_of_mem _ hu)).2)
      (fun u hu => spinorFactor_ne_zero (hbD _ (mem_image_of_mem _ hu))
        (hr'p _ (mem_image_of_mem _ hu)).1 (hr'p _ (mem_image_of_mem _ hu)).2
        (hR1 _ (mem_image_of_mem _ hu)).1 (hR1 _ (mem_image_of_mem _ hu)).2)
      (continuous_const.add (continuous_const.mul continuous_rim)) hcirc
      fun θ => congrArg (fun z => c + (ρ : ℂ) * z) (periodic_rim θ)
  obtain ⟨k, hk⟩ := exists_winds (g := fun θ => spinorFactor (t (η θ)) (S (1, η θ)))
    (continuousOn_univ.1 (continuousOn_spinorFactor
      (ht.comp hηc.continuousOn fun θ _ => hP θ)
      (hS.comp (f := fun θ => ((1 : ℝ), η θ)) (continuous_const.prodMk hηc).continuousOn
        fun θ _ => ⟨h1, hP θ⟩)
      fun θ _ => (htp _ (hP θ)).2))
    (fun θ => spinorFactor_ne_zero (hbD _ (hηD θ)) (htp _ (hP θ)).1 (htp _ (hP θ)).2
      (hb' _ ▸ (hSp 1 h1 _ (hP θ)).1) (hSp 1 h1 _ (hP θ)).2)
    fun θ => by simp only [hηp θ]
  have e : n + k = 0 + m := by
    refine (hn.mul hk).unique ((congrArg (Winds · (0 + m)) (funext fun θ => ?_)).mp (hdisc.mul hW))
    have hv := hbD _ (hηD θ)
    have hS1 : IsSpinor (b (η θ)) (S (1, η θ)) := hb' _ ▸ (hSp 1 h1 _ (hP θ)).1
    show spinorFactor (r' (η θ)) (R (1, η θ)) * spinorFactor (R (1, η θ)) (S (1, η θ)) =
      spinorFactor (r' (η θ)) (t (η θ)) * spinorFactor (t (η θ)) (S (1, η θ))
    rw [spinorFactor_trans hv (hr'p _ (hηD θ)).1 (hr'p _ (hηD θ)).2 (hR1 _ (hηD θ)).1
        (hR1 _ (hηD θ)).2 hS1,
      spinorFactor_trans hv (hr'p _ (hηD θ)).1 (hr'p _ (hηD θ)).2 (htp _ (hP θ)).1 (htp _ (hP θ)).2
        hS1]
  rwa [show m - n = k by omega]

omit [TopologicalSpace.PseudoMetrizableSpace X] in
/-- **Drawn to the rims.**  A function without zeros off open discs of a surface and an open set
gives one off the centres and the open set. -/
theorem exists_punctured_extension [T2Space X] [ChartedSpace ℂ X] {κ : Type*} [Finite κ]
    {p : κ → X} {ρ : κ → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρt : ∀ k, closedBall (chartAt ℂ (p k) (p k)) (ρ k) ⊆ (chartAt ℂ (p k)).target)
    (hd : Pairwise fun k l =>
      Disjoint ((chartAt ℂ (p k)).symm '' closedBall (chartAt ℂ (p k) (p k)) (ρ k))
        ((chartAt ℂ (p l)).symm '' closedBall (chartAt ℂ (p l) (p l)) (ρ l)))
    {O : Set X}
    (hOd : ∀ k, Disjoint O ((chartAt ℂ (p k)).symm '' closedBall (chartAt ℂ (p k) (p k)) (ρ k)))
    {μ : X → ℂ}
    (hμ : ContinuousOn μ
      (O ∪ ⋃ k, (chartAt ℂ (p k)).symm '' ball (chartAt ℂ (p k) (p k)) (ρ k))ᶜ)
    (h0 : ∀ q ∈ (O ∪ ⋃ k, (chartAt ℂ (p k)).symm '' ball (chartAt ℂ (p k) (p k)) (ρ k))ᶜ,
      μ q ≠ 0) :
    ∃ h : X → ℂ, ContinuousOn h (O ∪ range p)ᶜ ∧ (∀ q ∈ (O ∪ range p)ᶜ, h q ≠ 0) ∧
      EqOn h μ (O ∪ ⋃ k, (chartAt ℂ (p k)).symm '' ball (chartAt ℂ (p k) (p k)) (ρ k))ᶜ := by
  classical
  set φ := fun k => chartAt ℂ (p k)
  set u₀ := fun k => chartAt ℂ (p k) (p k)
  set D := fun k => (φ k).symm '' closedBall (u₀ k) (ρ k) with hD
  set B := fun k => (φ k).symm '' ball (u₀ k) (ρ k) with hB
  have hBD : ∀ k, B k ⊆ D k := fun k => image_mono ball_subset_closedBall
  have hBo : ∀ k, IsOpen (B k) := fun k =>
    (φ k).isOpen_image_symm_of_subset_target isOpen_ball
      (ball_subset_closedBall.trans (hρt k))
  have hDc : ∀ k, IsCompact (D k) := fun k =>
    (isCompact_closedBall _ _).image_of_continuousOn ((φ k).continuousOn_symm.mono (hρt k))
  set T : Set X := (O ∪ ⋃ k, B k)ᶜ
  have hr : ∀ k, ∀ q ∈ D k, q ∈ (φ k).source ∧ φ k q ∈ closedBall (u₀ k) (ρ k) ∧
      (q ∈ B k ↔ φ k q ∈ ball (u₀ k) (ρ k)) ∧ (q = p k ↔ φ k q = u₀ k) := by
    rintro k _ ⟨u, hu, rfl⟩
    have ht := hρt k hu
    refine ⟨(φ k).map_target ht, by rwa [(φ k).right_inv ht], ?_, ?_⟩
    · rw [(φ k).right_inv ht]
      refine ⟨?_, fun h => mem_image_of_mem _ h⟩
      rintro ⟨v, hv, e⟩
      have := congrArg (φ k) e
      rw [(φ k).right_inv (hρt k (ball_subset_closedBall hv)), (φ k).right_inv ht] at this
      exact this ▸ hv
    · rw [(φ k).right_inv ht]
      refine ⟨fun e => ?_, fun e => ?_⟩
      · have := congrArg (φ k) e
        rwa [(φ k).right_inv ht] at this
      · rw [e]
        exact (φ k).left_inv (mem_chart_source ℂ (p k))
  set out : κ → X → X := fun k q => (φ k).symm
    (u₀ k + ((max (ρ k / ‖φ k q - u₀ k‖) 1 : ℝ) : ℂ) * (φ k q - u₀ k)) with hout
  have houts : ∀ k, ∀ q ∈ D k, q ≠ p k →
      u₀ k + ((max (ρ k / ‖φ k q - u₀ k‖) 1 : ℝ) : ℂ) * (φ k q - u₀ k) ∈ closedBall (u₀ k) (ρ k) ∧
      out k q ∈ T := fun k q hq hne => by
    set ζ := φ k q - u₀ k
    have hζ : ‖ζ‖ ≤ ρ k := mem_closedBall_iff_norm.1 (hr k q hq).2.1
    have hn : 0 < ‖ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => hne ((hr k q hq).2.2.2.2 e))
    have e : ‖((max (ρ k / ‖ζ‖) 1 : ℝ) : ℂ) * ζ‖ = ρ k := by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (zero_le_one.trans (le_max_right _ _)),
        max_eq_left ((one_le_div hn).2 hζ), div_mul_cancel₀ _ hn.ne']
    have hmem : u₀ k + ((max (ρ k / ‖ζ‖) 1 : ℝ) : ℂ) * ζ ∈ closedBall (u₀ k) (ρ k) := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, e]
    have hD' : out k q ∈ D k := mem_image_of_mem _ hmem
    refine ⟨hmem, fun h => h.elim (fun h => disjoint_left.1 (hOd k) h hD') fun h => ?_⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    by_cases ekl : k = l
    · subst ekl
      have h' := (hr k _ hD').2.2.1.1 hl
      have e' : φ k (out k q) = u₀ k + ((max (ρ k / ‖ζ‖) 1 : ℝ) : ℂ) * ζ :=
        (φ k).right_inv (hρt k hmem)
      rw [e', mem_ball_iff_norm, add_sub_cancel_left, e] at h'
      exact lt_irrefl _ h'
    · exact disjoint_left.1 (hd ekl) hD' (hBD l hl)
  have houtc : ∀ k, ContinuousOn (fun q => μ (out k q)) (D k \ {p k}) := fun k => by
    refine hμ.comp ((φ k).continuousOn_symm.comp ?_ fun q hq => hρt k (houts k q hq.1 hq.2).1)
      fun q hq => (houts k q hq.1 hq.2).2
    have hc : ContinuousOn (φ k) (D k \ {p k}) :=
      (φ k).continuousOn.mono fun q hq => (hr k q hq.1).1
    exact continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_const.div (hc.sub continuousOn_const).norm fun q hq =>
        (norm_pos_iff.2 (sub_ne_zero.2 fun e => hq.2 ((hr k q hq.1).2.2.2.2 e))).ne').sup
        continuousOn_const)).mul (hc.sub continuousOn_const))
  let h : X → ℂ := fun q => if hk : ∃ k, q ∈ B k then μ (out hk.choose q) else μ q
  have hval : ∀ k, ∀ q ∈ D k, q ≠ p k → h q = μ (out k q) := fun k q hq hne => by
    by_cases hk : ∃ l, q ∈ B l
    · simp only [h, dif_pos hk]
      rw [not_ne_iff.1 fun hl => disjoint_left.1 (hd hl) (hBD _ hk.choose_spec) hq]
    · simp only [h, dif_neg hk]
      have hζ : ρ k ≤ ‖φ k q - u₀ k‖ := not_lt.1 fun h' =>
        hk ⟨k, (hr k q hq).2.2.1.2 (mem_ball_iff_norm.2 h')⟩
      congr 1
      simp only [hout, max_eq_right ((div_le_one ((hρ k).trans_le hζ)).2 hζ), Complex.ofReal_one,
        one_mul, add_sub_cancel, (φ k).left_inv (hr k q hq).1]
  have heq : EqOn h μ T := fun q hq =>
    dif_neg fun ⟨k, hk⟩ => hq (Or.inr (mem_iUnion.2 ⟨k, hk⟩))
  have hcl : IsClosed (⋃ k, D k) := isClosed_iUnion_of_finite fun k => (hDc k).isClosed
  refine ⟨h, fun q hq => ?_, fun q hq => ?_, heq⟩
  · rw [mem_compl_iff, mem_union, not_or] at hq
    by_cases hk : ∃ k, q ∈ D k
    · obtain ⟨k, hk⟩ := hk
      set N : Set X := (⋃ l : {l // l ≠ k}, D l)ᶜ
      have hN : N ∈ 𝓝 q := (isClosed_iUnion_of_finite fun l : {l // l ≠ k} =>
        (hDc l.1).isClosed).isOpen_compl.mem_nhds fun h' => by
          obtain ⟨l, hl⟩ := mem_iUnion.1 h'
          exact disjoint_left.1 (hd l.2) hl hk
      have hc : ContinuousOn h ((O ∪ range p)ᶜ ∩ N) := by
        refine continuousOn_of_closed_cover (hDc k).isClosed (hBo k).isClosed_compl
          (fun x _ => (em (x ∈ B k)).imp (fun h' => hBD k h') id) ?_ ?_
        · refine ((houtc k).congr fun x hx => hval k x hx.1 hx.2).mono fun x hx =>
            ⟨hx.2, fun e => ?_⟩
          exact hx.1.1 (Or.inr ⟨k, (mem_singleton_iff.1 e).symm⟩)
        · have hsub : ((O ∪ range p)ᶜ ∩ N) ∩ (B k)ᶜ ⊆ T := fun x hx h' => h'.elim
            (fun h' => hx.1.1 (Or.inl h')) fun h' => by
              obtain ⟨l, hl⟩ := mem_iUnion.1 h'
              by_cases e : l = k
              · exact hx.2 (e ▸ hl)
              · exact hx.1.2 (mem_iUnion.2 ⟨⟨l, e⟩, hBD l hl⟩)
          exact (hμ.mono hsub).congr (heq.mono hsub)
      exact (hc q ⟨fun h' => h'.elim hq.1 hq.2, mem_of_mem_nhds hN⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ hN)
    · have hN : (⋃ k, D k)ᶜ ∈ 𝓝 q :=
        hcl.isOpen_compl.mem_nhds fun h' => hk (mem_iUnion.1 h')
      have hsub : (O ∪ range p)ᶜ ∩ (⋃ k, D k)ᶜ ⊆ T := fun x hx h' => h'.elim
        (fun h' => hx.1 (Or.inl h')) fun h' => hx.2 (iUnion_mono hBD h')
      exact (((hμ.mono hsub).congr (heq.mono hsub)) q
        ⟨fun h' => h'.elim hq.1 hq.2, mem_of_mem_nhds hN⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ hN)
  · by_cases hk : ∃ k, q ∈ B k
    · obtain ⟨k, hk⟩ := hk
      have hne : q ≠ p k := fun e => hq (Or.inr ⟨k, e.symm⟩)
      rw [hval k q (hBD k hk) hne]
      exact h0 _ (houts k q (hBD k hk) hne).2
    · have : q ∈ T := fun h' => h'.elim (fun h' => hq (Or.inl h')) fun h' => hk (mem_iUnion.1 h')
      rw [heq this]
      exact h0 q this

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
