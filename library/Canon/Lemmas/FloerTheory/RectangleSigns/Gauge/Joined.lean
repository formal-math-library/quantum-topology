/-
Two gauges on a rectangle give the same sign.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.ChangePath
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.GaugePath
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Strip

/-!
# The sign does not depend on the gauge

Two gauges with the same shift along a section differ by a change, which two paths of changes join
to the identity.  The gauge followed by such a path is a path of invertible gauges whose gauged
structures and terms are framed strips depending continuously on the parameter, so the two gauges
give the framings of one operator the same sign.

## Main results

* `FloerTheory.RectangleSigns.gaugedSign_eq_of_changePath`: along one path of changes.
* `FloerTheory.RectangleSigns.IsRectangleGauge.gaugedSign_eq`: two gauges give the same sign.
-/

open Set Filter Metric MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.GLUB
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h : ℝ}

/-- A field equal on the strip of a rectangle to a change of frame of sections is one. -/
theorem isScaledGauge_congr {P P' : ℝ × ℝ → RealLinearMaps d}
    (hP : Punctured.IsScaledGauge ({0, h} : Finset ℝ) P)
    (he : EqOn P' P (rectangleStrip h)) : Punctured.IsScaledGauge ({0, h} : Finset ℝ) P' := by
  refine ⟨hP.contDiffOn.congr fun x hx => he (rectangleStrip_eq h ▸ hx),
    hP.bounded.imp fun B hB x hx => ?_, fun x hx hs v hv => ?_⟩
  · have e : P' =ᶠ[𝓝 x] P := eventually_of_mem (isOpen_openStrip.mem_nhds hx) fun y hy =>
      he (openStrip_subset_rectangleStrip h hy)
    rw [e.eq_of_nhds, e.fderiv_eq]
    exact hB x hx
  · rw [he (rectangleStrip_eq h ▸ hx)]
    exact hP.edge x hx hs v hv

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {J : RectangleFields S d} {hh : 1 / 5 ≤ h} {φ : Fin 4 → Fin d → ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d} {f : ℝ × ℝ → Fin d → ℂ}
  {s : (ℝ × ℝ → RealLinearMaps d) → RectangleBorder d hh → ℤ}
  {G A A' : ℝ × ℝ → RealLinearMaps d} {R : ℝ → ℝ × ℝ → RealLinearMaps d}

/-- A path of changes is continuous, uniformly in the point, with the derivatives against the
scale. -/
theorem IsChangePath.isFieldContinuous {C : Finset ℝ} {Q : ℝ → ℝ × ℝ → RealLinearMaps d}
    (hQ : IsChangePath C Q) :
    IsFieldContinuous Q (Icc 0 1) ∧ ∀ e : ℝ × ℝ,
      IsFieldContinuous (fun σ x => Punctured.scale C x • fderiv ℝ (Q σ) x e) (Icc 0 1) := by
  refine ⟨fun σ₀ hσ₀ ε hε => (hQ.uniform σ₀ hσ₀ ε hε).mono fun σ hσ x hx =>
    (hσ x (Punctured.interior_strip_eq_openStrip ▸ hx)).1, fun e σ₀ hσ₀ ε hε => ?_⟩
  filter_upwards [hQ.uniform σ₀ hσ₀ (ε / (‖e‖ + 1)) (by positivity)] with σ hσ x hx
  have hs := (Punctured.scale_spec C x).1
  show ‖Punctured.scale C x • fderiv ℝ (Q σ) x e - Punctured.scale C x • fderiv ℝ (Q σ₀) x e‖ ≤ ε
  rw [← smul_sub (Punctured.scale C x) (fderiv ℝ (Q σ) x e) (fderiv ℝ (Q σ₀) x e), norm_smul,
    Real.norm_of_nonneg hs.le]
  refine (mul_le_mul_of_nonneg_left ((fderiv ℝ (Q σ) x - fderiv ℝ (Q σ₀) x).le_opNorm e)
    hs.le).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (hσ x (Punctured.interior_strip_eq_openStrip ▸ hx)).2
    (norm_nonneg e)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- The gauge followed by a path of changes is a path of gauges. -/
theorem isGaugePath_mul_change (hh : 1 / 5 ≤ h) (hG : IsInvertibleGauge h G)
    (hGu : ∀ p ∈ rectangleStrip h, IsUnit (G p))
    (hR : IsChangePath ({0, h} : Finset ℝ) R) {Γ : ℝ → ℝ × ℝ → RealLinearMaps d}
    (hΓ : ∀ σ, EqOn (Γ σ) (fun p => G p * R σ p) (rectangleStrip h)) : IsGaugePath h Γ := by
  have hC := isSpaced_pair hh
  have hmem : ∀ {x}, x ∈ interior strip → x ∈ rectangleStrip h := fun hx =>
    openStrip_subset_rectangleStrip h (Punctured.interior_strip_eq_openStrip ▸ hx)
  obtain ⟨hRc, hRd⟩ := hR.isFieldContinuous
  have hGb : ∃ B, ∀ x ∈ interior strip, ‖G x‖ ≤ B := hG.isPuncturedTerm.1.bounded
  have hRb : ∀ σ ∈ Icc (0 : ℝ) 1, ∃ B, ∀ x ∈ interior strip, ‖R σ x‖ ≤ B := fun σ hσ =>
    ((hR.change σ hσ).isScaledGauge hC).1.bounded.imp fun B hB x hx =>
      (hB x (Punctured.interior_strip_eq_openStrip ▸ hx)).1
  have hsb : ∀ {P : ℝ × ℝ → RealLinearMaps d}, Punctured.IsScaledGauge ({0, h} : Finset ℝ) P →
      ∀ e : ℝ × ℝ, ∃ B, ∀ x ∈ interior strip,
        ‖Punctured.scale ({0, h} : Finset ℝ) x • fderiv ℝ P x e‖ ≤ B := fun {P} hP e => by
    obtain ⟨B, hB⟩ := hP.bounded
    refine ⟨B * ‖e‖, fun x hx => ?_⟩
    have hs := (Punctured.scale_spec ({0, h} : Finset ℝ) x).1
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    refine (mul_le_mul_of_nonneg_left ((fderiv ℝ P x).le_opNorm e) hs.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hB x (Punctured.interior_strip_eq_openStrip ▸ hx)).2
      (norm_nonneg e)
  refine ⟨fun σ hσ => ⟨isScaledGauge_congr (isScaledGauge_mul hG.gauge
      ((hR.change σ hσ).isScaledGauge hC).1) (hΓ σ),
    isScaledGauge_congr (isScaledGauge_mul ((hR.change σ hσ).isScaledGauge hC).2 hG.inverse)
      fun p hp => ?_, fun x hx => ?_⟩,
    ((IsFieldContinuous.const G).mul hRc (fun _ _ => hGb) hRb).congr
      fun σ _ x hx => hΓ σ (hmem hx), fun e => ?_⟩
  · simp only [hΓ σ hp, inverse_mul_change (hGu p hp)
      ((hR.change σ hσ).commute p (rectangleStrip_eq h ▸ hp)).1]
  · have hp := openStrip_subset_rectangleStrip h hx
    rw [hΓ σ hp]
    exact (hG.isUnit x hx).mul ((hR.change σ hσ).commute x (rectangleStrip_eq h ▸ hp)).1
  · refine (((IsFieldContinuous.const G).mul (hRd e) (fun _ _ => hGb)
      fun σ hσ => hsb ((hR.change σ hσ).isScaledGauge hC).1 e).add
      ((IsFieldContinuous.const
        (fun x => Punctured.scale ({0, h} : Finset ℝ) x • fderiv ℝ G x e)).mul hRc
          (fun _ _ => hsb hG.gauge e) hRb)).congr fun σ hσ x hx => ?_
    have hn : Punctured.puncturedStrip ({0, h} : Finset ℝ) ∈ 𝓝 x :=
      mem_of_superset (isOpen_interior.mem_nhds hx) Punctured.interior_strip_subset
    have he : Γ σ =ᶠ[𝓝 x] fun p => G p * R σ p :=
      eventually_of_mem (isOpen_interior.mem_nhds hx) fun y hy => hΓ σ (hmem hy)
    rw [he.fderiv_eq, show (fun p => G p * R σ p) = G * R σ from rfl,
      ((((hG.gauge.contDiffOn.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt.mul'
        (((hR.change σ hσ).contDiffOn.contDiffAt hn).differentiableAt
          (by simp)).hasFDerivAt)).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, smul_add]
    refine ContinuousLinearMap.ext fun v => ?_
    simp

variable (hs : IsRectangleModelSign hh φ s) (hφ : IsGenericEnds φ) (hG : IsInvertibleGauge h G)
  (hGu : ∀ p ∈ rectangleStrip h, IsUnit (G p))
  (hS : Punctured.IsFramedStrip ({0, h} : Finset ℝ) (gaugedStructure J h Φ f G)
    (gaugedTerm J h Φ f G) (φ 3) (φ 0) (cornerEnds h φ))
  (hone : ∀ (Γ : ℝ × ℝ → RealLinearMaps d), ∀ p ∈ rectangleStrip h,
    gaugedStructure J h Φ f Γ (1, p) =
      Ring.inverse (Γ p) * chartA Φ (fun _ => J (h, trianglePoint p)) (p, f p) * Γ p)
  {D : RectangleW d hh →L[ℝ] RectangleE d h}
  (hD : ∀ (Γ : ℝ × ℝ → RealLinearMaps d) (hΓ : IsInvertibleGauge h Γ),
    Punctured.IsFramedStrip ({0, h} : Finset ℝ) (gaugedStructure J h Φ f Γ)
      (gaugedTerm J h Φ f Γ) (φ 3) (φ 0) (cornerEnds h φ) → IsUnscaled J h Φ f Γ →
    gaugeOperator hh hΓ D =
      rectangleFramedMap hh (gaugedStructure J h Φ f Γ) (gaugedTerm J h Φ f Γ) 1)
  {b : RectangleBorder d hh} (hb : IsRectangleFraming b D)
include hs hφ hG hGu hS hone hD hb

/-- **The sign along one path of changes.** -/
theorem gaugedSign_eq_of_changePath (hR : IsChangePath ({0, h} : Finset ℝ) R)
    (hA₀ : EqOn A (fun p => G p * R 0 p) (rectangleStrip h))
    (hA₁ : EqOn A' (fun p => G p * R 1 p) (rectangleStrip h))
    (hA : IsInvertibleGauge h A) (hA' : IsInvertibleGauge h A') :
    gaugedSign J hh s Φ f hA' b = gaugedSign J hh s Φ f hA b := by
  classical
  have hC := isSpaced_pair hh
  set Γ : ℝ → ℝ × ℝ → RealLinearMaps d := fun σ =>
    if σ = 0 then A else if σ = 1 then A' else fun p => G p * R σ p with hΓdef
  have hΓ : ∀ σ, EqOn (Γ σ) (fun p => G p * R σ p) (rectangleStrip h) := fun σ => by
    simp only [hΓdef]
    split_ifs with h0 h1
    exacts [h0 ▸ hA₀, h1 ▸ hA₁, fun p _ => rfl]
  have hpath := isGaugePath_mul_change hh hG hGu hR hΓ
  have hGs : ContDiffOn ℝ ∞ G (rectangleStrip h) := rectangleStrip_eq h ▸ hG.gauge.contDiffOn
  have hK : ∀ σ ∈ Icc (0 : ℝ) 1, Punctured.IsFramedStrip ({0, h} : Finset ℝ)
      (gaugedStructure J h Φ f (Γ σ)) (gaugedTerm J h Φ f (Γ σ)) (φ 3) (φ 0) (cornerEnds h φ) :=
    fun σ hσ => (hR.change σ hσ).isFramedStrip_frame hGu (hΓ σ) hGs (hone G) hC hS
  have hmem : ∀ {x}, x ∈ interior strip → x ∈ rectangleStrip h := fun hx =>
    openStrip_subset_rectangleStrip h (Punctured.interior_strip_eq_openStrip ▸ hx)
  have hAc : IsFieldContinuous (fun (z : ℝ × ℝ) x => gaugedStructure J h Φ f (Γ z.1) (z.2, x))
      (Icc 0 1 ×ˢ Icc 0 1) := by
    obtain ⟨M, hM⟩ := exists_bound_family hS hC
    have hKc : IsFieldContinuous (fun (z : ℝ × ℝ) x => gaugedStructure J h Φ f G (z.2, x))
        (Icc 0 1 ×ˢ Icc 0 1) := fun z₀ hz₀ ε hε => by
      obtain ⟨δ, hδ, hclose⟩ := exists_close_family hS hC hε
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hδ)]
        with z hz hd x hx
      refine hclose z.2 hz.2 z₀.2 hz₀.2 (lt_of_le_of_lt ?_ hd) x
        (Punctured.interior_strip_subset hx)
      rw [Prod.dist_eq]
      exact le_max_right _ _
    obtain ⟨hRc, -⟩ := hR.isFieldContinuous
    have hb' : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ {P : ℝ × ℝ → RealLinearMaps d},
        Punctured.IsScaledGauge ({0, h} : Finset ℝ) P → ∃ B, ∀ x ∈ interior strip, ‖P x‖ ≤ B :=
      fun _ _ _ hP => hP.bounded.imp fun B hB x hx =>
        (hB x (Punctured.interior_strip_eq_openStrip ▸ hx)).1
    have hRi := hRc.inverse (fun σ hσ x hx => ((hR.change σ hσ).commute x
        (Punctured.interior_strip_subset hx)).1)
      fun σ hσ => hb' σ hσ ((hR.change σ hσ).isScaledGauge hC).2
    have hfst : MapsTo Prod.fst (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) := fun z hz => hz.1
    refine (((hRi.comp continuousOn_fst hfst).mul hKc
        (fun z hz => hb' z.1 hz.1 ((hR.change z.1 hz.1).isScaledGauge hC).2)
        fun z hz => ⟨M, fun x hx => hM z.2 hz.2 x (Punctured.interior_strip_subset hx)⟩).mul
      (hRc.comp continuousOn_fst hfst) (fun z hz => ?_)
      fun z hz => hb' z.1 hz.1 ((hR.change z.1 hz.1).isScaledGauge hC).1).congr
        fun z hz x hx => stripStructure_mul_change hGu (fun p hp => ((hR.change z.1 hz.1).commute p
          (rectangleStrip_eq h ▸ hp)).1) (hΓ z.1) z.2 (hmem hx)
    obtain ⟨B, hB⟩ := hb' z.1 hz.1 ((hR.change z.1 hz.1).isScaledGauge hC).2
    exact ⟨|B| * |M|, fun x hx => (norm_mul_le _ _).trans (mul_le_mul
      ((hB x hx).trans (le_abs_self B))
      ((hM z.2 hz.2 x (Punctured.interior_strip_subset hx)).trans (le_abs_self M))
      (norm_nonneg _) (abs_nonneg B))⟩
  have key := hpath.gaugedSign_eq hs hφ hK hAc (D := D) (b := b)
    (fun σ hσ => hD _ (hpath.invertible σ hσ) (hK σ hσ)
      fun x hx => hone (Γ σ) x (openStrip_subset_rectangleStrip h hx)) hb
  have e : ∀ {P P' : ℝ × ℝ → RealLinearMaps d} (_ : P = P') (hP : IsInvertibleGauge h P)
      (hP' : IsInvertibleGauge h P'), gaugedSign J hh s Φ f hP b = gaugedSign J hh s Φ f hP' b := by
    rintro P _ rfl _ _
    rfl
  rwa [e (show Γ 1 = A' by simp [hΓdef]) _ hA', e (show Γ 0 = A by simp [hΓdef]) _ hA] at key

omit hs hφ hG hGu hS hone hD hb

section Multi

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
  {x y z v : SymmetricProductSpace D.Surface D.d}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R r' K κ : ℝ}
  (H : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v Φ Ψ V W₀ ρ R)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  {f : ℝ × ℝ → Fin D.d → ℂ} (hr' : r' < ρ) (hle : ∀ p, ‖f p‖ ≤ r')
  (hfs : ContDiffOn ℝ ∞ f (rectangleStrip h))
  (hfr : ∀ p ∈ rectangleStrip h, p.1 = 0 ∨ p.1 = 1 → ∀ m, (f p m).im = 0)
  (hκ : 0 < κ) (hf : Punctured.HasPuncturedDecay ({0, h} : Finset ℝ) K κ f)
  {hh : 1 / 5 ≤ h} {s : (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hh → ℤ} {k : ℤ}
  {G G' : ℝ × ℝ → RealLinearMaps D.d}

include hP hJ H hF hr' hle hfs hfr hκ hf in
/-- **The sign does not depend on the gauge.** -/
theorem IsRectangleGauge.gaugedSign_eq (hG : IsRectangleGauge F h Φ x y z v k f G)
    (hG' : IsRectangleGauge F h Φ x y z v k f G')
    (hs : IsRectangleModelSign hh (F.angles x y z v k) s)
    (hφ : IsGenericEnds (F.angles x y z v k))
    (hi : IsInvertibleGauge h G) (hi' : IsInvertibleGauge h G')
    {L : RectangleW D.d hh →L[ℝ] RectangleE D.d h}
    (hL : ∀ (Γ : ℝ × ℝ → RealLinearMaps D.d) (hΓ : IsInvertibleGauge h Γ),
      Punctured.IsFramedStrip ({0, h} : Finset ℝ) (gaugedStructure J h Φ f Γ)
        (gaugedTerm J h Φ f Γ) (F.angles x y z v k 3) (F.angles x y z v k 0)
        (cornerEnds h (F.angles x y z v k)) → IsUnscaled J h Φ f Γ →
      gaugeOperator hh hΓ L =
        rectangleFramedMap hh (gaugedStructure J h Φ f Γ) (gaugedTerm J h Φ f Γ) 1)
    {b : RectangleBorder D.d hh} (hb : IsRectangleFraming b L) :
    gaugedSign J hh s Φ f hi' b = gaugedSign J hh s Φ f hi b := by
  have hS := (hG.isFramedStrip Δ hP hJ H hF hr' hle hfs hfr hκ hf hh).1
  have hball : ∀ p ∈ rectangleStrip h, f p ∈ ball (0 : Fin D.d → ℂ) ρ := fun p _ =>
    mem_ball_zero_iff.2 ((hle p).trans_lt hr')
  have hM := hG'.isStripChange H hG hball rfl
  have hC := isSpaced_pair hh
  obtain ⟨Q, Q', hQ, hQ', hQ0, hQQ, hQ'0⟩ := hM.exists_paths hC
  have hGu : ∀ p ∈ rectangleStrip h, IsUnit (G p) := fun p hp => (hG.frame p hp).1
  have hmem : ∀ {p}, p ∈ rectangleStrip h → p ∈ Punctured.puncturedStrip ({0, h} : Finset ℝ) :=
    fun hp => rectangleStrip_eq h ▸ hp
  have hmid : IsInvertibleGauge h fun p => G p * Q 1 p :=
    (isGaugePath_mul_change hh hi hGu hQ fun _ _ _ => rfl).invertible 1
      (right_mem_Icc.2 zero_le_one)
  have hone := fun (Γ : ℝ × ℝ → RealLinearMaps D.d) p (hp : p ∈ rectangleStrip h) =>
    stripStructure_one Δ hJ (Φ := Φ) (f := f) H.height_pos (G := Γ) hp
  have h1 : gaugedSign J hh s Φ f hmid b = gaugedSign J hh s Φ f hi' b :=
    gaugedSign_eq_of_changePath hs hφ hi hGu hS hone hL hb hQ
      (fun p hp => ((hG'.quotient_spec hG).2 p hp).2.2.trans
        (congrArg (G p * ·) (hQ0 (hmem hp)).symm)) (fun p _ => rfl) hi' hmid
  have h2 : gaugedSign J hh s Φ f hmid b = gaugedSign J hh s Φ f hi b :=
    gaugedSign_eq_of_changePath hs hφ hi hGu hS hone hL hb hQ'
      (fun p hp => by simp [hQ'0 (hmem hp)]) (fun p hp => congrArg (G p * ·) (hQQ (hmem hp)))
      hi hmid
  rw [← h1, h2]

end Multi

end FloerTheory.RectangleSigns

end
