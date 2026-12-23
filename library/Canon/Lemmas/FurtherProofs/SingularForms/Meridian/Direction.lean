/-
One-forms near a meridian of a link with given values along the meridians.
-/
import Canon.Lemmas.InstantonFloer.SmoothHessian
import Canon.Lemmas.Manifold.AvoidCurves
import Canon.Lemmas.FurtherProofs.SingularForms.Meridian.Frame

/-!
# Directions for the holonomies round a link

The monodromy of a flat connection round a link is a section near the link.  There are one-forms
with compact support off the link and the arc which have its values along the meridians.

## Main definition

* `FurtherProofs.InstantonKnot.monodromyAt`: the monodromy as a function of the coordinates.

## Main results

* `FurtherProofs.InstantonKnot.monodromyAt_exp`: its values in polar coordinates.
* `FurtherProofs.InstantonKnot.IsMeridianChart.exists_direction`: the one-forms.
-/

open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology
open Filter Metric Set SingularInstanton GaugeAnalysis.HopfFlat FurtherProofs.PropertyP
open FurtherProofs.InstantonKnot.Model

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The value on the velocity of a curve of a one-form that is a linear function of the differential
of `ζ`. -/
theorem alongCurve_eq_of_frameDeriv (ζ : Orbifold.SimpleFunction) (φ : ℂ →L[ℝ] ℍ[ℝ]) {b : Form}
    {c : ℝ → ℍ[ℝ]} (hc : ∀ s, ‖c s‖ = 1) {τ : ℝ} {w : ℂ} (hd : DifferentiableAt ℝ c τ)
    (hw : HasDerivAt (fun s => ζ.toFun (c s)) w τ)
    (hb : ∀ a, b a (c τ) = φ (frameDeriv a ζ.toFun (c τ))) : alongCurve b c τ = φ w := by
  obtain ⟨k, hk⟩ := exists_sum_smul_mul_imUnit_eq (hc τ)
    (inner_deriv_eq_zero_of_norm_eq_one hc hd.hasDerivAt)
  have h1 : w = fderiv ℝ ζ.extension (c τ) (deriv c τ) := by
    refine hw.unique ((((ζ.contDiff_extension.differentiable (by simp) (c τ)).hasFDerivAt
      ).comp_hasDerivAt τ hd.hasDerivAt).congr_of_eventuallyEq (.of_forall fun s => ?_))
    exact (ζ.extension_apply (hc s)).symm
  rw [alongCurve_eq_radialForm b c (hc τ), h1, ← hk]
  simp only [map_sum, map_smul, radialForm_frame b _ (hc τ), hb, ζ.fderiv_extension (hc τ)]

/-- The monodromy `m` round the link in the frame `g`, as a function of the coordinates. -/
def monodromyAt (g : EuclideanSpace ℝ (Fin 1) × ℂ → ℍ[ℝ]) (m : ℍ[ℝ])
    (q : EuclideanSpace ℝ (Fin 1) × ℂ) : ℍ[ℝ] :=
  g (q.1, Complex.log q.2) * m * star (g (q.1, Complex.log q.2))

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {ζ : ℍ[ℝ] → ℂ}
  {η : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 1)} {U : Set ℍ[ℝ]}
  {S : EuclideanSpace ℝ (Fin 1) × ℂ → ℍ[ℝ]} {t : EuclideanSpace ℝ (Fin 1)} {ε : ℝ}
  {p : EuclideanSpace ℝ (Fin 1) × ℂ} {g : EuclideanSpace ℝ (Fin 1) × ℂ → ℍ[ℝ]} {m : ℍ[ℝ]}

/-- The domain of the monodromy. -/
private theorem mem_polarStrip {q : EuclideanSpace ℝ (Fin 1) × ℂ} (hε : 0 < ε)
    (hq : q ∈ ball (t, (0 : ℂ)) ε) {c : ℂ} (hc : Complex.exp c = q.2) :
    (q.1, c) ∈ polarStrip t ε := by
  rw [← ball_prod_same] at hq
  refine ⟨hq.1, (Real.lt_log_iff_exp_lt hε).2 ?_⟩
  rw [← Complex.norm_exp, hc]
  exact mem_ball_zero_iff.1 hq.2

/-- **The monodromy** in polar coordinates. -/
theorem monodromyAt_exp (hm : ‖m‖ = 1) (hgm : ∀ p ∈ polarStrip t ε, g (p + polarPeriod) = g p * m)
    (hp : p ∈ polarStrip t ε) : monodromyAt g m (p.1, Complex.exp p.2) = g p * m * star (g p) := by
  have h1 : Function.Periodic ((polarStrip t ε).indicator fun p => g p * m * star (g p))
      polarPeriod := by
    intro p
    by_cases hp : p ∈ polarStrip t ε
    · rw [indicator_of_mem hp, indicator_of_mem (add_polarPeriod_mem hp), hgm p hp, star_mul]
      simp only [mul_assoc]
      rw [← mul_assoc m (star m), mul_star_of_norm_eq_one hm, one_mul]
    · rw [indicator_of_notMem hp, indicator_of_notMem fun h => hp (by
        simpa [polarStrip, polarPeriod] using h)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (Complex.exp_log (Complex.exp_ne_zero p.2))
  have h2 : (p.1, Complex.log (Complex.exp p.2)) = p + k • polarPeriod := by
    refine Prod.ext (by simp [polarPeriod]) ?_
    simp [polarPeriod, hk]
  have h3 := h1.zsmul k p
  rw [← h2, indicator_of_mem hp, indicator_of_mem] at h3
  · exact h3
  · refine ⟨hp.1, ?_⟩
    simpa [hk] using hp.2

/-- **The monodromy is smooth** off the link. -/
theorem contDiffOn_monodromyAt (hε : 0 < ε) (hm : ‖m‖ = 1) (hg : ContDiffOn ℝ ∞ g (polarStrip t ε))
    (hgm : ∀ p ∈ polarStrip t ε, g (p + polarPeriod) = g p * m) :
    ContDiffOn ℝ ∞ (monodromyAt g m) (ball (t, 0) ε ∩ {q | q.2 ≠ 0}) := by
  rintro q ⟨hq, h0⟩
  set L : ℂ → ℂ := fun z => Complex.log (z / q.2) + Complex.log q.2 with hL
  have hLe {z : ℂ} (hz : z ≠ 0) : Complex.exp (L z) = z := by
    rw [hL, Complex.exp_add, Complex.exp_log (div_ne_zero hz h0), Complex.exp_log h0,
      div_mul_cancel₀ _ h0]
  have hLs : ContDiffAt ℝ ∞ L q.2 := by
    refine ContDiffAt.add (ContDiffAt.comp q.2 (g := Complex.log) (f := fun z => z / q.2)
      ?_ (contDiffAt_id.div_const _)) contDiffAt_const
    refine (Complex.contDiffAt_log ?_).restrict_scalars ℝ
    rw [div_self h0]
    exact Complex.one_mem_slitPlane
  have h1 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 1) × ℂ => (q.1, L q.2)) q :=
    contDiffAt_fst.prodMk (hLs.comp q contDiffAt_snd)
  have h2 : ContDiffAt ℝ ∞ g (q.1, L q.2) :=
    hg.contDiffAt (isOpen_polarStrip.mem_nhds (mem_polarStrip hε hq (hLe h0)))
  have h3 := h2.comp q h1
  refine (((h3.mul (contDiffAt_const (c := m))).mul (conjugation.contDiff.contDiffAt.comp q h3)
    ).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [isOpen_ball.mem_nhds hq, (isOpen_ne.preimage continuous_snd).mem_nhds h0]
    with z hz hz0
  have h4 := monodromyAt_exp hm hgm (mem_polarStrip hε hz (hLe hz0))
  rw [hLe hz0] at h4
  exact h4

namespace IsMeridianChart

variable (h : IsMeridianChart Γ ζ η U S t ε) (hζ : IsDefiningFunction Γ ζ)
include h hζ

/-- **One-forms** with compact support off the link and the arc which are given multiples of the
differential of the angle round the link over a compact set. -/
theorem exists_direction {W : EuclideanSpace ℝ (Fin 1) × ℂ → ℍ[ℝ]}
    (hW : ContDiffOn ℝ ∞ W (ball (t, 0) ε ∩ {q | q.2 ≠ 0}))
    (hre : ∀ q ∈ ball (t, 0) ε ∩ {q | q.2 ≠ 0}, (W q).re = 0)
    {L : Set (EuclideanSpace ℝ (Fin 1) × ℂ)} (hL : IsCompact L)
    (hLW : L ⊆ ball (t, 0) ε ∩ {q | q.2 ≠ 0}) : ∃ b : Form, (∀ a, SmoothOn (b a) (sphere 0 1)) ∧
      (∀ a x, (b a x).re = 0) ∧ (∃ K ⊆ Γ.complement, IsCompact K ∧ ∀ a, ∀ x ∉ K, b a x = 0) ∧
        ∀ a, ∀ q ∈ L, b a (S q) = (frameDeriv a ζ (S q) / q.2).im • W q := by
  have hD : IsOpen (ball (t, (0 : ℂ)) ε ∩ {q | q.2 ≠ 0}) :=
    isOpen_ball.inter (isOpen_ne.preimage continuous_snd)
  obtain ⟨β, C, hβ, hC, hCD, hβ1, hβ0⟩ := Manifold.exists_cutoff_of_isCompact hL hD hLW
  have hV : Γ.complement ∩ U ⊆ sphere 0 1 := fun x hx => mem_sphere_zero_iff_norm.2 hx.1.1
  have ho := isOpen_cone_inter Γ h.isOpen
  have hVD {x : ℍ[ℝ]} (hx : x ∈ Γ.complement ∩ U) :
      (η x, ζ x) ∈ ball (t, (0 : ℂ)) ε ∩ {q | q.2 ≠ 0} :=
    ⟨h.mem_ball hx.2 hx.1.1, fun h0 => hx.1.2 (.inl ((hζ.2.1 x hx.1.1).1 h0))⟩
  have hCV : S '' C ⊆ Γ.complement ∩ U := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨h.mem_complement (hCD hq).1 (hCD hq).2, h.mem (hCD hq).1⟩
  have hCc : IsCompact (S '' C) :=
    hC.image_of_continuousOn (h.contDiffOn.continuousOn.mono fun q hq => (hCD hq).1)
  have h0 (a : Fin 3) (x : ℍ[ℝ]) (hx : x ∉ S '' C) : (Γ.complement ∩ U).indicator (fun x =>
      (β (η x, ζ x) * (frameDeriv a ζ x / ζ x).im) • W (η x, ζ x)) x = 0 := by
    by_cases hxV : x ∈ Γ.complement ∩ U
    · rw [indicator_of_mem hxV, hβ0 _ fun h1 => hx ⟨_, h1, h.leftInverse hxV.2 hxV.1.1⟩, zero_mul,
        zero_smul]
    · exact indicator_of_notMem hxV _
  refine ⟨fun a => (Γ.complement ∩ U).indicator fun x =>
    (β (η x, ζ x) * (frameDeriv a ζ x / ζ x).im) • W (η x, ζ x), fun a => ?_, fun a x => ?_,
    ⟨S '' C, fun x hx => (hCV hx).1, hCc, h0⟩, fun a q hq => ?_⟩
  · refine SmoothOn.of_support_subset ho (Subset.antisymm (fun x hx => ⟨?_, hV hx⟩) fun x hx => ?_)
      ?_ hCc.isClosed hCV (h0 a)
    · rwa [mem_ofPred_eq, hx.1.1, inv_one, one_smul]
    · simpa [mem_sphere_zero_iff_norm.1 hx.2] using hx.1
    · have h1 : SmoothOn ζ (Γ.complement ∩ U) := hζ.1.mono_sphere hV
      have h2 : SmoothOn (fun x => (η x, ζ x)) (Γ.complement ∩ U) :=
        ContDiffOn.prodMk (fun x hx => (η.contDiff.contDiffAt.comp x (contDiffAt_inv_norm_smul
          (ne_zero_of_mem_cone (fun x hx => mem_sphere_zero_iff_norm.1 (hV hx))
            hx))).contDiffWithinAt) h1
      refine ContDiffOn.congr (ContDiffOn.smul (ContDiffOn.mul (hβ.comp_contDiffOn h2)
        (Complex.imCLM.contDiff.comp_contDiffOn ((h1.frameDeriv hV ho a).mul (ContDiffOn.inv h1
          fun x hx => (hVD hx).2)))) (hW.comp h2 fun x hx => hVD hx)) fun x hx => ?_
      exact indicator_of_mem (s := Γ.complement ∩ U) hx (M := ℍ[ℝ]) _
  · by_cases hx : x ∈ Γ.complement ∩ U
    · simp [indicator_of_mem hx, hre _ (hVD hx)]
    · simp [indicator_of_notMem hx]
  · have h1 := h.apply_eq (hLW hq).1
    refine (indicator_of_mem (s := Γ.complement ∩ U)
      ⟨h.mem_complement (hLW hq).1 (hLW hq).2, h.mem (hLW hq).1⟩ _).trans ?_
    rw [h1, hβ1 q hq, one_mul, ← congrArg Prod.snd h1]

/-- **The value along a meridian** of a multiple of the differential of the angle. -/
theorem alongCurve_direction (hε : 0 < ε) {b : Form} (hp : p ∈ polarStrip t ε) {τ : ℝ} {w : ℍ[ℝ]}
    (hb : ∀ a, b a (polarMap S (p + (0, τ * Complex.I))) = (frameDeriv a ζ
      (polarMap S (p + (0, τ * Complex.I))) / Complex.exp (p.2 + τ * Complex.I)).im • w) :
    alongCurve b (fun τ : ℝ => polarMap S (p + (0, τ * Complex.I))) τ = w := by
  have h1 (τ : ℝ) : ζ (polarMap S (p + (0, τ * Complex.I))) = Complex.exp (p.2 + τ * Complex.I) :=
    congrArg Prod.snd (h.apply_eq (exp_mem_ball hε (line_mem hp τ)))
  have h2 : HasDerivAt (fun τ : ℝ => Complex.exp (p.2 + τ * Complex.I))
      (Complex.exp (p.2 + τ * Complex.I) * Complex.I) τ := by
    refine HasDerivAt.cexp (.const_add _ ?_)
    simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const Complex.I
  have h3 : DifferentiableAt ℝ (polarMap S ∘ fun τ : ℝ => p + (0, τ * Complex.I)) τ :=
    (((h.contDiffOn_polarMap hε).contDiffAt (isOpen_polarStrip.mem_nhds
      (line_mem hp τ))).differentiableAt (by simp)).comp τ (hasDerivAt_line p τ).differentiableAt
  refine (alongCurve_eq_of_frameDeriv hζ.simpleFunction ((Complex.imCLM.comp
    (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (p.2 + τ * Complex.I))⁻¹)).smulRight w)
    (fun τ => (h.mapsTo_polarMap hε (line_mem hp τ)).1) h3 (h2.congr_of_eventuallyEq
      (.of_forall h1)) fun a => (hb a).trans ?_).trans ?_
  · simp [div_eq_inv_mul, IsDefiningFunction.simpleFunction]
  · simp [Complex.exp_ne_zero]

/-- **The holonomies round the link change** from a flat connection in some direction. -/
theorem exists_re_holonomyAround_eq_sin (hε : 0 < ε) {A B : Form} {G : Gram}
    (hA : IsSingularModel Γ A) (hol : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (holonomyAround A fun τ : ℝ => S (t, r * Complex.exp (τ * Complex.I))).re = 0)
    {C : ℝ} (hC : ∀ x, ‖x‖ = 1 → ζ x ≠ 0 → ∀ a, ‖ζ x‖ * G x a a ≤ C)
    (hG : ∀ x ∈ Γ.complement, (G x).PosDef) (hB : B ∈ configurationSpace Γ.complement G A)
    (hflat : ∀ a, ∀ x ∈ Γ.complement, curvatureForm B a x = 0)
    {L : Set (EuclideanSpace ℝ (Fin 1) × ℂ)} (hL : IsCompact L)
    (hLW : L ⊆ ball (t, 0) ε ∩ {q | q.2 ≠ 0}) : ∃ b : Form, (∀ a, SmoothOn (b a) (sphere 0 1)) ∧
      (∀ a x, (b a x).re = 0) ∧ (∃ K ⊆ Γ.complement, IsCompact K ∧ ∀ a, ∀ x ∉ K, b a x = 0) ∧
        ∀ s : ℝ, ∀ p ∈ polarStrip t ε, (∀ τ : ℝ, (p.1, Complex.exp (p.2 + τ * Complex.I)) ∈ L) →
          (holonomyAround (B + s • b) fun τ : ℝ => polarMap S (p + (0, τ * Complex.I))).re =
            Real.sin (2 * Real.pi * s) := by
  have hBs (a : Fin 3) : SmoothOn (B a) Γ.complement := by
    simpa [SmoothOn] using (hB.2.1 a).add (hA.1 a)
  have hBre (a : Fin 3) (x : ℍ[ℝ]) (hx : x ∈ Γ.complement) : (B a x).re = 0 := by
    rw [← sub_add_cancel (B a x) (A a x), Quaternion.re_add, hA.2.1 a x hx, add_zero]
    exact (hB.2.2.1 x hx).2 a
  have hα := h.isConnectionOn hε hBs hBre
  obtain ⟨g, m, hg, hm, hgm⟩ := h.exists_isFrameAlong hε hBs hBre hflat
  have hm0 := h.re_eq_zero hε hA hol hC hG hB hα hg hgm
  have hre (q : ℍ[ℝ]) (w : ℍ[ℝ]) (hq : ‖q‖ = 1) : (q * w * star q).re = w.re := by
    rw [PropertyP.re_mul_comm, ← mul_assoc, star_mul_of_norm_eq_one hq, one_mul]
  obtain ⟨b, hb1, hb2, hb3, hb4⟩ := h.exists_direction hζ (contDiffOn_monodromyAt hε hm
    hg.contDiffOn hgm) (fun q hq => (hre _ _ (hg.norm_eq_one _ (mem_polarStrip hε hq.1
      (Complex.exp_log hq.2)))).trans hm0) hL hLW
  refine ⟨b, hb1, hb2, hb3, fun s p hp hpL => ?_⟩
  have hmm : m * m = -1 := mul_self_eq_neg_one_of_re_eq_zero hm0 hm
  rw [h.holonomyAround_eq hε hα hg hgm hp (s := s)
    (e := fun τ => Real.cos (s * τ) • 1 - Real.sin (s * τ) • m) (by simp) (fun τ => ?_) fun τ => ?_]
  · rw [hre _ _ (hg.norm_eq_one _ hp)]
    simp [mul_sub, hmm, hm0, mul_comm s]
  · have h1 : HasDerivAt (fun τ : ℝ => s * τ) s τ := by simpa using (hasDerivAt_id τ).const_mul s
    refine ((h1.cos.smul_const (1 : ℍ[ℝ])).sub (h1.sin.smul_const m)).congr_deriv ?_
    simp only [mul_sub, mul_smul_comm, mul_one, hmm]
    module
  · have h1 := h.alongCurve_direction hζ hε hp (b := b) (τ := τ) fun a =>
      hb4 a _ (by simpa using hpL τ)
    rw [← monodromyAt_exp hm hgm (line_mem hp τ)]
    refine Eq.trans ?_ (congrArg (fun w => alongCurve B _ τ + s • w) h1)
    simp only [alongCurve, Pi.add_apply, Pi.smul_apply]
    module

end IsMeridianChart

end FurtherProofs.InstantonKnot
