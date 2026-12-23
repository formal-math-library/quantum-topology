/-
The kernel of the normal operator of a curve near a given one.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphError
import Canon.Lemmas.EmbeddedContact.Nearby.GraphImage
import Canon.Lemmas.EmbeddedContact.Nearby.GraphVariation
import Canon.Lemmas.EmbeddedContact.Nearby.LinearisedDecay
import Canon.Lemmas.EmbeddedContact.Nearby.NormalCoordinates
import Canon.Lemmas.FloerApplications.Taubes.Regularity.FramedCurves
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Weights
import Canon.Lemmas.FloerApplications.Taubes.Signs.Translation

/-!
# Kernel functions

A holomorphic curve near an immersed one is the graph of a function.  The elements of the kernel of
its normal operator are functions on the given curve that decay exponentially.  They move the graph
to surfaces that are holomorphic to second order.

## Main results

* `FarFloer.Taubes.IsFramedCurve.exists_kernelFunctions`: **kernel functions**.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold3 Metric Set
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M}

section Pointwise

variable {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Parametrisation M}
  {z : v.Domain}

/-- The kernel of the normal operator. -/
theorem normalPart_linearisedEquation_of_normalOperator {ξ : SectionAlong fun _ : Unit => v}
    (h : normalOperator α J (fun _ : Unit => v) 0 ξ = 0) (hz : z ∈ v.interior) (a : ℂ) :
    normalPart α J v z (linearisedEquation α J v (ξ ()) z a) = 0 := by
  have h1 := DFunLike.congr_fun (congrFun (congrFun h ()) z) a
  have hz' : z ∉ v.punctures := hz
  simpa [normalOperator, normalEquation, hz'] using h1

/-- Normal sections grow slower than every exponential function of the height. -/
theorem exists_forall_metricLength_le_of_mem_normalSections {ξ : SectionAlong fun _ : Unit => v}
    (h : ξ ∈ normalSections α J fun _ : Unit => v) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ v.interior,
      metricLength α J (v.map z).2 (ξ () z) ≤ C * Real.exp (ε * |(v.map z).1|) := by
  obtain ⟨-, -, -, -, ⟨δ, hδ, C, hC⟩, h1⟩ := h ()
  obtain ⟨C', hC'⟩ := h1 ε hε
  refine ⟨max 0 (max C C'), le_max_left _ _, fun z hz => ?_⟩
  rcases le_total 0 (v.map z).1 with h0 | h0
  · refine (hC z hz h0).trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) (le_max_left _ _))
    have h2 := mul_nonneg hδ.le h0
    have h3 := mul_nonneg hε.le (abs_nonneg (v.map z).1)
    linarith
  · refine (hC' z hz h0).trans ?_
    rw [abs_of_nonpos h0, mul_neg, ← neg_mul]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (Real.exp_nonneg _)

end Pointwise

section Jets

variable {v : Parametrisation M} {X f g : v.Domain → ℂ} {z : v.Domain}

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem norm_fieldJet_le_jetSize : ‖fieldJet X f z‖ ≤ jetSize X f z := by
  let df : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
  have h1 := norm_nonneg (f z)
  have h2 := norm_nonneg (df (X z))
  have h3 := norm_nonneg (df (I * X z))
  exact max_le (by change ‖f z‖ ≤ ‖f z‖ + ‖df (X z)‖ + ‖df (I * X z)‖; linarith)
    (max_le (by change ‖df (X z)‖ ≤ ‖f z‖ + ‖df (X z)‖ + ‖df (I * X z)‖; linarith)
      (by change ‖df (I * X z)‖ ≤ ‖f z‖ + ‖df (X z)‖ + ‖df (I * X z)‖; linarith))

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem fieldJet_add_smul (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z) (t : ℝ) :
    fieldJet X (f + t • g) z = fieldJet X f z + t • fieldJet X g z := by
  let df : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
  let dg : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f + t • g) z (df + t • dg) :=
    hf.hasMFDerivAt.add (hg.hasMFDerivAt.const_smul t)
  have h2 : fieldJet X (f + t • g) z =
      (f z + t • g z, (df + t • dg) (X z), (df + t • dg) (I * X z)) :=
    Prod.ext rfl (Prod.ext (DFunLike.congr_fun h1.mfderiv _) (DFunLike.congr_fun h1.mfderiv _))
  exact h2

end Jets

variable {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {E : TangentBundle (𝓡 3) M → M} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- **Kernel functions.**  For a holomorphic curve near an immersed one the elements of the kernel
of its normal operator are functions that decay exponentially, and the surfaces to which they move
the curve are holomorphic to second order. -/
theorem IsFramedCurve.exists_kernelFunctions [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J.1 v σ l e X T A) :
    ∃ δ₁ > 0, ∀ δ₀ ∈ Ioc 0 δ₁, ∃ δ > (0 : ℝ), ∀ᶠ J' in 𝓝 J, ∀ (v' : Parametrisation M) (c : ℝ)
      (h : v.Domain → ℂ) (φ : v.Domain → v'.Domain), v'.IsCurve α J'.1 →
      IsSmallFunction α J.1 v (δ • heightWeight v δ₀) h →
      IsCarried (moved E v (frameSection α J.1 v e h ())) (v'.shift c) φ →
        ∃ K : SectionAlong (fun _ : Unit => v') →ₗ[ℝ] (v.Domain → ℂ),
          ∀ ξ ∈ normalSections α J'.1 fun _ : Unit => v',
            normalOperator α J'.1 (fun _ : Unit => v') 0 ξ = 0 →
              ((∀ z ∈ v.interior, K ξ z = 0) → ∀ z ∈ v'.interior, ξ () z = 0) ∧
              ∃ C : ℝ, IsSmallFunction α J.1 v (C • heightWeight v δ₀) (K ξ) ∧
                ∀ᶠ t in 𝓝 (0 : ℝ), IsNearlyHolomorphic α J'.1
                  (moved E v (frameSection α J.1 v e (h + t • K ξ) ())) X
                    ((C * t ^ 2) • heightWeight v δ₀) := by
  obtain ⟨r₁, hr₁, h1⟩ := exists_forall_surjOn hα hn J.2 hE hv
  obtain ⟨δ₁, hδ₁, r₂, hr₂, h2⟩ := exists_forall_isSmallFunction hα hn hE hv
  obtain ⟨r₃, hr₃, h3⟩ := exists_forall_metricLength_normalDeriv_le hα hn J.2 hE hv
  obtain ⟨r₄, hr₄, h4⟩ := exists_norm_graphTerm_sub_sub_le hα hn J.2 hE hv
  obtain ⟨r₅, hr₅, h5⟩ := exists_metricLength_sub_le hα hn J.2 hE hv
  obtain ⟨r₆, hr₆, h6⟩ := exists_forall_injective_curveDeriv hα hn J.2 hE hv
  obtain ⟨r₇, K₇, hr₇, h7⟩ := exists_forall_abs_height_sub_le hα hn J.2 hE hv
  obtain ⟨r₈, n, x₀, κ, Ω, hr₈, hbox, hcov⟩ := exists_isNormalBox hα hn J.2 hE hv
  obtain ⟨C₀, hC₀⟩ := (hv.isTransverseFrame hα J.2).exists_jetSize_le hα hn
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ > 0, ρ < r₁ ∧ ρ < r₂ ∧ ρ < r₃ ∧ 2 * ρ < r₄ ∧ 2 * ρ < r₅ ∧ ρ < r₆ ∧
      ρ < r₇ ∧ ρ < r₈ := by
    have h (r : ℝ) (hr : 0 < r) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 2 * ρ < r := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with ρ hρ
      linarith [hρ.2]
    obtain ⟨ρ, hρ⟩ := ((h r₁ hr₁).and ((h r₂ hr₂).and ((h r₃ hr₃).and ((h r₄ hr₄).and
      ((h r₅ hr₅).and ((h r₆ hr₆).and ((h r₇ hr₇).and ((h r₈ hr₈).and
        self_mem_nhdsWithin)))))))).exists
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h0 : 0 < ρ⟩ := hρ
    exact ⟨ρ, h0, by linarith, by linarith, by linarith, h4, h5, by linarith, by linarith,
      by linarith⟩
  refine ⟨δ₁, hδ₁, fun δ₀ hδ₀ => ⟨ρ / (|C₀| + 1), by positivity, ?_⟩⟩
  filter_upwards [h2] with J' hJ' v' c h φ hv' hh hφ
  obtain ⟨hρ1, hρ2, hρ3, hρ4, hρ5, hρ6, hρ7, hρ8⟩ := hρr
  have hT2 := hv.isCurve.2.1
  have himm : immersedPart v = v.interior := Set.ext fun z =>
    ⟨fun hz => hz.1, fun hz => ⟨hz, hv.injective_curveDeriv z hz⟩⟩
  have hjet {b : v.Domain → ℝ} {f : v.Domain → ℂ} (hf : IsSmallFunction α J.1 v b f) {z : v.Domain}
      (hz : z ∈ v.interior) : ‖fieldJet X f z‖ ≤ |C₀| * b z := by
    have h0 : 0 ≤ b z := (norm_nonneg _).trans (hf.norm_le z (himm.symm ▸ hz))
    exact norm_fieldJet_le_jetSize.trans ((hC₀ b f hf z (himm.symm ▸ hz)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C₀) h0))
  have hW (z : v.Domain) : heightWeight v δ₀ z ≤ 1 := Real.exp_le_one_iff.2 (by
    have := mul_nonneg hδ₀.1.le (abs_nonneg (v.map z).1)
    linarith)
  have hhs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h v.interior := himm ▸ hh.contMDiffOn
  have hhρ (z : v.Domain) (hz : z ∈ v.interior) : ‖fieldJet X h z‖ ≤ ρ := by
    refine (hjet hh hz).trans ?_
    have h1 : |C₀| * (ρ / (|C₀| + 1) * heightWeight v δ₀ z) ≤ |C₀| * (ρ / (|C₀| + 1) * 1) := by
      gcongr
      exact hW z
    refine h1.trans ?_
    rw [mul_one, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg C₀]
  have hh0 (z : v.Domain) (hz : z ∈ v.interior) : ‖h z‖ ≤ ρ := (norm_fst_le _).trans (hhρ z hz)
  have hi := h6 h hhs fun z hz => (hh0 z hz).trans_lt hρ6
  have hu : (v'.shift c).IsCurve α J'.1 := hv'.shift c
  have hT2' := hu.2.1
  have hGD (z : v.Domain) (hz : z ∈ v.interior) :
      ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun q : v.Domain × ℂ => (constantMove α J.1 E v e q.2).map q.1) (z, h z) ∧
        (normalDeriv α J.1 E v e X z (h z)).IsInvertible := by
    obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcov hz)
    have hr := (hh0 _ hz).trans_lt hρ8
    exact ⟨(hbox j).contMDiffAt_constantMove hv.isCurve.2.2.2.2.1 hζ hr,
      (hbox j).isInvertible_normalDeriv hζ hr⟩
  have hhd {z : v.Domain} (hz : z ∈ v.interior) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z :=
    (hhs.contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt (by simp)
  have hwT : T1Space (moved E v (frameSection α J.1 v e h ())).Domain :=
    inferInstanceAs (T1Space v.Domain)
  -- the equation of the graph
  have heq (z : v.Domain) (hz : z ∈ v.interior) : surfaceOperator v X 0 h z =
      graphTerm α J.1 (complexStructure α J'.1) E v e X z (fieldJet X h z) :=
    (forall_exists_eq_curveDeriv_iff (complexStructure_apply_apply
      (isStableStructure_of_isContactForm hα J'.2)) ((hGD z hz).1.mdifferentiableAt (by simp))
        (hhd hz) hz (hv.isSurfaceField.ne_zero z hz) (hGD z hz).2).1 fun a =>
          hφ.exists_eq_curveDeriv hα J'.2 hu ⟨hz, hi z hz⟩ a
  let K : SectionAlong (fun _ : Unit => v') →ₗ[ℝ] (v.Domain → ℂ) :=
    { toFun ξ z := graphQuotient α J.1 E v e X h z (ξ () (φ z))
      map_add' ξ ξ' := funext fun z => map_add _ _ _
      map_smul' t ξ := funext fun z =>
        map_smul (graphQuotient α J.1 E v e X h z) t (ξ () (φ z)) }
  refine ⟨K, fun ξ hξ hξ0 => ?_⟩
  have hξs : IsSmoothAlong (v'.shift c) (ξ ()) v'.interior := ⟨(hξ ()).2.1, (hξ ()).2.2.1⟩
  have hKs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (K ξ) v.interior := fun z hz => by
    obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcov hz)
    exact ((hbox j).contMDiffAt_graphQuotient (u := v'.shift c) hζ hhs ((hh0 _ hz).trans_lt hρ8)
      (fun z hz => (hφ.contMDiffAt z ⟨hz, hi z hz⟩).contMDiffWithinAt) hφ.mapsTo hφ.map_apply
        hξs).contMDiffWithinAt
  have hKeq (z : v.Domain) (hz : z ∈ v.interior) : surfaceOperator v X 0 (K ξ) z =
      fderiv ℝ (graphTerm α J.1 (complexStructure α J'.1) E v e X z) (fieldJet X h z)
        (fieldJet X (K ξ) z) := by
    obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcov hz)
    refine (hbox j).surfaceOperator_graphQuotient (u := v'.shift c) hα J'.2 hv hζ hhs
      ((hh0 _ hz).trans_lt hρ8) hu hφ hi hξs fun a => ?_
    exact (DFunLike.congr (normalPart_shift v' c _) (DFunLike.congr_fun
      (linearisedEquation_shift v' c (ξ ()) _) a)).trans
        (normalPart_linearisedEquation_of_normalOperator hξ0 (hφ.mapsTo hz) a)
  obtain ⟨C₃, hC₃0, hC₃⟩ := h3 J'.1 J'.2
  have hgrow (ε : ℝ) (hε : 0 < ε) : ∃ C, ∀ z ∈ v.interior,
      ‖K ξ z‖ ≤ C * Real.exp (ε * |(v.map z).1|) := by
    obtain ⟨C₁, hC₁0, hC₁⟩ := exists_forall_metricLength_le_of_mem_normalSections hξ hε
    refine ⟨(1 + 2 * ρ) * (C₃ * (C₁ * Real.exp (ε * (K₇ + |c|)))), fun z hz => ?_⟩
    have hmap : (constantMove α J.1 E v e (h z)).map z =
        ((v'.map (φ z)).1 + c, (v'.map (φ z)).2) := (hφ.map_apply z hz).symm
    set a := (normalDeriv α J.1 E v e X z (h z)).inverse (ξ () (φ z))
    have h8 : normalDeriv α J.1 E v e X z (h z) a = ξ () (φ z) := (hGD z hz).2.self_apply_inverse _
    have h9 : ‖a‖ ≤ C₃ * (C₁ * Real.exp (ε * |(v'.map (φ z)).1|)) := by
      have h9 := (hC₃ z hz (h z) ((hh0 z hz).trans_lt hρ3) a).2
      rw [h8, hmap] at h9
      exact h9.trans (mul_le_mul_of_nonneg_left (hC₁ _ (hφ.mapsTo hz)) hC₃0)
    have h10 : |(v'.map (φ z)).1| ≤ K₇ + |c| + |(v.map z).1| := by
      have h10 := h7 z hz (h z) ((hh0 z hz).trans_lt hρ7)
      rw [hmap] at h10
      have h11 := abs_le.1 h10
      have h12 := neg_abs_le c
      have h13 := neg_abs_le (v.map z).1
      exact abs_le.2 ⟨by linarith [h11.1, le_abs_self c],
        by linarith [h11.2, le_abs_self (v.map z).1]⟩
    have h11 : ‖K ξ z‖ ≤ (1 + 2 * ρ) * ‖a‖ := by
      let dh : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z
      have h12 : ‖dh (X z)‖ ≤ ρ ∧ ‖dh (I * X z)‖ ≤ ρ :=
        ⟨((norm_fst_le _).trans (norm_snd_le (fieldJet X h z))).trans (hhρ z hz),
          ((norm_snd_le _).trans (norm_snd_le (fieldJet X h z))).trans (hhρ z hz)⟩
      have h13 : X z * a.1 = a.1.re • X z + a.1.im • (I * X z) := by
        rw [real_smul, real_smul]
        linear_combination (-X z) * re_add_im a.1
      have h14 : ‖dh (X z * a.1)‖ ≤ ‖a‖ * ρ + ‖a‖ * ρ := by
        rw [h13, map_add, map_smul, map_smul]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
        · exact mul_le_mul ((abs_re_le_norm _).trans (norm_fst_le a)) h12.1 (norm_nonneg _)
            (norm_nonneg a)
        · exact mul_le_mul ((abs_im_le_norm _).trans (norm_fst_le a)) h12.2 (norm_nonneg _)
            (norm_nonneg a)
      have h15 : K ξ z = a.2 - dh (X z * a.1) := rfl
      rw [h15]
      linarith [norm_sub_le a.2 (dh (X z * a.1)), norm_snd_le a]
    refine h11.trans ?_
    rw [mul_assoc (1 + 2 * ρ)]
    refine mul_le_mul_of_nonneg_left (h9.trans ?_) (by positivity)
    rw [mul_assoc C₃, mul_assoc C₁, ← Real.exp_add, ← mul_add]
    gcongr
  obtain ⟨C₁, hC₁⟩ := hJ' h (K ξ) hhs hKs (fun z hz => ⟨(hhρ z hz).trans hρ2.le, heq z hz,
    hKeq z hz⟩) hgrow
  refine ⟨fun h0 y hy => ?_, ?_⟩
  · -- sections without a function are tangent, so they vanish
    obtain ⟨z, hz, rfl⟩ := h1 h hhs (fun z hz => (hh0 z hz).trans hρ1.le) α
      (complexStructure α J'.1) (v'.shift c) φ (hu.isTamedCurve hα J'.2) hφ hy
    obtain ⟨a, ha⟩ := exists_normalDeriv_graphQuotient_add
      ((hGD z hz).1.mdifferentiableAt (by simp)) (hhd hz) (hGD z hz).2 (ξ () (φ z))
    have h8 : graphQuotient α J.1 E v e X h z (ξ () (φ z)) = 0 := h0 z hz
    rw [h8, Prod.mk_zero_zero, map_zero, zero_add, hφ.curveDeriv_eq hu.2.2.2.2.1 ⟨hz, hi z hz⟩,
      curveDeriv_shift] at ha
    have h9 : curveDeriv v' (φ z) 1 ≠ 0 := fun h9 => by
      let dφ : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z
      obtain ⟨b, hb : dφ b = 1⟩ := hφ.surjective_mfderiv hu.2.2.2.2.1 ⟨hz, hi z hz⟩ 1
      have h10 : curveDeriv (moved E v (frameSection α J.1 v e h ())) z b =
          curveDeriv (v'.shift c) (φ z) (dφ b) :=
        hφ.curveDeriv_eq hu.2.2.2.2.1 ⟨hz, hi z hz⟩ b
      rw [hb, curveDeriv_shift, h9] at h10
      rw [hi z hz (h10.trans (map_zero _).symm), map_zero] at hb
      exact zero_ne_one hb
    have h10 := (hξ ()).2.2.2.1 (φ z) hy
    rw [← h10, ← ha]
    exact normalPart_curveDeriv hα J'.2 (hv'.2.2.2.2.2.1 _ hy) h9 _
  · -- the functions decay, and the equation holds to second order
    obtain ⟨C₄, hC₄0, hC₄⟩ := h4 J'.1 J'.2
    obtain ⟨C₅, hC₅0, hC₅⟩ := h5 J'.1 J'.2
    have hW' (z : v.Domain) : heightWeight v δ₁ z ≤ heightWeight v δ₀ z :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hδ₀.2) (abs_nonneg _))
    set B := |C₀| * |C₁|
    have hW0 (z : v.Domain) : 0 ≤ heightWeight v δ₀ z := Real.exp_nonneg _
    have hCW (z : v.Domain) : C₁ * heightWeight v δ₁ z ≤ |C₁| * heightWeight v δ₀ z :=
      mul_le_mul (le_abs_self C₁) (hW' z) (Real.exp_nonneg _) (abs_nonneg C₁)
    have hB (z : v.Domain) (hz : z ∈ v.interior) :
        ‖fieldJet X (K ξ) z‖ ≤ B * heightWeight v δ₀ z := by
      rw [mul_assoc]
      exact (hjet hC₁ hz).trans (mul_le_mul_of_nonneg_left (hCW z) (abs_nonneg C₀))
    refine ⟨max |C₁| (C₅ * (C₄ * B ^ 2)), ?_, ?_⟩
    · have h8 (z : v.Domain) : (C₁ • heightWeight v δ₁) z ≤
          (max |C₁| (C₅ * (C₄ * B ^ 2)) • heightWeight v δ₀) z :=
        (hCW z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hW0 z))
      exact ⟨hC₁.contMDiffOn, fun z hz => (hC₁.norm_le z hz).trans (h8 z), fun z a hz =>
        (hC₁.norm_mfderiv_le z a hz).trans (mul_le_mul_of_nonneg_right (h8 z) (Real.sqrt_nonneg _))⟩
    · have h8 : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * B ≤ ρ :=
        ((continuous_abs.mul continuous_const).tendsto' 0 0 (by simp)).eventually_le_const hρ
      filter_upwards [h8] with t ht z hz
      have hz' : z ∈ v.interior := hz.1
      have hkd := (hKs.contMDiffAt (isOpen_punctured.mem_nhds hz')).mdifferentiableAt (by simp)
      have hq := fieldJet_add_smul (X := X) (hhd hz') hkd t
      have hq' : ‖t • fieldJet X (K ξ) z‖ ≤ ρ := by
        rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left ((hB z hz').trans (mul_le_of_le_one_right (by positivity)
          (hW z))) (abs_nonneg t)).trans ht
      have hq'' : ‖fieldJet X h z + t • fieldJet X (K ξ) z‖ ≤ 2 * ρ := by
        linarith [norm_add_le (fieldJet X h z) (t • fieldJet X (K ξ) z), hhρ z hz']
      obtain ⟨b, hb⟩ := hC₅ (h + t • K ξ) (hhs.add
        ((t • ContinuousLinearMap.id ℝ ℂ).contMDiff.comp_contMDiffOn hKs)) z hz' (by
        refine (norm_fst_le (fieldJet X (h + t • K ξ) z)).trans_lt ?_
        rw [hq]
        exact hq''.trans_lt hρ5)
      refine ⟨b, hb.trans ?_⟩
      have h9 (f : v.Domain → ℂ) : surfaceOperator v X 0 f z =
          (fieldJet X f z).2.1 + I * (fieldJet X f z).2.2 := by
        obtain ⟨L, hL, h9⟩ := surfaceOperator_of_mem (X := X) (T := 0) (f := f) hz'
        rw [h9, hL]
        exact add_zero _
      have h10 : surfaceOperator v X 0 (h + t • K ξ) z =
          surfaceOperator v X 0 h z + t • surfaceOperator v X 0 (K ξ) z := by
        rw [h9, h9, h9, hq]
        simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, real_smul]
        ring
      have h11 := hC₄ z hz' (fieldJet X h z) (t • fieldJet X (K ξ) z)
        ((hhρ z hz').trans_lt (by linarith)) (hq''.trans_lt hρ4)
      dsimp only at h11
      rw [map_smul] at h11
      have h12 : ‖t • fieldJet X (K ξ) z‖ ^ 2 ≤ t ^ 2 * (B ^ 2 * heightWeight v δ₀ z) := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (hB z hz') 2).trans ?_)
          (sq_nonneg t)
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (by nlinarith [hW z, hW0 z]) (sq_nonneg B)
      rw [h10, heq z hz', hKeq z hz', hq, ← norm_neg, neg_sub, ← sub_sub]
      refine (mul_le_mul_of_nonneg_left (h11.trans (mul_le_mul_of_nonneg_left h12 hC₄0))
        hC₅0).trans ?_
      have h13 : C₅ * (C₄ * (t ^ 2 * (B ^ 2 * heightWeight v δ₀ z))) =
          C₅ * (C₄ * B ^ 2) * t ^ 2 * heightWeight v δ₀ z := by ring
      rw [h13]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg t))
        (hW0 z)

end FarFloer.Taubes
