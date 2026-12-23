/-
Coordinates near the strand of a link on which a band stands.
-/
import Canon.Lemmas.Analysis.PointPush
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.Manifold.EquationTime
import Canon.Lemmas.Manifold.LineStretch
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CircleCoordinates
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Tubes
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Logarithm

/-!
# Coordinates at the foot of a band

A flat band stands on a component of a link.  Near its foot an equation of the link is a coordinate
of the band, after multiplication by a factor without zeros.  The component has a parametrisation
which passes the foot in a short time.

## Main results

* `FurtherProofs.SingularCube.exists_equation_eq_across`
* `FurtherProofs.SingularCube.exists_circle_of_band`
-/

open Function Manifold Metric Set Filter
open scoped ContDiff Manifold Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.SingularCube

/-- The coordinate of a plane across the line on which `re z = 1`. -/
private def across (p : ℂ × ℝ) : ℂ := ⟨p.1.re - 1, p.2⟩

private def acrossCLM : ℂ × ℝ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun p => ⟨p.1.re, p.2⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => Complex.ext (by simp) (by simp) }

private theorem across_eq (p : ℂ × ℝ) : across p = acrossCLM p - 1 :=
  Complex.ext rfl (sub_zero _).symm

private theorem hasFDerivAt_across (p : ℂ × ℝ) : HasFDerivAt across acrossCLM p := by
  rw [show across = fun p => acrossCLM p - 1 from funext across_eq]
  exact acrossCLM.hasFDerivAt.sub_const 1

/-- Near the points of the line the function `F` is the coordinate up to a factor. -/
private def IsAcross (F : ℂ × ℝ → ℂ) (y : ℝ) : Prop :=
  ∃ a : ℂ × ℝ → ℂ, (∀ᶠ p in 𝓝 (⟨1, y⟩, 0), ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ) ∞ a p) ∧
    a (⟨1, y⟩, 0) ≠ 0 ∧ ∀ᶠ p in 𝓝 (⟨1, y⟩, 0), F p = a p * across p

private theorem exists_isAcross {F : ℂ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) {r : ℝ}
    (h : ∀ y : ℝ, |y| ≤ r → IsConformalAt 𝓘(ℝ, ℂ × ℝ) F across (⟨1, y⟩, 0)) :
    (∀ y : ℝ, |y| ≤ r → IsAcross F y) ∨ ∀ y : ℝ, |y| ≤ r → IsAcross (fun p => conj (F p)) y := by
  let e (v : ℂ × ℝ) (y : ℝ) : ℂ := fderiv ℝ F (⟨1, y⟩, 0) v
  have he (v : ℂ × ℝ) : Continuous (e v) := by
    have h1 : Continuous fun y : ℝ => ((⟨1, y⟩, 0) : ℂ × ℝ) := by
      simp only [Complex.mk_eq_add_mul_I]
      fun_prop
    exact ((hF.continuous_fderiv (by simp)).comp h1).clm_apply continuous_const
  have key {y : ℝ} (hy : |y| ≤ r) : e (1, 0) y ≠ 0 ∧
      ((e (0, 1) y / e (1, 0) y = Complex.I ∧ IsAcross F y) ∨
        (e (0, 1) y / e (1, 0) y = -Complex.I ∧ IsAcross (fun p => conj (F p)) y)) := by
    obtain ⟨a, ha, h0, h1⟩ := h y hy
    have h2 {b : ℂ × ℝ → ℂ} {B : ℂ × ℝ →L[ℝ] ℂ} (hb : HasFDerivAt b B (⟨1, y⟩, 0))
        (hb0 : b (⟨1, y⟩, 0) = 0) (hb1 : ∀ᶠ p in 𝓝 (⟨1, y⟩, 0), F p = a p * b p) (v : ℂ × ℝ) :
        e v y = a (⟨1, y⟩, 0) * B v := by
      have h3 := ((ha.self_of_nhds.mdifferentiableAt (by simp)).differentiableAt.hasFDerivAt.mul
        hb).congr_of_eventuallyEq hb1
      simp only [e, h3.fderiv, hb0]
      simp
    have hg0 : across (⟨1, y⟩, 0) = 0 := Complex.ext (sub_self 1) rfl
    have h4 : acrossCLM (1, 0) = 1 := rfl
    have h5 : acrossCLM (0, 1) = Complex.I := rfl
    rcases h1 with h1 | h1
    · have h3 := h2 (hasFDerivAt_across _) hg0 h1
      rw [h3, h3, mul_div_mul_left _ _ h0, h4, h5, mul_one, div_one]
      exact ⟨h0, .inl ⟨rfl, a, ha, h0, h1⟩⟩
    · have h3 := h2 (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp _
        (hasFDerivAt_across _)) (by simp [hg0]) h1
      rw [h3, h3, mul_div_mul_left _ _ h0]
      exact ⟨by simpa [h4] using h0, .inr ⟨by simp [h4, h5], fun p => conj (a p),
        ha.mono fun p hp => contMDiffAt_complex_conj hp, by simpa using h0,
        h1.mono fun p hp => by simp [hp]⟩⟩
  have hc : ContinuousOn (fun y => e (0, 1) y / e (1, 0) y) (Icc (-r) r) :=
    (he _).continuousOn.div (he _).continuousOn fun y hy => (key (abs_le.2 hy)).1
  by_cases h0 : ∃ y, |y| ≤ r ∧ e (0, 1) y / e (1, 0) y = Complex.I
  · obtain ⟨y₀, hy₀, h0⟩ := h0
    refine .inl fun y hy => ((key hy).2.resolve_right fun h1 => ?_).2
    have h2 := isPreconnected_Icc.constant_of_mapsTo (T := {Complex.I, -Complex.I})
      (Set.toFinite _).isDiscrete hc (fun y hy => (key (abs_le.2 hy)).2.imp And.left And.left)
      (abs_le.1 hy) (abs_le.1 hy₀)
    have h3 : -Complex.I = Complex.I := h1.1.symm.trans (h2.trans h0)
    have h4 := congrArg Complex.im h3
    norm_num at h4
  · exact .inr fun y hy => ((key hy).2.resolve_left fun h1 => h0 ⟨y, hy, h1.1⟩).2

section Equation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {β : ℂ × ℝ → M} {f : M → ℂ}

/-- The factor between a function and the coordinate is smooth and has no zeros. -/
private theorem exists_factor {F : ℂ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) {r : ℝ}
    (h : ∀ y : ℝ, |y| ≤ r → IsAcross F y) : ∃ u : ℂ × ℝ → ℂ, ContDiff ℝ ∞ u ∧
      (∀ y : ℝ, |y| ≤ r → u (⟨1, y⟩, 0) ≠ 0) ∧ ∀ p, |p.1.im| ≤ r → F p = u p * across p := by
  have ha : ContDiff ℝ ∞ across := by
    rw [show across = fun p => acrossCLM p - 1 from funext across_eq]
    exact acrossCLM.contDiff.sub contDiff_const
  obtain ⟨u, hu⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, ℂ × ℝ) (n := ⊤)
    (t := fun p => {v : ℂ | |p.1.im| ≤ r → F p = v * across p})
    (fun p v hv v' hv' a b _ _ hab hp => by
      have h1 : F p = ((a + b : ℝ) : ℂ) * F p := by rw [hab]; simp
      rw [h1]
      simp only [Complex.real_smul, add_mul, mul_assoc, ← hv hp, ← hv' hp]
      push_cast
      ring) fun p => by
      by_cases hp : |p.1.im| ≤ r
      · by_cases h0 : across p = 0
        · have h1 : p = (⟨1, p.1.im⟩, 0) := Prod.ext (Complex.ext
            (sub_eq_zero.1 (congrArg Complex.re h0)) rfl) (congrArg Complex.im h0)
          obtain ⟨a, ha, -, haF⟩ := h _ hp
          rw [← h1] at ha haF
          exact ⟨_, ha.and haF, a, fun q hq => hq.1.contMDiffWithinAt, fun q hq _ => hq.2⟩
        · refine ⟨_, ha.continuous.continuousAt.eventually_ne h0, fun q => F q * (across q)⁻¹,
            fun q hq => (hF.contDiffAt.mul (ha.contDiffAt.inv hq)).contMDiffAt.contMDiffWithinAt,
            fun q hq _ => (inv_mul_cancel_right₀ hq _).symm⟩
      · exact ⟨{q | r < |q.1.im|}, (isOpen_lt continuous_const (by fun_prop)).mem_nhds
          (not_le.1 hp), 0, contMDiffOn_const, fun q hq h => absurd h (not_le.2 hq)⟩
  refine ⟨u, u.contMDiff.contDiff, fun y hy => ?_, hu⟩
  obtain ⟨a, ha, ha0, haF⟩ := h y hy
  have hγ : Continuous fun t : ℝ => ((⟨1 + t, y⟩, 0) : ℂ × ℝ) := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have hγ0 : Tendsto (fun t : ℝ => ((⟨1 + t, y⟩, 0) : ℂ × ℝ)) (𝓝[≠] 0) (𝓝 (⟨1, y⟩, 0)) := by
    have h1 := (hγ.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rwa [add_zero] at h1
  refine (tendsto_nhds_unique ((u.contMDiff.continuous.tendsto _).comp hγ0)
    ((ha.self_of_nhds.continuousAt.tendsto.comp hγ0).congr' ?_)).trans_ne ha0
  filter_upwards [hγ0.eventually haF, self_mem_nhdsWithin] with t ht ht0
  refine mul_right_cancel₀ (b := across (⟨1 + t, y⟩, 0)) (fun h0 => ht0 ?_)
    (ht.symm.trans (hu _ hy))
  have h1 := congrArg Complex.re h0
  simpa [across] using h1

/-- The factor extends to the manifold. -/
private theorem exists_eq_of_isAcross (hβ : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) I ∞ β)
    (hβi : Injective β) (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) {r : ℝ}
    (h : ∀ y : ℝ, |y| ≤ r → IsAcross (f ∘ β) y) :
    ∃ w : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ w ∧ (∀ x, IsConformalAt I w f x) ∧
      ∃ δ > 0, ∀ p : ℂ × ℝ, |p.1.re - 1| ≤ δ → |p.1.im| ≤ r → |p.2| ≤ δ →
        w (β p) = ⟨p.1.re - 1, p.2⟩ := by
  obtain ⟨u, hu, hu0, huF⟩ := exists_factor (hf.comp hβ.contMDiff).contDiff h
  obtain ⟨δ, hδ, hδu⟩ := ((isCompact_Icc (a := -r) (b := r)).image
    (f := fun y : ℝ => ((⟨1, y⟩, 0) : ℂ × ℝ)) (by
      simp only [Complex.mk_eq_add_mul_I]
      fun_prop)).exists_cthickening_subset_open (isOpen_ne_fun hu.continuous continuous_const) (by
        rintro _ ⟨y, hy, rfl⟩
        exact hu0 y (abs_le.2 hy))
  let K : Set (ℂ × ℝ) := (Icc (-δ) δ ×ℂ Icc (-r) r) ×ˢ Icc (-δ) δ
  have hK : IsCompact K := (isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_Icc
  have hKc : Convex ℝ K := (((convex_Icc _ _).linear_preimage Complex.reLm).inter
    ((convex_Icc _ _).linear_preimage Complex.imLm)).prod (convex_Icc _ _)
  have hmem {p : ℂ × ℝ} (h1 : |p.1.re - 1| ≤ δ) (h2 : |p.1.im| ≤ r) (h3 : |p.2| ≤ δ) :
      p - (1, 0) ∈ K := by
    refine ⟨⟨abs_le.1 h1, ?_⟩, ?_⟩
    · simpa using abs_le.1 h2
    · simpa using abs_le.1 h3
  have hK0 : K.Nonempty → (0 : ℂ × ℝ) ∈ K := fun ⟨p, hp⟩ => by
    have h1 : 0 ≤ r := (abs_nonneg _).trans (abs_le.2 hp.1.2)
    exact ⟨⟨⟨by simpa using hδ.le, hδ.le⟩, ⟨by simpa using h1, h1⟩⟩, ⟨by simpa using hδ.le, hδ.le⟩⟩
  obtain ⟨ℓ, hℓ, hℓu⟩ := SymplecticKhovanov.exists_contDiff_exp_eq (f := fun p => u (p + (1, 0))) hK
    (fun p hp => hKc (hK0 ⟨p, hp⟩) hp) (by fun_prop) fun p hp => hδu (mem_cthickening_of_dist_le _
      (⟨1, p.1.im⟩, 0) _ _ ⟨_, hp.1.2, rfl⟩ (max_le ((Complex.dist_of_im_eq (by simp)).trans_le
        (by simpa [Real.dist_eq] using abs_le.2 hp.1.1))
          (by simpa [Real.dist_eq] using abs_le.2 hp.2)))
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 0
  let ψ : ContDiffBump (0 : ℂ × ℝ) := ⟨R, R + 1, hR, by linarith⟩
  let g : M → ℂ := extend β (fun p => ψ (p - (1, 0)) • ℓ (p - (1, 0))) 0
  have hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g := contMDiff_extend_zero hβ hβi
    ((ψ.contDiff.smul hℓ).comp (contDiff_id.sub contDiff_const)).contMDiff
    (isCompact_closedBall (1, 0) (R + 1)) fun p hp => by
      rw [mem_closedBall, dist_eq_norm, ← dist_zero_right] at hp
      rw [ψ.zero_of_le_dist (not_le.1 hp).le, zero_smul]
  have he : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => Complex.exp (-g x) :=
    ContDiff.contMDiff (Complex.contDiff_exp.comp contDiff_neg) |>.comp hg
  refine ⟨fun x => Complex.exp (-g x) * f x, fun x => contMDiffAt_complex_mul (he x) (hf x),
    fun x => ⟨_, .of_forall he, Complex.exp_ne_zero _, .inl (.of_forall fun _ => rfl)⟩, δ, hδ,
    fun p h1 h2 h3 => ?_⟩
  have h4 := hℓu _ (hmem h1 h2 h3)
  rw [sub_add_cancel] at h4
  have h5 : g (β p) = ℓ (p - (1, 0)) := by
    simp only [g, hβi.extend_apply, ψ.one_of_mem_closedBall (hKR (hmem h1 h2 h3)), one_smul]
  have h6 : f (β p) = u p * across p := huF p h2
  beta_reduce
  rw [h5, h6, ← h4, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rfl

/-- **An equation which is a coordinate of the band.**  An equation of a link is the coordinate
across a line in a chart, up to factors and conjugation.  Then it is so up to a factor and
conjugation on the manifold. -/
theorem exists_equation_eq_across (hβ : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) I ∞ β)
    (hβi : Injective β) (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) {r : ℝ}
    (h : ∀ y : ℝ, |y| ≤ r → IsConformalAt 𝓘(ℝ, ℂ × ℝ) (f ∘ β)
      (fun p => (⟨p.1.re - 1, p.2⟩ : ℂ)) (⟨1, y⟩, 0)) :
    ∃ w : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ w ∧ (∀ x, IsConformalAt I w f x) ∧
      ∃ δ > 0, ∀ p : ℂ × ℝ, |p.1.re - 1| ≤ δ → |p.1.im| ≤ r → |p.2| ≤ δ →
        w (β p) = ⟨p.1.re - 1, p.2⟩ := by
  rcases exists_isAcross (hf.comp hβ.contMDiff).contDiff h with h1 | h1
  · exact exists_eq_of_isAcross hβ hβi hf h1
  · obtain ⟨w, hw, hwf, h2⟩ := exists_eq_of_isAcross hβ hβi
      (fun x => contMDiffAt_complex_conj (hf x)) h1
    exact ⟨w, hw, fun x => (hwf x).trans ⟨fun _ => 1, .of_forall fun _ => contMDiffAt_const,
      one_ne_zero, .inr (.of_forall fun y => (one_mul _).symm)⟩, h2⟩

end Equation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {β : ℂ × ℝ → M}

/-- The lines of a band, in the direction of the strands. -/
private def upright : (ℝ × ℝ × ℝ) ≃L[ℝ] ℂ × ℝ := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun p => (⟨p.2.1, p.1⟩, p.2.2)
    invFun := fun q => (q.1.im, q.1.re, q.2)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => Prod.ext (Complex.ext (by simp) (by simp)) rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- **A parametrisation of a circle** which passes a given part of it in a short time. -/
theorem exists_circle_of_band {c : Circle → M} (hc : IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ c)
    (hβ : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ β) (hβi : Injective β)
    (hcβ : ∀ p : ℂ × ℝ, p.1 ∈ bandRegion → |p.2| < 1 / 2 →
      (β p ∈ range c ↔ p.1.re = 1 ∧ p.2 = 0)) :
    ∃ r > 0, ∀ η > 0, ∃ (c' : Circle → M) (g : M → ℂ), ContMDiff (𝓡 1) (𝓡 3) ∞ c' ∧
      range c' = range c ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g ∧ (∀ a, g (c' a) = a) ∧
      (∀ θ : ℝ, |θ| ≤ r → ∃ y : ℝ, |y| < 25 / 8 ∧ c' (Circle.exp θ) = β (⟨1, y⟩, 0)) ∧
      ∀ y : ℝ, |y| ≤ 3 → ∃ θ : ℝ, |θ| < η ∧ c' (Circle.exp θ) = β (⟨1, y⟩, 0) := by
  have hβc := hβ.contMDiff.continuous
  have hline : Continuous fun y : ℝ => ((⟨1, y⟩, 0) : ℂ × ℝ) := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have hmem (y : ℝ) (hy : |y| < 4) : β (⟨1, y⟩, 0) ∈ range c :=
    (hcβ _ ⟨⟨by norm_num, by norm_num⟩, abs_lt.1 hy⟩ (by norm_num)).2 ⟨rfl, rfl⟩
  obtain ⟨a₁, ha₁⟩ := hmem 0 (by norm_num)
  obtain ⟨g, hg, hgc⟩ := exists_angle hc
  let c₀ : Circle → M := fun a => c (a * a₁)
  have hc₀ : ContMDiff (𝓡 1) (𝓡 3) ∞ c₀ := hc.contMDiff.comp contMDiff_mul_right
  let g₀ : M → ℂ := fun y => g y * (a₁⁻¹ : Circle)
  have hg₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g₀ := fun y =>
    contMDiffAt_complex_mul (hg y) contMDiffAt_const
  have hgc₀ (a : Circle) : g₀ (c₀ a) = a := by
    simp only [g₀, c₀, hgc, ← Circle.coe_mul, mul_inv_cancel_right]
  have hr₀ : range c₀ = range c := (Equiv.mulRight a₁).surjective.range_comp c
  -- the circle near the base point lies in the band
  obtain ⟨r, hr, hrβ⟩ : ∃ r > 0, ∀ θ : ℝ, |θ| ≤ r →
      ∃ y : ℝ, |y| < 25 / 8 ∧ c₀ (Circle.exp θ) = β (⟨1, y⟩, 0) := by
    have h1 : IsOpen {p : ℂ × ℝ | |p.1.re - 1| < 1 / 4 ∧ |p.1.im| < 25 / 8 ∧ |p.2| < 1 / 4} :=
      .and (isOpen_lt (by fun_prop) continuous_const)
        (.and (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt (by fun_prop) continuous_const))
    obtain ⟨r, hr, h2⟩ := Metric.isOpen_iff.1 ((hβ.isOpenMap _ h1).preimage
      (hc₀.continuous.comp Circle.exp.continuous)) 0 ⟨(⟨1, 0⟩, 0), by norm_num, by simp [c₀, ha₁]⟩
    refine ⟨r / 2, by positivity, fun θ hθ => ?_⟩
    obtain ⟨p, ⟨h3, h4, h5⟩, h6⟩ := h2 (mem_ball_zero_iff.2 (hθ.trans_lt (half_lt_self hr)))
    have h7 := (hcβ p ⟨⟨by linarith [(abs_lt.1 h3).1], by linarith [(abs_lt.1 h3).2]⟩,
      by linarith [(abs_lt.1 h4).1], by linarith [(abs_lt.1 h4).2]⟩ (by linarith)).1
        (h6 ▸ hr₀ ▸ mem_range_self _)
    exact ⟨p.1.im, h4, h6.symm.trans (congrArg β (Prod.ext (Complex.ext h7.1 rfl) h7.2))⟩
  refine ⟨r, hr, fun η hη => ?_⟩
  -- a short part of the circle near the base point
  obtain ⟨ε, hε, hε3, hεη⟩ : ∃ ε > 0, ε < 3 ∧ ∀ y : ℝ, |y| ≤ ε →
      ∃ θ : ℝ, |θ| < η ∧ c₀ (Circle.exp θ) = β (⟨1, y⟩, 0) := by
    have h1 : ContinuousAt (fun y : ℝ => (g₀ (β (⟨1, y⟩, 0))).arg) 0 := by
      have h2 : g₀ (β (⟨1, 0⟩, 0)) = 1 := by simp [g₀, ← ha₁, hgc]
      exact (Complex.continuousAt_arg (h2 ▸ Complex.one_mem_slitPlane)).comp
        (f := fun y : ℝ => g₀ (β (⟨1, y⟩, 0)))
        (hg₀.continuous.comp (hβc.comp hline)).continuousAt
    obtain ⟨ε, hε, h2⟩ := Metric.continuousAt_iff.1 h1 η hη
    refine ⟨min (ε / 2) 1, by positivity, (min_le_right _ _).trans_lt (by norm_num), fun y hy => ?_⟩
    obtain ⟨a, ha⟩ := hr₀ ▸ hmem y (hy.trans_lt ((min_le_right _ _).trans_lt (by norm_num)))
    have h3 := h2 (x := y) (by
      rw [Real.dist_eq, sub_zero]
      exact hy.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε)))
    refine ⟨(a : ℂ).arg, ?_, by rw [Circle.exp_arg, ha]⟩
    have h4 : (g₀ (β (⟨1, 0⟩, 0))).arg = 0 := by simp [g₀, ← ha₁, hgc]
    rwa [h4, Real.dist_eq, sub_zero, ← ha, hgc₀] at h3
  obtain ⟨L, hL, hL', hLa, hLb, hLε⟩ := SmoothReparam.exists_contDiff_deriv_pos_apply_eq
    (a := -(25 / 8)) (b := 25 / 8) (p := ![-ε, ε]) (q := ![-3, 3])
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simpa using hε)
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; norm_num)
    (fun i => by fin_cases i <;> simp <;> linarith) (fun i => by fin_cases i <;> simp <;> linarith)
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
  have hLm := strictMono_of_deriv_pos hL'
  have hL3 : L (-ε) = -3 ∧ L ε = 3 := ⟨hLε 0, hLε 1⟩
  let ψ : ContDiffBump ((1, 0) : ℝ × ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let q : ℝ × ℝ × ℝ → M := β ∘ upright
  obtain ⟨F, hF, hFq⟩ := exists_diffeomorph_stretch (I := 𝓡 3) (q := q) (fun p =>
    IsLocalDiffeomorphAt.comp _ _ (upright.toDiffeomorph.isLocalDiffeomorph p) (hβ _))
    (hβi.comp upright.injective) hL hL' (by norm_num) hLa hLb ψ.contDiff
    (fun n => ⟨ψ.nonneg, ψ.le_one⟩) (isCompact_closedBall (1, 0) (1 / 4)) fun n hn =>
      ψ.zero_of_le_dist (not_le.1 hn).le
  have hL8 : L (-(25 / 8)) = -(25 / 8) ∧ L (25 / 8) = 25 / 8 := ⟨hLa _ le_rfl, hLb _ le_rfl⟩
  have hFc (z : M) : F z ∈ range c ↔ z ∈ range c := by
    by_cases hz : z ∈ q '' (Icc (-(25 / 8)) (25 / 8) ×ˢ closedBall (1, 0) (1 / 4))
    · obtain ⟨⟨t, n⟩, ⟨ht, hn⟩, rfl⟩ := hz
      have hn' : dist n.1 1 ≤ 1 / 4 ∧ dist n.2 0 ≤ 1 / 4 := max_le_iff.1 (mem_closedBall.1 hn)
      rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_le] at hn'
      have h1 {s : ℝ} (hs : s ∈ Icc (-(25 / 8) : ℝ) (25 / 8)) :
          q (s, n) ∈ range c ↔ n.1 = 1 ∧ n.2 = 0 :=
        hcβ (⟨n.1, s⟩, n.2) ⟨⟨(by linarith : -1 / 2 < n.1), (by linarith : n.1 < 3 / 2)⟩,
          (by linarith [hs.1] : -4 < s), (by linarith [hs.2] : s < 4)⟩
          (hn'.2.trans_lt (by norm_num))
      rw [hFq, h1 ht, h1]
      exact (convex_Icc _ _).add_smul_sub_mem ht
        ⟨hL8.1.symm.trans_le (hLm.monotone ht.1), (hLm.monotone ht.2).trans_eq hL8.2⟩
        ⟨ψ.nonneg, ψ.le_one⟩
    · rw [hF z hz]
  have hFl (y : ℝ) : F (β (⟨1, y⟩, 0)) = β (⟨1, L y⟩, 0) := by
    have h1 := hFq y (1, 0)
    rwa [ψ.one_of_mem_closedBall (mem_closedBall_self ψ.rIn_pos.le), one_mul,
      add_sub_cancel] at h1
  refine ⟨F ∘ c₀, g₀ ∘ F.symm, F.contMDiff.comp hc₀, ?_, hg₀.comp F.symm.contMDiff, fun a => ?_,
    fun θ hθ => ?_, fun y hy => ?_⟩
  · ext z
    rw [range_comp, hr₀]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hFc x).2 hx
    · exact fun hz => ⟨F.symm z, (hFc _).1 (by rwa [F.apply_symm_apply]), F.apply_symm_apply z⟩
  · rw [comp_apply, comp_apply, F.symm_apply_apply, hgc₀]
  · obtain ⟨y, hy, h1⟩ := hrβ θ hθ
    refine ⟨L y, ?_, (congrArg F h1).trans (hFl y)⟩
    rw [abs_lt] at hy ⊢
    exact ⟨hL8.1.symm.trans_lt (hLm hy.1), (hLm hy.2).trans_eq hL8.2⟩
  · obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (neg_le_self hε.le) hL.continuous.continuousOn
      (by rw [hL3.1, hL3.2]; exact abs_le.1 hy)
    obtain ⟨θ, hθ, h1⟩ := hεη x (abs_le.2 hx)
    exact ⟨θ, hθ, (congrArg F h1).trans (hFl x)⟩

end FurtherProofs.SingularCube
