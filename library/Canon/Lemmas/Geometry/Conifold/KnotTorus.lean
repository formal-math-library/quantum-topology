/-
A Lagrangian torus in the resolved conifold attached to a knot, in the parameter in which its end
is a cone.
-/
import Canon.Geometry.Conifold.SolidTorus
import Canon.Knot.Basic
import Canon.Lemmas.Geometry.Conifold.ChartIsotopy
import Canon.Lemmas.Geometry.Conifold.Conormal
import Canon.Lemmas.Geometry.Conifold.EndAsymptotic
import Canon.Lemmas.Geometry.Conifold.EndLagrangian
import Canon.Lemmas.Geometry.Conifold.EndMaslov
import Canon.Lemmas.Geometry.Conifold.SolidTorusTopology
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Knot tori with a conical parametrisation

* `ConifoldTransition.IsProperSolidTorus.comp_scale`,
  `ConifoldTransition.IsLagrangianImmersion.comp_scale`,
  `ConifoldTransition.HasZeroMaslovClass.comp_scale`: scaling the plane by a positive number.
* `ConifoldTransition.exists_knotTorus`: for a knot, a Lagrangian solid torus of zero Maslov class
  asymptotic to the cone over its unit conormal, isotopic off the zero section to the transferred
  shifted conormal.
-/

open scoped Manifold ContDiff
open Real

noncomputable section

namespace ConifoldTransition

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The scaling of the plane by a real number, as a linear map of the parameters. -/
def planeScale (c : ℝ) : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℂ)

/-- The value of the scaling of the plane. -/
theorem planeScale_apply (c : ℝ) (x : ℝ × ℂ) : planeScale c x = (x.1, c • x.2) := rfl

/-- A scaling by a nonzero number is injective. -/
theorem planeScale_injective {c : ℝ} (hc : c ≠ 0) : Function.Injective (planeScale c) := by
  intro x y h
  rw [planeScale_apply, planeScale_apply, Prod.ext_iff] at h
  exact Prod.ext h.1 (smul_right_injective ℂ hc h.2)

/-- A scaling by a nonzero number is surjective. -/
theorem planeScale_surjective {c : ℝ} (hc : c ≠ 0) : Function.Surjective (planeScale c) :=
  fun y => ⟨(y.1, c⁻¹ • y.2), by rw [planeScale_apply, smul_inv_smul₀ hc]⟩

/-- A proper solid torus stays one when the plane is scaled. -/
theorem IsProperSolidTorus.comp_scale {i : ℝ × ℂ → V} (h : IsProperSolidTorus i) {c : ℝ}
    (hc : c ≠ 0) : IsProperSolidTorus fun x => i (planeScale c x) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1.comp (planeScale c).contDiff, fun t v => h2 t _, fun x => ?_,
    fun x y e => ?_, fun r => ?_⟩
  · rw [show (fun x => i (planeScale c x)) = i ∘ planeScale c from rfl,
      fderiv_comp x (h1.differentiable (by simp) _) (planeScale c).differentiableAt,
      ContinuousLinearMap.fderiv]
    exact (h3 _).comp (planeScale_injective hc)
  · obtain ⟨e2, k, e1⟩ := h4 _ _ e
    exact ⟨smul_right_injective ℂ hc e2, k, e1⟩
  · obtain ⟨R, hR⟩ := (h5 r).exists_norm_le
    refine isBounded_iff_forall_norm_le.2 ⟨max R (|c|⁻¹ * R), fun x hx => ?_⟩
    have hn := hR (planeScale c x) hx
    rw [planeScale_apply, Prod.norm_def, max_le_iff, norm_smul, Real.norm_eq_abs] at hn
    have hc' : 0 < |c| := abs_pos.2 hc
    rw [Prod.norm_def]
    refine max_le_max hn.1 ?_
    rw [inv_mul_eq_div, le_div_iff₀ hc', mul_comm]
    exact hn.2

/-- A Lagrangian immersion stays one when the plane is scaled. -/
theorem IsLagrangianImmersion.comp_scale {T : V → Set V} {η : V → V [⋀^Fin 2]→L[ℝ] ℝ}
    {i : ℝ × ℂ → V} (h : IsLagrangianImmersion T η i) {c : ℝ} (hc : c ≠ 0) :
    IsLagrangianImmersion T η fun x => i (planeScale c x) := by
  refine ⟨h.1.comp (planeScale c).contDiff, fun x => ?_⟩
  rw [show fderiv ℝ (fun x => i (planeScale c x)) x =
      (fderiv ℝ i (planeScale c x)).comp (planeScale c) by
    rw [show (fun x => i (planeScale c x)) = i ∘ planeScale c from rfl,
      fderiv_comp x (h.1.differentiable (by simp) _) (planeScale c).differentiableAt,
      ContinuousLinearMap.fderiv]]
  obtain ⟨hi, hT⟩ := h.2 (planeScale c x)
  refine ⟨hi.comp (planeScale_injective hc), fun w => ?_⟩
  rw [ContinuousLinearMap.coe_comp, (planeScale_surjective hc).range_comp, ← hT w]
  refine and_congr_right fun _ => ⟨fun H u => ?_, fun H u => H _⟩
  obtain ⟨u', rfl⟩ := planeScale_surjective hc u
  exact H u'

/-- A scaling of the last two arguments of the holomorphic volume multiplies it by the square. -/
theorem holomorphicVolume_smul_smul (c : ℝ) (x a b d : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    holomorphicVolume x ![a, c • b, c • d] = (c : ℂ) ^ 2 * holomorphicVolume x ![a, b, d] := by
  simp only [holomorphicVolume, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h : ∀ k : Fin 3, ![a, c • b, c • d] k = (![1, c, c] : Fin 3 → ℝ) k • ![a, b, d] k := by
    intro k; fin_cases k <;> simp
  have hp : (![1, c, c] : Fin 3 → ℝ) (σ 0) * ![1, c, c] (σ 1) * ![1, c, c] (σ 2) = c ^ 2 := by
    have := Equiv.prod_comp σ (![1, c, c] : Fin 3 → ℝ)
    rw [Fin.prod_univ_three, Fin.prod_univ_three] at this
    rw [this]; simp [sq]
  simp only [h]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, lineProjectionDeriv,
    Complex.real_smul]
  rw [← Complex.ofReal_pow, ← hp]
  push_cast
  ring

/-- A solid torus of zero Maslov class keeps it when the plane is scaled positively. -/
theorem HasZeroMaslovClass.comp_scale {i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (h : HasZeroMaslovClass i) {c : ℝ} (hc : 0 < c) :
    HasZeroMaslovClass fun x => i (planeScale c x) := by
  obtain ⟨h1, h2, h3, θ, hθc, hθp, hθ⟩ := h
  refine ⟨h1.comp (planeScale c).contDiff, fun x => h2 _, fun t v => h3 t _,
    fun x => θ (planeScale c x), hθc.comp (planeScale c).continuous, fun t v => hθp t _,
    fun x => ?_⟩
  obtain ⟨hne, harg⟩ := hθ (planeScale c x)
  have e : ∀ u, fderiv ℝ (fun x => i (planeScale c x)) x u =
      fderiv ℝ i (planeScale c x) (planeScale c u) := fun u => by
    rw [show (fun x => i (planeScale c x)) = i ∘ planeScale c from rfl,
      fderiv_comp x (h1.differentiable (by simp) _) (planeScale c).differentiableAt,
      ContinuousLinearMap.fderiv]
    rfl
  have e0 : planeScale c ((1 : ℝ), (0 : ℂ)) = (1, 0) := by simp [planeScale_apply]
  have e1 : ∀ w : ℂ, planeScale c ((0 : ℝ), w) = c • ((0 : ℝ), w) := fun w => by
    simp [planeScale_apply]
  dsimp only
  rw [e, e, e, e0, e1, e1, map_smul, map_smul, holomorphicVolume_smul_smul]
  refine ⟨mul_ne_zero (pow_ne_zero 2 (by exact_mod_cast hc.ne')) hne, ?_⟩
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
    Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
  exact congrArg _ harg

variable {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
  ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}

/-- For a Kähler form asymptotic to the cone form and a knot of the three-sphere there are a
Lagrangian solid torus of zero Maslov class with end on the cone over the unit conormal, and an
isotopy to it, off the zero section, from the transferred shifted conormal. -/
theorem exists_knotTorus (hη : IsKahlerForm η) (hinf : IsAsymptoticToConeForm η)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    let γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))
    ∃ (i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
      (iM : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (T : ℝ)
      (F : ℝ → ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)),
      IsProperSolidTorus i ∧ (∀ x, i x ∈ resolvedConifold \ zeroSection) ∧
      IsLagrangianImmersion resolvedConifoldTangent η i ∧ HasZeroMaslovClass i ∧
      IsAsymptoticToConeInConifold (unitConormal γ) i ∧
      IsProperSolidTorus iM ∧ Set.range iM = displacedConormal γ (fun t => ‖deriv γ t‖) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℂ => F p.1 p.2) ∧
      (∀ x, F 0 x = conifoldMap (liouvilleFlow T (iM x))) ∧ (∀ x, F 1 x = i x) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, IsProperSolidTorus (F u) ∧
        IsAsymptoticToConeInConifold (unitConormal γ) (F u) ∧
        ∀ x, F u x ∈ resolvedConifold \ zeroSection := by
  intro γ
  obtain ⟨N, e₁, e₂, hF⟩ := exists_isKnotFrame K
  obtain ⟨-, -, -, h4, h5, -, -, -, -, -⟩ := hF.displacedTorus_spec
  obtain ⟨r, ε, C, T₁, Φ, hr, -, hε, hε2, hC, himm, hinj, hΦ, hΦ0, hΦe, hΦi, hΦd, hΦC, hΦb,
    hpull⟩ := exists_chartIsotopy hη hinf hF
  have hℓ : ∀ x, chartRadial x = x.2.2.1 := fun x => rfl
  have hΦu : ∀ u, ContDiff ℝ ∞ (Φ u) := fun u =>
    hΦ.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨τ₀, hτ₀⟩ := hF.exists_hasZeroMaslovClass_endTorus hη hℓ hε (hΦu 1)
    (hΦb 1 (Set.right_mem_Icc.2 zero_le_one))
  have hdec : Filter.Tendsto (fun τ : ℝ => Real.exp (-ε * τ)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      ((Filter.tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hε)).2 Filter.tendsto_id)
  obtain ⟨τ, hτ0, hτ1, hτ2, hτr⟩ : ∃ τ, 0 ≤ τ ∧ T₁ ≤ τ ∧ τ₀ ≤ τ ∧
      C * Real.exp (-ε * τ) < r :=
    ((Filter.eventually_ge_atTop 0).and ((Filter.eventually_ge_atTop T₁).and
      ((Filter.eventually_ge_atTop τ₀).and
        ((hdec.const_mul C).eventually (gt_mem_nhds (by simpa using hr)))))).exists
  have hsolid : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      IsProperSolidTorus (endTorus γ N e₁ e₂ (Φ u) τ) := fun u hu =>
    hF.isProperSolidTorus_endTorus hℓ hε.le hC himm hinj (hΦu u) (hΦe u) (hΦi u) (hΦd u)
      (hΦC u hu) hτ0 hτr
  have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have hLag := hF.isLagrangianImmersion_endTorus ((hΦu 1).differentiable (by simp)) hpull hη hτ1
    (hsolid 1 hone)
  set σ := planeScale (Real.exp (-τ))
  have hσ : Real.exp (-τ) ≠ 0 := (Real.exp_pos _).ne'
  have hsurj : Set.range (fun x => displacedTorus γ N e₁ e₂ 1 (σ x)) =
      Set.range (displacedTorus γ N e₁ e₂ 1) :=
    (planeScale_surjective hσ).range_comp (displacedTorus γ N e₁ e₂ 1)
  refine ⟨fun x => endTorus γ N e₁ e₂ (Φ 1) τ (σ x),
    fun x => displacedTorus γ N e₁ e₂ 1 (σ x), τ,
    fun u x => endTorus γ N e₁ e₂ (Φ u) τ (σ x),
    (hsolid 1 hone).comp_scale hσ, fun x => hF.endMap_mem _, hLag.comp_scale hσ,
    (hτ₀ τ hτ2 (hsolid 1 hone) hLag).comp_scale (Real.exp_pos _),
    hF.isAsymptoticToCone_endTorus hℓ hε (by linarith) (hΦu 1) (hΦe 1) (hΦb 1 hone),
    h4.comp_scale hσ, hsurj.trans h5,
    ?_, fun x => ?_, fun x => rfl, fun u hu => ⟨(hsolid u hu).comp_scale hσ,
      hF.isAsymptoticToCone_endTorus hℓ hε (by linarith) (hΦu u) (hΦe u) (hΦb u hu),
      fun x => hF.endMap_mem _⟩⟩
  · exact hF.contDiff_endMap.comp (hΦ.comp (contDiff_fst.prodMk
      ((contDiff_endPoint τ).comp (σ.contDiff.comp contDiff_snd))))
  · beta_reduce
    rw [show Φ 0 = id from funext hΦ0, hF.endTorus_id]

end ConifoldTransition
