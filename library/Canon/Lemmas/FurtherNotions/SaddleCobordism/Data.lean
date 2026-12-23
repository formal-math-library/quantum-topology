/-
Cobordism data from a map of space-time to the Hopf link.
-/
import Canon.Lemmas.InstantonFloer.PerturbationSpace
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.ExactStructure
import Canon.Lemmas.FurtherProofs.SingularModel.PathModel

/-!
# Cobordism data from maps to the Hopf link

A map that describes a surface with a sheet in `ℝ × S³`, and that does not move on the two ends,
gives data on the cobordism: the metric is the round one plus the cone form of the product of its
two numbers, and the model connection is the pullback of the flat connection of the Hopf link.

## Main definition

* `FurtherNotions.SaddleCobordism.hopfMapData`: the data.
-/

open scoped Quaternion ContDiff Matrix ComplexConjugate
open Metric SingularInstanton FurtherProofs.SingularModel FurtherProofs.SingularCube

noncomputable section

namespace FurtherNotions.SaddleCobordism

/-- A function that is constant along a set with a unique derivative has the derivative zero. -/
private theorem deriv_eq_zero_of_forall_mem {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {t : ℝ} {s : Set ℝ} (hs : UniqueDiffWithinAt ℝ s t) (hf : DifferentiableAt ℝ f t)
    (h : ∀ r ∈ s, f r = f t) : deriv f t = 0 :=
  hs.eq_deriv s hf.hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const t s (f t)).congr h rfl)

/-- At a time when the function does not move, the round metric with its cone form is a product. -/
private theorem one_add_surfaceConeForm {ζ : ℝ → ℍ[ℝ] → ℂ} {t : ℝ} {x : ℍ[ℝ]}
    (h : deriv (fun s => ζ s x) t = 0) :
    1 + surfaceConeForm ζ t x = productGram (coneMetric (ζ t) x) := by
  have h0 : surfaceDeriv ζ (t, x) (Pi.single 0 1) = 0 := by
    simp [surfaceDeriv, h, Fin.succ_ne_zero]
  have h1 (k : Fin 3) : surfaceDeriv ζ (t, x) (Pi.single k.succ 1) = frameDeriv k (ζ t) x := by
    simp [surfaceDeriv, Pi.single_apply]
  ext μ ν
  refine Fin.cases ?_ (fun k => ?_) μ <;> refine Fin.cases ?_ (fun l => ?_) ν
  · simp [surfaceConeForm, productGram, h0]
  · simp [surfaceConeForm, productGram, h0, (Fin.succ_ne_zero l).symm]
  · simp [surfaceConeForm, productGram, h0, Fin.succ_ne_zero]
  · simp [surfaceConeForm, productGram, h1, coneMetric, Matrix.one_apply]

variable {S R : Set (ℝ × ℍ[ℝ])} {Ψ : ℝ × ℍ[ℝ] → ℂ × ℂ} {n₁ n₀ : ℕ}
  {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀}

/-- At a time when the map does not move, its metric and its model connection are the products. -/
private theorem slice (h : ContDiff ℝ ∞ Ψ) {t : ℝ} {s : Set ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    {Φ : ℍ[ℝ] → ℂ × ℂ} (ht : t ∈ s) (hΦ : ∀ r ∈ s, ∀ x, Ψ (r, x) = Φ x) (x : ℍ[ℝ]) :
    1 + surfaceConeForm (fun t x => (Ψ (t, x)).1 * (Ψ (t, x)).2) t x =
        productGram (coneMetric (fun x => (Φ x).1 * (Φ x).2) x) ∧
      (pathModel Ψ t).1 x = 0 ∧ ∀ k, (pathModel Ψ t).2 k x = pullModel Φ k x := by
  have h1 : (fun x => Ψ (t, x)) = Φ := funext (hΦ t ht)
  have h2 : HasDerivAt (fun s => Ψ (s, x)) (fderiv ℝ Ψ (t, x) (1, 0)) t :=
    (h.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have h3 : fderiv ℝ Ψ (t, x) (1, 0) = 0 := h2.deriv.symm.trans
    (deriv_eq_zero_of_forall_mem hs h2.differentiableAt fun r hr => by rw [hΦ r hr, hΦ t ht])
  refine ⟨?_, ?_, fun k => ?_⟩
  · rw [one_add_surfaceConeForm]
    · simp only [hΦ t ht]
    · exact deriv_eq_zero_of_forall_mem hs (h2.differentiableAt.fst.mul h2.differentiableAt.snd)
        fun r hr => by rw [hΦ r hr, hΦ t ht]
  · rw [pathModel_fst, pullForm, ContinuousLinearMap.comp_apply, h3, map_zero]
  · rw [← h1]
    rfl

/-- Three complex numbers that span the plane are not all proportional over the reals. -/
private theorem exists_im_mul_conj_ne_zero {z : Fin 3 → ℂ}
    (h : ∀ w, ∃ c : Fin 3 → ℝ, ∑ k, c k • z k = w) : ∃ a b, (z a * conj (z b)).im ≠ 0 := by
  by_contra! H
  have h0 (b : Fin 3) : z b = 0 := by
    obtain ⟨c, hc⟩ := h (Complex.I * z b)
    have h1 : (∑ k, c k • (z k * conj (z b))).im = 0 := by
      simp [Complex.im_sum, H]
    have h2 : ∑ k, c k • (z k * conj (z b)) = Complex.I * (Complex.normSq (z b) : ℂ) := by
      rw [← Complex.mul_conj, ← mul_assoc, ← hc, Finset.sum_mul]
      simp only [smul_mul_assoc]
    rw [h2] at h1
    exact Complex.normSq_eq_zero.1 (by simpa using h1)
  obtain ⟨c, hc⟩ := h 1
  simp [h0] at hc

/-- At a time when the map does not move, the product of its numbers is a defining function of the
link there. -/
theorem isDefiningFunction (h : IsHopfMapAlong S R Ψ) (hS : ∀ p ∈ S, ‖p.2‖ = 1) {t : ℝ} {s : Set ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) (ht : t ∈ s) {Φ : ℍ[ℝ] → ℂ × ℂ}
    (hΦ : ∀ r ∈ s, ∀ x, Ψ (r, x) = Φ x)
    (hΓ : ∀ x, (t, x) ∈ S ↔ ∃ i θ, x = toQuaternion (Γ₁.link i θ)) :
    IsDefiningFunction Γ₁ fun x => (Φ x).1 * (Φ x).2 := by
  have hΦ' : (fun x => Ψ (t, x)) = Φ := funext (hΦ t ht)
  have h1 : ContDiff ℝ ∞ Φ := hΦ' ▸ h.contDiff.comp (contDiff_prodMk_right t)
  have h2 := h.isSurfaceFunctionOn hS
  refine ⟨SmoothOn.of_contDiff (h1.fst.mul h1.snd) subset_rfl, fun x hx => ?_, fun i θ => ?_⟩
  · have h3 := h2.2.2.1 t x hx trivial
    simp only [hΦ t ht] at h3
    exact h3.trans (hΓ x)
  · refine exists_im_mul_conj_ne_zero fun w => ?_
    set y := toQuaternion (Γ₁.link i θ)
    obtain ⟨c, hc⟩ := h2.2.2.2 (t, y) ⟨(hΓ _).2 ⟨i, θ, rfl⟩, trivial⟩ w
    have h3 : DifferentiableAt ℝ (fun s => Ψ (s, y)) t :=
      (h.contDiff.comp (contDiff_prodMk_left y)).differentiable (by simp) t
    have h4 : deriv (fun s => (Ψ (s, y)).1 * (Ψ (s, y)).2) t = 0 :=
      deriv_eq_zero_of_forall_mem hs (h3.fst.mul h3.snd) fun r hr => by simp [hΦ r hr, hΦ t ht]
    simp only [surfaceDeriv, h4, smul_zero, zero_add, hΦ t ht] at hc
    exact ⟨fun k => c k.succ, hc⟩

/-- **Data on a cobordism** from a map that describes the surface and the sheet and does not move on
the ends, where it is `Φ₁` and `Φ₀`. -/
def hopfMapData (h : IsHopfMapAlong S R Ψ) (hS : ∀ p ∈ S, ‖p.2‖ = 1) (hR : IsSheet S R)
    (hS' : HoldsAtEnds (fun t => Prod.mk t ⁻¹' S)
      (· = {x | ∃ i θ, x = toQuaternion (Γ₁.link i θ)})
      (· = {x | ∃ i θ, x = toQuaternion (Γ₀.link i θ)}))
    (hR' : HoldsAtEnds (fun t => Prod.mk t ⁻¹' R)
      (· = {x | ∃ s ∈ Set.Icc (0 : ℝ) 1, x = toQuaternion (Γ₁.arcCoe s)})
      (· = {x | ∃ s ∈ Set.Icc (0 : ℝ) 1, x = toQuaternion (Γ₀.arcCoe s)}))
    {Φ₁ Φ₀ : ℍ[ℝ] → ℂ × ℂ} (hΦ₁ : ∀ t ≤ 0, ∀ x, Ψ (t, x) = Φ₁ x)
    (hΦ₀ : ∀ t, 1 ≤ t → ∀ x, Ψ (t, x) = Φ₀ x) (a₁ : AuxData Γ₁ (pullModel Φ₁))
    (a₀ : AuxData Γ₀ (pullModel Φ₀)) (ha₁ : a₁.metric = coneMetric fun x => (Φ₁ x).1 * (Φ₁ x).2)
    (ha₀ : a₀.metric = coneMetric fun x => (Φ₀ x).1 * (Φ₀ x).2) : CobordismData S a₁ a₀ where
  sheet := R
  metric t x := 1 + surfaceConeForm (fun t x => (Ψ (t, x)).1 * (Ψ (t, x)).2) t x
  model := pathModel Ψ
  secondary₁ _ := 0
  secondary₀ _ := 0
  isSurface := h.isSurface hS
  surface_ends := hS'
  isSheet := hR
  sheet_ends := hR'
  isOrbifoldMetricAlong := isOrbifoldMetricAlong_of_cone fun _ _ _ =>
    ⟨Set.univ, _, fun _ _ => 1, fun _ _ => 1, trivial, h.isSurfaceFunctionOn hS,
      fun _ _ => contDiffOn_const, contDiffOn_const, fun _ _ _ _ =>
        ⟨Matrix.PosDef.one, zero_le_one, fun _ => one_pos, fun _ => by rw [one_smul]⟩⟩
  metric_ends := ⟨fun t ht x _ _ => ha₁ ▸
      (slice h.contDiff (uniqueDiffWithinAt_convex (convex_Iic 0) (by simp) (by simpa)) ht hΦ₁ x).1,
    fun t ht x _ _ => ha₀ ▸
      (slice h.contDiff (uniqueDiffWithinAt_convex (convex_Ici 1) (by simp) (by simpa)) ht hΦ₀ x).1⟩
  isSingularModelAlong := h.isSingularModelAlong hS hR
  model_ends := ⟨fun t ht x _ =>
      (slice h.contDiff (uniqueDiffWithinAt_convex (convex_Iic 0) (by simp) (by simpa)) ht hΦ₁ x).2,
    fun t ht x _ =>
      (slice h.contDiff (uniqueDiffWithinAt_convex (convex_Ici 1) (by simp) (by simpa)) ht hΦ₀ x).2⟩
  isHolonomyPerturbation₁ := isHolonomyPerturbation_zero_of_isOpen
    Γ₁.isClosed_singularSet.isOpen_compl Γ₁.complement_eq_inter _ _
  isHolonomyPerturbation₀ := isHolonomyPerturbation_zero_of_isOpen
    Γ₀.isClosed_singularSet.isOpen_compl Γ₀.complement_eq_inter _ _

end FurtherNotions.SaddleCobordism
