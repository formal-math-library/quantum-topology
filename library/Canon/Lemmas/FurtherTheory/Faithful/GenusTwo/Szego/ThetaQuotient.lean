/-
The determinants of the Szegő kernels near a flat bundle with spinors.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.NearDeterminant
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.NearTheta

/-!
# Determinants of the Szegő kernel near the theta divisor

Near a flat bundle with spinors, for a separating pair `p`, `q`, the inverse of the determinant of
the Szegő kernel at `p` and `q` is smooth, and zero where there are spinors.  The quotients of the
determinants at other points by this one are smooth too.

## Main results

* `FurtherTheory.Faithful.IsSpinorFamily.isSmoothWithin_inv_det`
* `FurtherTheory.Faithful.IsSpinorFamily.isSmoothWithin_det_div_det`
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

/-- The entries of a smooth function with values in matrices are smooth. -/
theorem IsSmoothWithin.entry {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {x : X} {f : X → Matrix (Fin 2) (Fin 2) ℂ} (hf : IsSmoothWithin f s x) (i k : Fin 2) :
    IsSmoothWithin (fun y => f y i k) s x := by
  obtain ⟨F, hF, hfF⟩ := hf
  exact ⟨fun y => F y i k, ((entryCLM i k).restrictScalars ℝ).contDiff.contDiffAt.comp _ hF,
    hfF.mono fun y hy => congrArg (fun M => M i k) hy⟩

variable {Γ : Type*} [Group Γ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Set E}
  {x₀ : E} {ι : E → Γ →* SL(2, ℝ)} {ρ : E → Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {S : E → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {p q z w : ℂ}

namespace IsSpinorFamily

/-- **The inverse of the determinant** of the Szegő kernel at a separating pair is smooth, and zero
where there are spinors. -/
theorem isSmoothWithin_inv_det (h : IsSpinorFamily R x₀ ι ρ)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1)
    (hpq : IsSeparatingPair (ι x₀) (ρ x₀) p q)
    (hS : ∀ᶠ x in 𝓝[regularParameters R ι ρ] x₀, IsSzegoKernel (ι x) (ρ x) (S x))
    (h0 : ∀ᶠ x in 𝓝[R] x₀, ¬ HasNoSpinor (ι x) (ρ x) → S x = 0) :
    IsSmoothWithin (fun x => ((S x p q).det)⁻¹) R x₀ := by
  obtain ⟨m, j, hK, hj⟩ := h.exists_isKernelNear hfree hpq hS
  obtain ⟨r, M, hr, -, hr0, hrS⟩ := hK.exists_frame
  refine (isSmoothWithin_det hr.entry).congr ?_
  filter_upwards [h0, hr0, eventually_nhdsWithin_iff.1 hrS |>.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with x hx hx0 hxS hxR
  by_cases hns : HasNoSpinor (ι x) (ρ x)
  · have h1 := congrArg Matrix.det (hxS ⟨hxR, hns⟩).2.2.1
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact (eq_inv_of_mul_eq_one_left h1).symm
  · have h1 : ¬ IsUnit (r x) := fun hu => hns (HasNoDualForm.hasNoSpinor (hj x hxR ▸ hx0 hu))
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at h1
    rw [hx hns, h1]
    simp

/-- **The quotients of the determinants** of the Szegő kernel by the one at a separating pair are
smooth. -/
theorem isSmoothWithin_det_div_det (h : IsSpinorFamily R x₀ ι ρ)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1)
    (hpq : IsSeparatingPair (ι x₀) (ρ x₀) p q)
    (hS : ∀ᶠ x in 𝓝[regularParameters R ι ρ] x₀, IsSzegoKernel (ι x) (ρ x) (S x))
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet)
    (hqz : ∀ γ, moebius (ι x₀ γ) q ≠ z) (hqw : ∀ γ, moebius (ι x₀ γ) q ≠ w)
    (hwp : ∀ γ, moebius (ι x₀ γ) w ≠ p) (hwz : ∀ γ, moebius (ι x₀ γ) w ≠ z) :
    IsSmoothWithin (fun x => (S x z w).det / (S x p q).det) (regularParameters R ι ρ) x₀ := by
  obtain ⟨m, j, hK, -⟩ := h.exists_isKernelNear hfree hpq hS
  obtain ⟨r, M, hr, hM, -, hrS⟩ := hK.exists_frame
  have hR : regularParameters R ι ρ ⊆ R := sep_subset _ _
  have hi : ∀ᶠ x in 𝓝[regularParameters R ι ρ] x₀, (S x p q)⁻¹ = r x :=
    hrS.mono fun x hx => Matrix.inv_eq_right_inv hx.2.2.2.1
  have t : Tendsto (fun x : E => ((x, q), z)) (𝓝[regularParameters R ι ρ] x₀)
      (𝓝[(R ×ˢ univ) ×ˢ univ] ((x₀, q), z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Continuous.tendsto (by fun_prop) x₀).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun x hx => ⟨⟨hR hx, mem_univ _⟩, mem_univ _⟩)
  have hn := t.eventually
    (hK.isFactorFamily.eventually_forall_moebius_ne hpq.right_mem hz hqz)
  refine isSmoothWithin_det_div (B := fun x => S x z q) (C := fun x => S x p w) (fun i k => ?_)
    (fun i k => ?_) (fun i k => ?_) fun i k => ?_
  · exact ((hr.mono hR).congr hi).entry i k
  · refine IsSmoothWithin.entry (((hM z hz hqz).comp (φ := fun x => (x, z)) (by fun_prop)
      (eventually_mem_nhdsWithin.mono fun x hx => ⟨hR hx, mem_univ _⟩)).congr ?_) i k
    filter_upwards [hi, hrS, hn] with x hx hxS hxn
    rw [hx, hxS.2.2.2.2 z hz hxn]
  · simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact ((hK.isSmoothWithin_right hw hqw hwp).comp (φ := fun x => (x, w)) (by fun_prop)
      (eventually_mem_nhdsWithin.mono fun x hx => ⟨hx, mem_univ _⟩)).entry i k
  · simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact (((hK.isSmoothWithin_sub hw hqw hwp).1 z hz hqz hwz).comp (φ := fun x => (x, z, w))
      (by fun_prop) (eventually_mem_nhdsWithin.mono fun x hx => ⟨hx, mem_univ _⟩)).entry i k

end IsSpinorFamily

end FurtherTheory.Faithful

end
