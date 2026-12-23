/-
Paths of submanifolds that are exact for arbitrary potentials link their ends.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Fibres
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.FlatEnd
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Linked

/-!
# Potentials that are not flat far out

A path of submanifolds that are exact for arbitrary potentials is one for potentials that are flat
far out, since it lies in a ball.  So a path of graded ones links its ends.

## Main results

* `SeidelSmith.IsPotentialPath.exists_isPotentialFamily`
* `SeidelSmith.IsGradedPotentialPath.linkedAlong`
-/

open Filter Function Set SymplecticKhovanov Topology
open FurtherProofs.SeidelSmith SeidelSmith.Transport
open scoped ContDiff

noncomputable section

namespace SeidelSmith

/-- A path of submanifolds that are exact for arbitrary potentials is one for potentials that are flat
far out. -/
theorem IsPotentialPath.exists_isPotentialFamily {B E W : Type} [NormedAddCommGroup B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup W]
    [NormedSpace ℂ W] {G : B × E → W} (hG : Continuous G) {c : ℝ → B} (hc : Continuous c)
    {d : ℕ} {Φ : ℝ → E → ℝ} (hΦ : ContDiff ℝ ∞ (uncurry Φ))
    (hpos : ∀ r ∈ Icc (0 : ℝ) 1, ∀ z v, v ≠ 0 → 0 < levi (Φ r) z v) {K : Set E} {f : ℝ → E → E}
    (h : IsPotentialPath d (fun r => level G (c r)) Φ K f) :
    ∃ Ψ, IsPotentialFamily G c (Icc 0 1) 1 Ψ ∧
      IsPotentialPath d (fun r => level G (c r)) Ψ K f := by
  obtain ⟨R, hR⟩ := ((isCompact_Icc.prod h.isCompact).image
    h.contDiff.continuous).isBounded.exists_norm_le
  obtain ⟨Ψ, N, b, hN, hΨ, he⟩ := exists_isPotentialFamily_eq hG hc
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hΦ (fun r hr z _ v _ => hpos r hr z v) R
  obtain ⟨k, hk, hΦk⟩ := h.exact
  refine ⟨Ψ, hΨ, { h with
    exact := ⟨fun r z => N * k r z, contDiff_const.mul hk, fun r hr z hz v hv => ?_⟩ }⟩
  have h1 : Ψ r =ᶠ[𝓝 (f r z)] fun w => N * (Φ r w + b) :=
    (he r hr (f r z) (h.mapsTo r hr hz) (hR _ ⟨(r, z), ⟨hr, hz⟩, rfl⟩)).comp_tendsto
      (Continuous.prodMk_right r).continuousAt
  have h2 : DifferentiableAt ℝ (Φ r) (f r z) :=
    (hΦ.comp (contDiff_prodMk_right r)).differentiable (by simp) _
  have h3 : DifferentiableAt ℝ (k r) z :=
    (hk.comp (contDiff_prodMk_right r)).differentiable (by simp) _
  rw [fderiv_const_mul h3, potentialForm, h1.fderiv_eq, fderiv_const_mul (h2.add_const b),
    fderiv_add_const, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← hΦk r hr z hz v hv,
    potentialForm, mul_neg]

/-- A path of graded submanifolds that are exact for arbitrary potentials is one for potentials that
are flat far out. -/
theorem IsGradedPotentialPath.exists_isPotentialFamily {B E W : Type} [NormedAddCommGroup B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup W]
    [NormedSpace ℂ W] {G : B × E → W} (hG : Continuous G) {c : ℝ → B} (hc : Continuous c)
    {d : ℕ} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {Φ : ℝ → E → ℝ} (hΦ : ContDiff ℝ ∞ (uncurry Φ))
    (hpos : ∀ r ∈ Icc (0 : ℝ) 1, ∀ z v, v ≠ 0 → 0 < levi (Φ r) z v) {K : Set E}
    {f : ℝ → E → E} {θ : E → ℝ → ℝ}
    (h : IsGradedPotentialPath η (fun r => level G (c r)) Φ K f θ) :
    ∃ Ψ, IsPotentialFamily G c (Icc 0 1) 1 Ψ ∧
      IsGradedPotentialPath η (fun r => level G (c r)) Ψ K f θ :=
  have ⟨Ψ, hΨ, hf⟩ := h.toIsPotentialPath.exists_isPotentialFamily hG hc hΦ hpos
  ⟨Ψ, hΨ, { h with toIsPotentialPath := hf }⟩

variable {m : ℕ} {x y : UnorderedConfigurationSpace (Fin (2 * m)) ℂ}

/-- The fibres of the slice are the members of a family. -/
theorem fibre_eq_level (μ : Fin (2 * m) → ℂ) : fibre m μ = level (fibreEquation m) μ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h : IsEmpty (Fin (2 * 0 - 1)) := inferInstanceAs (IsEmpty (Fin 0))
    exact ((eq_univ_of_forall fun y => by simp [fibre, Matrix.charpoly]).trans
      (eq_univ_of_forall fun y => funext fun i => h.elim i).symm)
  · exact (level_fibreEquation hm μ).symm

/-- **A path of graded submanifolds that are exact for arbitrary potentials links its ends.** -/
theorem IsGradedPotentialPath.linkedAlong {c : ℝ → Fin (2 * m) → ℂ} (hc : ContDiff ℝ ∞ c)
    {Φ : ℝ → Slice m → ℝ} (hΦ : ContDiff ℝ ∞ (uncurry Φ))
    (hpos : ∀ r ∈ Icc (0 : ℝ) 1, ∀ z v, v ≠ 0 → 0 < levi (Φ r) z v) {K : Set (Slice m)}
    {f : ℝ → Slice m → Slice m} {θ : Slice m → ℝ → ℝ}
    (h : IsGradedPotentialPath (fibreVolume m) (fun r => fibre m (c r)) Φ K f θ) {p q : Path x y}
    (hq : HasTrace c q) (hqp : q.Homotopic p) {a a' : Slice m → ℝ} (ha : ∀ z ∈ K, θ z 0 = a z)
    (ha' : ∀ z ∈ K, a' (f 1 z) = θ z 1) : LinkedAlong p K a (f 1 '' K) a' := by
  simp only [fibre_eq_level] at h
  obtain ⟨Ψ, hΨ, hΨf⟩ := h.exists_isPotentialFamily (contDiff_fibreEquation m).continuous
    hc.continuous hΦ (fun r hr z v hv => by have h2 := hpos r hr z v hv; exact h2)
  refine ⟨c, q, Ψ, f, θ, hc, hq, hqp, hΨ, ?_, ha, rfl, ha'⟩
  simpa only [fibre_eq_level] using hΨf

end SeidelSmith
