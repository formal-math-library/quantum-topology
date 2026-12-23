import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Core
import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.SelfAdjoint
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Chart

/-!
# Potentials near the double loci

Two points of a configuration of the larger slice are close together.  Near the double locus the
potential, for example that of a Hermitian metric, can be prescribed in the coordinates.

## Main definitions

* `SeidelSmith.IsMetricFamily`: families of Hermitian metrics.
* `SeidelSmith.IsCorePotential`: potentials in coordinates of a point and a small matrix.
* `SeidelSmith.IsCoreChart`: coordinates near the double loci.

## Main results

* `SeidelSmith.IsCoreChart.exists_isPotentialFamily_of_levi`: potentials near the double loci.
* `SeidelSmith.IsCoreChart.exists_isPotentialFamily`: those of Hermitian metrics.
-/

open Filter Function Matrix Polynomial FurtherProofs.SeidelSmith Set SymplecticKhovanov Topology
open scoped ComplexOrder ContDiff Matrix.Norms.Frobenius

namespace SeidelSmith

open Transport

section Metric

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V]

/-- A smooth family of Hermitian metrics on `ℂ²`. -/
structure IsMetricFamily
    (g : P × (V × Matrix (Fin 2) (Fin 2) ℂ) → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  posDef : ∀ z, (g z).PosDef

variable {g : P × (V × Matrix (Fin 2) (Fin 2) ℂ) → Matrix (Fin 2) (Fin 2) ℂ} (hg : IsMetricFamily g)
include hg

/-- The potentials of the metrics are smooth. -/
theorem IsMetricFamily.contDiff_matrixPotential :
    ContDiff ℝ ∞ fun x : P × (V × Matrix (Fin 2) (Fin 2) ℂ) =>
      matrixPotential (fun z => g (x.1, z)) x.2 := by
  have h1 : ContDiff ℝ ∞ fun z : P × (V × Matrix (Fin 2) (Fin 2) ℂ) => ‖z.2.1‖ ^ 2 / 4 := by
    simp only [div_eq_mul_inv]
    exact ((contDiff_norm_sq ℂ).comp (contDiff_fst.comp contDiff_snd)).mul contDiff_const
  have h2 : ContDiff ℝ ∞ fun z => (g z, z.2.2) :=
    hg.contDiff.prodMk (contDiff_snd.comp contDiff_snd)
  have h3 : ContDiff ℝ ∞ fun z => (z.2.2 * ((g z)⁻¹ * z.2.2ᴴ * g z)).trace.re :=
    contDiff_iff_contDiffAt.2 fun z => by
      have h4 := (contDiffAt_trace_mul_adjoint (x := (g z, z.2.2)) (hg.posDef z).isUnit).comp z
        h2.contDiffAt
      exact h4
  exact h1.add h3

end Metric

section Core

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V]

/-- The function `χ` of a point and a matrix is smooth, and it is strictly plurisubharmonic at the
points of `C` and the matrix zero. -/
structure IsCorePotential (C : Set (P × V)) (χ : P × (V × Matrix (Fin 2) (Fin 2) ℂ) → ℝ) :
    Prop where
  contDiff : ContDiff ℝ ∞ χ
  levi_pos : ∀ x ∈ C, ∀ w ≠ 0, 0 < levi (fun z => χ (x.1, z)) (x.2, 0) w

theorem IsMetricFamily.isCorePotential
    {g : P × (V × Matrix (Fin 2) (Fin 2) ℂ) → Matrix (Fin 2) (Fin 2) ℂ} (hg : IsMetricFamily g)
    (C : Set (P × V)) : IsCorePotential C fun x => matrixPotential (fun z => g (x.1, z)) x.2 :=
  ⟨hg.contDiff_matrixPotential, fun x _ _ hw => matrixPotential_pos
    (hg.contDiff.comp (contDiff_prodMk_right x.1)) (fun z => hg.posDef (x.1, z)) hw⟩

variable [FiniteDimensional ℝ P] [FiniteDimensional ℂ V] {B E W U : Type*} [NormedAddCommGroup B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [NormedAddCommGroup U] [InnerProductSpace ℂ U]

/-- Potentials that are given in coordinates of a point and a small matrix near a degeneration. -/
theorem IsCorePotential.exists_isPotentialFamily {G : B × E → W} (hG : Continuous G)
    {b : P × ℝ → B} (hb : Continuous b) {S : Set P} (hS : IsCompact S) {f : P × E → U}
    (hf : ContDiff ℝ ∞ f) (hfd : ∀ p, Differentiable ℂ fun y => f (p, y)) {A : ℝ}
    (hA : ∀ p ∈ S, ∀ y, ‖f (p, y)‖ ≤ A * (1 + ‖y‖))
    {Ψ : P × (V × Matrix (Fin 2) (Fin 2) ℂ) → E} (h : IsHolomorphicFamily Ψ)
    {C : Set (P × V)} (hC : IsCompact C)
    (hi : ∀ x ∈ C, ∀ y ∈ C, x.1 = y.1 → Ψ (x.1, (x.2, 0)) = Ψ (y.1, (y.2, 0)) → x = y)
    (hbij : ∀ x ∈ C, Bijective (fderiv ℂ (fun z => Ψ (x.1, z)) (x.2, 0)))
    {χ : P × (V × Matrix (Fin 2) (Fin 2) ℂ) → ℝ} (hχ : IsCorePotential C χ) {r R : ℝ} (hr : 0 ≤ r)
    (hrR : r < R) (hD : ∀ p ∈ S, ∀ y ∈ level G (b (p, 0)), f (p, y) = 0 → ‖y‖ ≤ R →
      ∃ Q, (p, Q) ∈ C ∧ Ψ (p, (Q, 0)) = y)
    {K : Set (P × V)} (hKC : K ⊆ C) (hK : IsCompact K)
    (hKf : ∀ x ∈ K, f (x.1, Ψ (x.1, (x.2, 0))) = 0 ∧ ‖Ψ (x.1, (x.2, 0))‖ < r) :
    ∃ δ > 0, IsChartOn S (fun p => {z | (p, z.1) ∈ K ∧ ‖z.2‖ < δ}) Ψ ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ Φ : P → E → ℝ, IsPotentialFamily G (fun p => b (p, η)) S 1 Φ ∧
        IsMultipleOn S (fun p => {z | (p, z.1) ∈ K ∧ ‖z.2‖ < δ}) Ψ (fun p => level G (b (p, η))) Φ
          fun p z => χ (p, z) := by
  let j : P × V → P × (V × Matrix (Fin 2) (Fin 2) ℂ) := fun x => (x.1, (x.2, 0))
  have hj : Continuous j := by fun_prop
  obtain ⟨T, hT, hKT, hTi, H⟩ := exists_isPotentialFamily_of_coordinates hG hb hS hf hfd hA h
    (hC.image hj) (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h1
      exact congrArg j (hi x hx y hy (congrArg Prod.fst h1 :) (congrArg Prod.snd h1 :))) (by
      rintro _ ⟨x, hx, rfl⟩
      exact hbij x hx) hχ.contDiff (by
      rintro _ ⟨x, hx, rfl⟩ w hw
      exact hχ.levi_pos x hx w hw) hr hrR (fun p hp y hy hfy hyR => by
      obtain ⟨Q, hQ, hQy⟩ := hD p hp y hy hfy hyR
      exact ⟨(Q, 0), ⟨(p, Q), hQ, rfl⟩, hQy⟩) (K := j '' K) (image_mono hKC) (by
      rintro _ ⟨x, hx, rfl⟩
      exact hKf x hx)
  obtain ⟨δ, hδ, hδT⟩ := Metric.eventually_nhds_iff.1
    (hK.eventually_forall_of_forall_eventually (x₀ := (0 : Matrix (Fin 2) (Fin 2) ℂ))
      (P := fun m x => (x.1, (x.2, m)) ∈ T) fun x hx =>
        (Continuous.tendsto (by fun_prop) _).eventually (hT.mem_nhds (hKT ⟨x, hx, rfl⟩)))
  have hδ' : ∀ p ∈ S, {z : V × Matrix (Fin 2) (Fin 2) ℂ | (p, z.1) ∈ K ∧ ‖z.2‖ < δ} ⊆
      {z | (p, z) ∈ T} := fun p hp z hz => hδT (y := z.2) (by simpa using hz.2) (p, z.1) hz.1
  refine ⟨δ, hδ, hTi.mono hδ', ?_⟩
  filter_upwards [H] with η ⟨Φ, hΦ, hN⟩
  exact ⟨Φ, hΦ, hN.mono hδ' fun s _ => Subset.rfl⟩

end Core

variable {n : ℕ}

/-- Holomorphic coordinates near the double loci over a path of configurations of the smaller
slice. -/
structure IsCoreChart (c : ℝ → Fin (2 * n) → ℂ)
    (Ψ : ℝ × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) → Slice (n + 1)) : Prop
    extends IsHolomorphicFamily Ψ where
  apply_zero : ∀ s Q, Ψ (s, (Q, 0)) = linearChart (place (c s)) 0 0 0 (Q, 0)
  bijective : ∀ s ∈ Icc (0 : ℝ) 1, ∀ Q ∈ fibre n (c s),
    Bijective (fderiv ℂ (fun z => Ψ (s, z)) (Q, 0))

/-- A part of the coordinates near the double locus. -/
def coreTube (c : ℝ → Fin (2 * n) → ℂ) (R δ s : ℝ) : Set (Slice n × Matrix (Fin 2) (Fin 2) ℂ) :=
  {z | z.1 ∈ fibre n (c s) ∧ ‖z.1‖ ≤ R ∧ ‖z.2‖ < δ}

variable {c : ℝ → Fin (2 * n) → ℂ} {Ψ : ℝ × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) → Slice (n + 1)}

/-- **Potentials near the double loci.**  For configurations `c' (s, η)` with two points that
collide for `η = 0` there are potentials that are, near the double locus, a multiple of given ones in
the coordinates.  These need to be strictly plurisubharmonic only after a change that does not matter
over the fibres of the smaller slice. -/
theorem IsCoreChart.exists_isPotentialFamily_of_levi (h : IsCoreChart c Ψ) (hn : 1 ≤ n)
    (hc : ContDiff ℝ ∞ c) {c' : ℝ × ℝ → Fin (2 * (n + 1)) → ℂ} (hc' : Continuous c')
    (hcc : ∀ s ∈ Icc (0 : ℝ) 1, ∏ k, (X - C (c' (s, 0) k)) = X ^ 2 * ∏ k, (X - C (c s k)))
    {τ : ℝ → Slice n × Matrix (Fin 2) (Fin 2) ℂ → ℝ}
    (hτ : ∀ M : ℝ, ∃ χ, IsCorePotential {x | x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ fibre n (c x.1) ∧
      ‖x.2‖ ≤ M} χ ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, z.1 ∈ fibre n (c s) → ∀ w,
        potentialForm (fun z => χ (s, z)) z w = potentialForm (τ s) z w) (R : ℝ) :
    ∃ δ > 0, IsChartOn (Icc 0 1) (coreTube c R δ) Ψ ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ Φ : ℝ → Slice (n + 1) → ℝ,
        IsPotentialFamily (fibreEquation (n + 1)) (fun s => c' (s, η)) (Icc 0 1) 1 Φ ∧
        IsMultipleOn (Icc 0 1) (coreTube c R δ) Ψ (fun s => fibre (n + 1) (c' (s, η))) Φ τ := by
  have h01 : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hp : ContDiff ℝ ∞ fun s => place (c s) := by
    unfold place
    fun_prop
  let T : ℝ → Set (ℝ × Slice n) := fun M => {x | x.1 ∈ Icc 0 1 ∧ x.2 ∈ fibre n (c x.1) ∧ ‖x.2‖ ≤ M}
  have hT : ∀ M, IsCompact (T M) := isCompact_fibre hn h01 hc.continuous
  obtain ⟨r, hr⟩ := (hT R).exists_bound_of_continuousOn
    (f := fun x : ℝ × Slice n => Ψ (x.1, (x.2, 0)))
    (h.contDiff.continuous.comp (by fun_prop)).continuousOn
  obtain ⟨M, hM⟩ := exists_linearChart_eq_of_norm_le hn h01 hc.continuous
    (c' := fun s => c' (s, 0)) hcc (|r| + 2)
  obtain ⟨e, he⟩ := h01.exists_bound_of_continuousOn hp.continuous.continuousOn
  obtain ⟨A, hA⟩ := exists_norm_placeValue_le (n + 1) e
  obtain ⟨χ, hχ, hχτ⟩ := hτ (max R M)
  obtain ⟨δ, hδ, hδi, H⟩ := hχ.exists_isPotentialFamily
    (contDiff_fibreEquation (n + 1)).continuous hc' h01
    (f := fun q : ℝ × Slice (n + 1) => placeValue (place (c q.1)) q.2)
    ((contDiff_placeValue.of_le le_top).restrict_scalars ℝ |>.comp
      ((hp.comp contDiff_fst).prodMk contDiff_snd))
    (fun s => (contDiff_placeValue.comp
      (contDiff_prodMk_right (place (c s)))).differentiable (by simp))
    (fun s hs y => hA _ (he s hs) y) h.toIsHolomorphicFamily (hT (max R M))
    (fun x _ y _ hxy h1 => Prod.ext hxy (by
      rw [h.apply_zero, h.apply_zero, hxy] at h1
      exact injective_linearChart_zero hn _ _ _ _ h1))
    (fun x hx => by exact h.bijective x.1 hx.1 x.2 hx.2.1) (r := |r| + 1) (R := |r| + 2)
    (by positivity) (by linarith)
    (fun s hs y hy hfy hyR => by
      obtain ⟨Q, hQ, hQM, hQy⟩ := hM s hs y ((mem_fibre_iff_fibreEquation (by omega) _ _).2 hy)
        hfy hyR
      exact ⟨Q, ⟨hs, hQ, hQM.trans (le_max_right _ _)⟩, (h.apply_zero s Q).trans (hQy 0 0 0)⟩)
    (K := T R) (fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans (le_max_left _ _)⟩) (hT R) fun x hx => by
      refine ⟨?_, (hr x hx).trans_lt (by linarith [le_abs_self r])⟩
      ext a
      simp [h.apply_zero, placeValue, blockPolynomial_linearChart_zero hn]
  have hδ' : ∀ s ∈ Icc (0 : ℝ) 1, coreTube c R δ s ⊆ {z | (s, z.1) ∈ T R ∧ ‖z.2‖ < δ} :=
    fun s hs z hz => ⟨⟨hs, hz.1, hz.2.1⟩, hz.2.2⟩
  refine ⟨δ, hδ, hδi.mono hδ', ?_⟩
  filter_upwards [H] with η ⟨Φ, hΦ, N, hN, hNχ⟩
  exact ⟨Φ, hΦ, N, hN, fun s hs z hz hzF w => (hNχ s hs z (hδ' s hs hz)
    ((mem_fibre_iff_fibreEquation (by omega) _ _).1 hzF) w).trans
      (congrArg (N * ·) (hχτ s hs z hz.1 w))⟩

/-- The same for the potential of a Hermitian metric. -/
theorem IsCoreChart.exists_isPotentialFamily (h : IsCoreChart c Ψ) (hn : 1 ≤ n)
    (hc : ContDiff ℝ ∞ c) {c' : ℝ × ℝ → Fin (2 * (n + 1)) → ℂ} (hc' : Continuous c')
    (hcc : ∀ s ∈ Icc (0 : ℝ) 1, ∏ k, (X - C (c' (s, 0) k)) = X ^ 2 * ∏ k, (X - C (c s k)))
    {g : ℝ × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hg : IsMetricFamily g) (R : ℝ) :
    ∃ δ > 0, IsChartOn (Icc 0 1) (coreTube c R δ) Ψ ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ Φ : ℝ → Slice (n + 1) → ℝ,
        IsPotentialFamily (fibreEquation (n + 1)) (fun s => c' (s, η)) (Icc 0 1) 1 Φ ∧
        IsMultipleOn (Icc 0 1) (coreTube c R δ) Ψ (fun s => fibre (n + 1) (c' (s, η))) Φ
          fun s => matrixPotential fun z => g (s, z) :=
  h.exists_isPotentialFamily_of_levi hn hc hc' hcc
    (fun _ => ⟨_, hg.isCorePotential _, fun _ _ _ _ _ => rfl⟩) R

end SeidelSmith
