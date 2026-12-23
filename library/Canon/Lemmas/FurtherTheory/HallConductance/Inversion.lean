/-
A gap filter inverts the derivation of the dynamics in a gapped ground state.
-/
import Canon.Lemmas.FurtherTheory.FilterIndependence
import Canon.Lemmas.FurtherTheory.HallConductance.Locality
import Canon.Lemmas.LatticeDynamics.GappedGroundState

/-!
# A filter at the gap inverts the derivation

In a ground state of bounded terms of finite range with the gap inequality, the time average of
`i [H, b]` against a filter at the gap is `-b`, up to a scalar and an element that the state does
not see.

* `FurtherTheory.HasCommutator.eventually_eq`: the commutators with the balls settle.
* `FurtherTheory.isNegligible_filteredEvolution_add`: the inversion.
-/

open Filter Topology MeasureTheory ComplexOrder
open Quantum.Lattice LatticeDynamics

namespace FurtherTheory

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
  {G : SiteGeometry V} {R : ℕ} (hR : ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, G.dist x y ≤ R)

omit [DecidableEq V] in
/-- The average of the adjoint is the adjoint of the average. -/
theorem star_filteredEvolution (τ : ℝ → (A ≃⋆ₐ[ℂ] A)) (W : ℝ → ℝ) (a : A) :
    star (filteredEvolution τ W a) = filteredEvolution τ W (star a) := by
  rw [filteredEvolution, filteredEvolution, ← starL'_apply ℝ,
    ← ContinuousLinearEquiv.integral_comp_comm]
  simp [map_star]

include hR

/-- The commutators of a local element with the Hamiltonians of the balls are eventually equal to
its derivation. -/
theorem HasCommutator.eventually_eq (hι : IsQuasiLocalAlgebra d ι) (x₀ : V) {X : Finset V}
    {b : VolumeOp d X} {c : A} (hc : HasCommutator ι Φ (ι X b) c) :
    ∀ᶠ n in atTop, ballHamiltonian G R ι Φ x₀ n * ι X b - ι X b * ballHamiltonian G R ι Φ x₀ n =
      c := by
  obtain ⟨N, hN⟩ := exists_forall_commutator_eq (ballSequence G R x₀) hι.isLocalNet_localRange
    (X := X)
  have hev := (eventually_ge_atTop N).mono fun n hn => hN (smallTerm ι Φ)
    (fun i => apply_mem_localRange _ _) _ (apply_mem_localRange X b) n hn
  rwa [tendsto_nhds_unique (hc.comp (tendsto_ball_atTop G x₀))
    (tendsto_const_nhds.congr' (hev.mono fun n hn => ?_))]
  rw [← hn, Function.comp_apply, apply_volumeHamiltonian_ball hR hι, add_mul, mul_add,
    (commute_apply_empty hι (Φ ∅) (ι X b)).eq, add_sub_add_left_eq_sub]
  rfl

/-- **A filter at the gap inverts the derivation.** The average of `i [H, b]` is `-b`, up to a
scalar and an element invisible in the state. -/
theorem isNegligible_filteredEvolution_add (x₀ : V) {M : ℝ} (hM : ∀ X, ‖Φ X‖ ≤ M) {ψ : A →ₗ[ℂ] ℂ}
    (hψ : IsGroundState ι Φ ψ) {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ (X : Finset V) (a : VolumeOp d X) (b : A), HasCommutator ι Φ (ι X a) b →
      γ * ((ψ (star (ι X a) * ι X a)).re - ‖ψ (ι X a)‖ ^ 2) ≤ (ψ (star (ι X a) * b)).re)
    {W : ℝ → ℝ} (hW : IsGapFilter γ W) {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ)
    {X : Finset V} {b : VolumeOp d X} {c : A} (hc : HasCommutator ι Φ (ι X b) c) :
    IsNegligible ψ (filteredEvolution τ W (Complex.I • c) + ι X b - ψ (ι X b) • 1) := by
  have hι := hψ.isQuasiLocalAlgebra
  have hs := hψ.isState
  have hsa : ∀ i : SmallSet G R, IsSelfAdjoint (smallTerm ι Φ i) := fun i =>
    (hτ.isSelfAdjoint _).map (ι i.1)
  have hev := fun {S : Finset V} {x : VolumeOp d S} {c : A}
    (hc : HasCommutator ι Φ (ι S x) c) => hc.eventually_eq hR hι x₀
  have key : ∀ {b : VolumeOp d X} {c : A}, HasCommutator ι Φ (ι X b) c →
      ψ (star (filteredEvolution τ W (Complex.I • c) + ι X b - ψ (ι X b) • 1) *
        (filteredEvolution τ W (Complex.I • c) + ι X b - ψ (ι X b) • 1)) = 0 := fun {b c} hc => by
    have h := apply_inverse_commutator_eq_zero (E := ballSequence G R x₀) (h := smallTerm ι Φ)
      hι.isLocalNet_localRange ((norm_nonneg _).trans (hM ∅))
      (fun i => apply_mem_localRange _ _) hsa
      (fun i => by simpa [smallTerm, hι.norm_apply] using hM i.1)
      (tendsto_heisenberg_ballHamiltonian hR hM hτ x₀) hτ.continuous hι.dense_localRange hs hγ
      (fun S x hx => by
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨e, he, he0⟩ := hψ.nonneg S a
        exact (hev he).mono fun n hn => by rw [← hn] at he0; exact he0)
      (fun S x hx => by
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨e, he, -⟩ := hψ.nonneg S a
        exact (hev he).mono fun n hn => by
          have := hgap S a e he
          rw [← hn] at this
          exact this)
      hW.integrable.neg (fun x hx => by
        simp only [Pi.neg_apply, Complex.ofReal_neg, neg_mul, integral_neg, hW.transform x hx,
          neg_div])
      (apply_mem_localRange X b) (hev hc)
    have hJ : filteredEvolution τ W (Complex.I • c) + ι X b - ψ (ι X b) • 1 =
        ι X b - Complex.I • (∫ t, ((-W) t : ℂ) • τ t c) - ψ (ι X b) • 1 := by
      simp only [filteredEvolution, map_smul, Pi.neg_apply, Complex.ofReal_neg, neg_smul,
        integral_neg, smul_neg, sub_neg_eq_add, ← integral_smul, smul_comm Complex.I]
      rw [add_comm]
    rw [hJ]
    exact h
  refine isNegligible_of_apply_eq_zero hs (key hc) ?_
  have hstar := key (b := star b) (c := -star c) ((hc.star.neg).congr fun Λ => by
    have hH : star (ι Λ (Quantum.Lattice.volumeHamiltonian Φ Λ)) =
        ι Λ (Quantum.Lattice.volumeHamiltonian Φ Λ) := by
      rw [hι.apply_volumeHamiltonian, star_sum]
      exact Finset.sum_congr rfl fun Y _ => ((hτ.isSelfAdjoint Y).map (ι Y)).star_eq
    rw [star_sub, star_mul, star_mul, hH, map_star, neg_sub])
  have hz : star (filteredEvolution τ W (Complex.I • c) + ι X b - ψ (ι X b) • 1) =
      filteredEvolution τ W (Complex.I • -star c) + ι X (star b) - ψ (ι X (star b)) • 1 := by
    rw [star_sub, star_add, star_filteredEvolution, star_smul, star_smul, map_star, apply_star hs,
      star_one]
    simp
  rwa [← hz, star_star] at hstar

end FurtherTheory
