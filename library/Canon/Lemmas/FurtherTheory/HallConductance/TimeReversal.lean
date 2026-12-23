/-
Time reversal of the Kubo formula.
-/
import Canon.Lemmas.Quantum.CommutingProjector.KuboVanishing
import Canon.Quantum.Lattice.KuboHall
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Time reversal of the Kubo formula

A time reversal is a multiplicative conjugate-linear map of the quasi-local algebra into itself that
fixes the terms of the interaction and the charges.  It turns the dynamics round and the sign of a
current, so it changes the response of a pair of terms to minus its conjugate, up to the reflection
of the weight.

* `FurtherTheory.isGapFilter_neg_comp_neg`: the reflected weight.
* `FurtherTheory.IsTimeReversal`: the maps.
* `FurtherTheory.IsTimeReversal.apply_evolution`: the dynamics runs backwards.
* `FurtherTheory.IsTimeReversal.kuboSummand_eq`: the response.
* `FurtherTheory.IsTimeReversal.apply_gappedGroundState`: a unique ground state is conjugated.
-/

open Filter Topology MeasureTheory ComplexOrder
open Quantum.Lattice

namespace FurtherTheory

/-- The reflected negative of a filter at a gap is again one. -/
theorem isGapFilter_neg_comp_neg {γ : ℝ} {W : ℝ → ℝ} (h : IsGapFilter γ W) :
    IsGapFilter γ fun t => -W (-t) := by
  refine ⟨h.integrable.comp_neg.neg, fun n => ?_, fun ω hω => ?_⟩
  · have hneg : Tendsto (fun t : ℝ => -t) (cocompact ℝ) (cocompact ℝ) :=
      (Homeomorph.neg ℝ).map_cocompact.le
    exact (((h.decay n).comp_tendsto hneg).congr_right fun t => by simp).neg_left
  · have h1 := h.transform (-ω) (by rwa [abs_neg])
    rw [← integral_neg_eq_self] at h1
    simp only [Complex.ofReal_neg, mul_neg, neg_mul, neg_neg, div_neg, integral_neg] at h1 ⊢
    rw [h1, neg_neg]

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]

/-- The continuous ring homomorphism `Θ` is conjugate-linear and fixes the terms of `Φ` and the
on-site charges `Q`. -/
structure IsTimeReversal (ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A)
    (Φ : ∀ X : Finset V, VolumeOp d X) (Q : ∀ j : V, VolumeOp d {j}) (Θ : A →+* A) : Prop where
  continuous : Continuous Θ
  map_I_smul : ∀ a, Θ (Complex.I • a) = -(Complex.I • Θ a)
  map_star : ∀ a, Θ (star a) = star (Θ a)
  map_local : ∀ X a, ∃ b, Θ (ι X a) = ι X b
  map_term : ∀ Z, Θ (ι Z (Φ Z)) = ι Z (Φ Z)
  map_charge : ∀ j, Θ (ι {j} (Q j)) = ι {j} (Q j)

namespace IsTimeReversal

variable {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
  {Q : ∀ j : V, VolumeOp d {j}} {Θ : A →+* A} (h : IsTimeReversal ι Φ Q Θ)

include h

theorem map_ofReal_smul (r : ℝ) (a : A) : Θ ((r : ℂ) • a) = (r : ℂ) • Θ a := by
  simpa only [Complex.coe_smul] using map_real_smul Θ h.continuous r a

theorem map_smul (z : ℂ) (a : A) : Θ (z • a) = star z • Θ a := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [add_smul, mul_smul, map_add, h.map_ofReal_smul, h.map_ofReal_smul, h.map_I_smul, smul_neg,
    ← sub_eq_add_neg, smul_smul, ← sub_smul]
  congr 1
  apply Complex.ext <;> simp

/-- The Hamiltonians of the volumes are fixed. -/
theorem map_volumeHamiltonian (hι : IsQuasiLocalAlgebra d ι) (Λ : Finset V) :
    Θ (ι Λ (volumeHamiltonian Φ Λ)) = ι Λ (volumeHamiltonian Φ Λ) := by
  rw [hι.apply_volumeHamiltonian, map_sum]
  exact Finset.sum_congr rfl fun Z _ => h.map_term Z

/-- Time runs backwards. -/
theorem apply_evolution {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ) (t : ℝ) (a : A) :
    Θ (τ t a) = τ (-t) (Θ a) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hι := hτ.isQuasiLocalAlgebra
  have hc : ∀ t, Continuous (τ t) := fun t => (StarAlgEquiv.isometry (τ t)).continuous
  refine congrFun (Continuous.ext_on hι.dense (h.continuous.comp (hc t))
    ((hc (-t)).comp h.continuous) ?_) a
  rintro _ hx
  obtain ⟨X, b, rfl⟩ := Set.mem_iUnion.1 hx
  obtain ⟨b', hb'⟩ := h.map_local X b
  have h1 := (h.continuous.tendsto _).comp (hτ.tendsto t X b)
  show Θ (τ t (ι X b)) = τ (-t) (Θ (ι X b))
  rw [hb']
  refine tendsto_nhds_unique h1 ((hτ.tendsto (-t) X b').congr fun Λ => ?_)
  simp only [Function.comp_apply, map_mul, hb', NormedSpace.map_exp Θ h.continuous, map_neg,
    h.map_smul, h.map_volumeHamiltonian hι, star_mul', Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg, mul_neg, neg_mul]

/-- The average of the current of a term turns into that for the weight `-W (-t)`. -/
theorem apply_filteredEvolution {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ) {W : ℝ → ℝ}
    (hW : Integrable W) (S : Set V) (Z : Finset V) :
    Θ (filteredEvolution τ W (boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q S Z)) =
      filteredEvolution τ (fun t => -W (-t))
        (boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q S Z) := by
  set J := boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q S Z with hJ
  have hΘJ : Θ J = -J := by
    have hq : ∀ X, Θ (regionCharge hτ.isQuasiLocalAlgebra Q X) =
        regionCharge hτ.isQuasiLocalAlgebra Q X := fun X => by
      rw [regionCharge, map_sum]
      exact Finset.sum_congr rfl fun j _ => h.map_charge j
    rw [hJ, boundaryCurrent, h.map_I_smul, map_sub, map_mul, map_mul, h.map_term, hq]
  have hint : Integrable fun t => (W t : ℂ) • τ t J :=
    ((hW.ofReal (𝕜 := ℂ)).smul_bdd ‖J‖ (hτ.continuous J).aestronglyMeasurable
      (.of_forall fun t => le_of_eq (StarAlgEquiv.norm_map _ _))).congr (.of_forall fun _ => rfl)
  calc Θ (filteredEvolution τ W J)
      = ∫ t, Θ ((W t : ℂ) • τ t J) :=
        (((Θ : A →+ A).toRealLinearMap h.continuous).integral_comp_comm hint).symm
    _ = ∫ t, (fun s => ((-W (-s) : ℝ) : ℂ) • τ s J) (-t) := by
        refine integral_congr_ae (.of_forall fun t => ?_)
        simp only [h.map_ofReal_smul, h.apply_evolution hτ, hΘJ, map_neg, neg_neg,
          Complex.ofReal_neg, neg_smul, smul_neg]
    _ = filteredEvolution τ (fun t => -W (-t)) J :=
        integral_neg_eq_self (fun s => ((-W (-s) : ℝ) : ℂ) • τ s J) volume

/-- The response of a pair of terms turns into minus its conjugate in a functional that is
conjugated by the time reversal. -/
theorem kuboSummand_eq {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ) {ψ : A →ₗ[ℂ] ℂ}
    (hψ : ∀ a, ψ (Θ a) = star (ψ a)) {W : ℝ → ℝ} (hW : Integrable W) (S₁ S₂ : Set V)
    (p : Finset V × Finset V) :
    kuboSummand hτ ψ (fun t => -W (-t)) Q S₁ S₂ p = -star (kuboSummand hτ ψ W Q S₁ S₂ p) := by
  simp only [kuboSummand, ← h.apply_filteredEvolution hτ hW, ← map_mul, ← map_sub, hψ, star_mul',
    Complex.star_def, Complex.conj_I, neg_mul, neg_neg]

/-- The only ground state is conjugated. -/
theorem apply_gappedGroundState {ψ : A →ₗ[ℂ] ℂ} {γ : ℝ} (hψ : IsGappedGroundState ι Φ ψ γ) (a : A) :
    ψ (Θ a) = star (ψ a) := by
  have hg := hψ.isGroundState
  have hι := hg.isQuasiLocalAlgebra
  let φ : A →ₗ[ℂ] ℂ :=
    { toFun := fun a => star (ψ (Θ a))
      map_add' := fun a b => by simp only [map_add, star_add]
      map_smul' := fun z a => by
        simp only [h.map_smul, LinearMap.map_smul, smul_eq_mul, star_mul', star_star,
          RingHom.id_apply] }
  have hφ : φ = ψ := hψ.unique φ
    { isQuasiLocalAlgebra := hι
      isState := ⟨fun a => by
          show 0 ≤ star (ψ (Θ (star a * a)))
          rw [map_mul, h.map_star]
          exact star_nonneg_iff.2 (hg.isState.apply_star_mul_self_nonneg _),
        by show star (ψ (Θ 1)) = 1; rw [map_one, hg.isState.apply_one, star_one]⟩
      isSelfAdjoint := hg.isSelfAdjoint
      nonneg := fun X a => by
        obtain ⟨a', ha'⟩ := h.map_local X a
        obtain ⟨b, hb, -⟩ := hg.nonneg X a
        obtain ⟨b', hb', hpos⟩ := hg.nonneg X a'
        refine ⟨b, hb, ?_⟩
        have hbb : Θ b = b' := tendsto_nhds_unique ((h.continuous.tendsto b).comp hb)
          (hb'.congr fun Λ => by
            simp only [Function.comp_apply, map_sub, map_mul, h.map_volumeHamiltonian hι, ha'])
        show 0 ≤ star (ψ (Θ (star (ι X a) * b)))
        rw [map_mul, h.map_star, ha', hbb]
        exact star_nonneg_iff.2 hpos }
  have h1 : star (ψ (Θ a)) = ψ a := LinearMap.congr_fun hφ a
  rw [← h1, star_star]

end IsTimeReversal

end FurtherTheory
