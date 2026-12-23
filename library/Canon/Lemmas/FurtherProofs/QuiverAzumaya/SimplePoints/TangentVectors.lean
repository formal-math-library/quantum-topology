/-
Tangent vectors at the stable points of the fibres of the moment map.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SimplePoints.Submersion
import Canon.Lemmas.ShortProofs.QuiverReduction.FrobeniusSections

/-!
# Tangent vectors at the stable points of the fibres

Let `x` be a stable point of the fibre of the moment map over the scalars `ξ v ^ ℓ`.  Every family
of matrices `r v` with `∑ v, (ξ v ^ ℓ)⁻¹ * tr (r v) = 0` is a value of the differential of the
moment map at `x`.

## Main results

* `FurtherProofs.QuiverAzumaya.exists_tangent`: a derivation at `x` with given values on the
  moment matrices.
-/

noncomputable section

open Matrix QuantumGroup SourceTargetQuiver QuantumGroup.QuiverFrobenius
  ShortProofs.QuiverStability ShortProofs.QuiverFinite Topology

namespace FurtherProofs.QuiverAzumaya

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {ℓ : ℕ}

/-- **Tangent vectors at a stable point**: a derivation with given values on the moment matrices.
-/
theorem exists_tangent (ξ : Q.I₀ → ℂˣ) {θ : Q.I₀ → ℤ} {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ}
    (hx : ∀ z ∈ reductionFibre ℓ ξ, x z = 0) (hs : FramedCoordinateRing.IsStablePoint θ x)
    (r : ∀ v, Matrix (Fin (d v)) (Fin (d v)) ℂ) (hr : ∑ v, ((ξ v : ℂ) ^ ℓ)⁻¹ * (r v).trace = 0) :
    ∃ D : FramedCoordinateRing ℂ Q d →ₗ[ℂ] ℂ, (∀ y z, D (y * z) = x y * D z + x z * D y) ∧
      ∀ v i j, D (FramedCoordinateRing.momentMap ℂ Q d v i j) = r v i j := by
  let Φ : (Q.Entry d → ℂ) →ₗ[ℂ] ∀ v, Fin (d v) → Fin (d v) → ℂ :=
    (scaledMomentDerivative x).toLinearMap ∘ₗ LinearMap.inl ℂ _ _
  have hΦ : ∀ Y v i j, Φ Y v i j =
      partialDerivation x Y (FramedCoordinateRing.momentMap ℂ Q d v i j) := fun Y v i j => by
    refine (scaledMomentDerivative_apply x Y 0 v i j).trans ?_
    rw [mul_zero, add_zero]
  have key : (fun v i j => r v i j) ∈ LinearMap.range Φ := by
    by_contra h
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_notMem h
    obtain ⟨z, hz⟩ := exists_eq_sum_trace φ
    refine hφ ((hz _).trans ?_)
    let l : List Q.I₁ := (Finset.univ : Finset Q.I₁).sort.reverse
    have hint := intertwines_of_trace (G := FramedCoordinateRing.gen ℂ Q d) (f := x)
      (δ := fun p => partialDerivation x (Pi.single p 1)) (z := z) (l := l)
      (fun p => partialDerivation_mul x _) (fun p => partialDerivation_gen x _)
      (fun e => (isUnit_framedFactors (Q := Q) (d := d) e).1)
      (fun e => (isUnit_framedFactors (Q := Q) (d := d) e).2)
      (List.nodup_reverse.2 (Finset.sort_nodup _ _)) (fun e => by simp [l]) fun p => by
        rw [← LinearMap.mem_ker.1 (hle ⟨Pi.single p 1, rfl⟩), hz]
        refine Finset.sum_congr rfl fun v _ => congrArg (fun M => (z v * M).trace) ?_
        ext i j
        rw [Matrix.of_apply, hΦ]
        rfl
    obtain ⟨c, hc⟩ := exists_eq_smul_one hs (z := fun v =>
      z v * (listMoment (FramedCoordinateRing.gen ℂ Q d) l v).map x) hint
    have hz' : ∀ v, z v = (c * ((ξ v : ℂ) ^ ℓ)⁻¹) • (1 : Matrix (Fin (d v)) (Fin (d v)) ℂ) :=
        fun v => by
      have hl : (listMoment (FramedCoordinateRing.gen ℂ Q d) l v).map x =
          ((ξ v : ℂ) ^ ℓ) • (1 : Matrix (Fin (d v)) (Fin (d v)) ℂ) := Matrix.ext fun i j => by
        have h := hx _ (Ideal.subset_span ⟨v, i, j, rfl⟩)
        rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h
        refine h.trans ?_
        simp [Matrix.one_apply, apply_ite x]
      have h := hc v
      rw [hl, mul_smul_comm, mul_one] at h
      rw [mul_comm, mul_smul, ← h, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (ξ v).ne_zero),
        one_smul]
    have hφr : ∀ v, (z v * Matrix.of (r v)).trace = c * (((ξ v : ℂ) ^ ℓ)⁻¹ * (r v).trace) :=
        fun v => by
      rw [hz', smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul, mul_assoc]
      rfl
    rw [Finset.sum_congr rfl fun v _ => hφr v, ← Finset.mul_sum, hr, mul_zero]
  obtain ⟨Y, hY⟩ := key
  have hD : ∀ c, partialDerivation x Y (algebraMap ℂ _ c) = 0 := fun c => by
    have h : evaluation (algebraMap ℂ (FramedCoordinateRing ℂ Q d) c) =ᶠ[𝓝 (coordinates x)]
        fun _ => c := (eventually_exists_coordinates_eq x).mono fun y ⟨x', hx'⟩ => by
      rw [← hx', evaluation_coordinates, x'.commutes]
      rfl
    refine (congrArg (fun L : (Q.Entry d → ℂ) →L[ℂ] ℂ => L Y) (h.fderiv_eq (𝕜 := ℂ))).trans ?_
    simp
  refine ⟨{ partialDerivation x Y with map_smul' := fun c z => ?_ }, fun y z => ?_, fun v i j => ?_⟩
  · refine (congrArg (partialDerivation x Y) (Algebra.smul_def c z)).trans ?_
    rw [partialDerivation_mul, hD, zero_mul, add_zero, x.commutes]
    rfl
  · refine (partialDerivation_mul x Y y z).trans ?_
    rw [mul_comm (partialDerivation x Y y)]
    rfl
  · exact (hΦ Y v i j).symm.trans (congrFun (congrFun (congrFun hY v) i) j)

end FurtherProofs.QuiverAzumaya
