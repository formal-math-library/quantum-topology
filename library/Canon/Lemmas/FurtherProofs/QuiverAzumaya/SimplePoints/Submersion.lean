/-
The moment map of a quiver is a submersion at the stable points.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SimplePoints.PointEvaluation
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SimplePoints.StableSchur
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SimplePoints.TangentMoment
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The moment map at the stable points

The moment map of a quiver, up to a common scalar, is open at the stable points.

## Main results

* `FurtherProofs.QuiverAzumaya.map_nhds_scaledMoment`: openness.
-/

noncomputable section

universe u v

open Matrix Filter Topology

namespace FurtherProofs.QuiverAzumaya

open QuantumGroup SourceTargetQuiver QuantumGroup.QuiverFrobenius ShortProofs.QuiverStability
  ShortProofs.QuiverFinite

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

/-- The moment map in the coordinates, times a scalar. -/
def scaledMoment (Q : SourceTargetQuiver.{u, v}) [DecidableEq Q.I₀] [Fintype Q.I₁]
    [LinearOrder Q.I₁] (d : Q.I₀ → ℕ) (p : (Q.Entry d → ℂ) × ℂ) :
    ∀ v, Fin (d v) → Fin (d v) → ℂ := fun v i j =>
  p.2 * evaluation (FramedCoordinateRing.momentMap ℂ Q d v i j) p.1

/-- The differential of the moment map times a scalar. -/
def scaledMomentDerivative (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) :
    (Q.Entry d → ℂ) × ℂ →L[ℂ] (∀ v, Fin (d v) → Fin (d v) → ℂ) :=
  ContinuousLinearMap.pi fun v => ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (fderiv ℂ (evaluation (FramedCoordinateRing.momentMap ℂ Q d v i j)) (coordinates x)).comp
      (ContinuousLinearMap.fst ℂ _ _) +
      x (FramedCoordinateRing.momentMap ℂ Q d v i j) • ContinuousLinearMap.snd ℂ _ _

omit [Fintype Q.I₀] in
theorem scaledMomentDerivative_apply (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) (Y : Q.Entry d → ℂ)
    (s : ℂ) (v : Q.I₀) (i j : Fin (d v)) :
    scaledMomentDerivative x (Y, s) v i j =
      partialDerivation x Y (FramedCoordinateRing.momentMap ℂ Q d v i j) +
        x (FramedCoordinateRing.momentMap ℂ Q d v i j) * s :=
  rfl

omit [Fintype Q.I₀] in
theorem hasStrictFDerivAt_scaledMoment [Fintype Q.I₀] (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) :
    HasStrictFDerivAt (scaledMoment Q d) (scaledMomentDerivative x) (coordinates x, 1) := by
  refine hasStrictFDerivAt_pi.2 fun v => hasStrictFDerivAt_pi.2 fun i =>
    hasStrictFDerivAt_pi.2 fun j => ?_
  have h₁ :=
    (analyticAt_evaluation (FramedCoordinateRing.momentMap ℂ Q d v i j) x).hasStrictFDerivAt
  have h₂ := (hasStrictFDerivAt_snd (𝕜 := ℂ) (p := (coordinates x, (1 : ℂ)))).mul
    (h₁.comp (coordinates x, (1 : ℂ))
      (hasStrictFDerivAt_fst (𝕜 := ℂ) (p := (coordinates x, (1 : ℂ)))))
  refine h₂.congr_fderiv ?_
  ext
  · simp
  · simp [evaluation_coordinates]

omit [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] in
/-- The linear functionals on families of square matrices are trace pairings. -/
theorem exists_eq_sum_trace [DecidableEq Q.I₀]
    (φ : (∀ v, Fin (d v) → Fin (d v) → ℂ) →ₗ[ℂ] ℂ) :
    ∃ z : ∀ v, Matrix (Fin (d v)) (Fin (d v)) ℂ,
      ∀ w, φ w = ∑ v, (z v * Matrix.of (w v)).trace := by
  refine ⟨fun v => Matrix.of fun i j => φ (Pi.single v (Pi.single j (Pi.single i 1))), fun w => ?_⟩
  have h : ∀ v, w v = ∑ j, ∑ i, w v j i • Pi.single j (Pi.single i (1 : ℂ)) := fun v => by
    ext j i
    simp [Finset.sum_apply, Pi.single_apply, ite_apply]
  conv_lhs => rw [← Finset.univ_sum_single w, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  refine (congrArg (φ ∘ₗ LinearMap.single ℂ _ v) (h v)).trans ?_
  simp only [map_sum, map_smul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **The moment map is a submersion at the stable points**, up to a common scalar. -/
theorem surjective_scaledMomentDerivative {θ : Q.I₀ → ℤ}
    {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ} (hx : FramedCoordinateRing.IsStablePoint θ x) :
    LinearMap.range (scaledMomentDerivative x).toLinearMap = ⊤ := by
  by_contra h
  obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
  obtain ⟨z', hz'⟩ := exists_eq_sum_trace φ
  have hker : ∀ p, ∑ v, (z' v * Matrix.of (scaledMomentDerivative x p v)).trace = 0 := fun p =>
    (hz' _).symm.trans (hle ⟨p, rfl⟩)
  let l : List Q.I₁ := (Finset.univ : Finset Q.I₁).sort.reverse
  have hs := fun e => (isUnit_framedFactors (Q := Q) (d := d) e).1
  have ht := fun e => (isUnit_framedFactors (Q := Q) (d := d) e).2
  have hint := intertwines_of_trace (G := FramedCoordinateRing.gen ℂ Q d) (f := x)
    (δ := fun p => partialDerivation x (Pi.single p 1)) (z := z') (l := l)
    (fun p => partialDerivation_mul x _) (fun p => partialDerivation_gen x _) hs ht
    (List.nodup_reverse.2 (Finset.sort_nodup _ _)) (fun e => by simp [l]) fun p => by
      rw [← hker (Pi.single p 1, 0)]
      refine Finset.sum_congr rfl fun v _ => congrArg (fun M => (z' v * M).trace) ?_
      ext i j
      rw [Matrix.of_apply, scaledMomentDerivative_apply, mul_zero, add_zero]
      rfl
  obtain ⟨c, hc⟩ := exists_eq_smul_one hx (z := fun v =>
    z' v * (listMoment (FramedCoordinateRing.gen ℂ Q d) l v).map x) hint
  have hsum : ∑ v, (z' v * (listMoment (FramedCoordinateRing.gen ℂ Q d) l v).map x).trace = 0 := by
    rw [← hker (0, 1)]
    refine Finset.sum_congr rfl fun v _ => congrArg (fun M => (z' v * M).trace) ?_
    ext i j
    rw [Matrix.of_apply, scaledMomentDerivative_apply, mul_one, partialDerivation_zero, zero_add]
    rfl
  simp only [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hc0 : c = 0 := by
    refine (mul_eq_zero.1 hsum).resolve_right ?_
    obtain ⟨-, ⟨v, hv⟩, -⟩ := hx
    rw [← Nat.cast_sum]
    exact Nat.cast_ne_zero.2 (Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨v, Finset.mem_univ _, Nat.pos_of_ne_zero hv⟩).ne'
  have hz0 : ∀ v, z' v = 0 := fun v => by
    have h := congrArg (· * (listMoment (FramedCoordinateRing.gen ℂ Q d) l v)⁻¹.map x) (hc v)
    simpa only [hc0, zero_smul, Matrix.zero_mul, Matrix.mul_assoc,
      map_mul_map_inv x (isUnit_listMoment hs ht l v), Matrix.mul_one] using h
  exact hφ (LinearMap.ext fun w => by rw [hz', LinearMap.zero_apply]; simp [hz0])

/-- **The moment map is open at the stable points**, up to a common scalar. -/
theorem map_nhds_scaledMoment {θ : Q.I₀ → ℤ} {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ}
    (hx : FramedCoordinateRing.IsStablePoint θ x) :
    map (scaledMoment Q d) (𝓝 (coordinates x, 1)) = 𝓝 (scaledMoment Q d (coordinates x, 1)) :=
  (hasStrictFDerivAt_scaledMoment x).map_nhds_eq_of_surj (surjective_scaledMomentDerivative hx)

end FurtherProofs.QuiverAzumaya

end
