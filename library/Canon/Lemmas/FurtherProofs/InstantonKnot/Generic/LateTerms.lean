/-
The symmetries of the terms at late times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.DetectingSpace
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Symmetries

/-!
# Late terms

On the ends of a four-manifold a perturbation from a detecting space is a series of slice terms with
functions of the time as weights.  So infinitesimal gauge transformations of the slices which keep
the connection keep the perturbation as well.

## Main result

* `FurtherProofs.InstantonKnot.PerturbationSpace.IsDetecting.exists_hasSymmetries`: this fact.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [BoundarylessManifold I M] {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {D : PerturbationSpace F X} {W : F.Ends N ε} {𝓣 : ∀ k, Set (SliceTerm (N k).bundle)} {R : ℝ}

/-- The part of a one-form on a cylinder along the slices. -/
private def slicePart : FormSpace →L[ℝ] PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => WithLp.toLp 2 fun i => a i.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- **The symmetries of the terms** on the slices of an end. -/
theorem PerturbationSpace.IsDetecting.exists_hasSymmetries (hD : D.IsDetecting W 𝓣 R) (k : κ)
    (v : X) : ∃ C, ∀ A, F.IsConnection A → ∀ t, 0 < ε k * t → ∃ q,
      (N k).bundle.HasSymmetries ((W.toEnd k).slice A t) q C ∧
        ∀ y, liftForm ((N k).term.toFun ((W.toEnd k).slice A t) y) +
          (D.perturbation v).toFun A ((W.endAt k).map (t, y)) = liftForm (q y) := by
  obtain ⟨S, φ, B, hB, hφ, hS⟩ := hD.exists_isWeightedTerm k
  refine ⟨(N k).term.majorant.bound + ‖v‖₊ * ∑' i, B i * (S i).majorant.bound,
    fun A hA t ht => ?_⟩
  set a := (W.toEnd k).slice A t
  have ha : (N k).bundle.IsConnection a := (W.toEnd k).isConnection_slice hA ht
  obtain ⟨S', hS0, hS1⟩ : ∃ S' : ℕ → SliceTerm (N k).bundle, S' 0 = (N k).term ∧
      ∀ i, S' (i + 1) = S i := ⟨fun i => i.casesOn (N k).term S, rfl, fun _ => rfl⟩
  obtain ⟨c, hc0, hc1⟩ : ∃ c : ℕ → ℝ, c 0 = 1 ∧ ∀ i, c (i + 1) = D.coordinate i v * φ i t :=
    ⟨fun i => i.casesOn 1 fun i => D.coordinate i v * φ i t, rfl, fun _ => rfl⟩
  have h1 (i : ℕ) : ‖c (i + 1)‖₊ * (S' (i + 1)).majorant.bound ≤
      ‖v‖₊ * (B i * (S i).majorant.bound) := by
    have h2 : ‖D.coordinate i v‖ ≤ ‖v‖ := by
      simpa using (D.coordinate i).le_of_opNorm_le (D.norm_coordinate_le i) v
    rw [← mul_assoc, hc1, hS1, nnnorm_mul]
    exact mul_le_mul' (mul_le_mul' h2 (hφ i t)) le_rfl
  have h2 : Summable fun i => ‖c (i + 1)‖₊ * (S' (i + 1)).majorant.bound :=
    NNReal.summable_of_le h1 (hB.mul_left _)
  have h3 : ∑' i, ‖c (i + 1)‖₊ * (S' (i + 1)).majorant.bound ≤
      ‖v‖₊ * ∑' i, B i * (S i).majorant.bound := by
    rw [← NNReal.tsum_mul_left]
    exact h2.tsum_le_tsum h1 (hB.mul_left _)
  refine ⟨fun x => ∑' m, c m • (S' m).toFun a x, fun ψ hψ => ?_, fun y => ?_⟩
  · have h4 : ∑' i, ‖c i‖₊ * (S' i).majorant.bound ≤
        (N k).term.majorant.bound + ‖v‖₊ * ∑' i, B i * (S i).majorant.bound := by
      rw [tsum_eq_zero_add' (f := fun i => ‖c i‖₊ * (S' i).majorant.bound) h2, hc0, hS0, nnnorm_one,
        one_mul]
      exact add_le_add le_rfl h3
    have h5 := QuaternionBundle.hasSymmetries_tsum S' ((NNReal.summable_nat_add_iff 1).1 h2) ha ψ hψ
    exact h5.trans (mul_le_mul' (ENNReal.coe_le_coe.2 h4) le_rfl)
  · obtain ⟨Q, hQ, h3, h4⟩ := D.exists_eq_series v
    set x := (W.endAt k).map (t, y)
    have h5 : HasSum (fun i => (Q i).toFun A x) ((D.perturbation v).toFun A x) := by
      rw [h3]
      exact Perturbation.hasSum_toFun hQ hA x
    have h6 (i : ℕ) : slicePart ((Q i).toFun A x) = c (i + 1) • (S' (i + 1)).toFun a y := by
      rw [h4, hc1, hS1]
      refine (congrArg (fun b => slicePart (D.coordinate i v • b)) (hS i A hA t ht y)).trans ?_
      rw [smul_smul]
      exact map_smul slicePart _ _
    have h7 : HasSum (fun i => c (i + 1) • (S' (i + 1)).toFun a y)
        (slicePart ((D.perturbation v).toFun A x)) := by
      simpa only [h6] using slicePart.hasSum h5
    refine Eq.trans ?_ (congrArg liftForm
      (HasSum.zero_add (f := fun m => c m • (S' m).toFun a y) h7).tsum_eq.symm)
    rw [hc0, hS0, one_smul]
    refine PiLp.ext fun i => Fin.cases ?_ (fun i => rfl) i
    exact (zero_add _).trans ((D.perturbation v).apply_zero x hA)

end FurtherProofs.InstantonKnot
