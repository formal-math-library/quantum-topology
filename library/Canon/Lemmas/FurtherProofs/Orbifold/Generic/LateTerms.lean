/-
The terms at late times, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.DetectingSpace
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndSlices

/-!
# Late terms over orbifolds

On the ends of a four-dimensional orbifold a perturbation from a detecting space is a series of
slice terms with functions of the time as weights.

## Main result

* `FurtherProofs.Orbifold.PerturbationSpace.IsDetecting.exists_eq_tsum`: this fact.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {X : Type*} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {D : PerturbationSpace F X} {W : F.Ends N ε}
  {𝓣 : ∀ k, Set (SliceTerm (N k).bundle)} {R : ℝ}

/-- The part of a one-form on a cylinder along the slices. -/
private def slicePart : FormSpace →L[ℝ] PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => WithLp.toLp 2 fun i => a i.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- **The perturbations on the slices** of an end are series of slice terms. -/
theorem PerturbationSpace.IsDetecting.exists_hasSum (hD : D.IsDetecting W 𝓣 R) (k : κ) (v : X) :
    ∃ (S : ℕ → SliceTerm (N k).bundle) (C : ℝ≥0), ∀ t, 0 < ε k * t → ∃ c : ℕ → ℝ,
      (∀ m, c m = 0 ∨ S m ∈ 𝓣 k) ∧ (Summable fun m => ‖c m‖₊ * (S m).majorant.bound) ∧
      ∑' m, ‖c m‖₊ * (S m).majorant.bound ≤ C ∧ ∀ A, F.IsConnection A → ∀ y, ∃ q,
        HasSum (fun m => c m • (S m).toFun ((W.toEnd k).slice A t) y) q ∧
          (D.perturbation v).toFun A ((W.endAt k).map (t, y)) = liftForm q := by
  obtain ⟨S, φ, B, hB, hφ, hφ𝓣, hS⟩ := hD.exists_isWeightedTerm k
  refine ⟨S, ‖v‖₊ * ∑' i, B i * (S i).majorant.bound, fun t ht =>
    ⟨fun i => D.coordinate i v * φ i t, fun m => (hφ𝓣 m).imp_left fun h =>
      mul_eq_zero_of_right _ (congrFun h t), ?_⟩⟩
  have h1 (i : ℕ) : ‖D.coordinate i v * φ i t‖₊ * (S i).majorant.bound ≤
      ‖v‖₊ * (B i * (S i).majorant.bound) := by
    have h2 : ‖D.coordinate i v‖ ≤ ‖v‖ := by
      simpa using (D.coordinate i).le_of_opNorm_le (D.norm_coordinate_le i) v
    rw [← mul_assoc, nnnorm_mul]
    exact mul_le_mul' (mul_le_mul' h2 (hφ i t)) le_rfl
  have h2 := NNReal.summable_of_le h1 (hB.mul_left _)
  refine ⟨h2, (h2.tsum_le_tsum h1 (hB.mul_left _)).trans_eq (NNReal.tsum_mul_left ..),
    fun A hA y => ?_⟩
  obtain ⟨Q, hQ, h3, h4⟩ := D.exists_eq_series v
  set x := (W.endAt k).map (t, y)
  have h5 : HasSum (fun i => (Q i).toFun A x) ((D.perturbation v).toFun A x) := by
    rw [h3]
    exact Perturbation.hasSum_toFun hQ hA x
  refine ⟨_, (slicePart.hasSum h5).congr_fun fun i => Eq.symm ?_, PiLp.ext fun i =>
    Fin.cases ((D.perturbation v).apply_zero x hA) (fun i => rfl) i⟩
  refine (congrArg slicePart (congrFun (h4 i A) x)).trans
    ((congrArg (fun b => slicePart (D.coordinate i v • b)) (hS i A hA t ht y)).trans ?_)
  rw [smul_smul]
  exact map_smul slicePart _ _

/-- **The terms on the slices** of an end are series of slice terms. -/
theorem PerturbationSpace.IsDetecting.exists_eq_tsum (hD : D.IsDetecting W 𝓣 R) (k : κ) (v : X) :
    ∃ (S : ℕ → SliceTerm (N k).bundle) (C : ℝ≥0), ∀ t, 0 < ε k * t → ∃ c : ℕ → ℝ,
      (∀ m, c m = 0 ∨ S m ∈ insert (N k).term (𝓣 k)) ∧
      (Summable fun m => ‖c m‖₊ * (S m).majorant.bound) ∧
      ∑' m, ‖c m‖₊ * (S m).majorant.bound ≤ C ∧ ∀ A, F.IsConnection A → ∀ y,
        liftForm ((N k).term.toFun ((W.toEnd k).slice A t) y) +
          (D.perturbation v).toFun A ((W.endAt k).map (t, y)) =
            liftForm (∑' m, c m • (S m).toFun ((W.toEnd k).slice A t) y) := by
  obtain ⟨S, C, h⟩ := hD.exists_hasSum k v
  obtain ⟨S', hS0, hS⟩ : ∃ S' : ℕ → SliceTerm (N k).bundle, S' 0 = (N k).term ∧
      ∀ i, S' (i + 1) = S i := ⟨fun i => i.casesOn (N k).term S, rfl, fun _ => rfl⟩
  refine ⟨S', (N k).term.majorant.bound + C, fun t ht => ?_⟩
  obtain ⟨c, hc, hs, hC, h⟩ := h t ht
  obtain ⟨c', hc0, hc'⟩ : ∃ c' : ℕ → ℝ, c' 0 = 1 ∧ ∀ i, c' (i + 1) = c i :=
    ⟨fun i => i.casesOn 1 c, rfl, fun _ => rfl⟩
  simp only [← hc', ← hS] at hc hs hC h
  refine ⟨c', fun m => ?_, (NNReal.summable_nat_add_iff 1).1 hs, ?_, fun A hA y => ?_⟩
  · rcases m with _ | m
    exacts [.inr (hS0 ▸ mem_insert _ _), (hc m).imp_right (mem_insert_of_mem _)]
  · rw [tsum_eq_zero_add' (f := fun i => ‖c' i‖₊ * (S' i).majorant.bound) hs, hc0, hS0,
      nnnorm_one, one_mul]
    exact add_le_add le_rfl hC
  · obtain ⟨q, hq, h⟩ := h A hA y
    rw [h, (HasSum.zero_add (f := fun m => c' m • (S' m).toFun ((W.toEnd k).slice A t) y)
      hq).tsum_eq, hc0, hS0, one_smul]
    exact PiLp.ext fun i => Fin.cases (zero_add _) (fun i => rfl) i

end FurtherProofs.Orbifold
