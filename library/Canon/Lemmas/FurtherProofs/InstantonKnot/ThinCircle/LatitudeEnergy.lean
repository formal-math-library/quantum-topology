/-
The energies of solutions on sums along the circles of latitude.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.DimensionEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Regular
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.LatitudeRegular

/-!
# The energies on sums along the circles of latitude

On the sum of a cylinder and the projective plane the dimension of a solution gives its energy, up
to the difference of a function at the two limits.  The solutions of low energy from a critical
class to itself determine the constant.

## Main results

* `FurtherProofs.InstantonKnot.LatitudeSum.IsThin.exists_limitEnergy_eq`: the energies.
* `FurtherProofs.InstantonKnot.LatitudeSum.IsThin.hasIndices_eq`: the number of the sum.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Filter Manifold MeasureTheory Kirby Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {N : SliceDatum (𝓡 3)} [ConnectedSpace N.Slice]
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} [MeasurableSpace ProjectivePlane]
  [BorelSpace ProjectivePlane] {D : LatitudeSum W}

namespace LatitudeSum

/-- A regular solution from a critical class with a twist to itself, and its energy. -/
private theorem IsThin.exists_isLow (hD : D.IsThin) (hN : N.term.IsRegular)
    (B : {B // N.term.IsCritical B}) (hB : N.bundle.IsIrreducible B.1)
    (hB' : N.bundle.HasTwist (D.sum.tube '' {p | ‖p.2‖ < D.sum.size 2}) B.1) :
    ∃ r z, D.IsLow r z ∧ z.2 ∈ W.between (fun _ => (⟦B⟧ : N.CriticalClass)) (fun _ => ⟦B⟧) ∧
      Tendsto (W.energy z.2) atTop (𝓝 (Real.pi ^ 2 / 2)) ∧
        ((D.family r).problem fun _ _ => ()).HasDimension z 0 := by
  obtain ⟨s, hs⟩ := hD.exists_parameter B hB'
  have hs' : 0 < Real.sin (Real.pi * s.sigmoid) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (Real.sigmoid_pos s))
    (mul_lt_of_lt_one_right Real.pi_pos (Real.sigmoid_lt_one s))
  obtain ⟨r, hr, hrs⟩ := exists_between (half_pos hs')
  obtain ⟨A, hA, hlow, hE⟩ := (hs r hr).1 hrs.le
  exact ⟨r, (s, A), hlow, hA, tendsto_const_nhds.congr' (hE.mono fun _ h => h.symm),
    Problem.IsRegular.hasDimension (hD.isRegular hN B hB hr hlow hrs hA)⟩

/-- **Energy and dimension** on the sums along the circles of latitude. -/
theorem IsThin.exists_limitEnergy_eq (hD : D.IsThin) (hN : N.term.IsRegular)
    (B : {B // N.term.IsCritical B}) (hB : N.bundle.IsIrreducible B.1)
    (hB' : N.bundle.HasTwist (D.sum.tube '' {p | ‖p.2‖ < D.sum.size 2}) B.1) :
    ∃ e : N.CriticalClass → ℝ, ∀ {Λ Φ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
      [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
      {P : Family F Λ} {f : Λ → (M → FormSpace) → Φ}
      {z : Λ × (M → FormSpace)} {x y : N.CriticalClass} {d : ℤ}, P.fixedTerm = D.fixedTerm →
        (∀ p, ((P.metric z.1).toFun p).PosDef) → F.theory.IsCondition f → F.theory.IsField z.2 →
          (P.problem f).equation z = 0 → z.2 ∈ W.between (fun _ => x) (fun _ => y) →
            (P.problem f).HasDimension z d →
              Tendsto (W.energy z.2) atTop (𝓝 (Real.pi ^ 2 / 4 *
                (d + finrank ℝ Φ - finrank ℝ Λ + 3) + (e x - e y))) := by
  have : SigmaCompactSpace M := W.isEndSystem.sigmaCompactSpace
  have : Nonempty M := ⟨(W.endAt (.inr 0)).map (1, Classical.arbitrary N.Slice)⟩
  obtain ⟨c, e, h⟩ := QuaternionBundle.Cobordism.exists_limitEnergy_eq.{0, 0} T.finrank_eq
    finrank_euclideanSpace_fin W hN (D.isOver 1).isAdapted
  rw [(D.isOver 1).fixedTerm_eq] at h
  obtain ⟨r, z₀, hz, hz', hE, hd₀⟩ := hD.exists_isLow hN B hB hB'
  have h1 := tendsto_nhds_unique (h (D.isOver r).fixedTerm_eq ((D.isOver r).posDef z₀.1)
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) hz.isSolution.isField
    hz.isSolution.equation_eq_zero hz' hd₀) hE
  rw [finrank_self, finrank_zero_of_subsingleton] at h1
  refine ⟨e, fun {Λ Φ _ _ _ _ _ _ P f z x y d} hP hp hf hA he hx hd => ?_⟩
  convert h hP hp hf hA he hx hd using 2
  push_cast at h1
  linear_combination -h1

/-- **The number of the sum** at the limits `x` and `x`. -/
theorem IsThin.hasIndices_eq (hD : D.IsThin) (hN : N.term.IsRegular)
    (B : {B // N.term.IsCritical B}) (hB : N.bundle.IsIrreducible B.1)
    (hB' : N.bundle.HasTwist (D.sum.tube '' {p | ‖p.2‖ < D.sum.size 2}) B.1)
    {c₀ : (∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).CriticalClass) → ℝ}
    [SigmaCompactSpace M] (h₀ : W.HasIndices D.fixedTerm c₀) :
    c₀ (SliceDatum.limits (⟦B⟧ : N.CriticalClass) ⟦B⟧) = -3 := by
  have hN' (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum (𝓡 3)).term.IsRegular := by
    rcases k with k | k <;> exact hN
  have hS (k : Fin 1 ⊕ Fin 1) :
      ConnectedSpace (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum (𝓡 3)).Slice := by
    rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace N.Slice)
  obtain ⟨r, z, hz, hz', hE, L, hL, -, hL0⟩ := hD.exists_isLow hN B hB hB'
  replace hz' : z.2 ∈ QuaternionBundle.Ends.withLimits W
      (SliceDatum.limits (⟦B⟧ : N.CriticalClass) ⟦B⟧) := by
    convert hz' using 1
    refine congrArg (QuaternionBundle.Ends.withLimits W) (funext fun k => ?_)
    rcases k with k | k <;> rfl
  rw [← (D.isOver r).fixedTerm_eq] at h₀
  obtain ⟨d, ⟨L', hL', -, rfl⟩, hd⟩ := h₀.exists_hasDimension hN' (D.isOver r).isAdapted
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) ((D.isOver r).posDef z.1)
    hz.isSolution.isField hz.isSolution.equation_eq_zero hz'
  rw [hL'.eq hL, hL0, finrank_self, finrank_zero_of_subsingleton] at hd
  have hs := (D.isOver r).isAdapted.exists_isSolutionAfter hz.isSolution.isField.1
    hz.isSolution.equation_eq_zero
  have h1 := tendsto_nhds_unique (W.tendsto_energy hz.isSolution.isField.1 hz' hs
    (QuaternionBundle.Ends.integrable_chargeDensity hN' hz.isSolution.isField.1 hz' hs)) hE
  have h2 : W.limitEnergy (SliceDatum.limits (⟦B⟧ : N.CriticalClass) ⟦B⟧) (F.charge z.2) =
      2 * Real.pi ^ 2 * F.charge z.2 - (-1 * N.value ⟦B⟧ + 1 * N.value ⟦B⟧) := by
    rw [QuaternionBundle.Ends.limitEnergy, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
    rfl
  have h3 : F.charge z.2 = 1 / 4 := by
    have hπ : Real.pi ^ 2 ≠ 0 := by positivity
    refine mul_left_cancel₀ hπ ?_
    linear_combination (h1 - h2) / 2
  rw [h3] at hd
  push_cast at hd
  linarith

end LatitudeSum

end FurtherProofs.InstantonKnot
