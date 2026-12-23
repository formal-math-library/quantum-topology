/-
The trajectories which monopoles lose at the ends are those of the complexes.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.LevelFormula
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.EndLoss

/-!
# Lost trajectories of bordisms

Monopoles of dimension one which lose a trajectory at an end of a bordism are counted by pairs of a
monopole and a trajectory.  With coherent signs, and with those of the complexes on the cylinders,
the differentials of the ends count these trajectories.  The same holds for the cylinder over one
slice.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.IsCoherent.hasLosses`
* `FurtherProofs.MonopoleKnot.SliceDatum.IsCount.hasLoss`
-/

open scoped Manifold ContDiff
open Set Manifold Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]

/-- **Lost trajectories on bordisms** are counted by the differentials of the ends. -/
theorem Bordism.IsCoherent.hasLosses {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
    {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4} {S : SpincBundle T}
    {W : S.Cobordism (fun i => (N i).toSliceDatum) fun i => (N' i).toSliceDatum} {P : S.Family Λ}
    {C : Λ → (M → PairSpace) → Φ} {U : Set Λ} {o : ∀ x, P.Signs (withLimits W.toEnd x)}
    {o₀ : ∀ {Y : FramedSlice} (N : Y.FloerData), N.toSliceDatum.Signs} (ho : IsCoherent o₀ P o)
    (ho₀ : ∀ {Y : FramedSlice} (N : Y.FloerData), N.IsOfficial (o₀ N))
    (hU : P.IsRegularOver W C U 1) (hE : finrank ℝ E = 4) :
    HasLosses o C U (-(-1) ^ finrank ℝ Λ * productSign Φ ℝ)
      ((-1) ^ finrank ℝ Φ * productSign Φ ℝ) := by
  have h0 {Y : FramedSlice} (N : Y.FloerData) (s) : N.count s s = 0 := by
    by_contra h
    exact absurd (FramedSlice.FloerData.parity_of_count_ne_zero h) (by simp)
  rintro x (i | i)
  · have h1 := SpincBundle.Ends.IsCoherent.hasLoss ho hU hE (k := (.inl i : Fin m ⊕ Fin n))
      (ho₀ (N i)).isCoherent.isInvariant (n := trajectories N N') (ho₀ (N i)).toIsCount (h0 _) x
    rwa [if_neg (by norm_num)] at h1
  · have h1 := SpincBundle.Ends.IsCoherent.hasLoss ho hU hE (k := (.inr i : Fin m ⊕ Fin n))
      (ho₀ (N' i)).isCoherent.isInvariant (n := trajectories N N') (ho₀ (N' i)).toIsCount (h0 _) x
    rwa [if_pos (by norm_num)] at h1

/-- **Lost trajectories on cylinders** over a slice with given numbers of trajectories. -/
theorem SliceDatum.IsCount.hasLoss {D : SliceDatum} {o₀ : D.Signs}
    {n : D.CriticalClass → D.CriticalClass → ℤ} (hn : D.IsCount o₀ n) (hn₀ : ∀ s, n s s = 0)
    (hi : ∀ x, (o₀ x).IsInvariant) {P : D.spinc.Family Λ} {C : Λ → (ℝ × D.Slice → PairSpace) → Φ}
    {U : Set Λ} {o : ∀ x, P.Signs (withLimits D.cylinder.toEnd x)}
    {d : ∀ k, (Sum.elim (fun _ : Unit => D) (fun _ : Unit => D) k).CriticalClass → ZMod 2}
    (ho : D.cylinder.IsCoherent (fun _ => 0) d (fun | .inl _ => o₀ | .inr _ => o₀) P o)
    (hU : P.IsRegularOver D.cylinder C U 1) (x k) :
    D.cylinder.HasLoss x (P.problem C) U ((o x).sgn (Ψ := Φ × ℝ)) k
      ((if 0 < (Sum.elim (fun _ => -1) fun _ => 1 : Unit ⊕ Unit → ℝ) k then
        (-1) ^ finrank ℝ Φ * productSign Φ ℝ else -(-1) ^ finrank ℝ Λ * productSign Φ ℝ) *
        D.cylinder.lossNumber (fun _ => 0) d (fun | .inl _ => n | .inr _ => n)
          (fun y => (P.problem C).number {z | z.2 ∈ withLimits D.cylinder.toEnd y ∧ z.1 ∈ U}
            (o y).sgn) x k) := by
  have hE : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by simp
  rcases k with k | k
  · exact SpincBundle.Ends.IsCoherent.hasLoss ho hU hE (k := (.inl k : Unit ⊕ Unit))
      (n := fun | .inl _ => n | .inr _ => n) hi hn hn₀ x
  · exact SpincBundle.Ends.IsCoherent.hasLoss ho hU hE (k := (.inr k : Unit ⊕ Unit))
      (n := fun | .inl _ => n | .inr _ => n) hi hn hn₀ x

end FurtherProofs.MonopoleKnot
