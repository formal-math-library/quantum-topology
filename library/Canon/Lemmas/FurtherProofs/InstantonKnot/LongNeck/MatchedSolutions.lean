/-
Solutions on long necks from matched solutions on the halves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ExistsGluedChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Sheets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ExistsSliceChart

/-!
# Solutions on long necks

Let the halves of a long neck have regular solutions of the dimensions `k` and `k'` with the same
limits on the neck.  Then long necks have solutions of the dimension `k + k'`.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.eventually_nonempty_of_areMatched`
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.eventually_nonempty_of_canBeJoined`
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold Filter Module
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R]
  [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η] [Finite κ] [Finite κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')}
  {P' : Perturbation F'} {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)}
  {k k' : ℕ} {u : ∀ k, (K k).CriticalClass} {x : ∀ k, (N k).CriticalClass}
  {y : ∀ k, (N' k).CriticalClass}
  (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
    (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
  (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
  (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
  (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hP' : W'.IsRegularUpTo P' k)
  (hP'' : W''.IsRegularUpTo P'' k') (hs' : P'.IsSmoothTerm) (hs'' : P''.IsSmoothTerm)
  {a : P'.problem.SolutionSpace (W'.ofDimension P'.problem (Sum.rec u x) k)}
  {b : P''.problem.SolutionSpace (W''.ofDimension P''.problem (Sum.rec u y) k')}
include h hL hR hE₁ hE₂ hP' hP'' hs' hs''

/-- **Long necks have solutions** if the halves have solutions with the same limits on the neck. -/
theorem IsStretching.eventually_nonempty_of_areMatched (hab : W'.AreMatched W'' a.field b.field) :
    ∀ᶠ i in l, Nonempty ((P i).problem.SolutionSpace
      ((W i).ofDimension (P i).problem (Sum.rec x y) (k + k' : ℕ))) := by
  obtain ⟨r₁, hr₁, j', γ', ha, hγ', -⟩ := hP'.exists_isSliceChart hs' hE₁ hL a
  obtain ⟨r₂, hr₂, j'', γ'', hb, hγ'', -⟩ := hP''.exists_isSliceChart hs'' hE₂ hR b
  obtain ⟨g, rfl⟩ := OrbitSpace.mk_eq_iff.1 ha
  obtain ⟨g', rfl⟩ := OrbitSpace.mk_eq_iff.1 hb
  exact h.eventually_nonempty hP' hP'' (lt_min hr₁ hr₂) ((hγ'.mono (min_le_left r₁ r₂)).smul g)
    ((hγ''.mono (min_le_right r₁ r₂)).smul g') hab

/-- **Long necks have solutions** if the halves have solutions which can be joined. -/
theorem IsStretching.eventually_nonempty_of_canBeJoined
    (hab : W'.CanBeJoined W'' a.field b.field) : ∀ᶠ i in l, Nonempty ((P i).problem.SolutionSpace
      ((W i).ofDimension (P i).problem (Sum.rec x y) (k + k' : ℕ))) := by
  have hK (k) : (K k).IsMorse := hP'.isMorse (.inl k)
  obtain ⟨θ, hθ, -⟩ := haveMatchedPairs hK (fun k => hP'.isMorse (.inr k))
    (fun k => hP''.isMorse (.inr k)) hL hR hP'.isCylindrical hP''.isCylindrical a.isSolution
    a.mem.1 b.isSolution b.mem.1 hab
  obtain ⟨h1, h2, h3⟩ := hθ 1
  obtain ⟨B, B', hB, hB', -⟩ := id h3
  obtain ⟨g, hg⟩ := exists_smul_field_eq hP'.isMorse hP'.isCylindrical a h1 hB
  obtain ⟨g', hg'⟩ := exists_smul_field_eq hP''.isMorse hP''.isCylindrical b h2 hB'
  rw [← hg, ← hg'] at h3
  exact h.eventually_nonempty_of_areMatched hL hR hE₁ hE₂ hP' hP'' hs' hs'' h3

end FurtherProofs.InstantonKnot.LongNeck
