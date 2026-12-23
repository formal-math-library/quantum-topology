/-
Segments along which one fibre component passes an integral difference.
-/
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.Count
import Canon.Lemmas.Gauge.SeifertFlow.FreeSegments
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.CrossingSegment
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.VerticalSegment

/-!
# The crossing of one fibre component

Along a segment of configurations the first fibre component of the right factor falls by a half
through an integral difference from the left components. The fibre part is injective off the
middle, so for small fibres the flow is counted on the common kernel at the middle.

## Main results

* `Gauge.SeifertFlow.hasCrossingFlows`: the flow of a crossing.
-/

open Module Set Filter Manifold3.SeifertBlocks
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b : Fin 3 → ℤ} (B : Manifold3.SeifertBlocks o α β a b) (hβ : ∀ i, 1 ≤ β i)
  {n n' : Fin 3 → Fin 2 → ℤ} {G H : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ} {c : ℝ} {d : Fin 2 → ℝ}
  {k : ℤ} {f e₀ e₁ : skewHermitianForms (𝓡 3) M}

/-- The reading of the right factor on the segment. -/
theorem hasReading_crossing (he₀ : HasReading B H (lineForm α β n' (d + ![1 / 4, 0])) e₀.1)
    (he₁ : HasReading B H (lineForm α β n' (d - ![1 / 4, 0])) e₁.1) (t : ℝ) :
    HasReading B H (lineForm α β n' (d + ![1 / 4 - t / 2, 0])) (e₀ + t • (e₁ - e₀)).1 := by
  have h : d + ![1 / 4, 0] + t • ((d - ![1 / 4, 0]) - (d + ![1 / 4, 0])) =
      d + ![1 / 4 - t / 2, 0] := by
    funext j
    fin_cases j
    · simp [Matrix.vecHead]
      ring
    · simp [Matrix.vecHead, Matrix.vecTail]
  rw [← h, ← lineForm_segment]
  exact hasReading_segment B he₀ he₁ t

include hβ in
/-- On the segment the curvature vanishes on the fibres. -/
theorem twistedCurvature_crossing (hG : IsPantsFrame α β a b n G)
    (hH : IsPantsFrame α β a b n' H) (hf : HasReading B G (lineForm α β n fun _ => c) f.1)
    (he₀ : HasReading B H (lineForm α β n' (d + ![1 / 4, 0])) e₀.1)
    (he₁ : HasReading B H (lineForm α β n' (d - ![1 / 4, 0])) e₁.1) (t : ℝ) (x : M)
    (v : TangentSpace (𝓡 3) x) :
    twistedCurvature ((matrixPair (𝓡 3) M (f, e₀)).1 +
      t • ((matrixPair (𝓡 3) M (f, e₁)).1 - (matrixPair (𝓡 3) M (f, e₀)).1)) x
        ((B.fibreData fun i => hβ i).field x) v = 0 := by
  rw [matrixPair_segment f f e₀ e₁ t]
  refine twistedCurvature_field_eq_zero (fun i => hβ i) ?_
    (IsFibreFlat.of_lineForm hH (hasReading_crossing B he₀ he₁ t)) x v
  simpa using IsFibreFlat.of_lineForm hG hf

/-- Off the middle no difference of components on the segment is an integer. -/
theorem sub_crossing_ne (hk : c - d 0 = k) (hne : ∀ k' : ℤ, c - d 1 ≠ k') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t ≠ 1 / 2) (j : Fin 2) (m : ℤ) :
    c - (d + ![1 / 4 - t / 2, 0]) j ≠ m := by
  fin_cases j
  · intro he
    simp at he
    have hkm : ((k - m : ℤ) : ℝ) = 1 / 4 - t / 2 := by push_cast; linarith
    have h1 : k - m = 0 := Int.abs_lt_one_iff.1 <| by
      have h : |((k - m : ℤ) : ℝ)| < 1 := by
        rw [hkm, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      exact_mod_cast h
    rw [h1, Int.cast_zero] at hkm
    exact ht' (by linarith)
  · simpa using hne m

/-- The parts at equal coefficient forms. -/
theorem fibreOp_congr {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (D : FibreData g o) {Φ Ψ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (h : Φ = Ψ) {hF : ∀ x v, twistedCurvature Φ x (D.field x) v = 0}
    {hΦ : Manifold.IsSmoothForm (𝓡 3) Φ}
    (hF' : ∀ x v, twistedCurvature Ψ x (D.field x) v = 0) (hΨ : Manifold.IsSmoothForm (𝓡 3) Ψ) :
    D.fibreOp hF hΦ = D.fibreOp hF' hΨ ∧ D.horizontalOp hF hΦ = D.horizontalOp hF' hΨ := by
  subst h
  exact ⟨rfl, rfl⟩

omit hβ in
/-- The forms of the segment are pairs. -/
theorem matrixPair_crossing (t : ℝ) : (matrixPair (𝓡 3) M (f, e₀)).1 +
    t • ((matrixPair (𝓡 3) M (f, e₁)).1 - (matrixPair (𝓡 3) M (f, e₀)).1) =
      (matrixPair (𝓡 3) M (f, e₀ + t • (e₁ - e₀))).1 := by
  have hff : f + t • (f - f) = f := by module
  exact (matrixPair_segment f f e₀ e₁ t).trans
    (congrArg (fun w => (matrixPair (𝓡 3) M (w, e₀ + t • (e₁ - e₀))).1) hff)

section Segment

variable (he₀ : HasReading B H (lineForm α β n' (d + ![1 / 4, 0])) e₀.1)
  (he₁ : HasReading B H (lineForm α β n' (d - ![1 / 4, 0])) e₁.1)
  (hF : ∀ (t : ℝ) (x : M) (v : TangentSpace (𝓡 3) x),
    twistedCurvature ((matrixPair (𝓡 3) M (f, e₀)).1 +
      t • ((matrixPair (𝓡 3) M (f, e₁)).1 - (matrixPair (𝓡 3) M (f, e₀)).1)) x
        ((B.fibreData fun i => hβ i).field x) v = 0)
  (hΦ : ∀ t : ℝ, Manifold.IsSmoothForm (𝓡 3) ((matrixPair (𝓡 3) M (f, e₀)).1 +
    t • ((matrixPair (𝓡 3) M (f, e₁)).1 - (matrixPair (𝓡 3) M (f, e₀)).1)))

include he₀ he₁ in
/-- The horizontal part is constant on the segment. -/
theorem horizontalOp_crossing (t : ℝ) : (B.fibreData fun i => hβ i).horizontalOp (hF t) (hΦ t) =
    (B.fibreData fun i => hβ i).horizontalOp (hF 0) (hΦ 0) :=
  horizontalOp_matrixPair_eq B (fun i => hβ i) (hasReading_crossing B he₀ he₁ 0)
    (hasReading_crossing B he₀ he₁ t) (matrixPair_crossing 0) (matrixPair_crossing t) _ _ _ _

include he₀ he₁ in
/-- The fibre part is injective off the middle. -/
theorem eq_zero_of_fibreOp_crossing (hG : IsPantsFrame α β a b n G)
    (hH : IsPantsFrame α β a b n' H) (hk : c - d 0 = k) (hne : ∀ k' : ℤ, c - d 1 ≠ k')
    (hf : HasReading B G (lineForm α β n fun _ => c) f.1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t ≠ 1 / 2) : ∀ v, (B.fibreData fun i => hβ i).fibreOp (hF t) (hΦ t) v = 0 → v = 0 :=
  eq_zero_of_fibreOp_of_eq B (fun i => hβ i) hG hH hf (hasReading_crossing B he₀ he₁ t)
    (fun p _ => lineForm_fibre p) (fun p _ => lineForm_fibre p)
    (fun _ j m => sub_crossing_ne hk hne ht ht' j m) (hΦ t) (matrixPair_crossing t) (hF t)

end Segment

variable [T2Space M] [CompactSpace M]

set_option maxHeartbeats 400000 in
-- the instances of the matrix values are compared by unfolding
/-- **The flow of a crossing** is twice the sum of the counts of the two lines of the first
column. -/
theorem hasCrossingFlows : HasCrossingFlows B (𝓝[>] (0 : ℝ))
    fun ε => pairRealisation (stretchMetric B hβ ε) o MatrixValues := by
  intro n n' G H c d k f e₀ e₁ hG hH hk hne hf he₀ he₁
  have hβ' : ∀ i, 0 < β i := fun i => hβ i
  have hg : ∀ ε, 0 < ε → (B.fibreData hβ').IsStretched (stretchMetric B hβ ε) ε := fun ε hε => by
    rw [stretchMetric, dif_pos hε.ne']
    exact B.isStretched_contactMetric hβ' hε.ne'
  have hF := twistedCurvature_crossing B hβ hG hH hf he₀ he₁
  have hΦ : ∀ t : ℝ, Manifold.IsSmoothForm (𝓡 3) ((matrixPair (𝓡 3) M (f, e₀)).1 +
      t • ((matrixPair (𝓡 3) M (f, e₁)).1 - (matrixPair (𝓡 3) M (f, e₀)).1)) := fun t =>
    (matrixPair (𝓡 3) M (f, e₀)).2.1.add
      (((matrixPair (𝓡 3) M (f, e₁)).2.1.sub (matrixPair (𝓡 3) M (f, e₀)).2.1).const_smul t)
  have he := matrixPair_crossing (f := f) (e₀ := e₀) (e₁ := e₁)
  have hF' : ∀ (t : ℝ) x v, twistedCurvature
      (matrixPair (𝓡 3) M (f, e₀ + t • (e₁ - e₀))).1 x ((B.fibreData hβ').field x) v = 0 :=
    fun t => he t ▸ hF t
  have hΨ : ∀ t : ℝ, Manifold.IsSmoothForm (𝓡 3)
      (matrixPair (𝓡 3) M (f, e₀ + t • (e₁ - e₀))).1 := fun t => (matrixPair (𝓡 3) M _).2.1
  -- the middle and the two ends
  have hmid : HasReading B H (lineForm α β n' d) (e₀ + (1 / 2 : ℝ) • (e₁ - e₀)).1 := by
    have h : d + ![1 / 4 - (1 / 2 : ℝ) / 2, 0] = d := by
      funext j
      fin_cases j <;> norm_num
    simpa only [h] using hasReading_crossing B he₀ he₁ (1 / 2)
  have hzero : e₀ + (0 : ℝ) • (e₁ - e₀) = e₀ := by module
  have hone : e₀ + (1 : ℝ) • (e₁ - e₀) = e₁ := by module
  obtain ⟨U, U', hUfin, hU'fin, hU, hU', hker, hdim⟩ :=
    exists_crossing_subspaces hβ' hG hH hk hne hf hmid (hF' (1 / 2)) (hΨ _) (hzero.symm ▸ he₀)
      (hone.symm ▸ he₁) (hF' 0) (hΨ _) (hF' 1) (hΨ _)
  have hop : ∀ t, (B.fibreData hβ').fibreOp (hF t) (hΦ t) =
        (B.fibreData hβ').fibreOp (hF' t) (hΨ t) ∧
      (B.fibreData hβ').horizontalOp (hF t) (hΦ t) =
        (B.fibreData hβ').horizontalOp (hF' t) (hΨ t) := fun t =>
    fibreOp_congr (B.fibreData hβ') (he t) (hF' t) (hΨ t)
  have h := FibreData.eventually_isSegmentFlow_crossing (B.fibreData hβ') hg
    (Φ₀ := (matrixPair (𝓡 3) M (f, e₀)).1) (Φ₁ := (matrixPair (𝓡 3) M (f, e₁)).1)
    (matrixPair (𝓡 3) M (f, e₀)).2 (matrixPair (𝓡 3) M (f, e₁)).2 hF
    (fun t => B.isStarInvariant_fibreData hβ' _ _)
    (horizontalOp_crossing B hβ he₀ he₁ hF hΦ) one_half_pos
    (U := U) (U' := U')
    (fun v hv => ⟨(LinearMap.congr_fun (hop (1 / 2)).1 v).trans (hU v hv).1,
      (LinearMap.congr_fun (hop (1 / 2)).2 v).trans (hU v hv).2.1,
      (congrArg₂ (· - ·) (LinearMap.congr_fun (hop 1).1 v)
        (LinearMap.congr_fun (hop 0).1 v)).trans (hU v hv).2.2⟩)
    (fun v hv => ⟨(LinearMap.congr_fun (hop (1 / 2)).1 v).trans (hU' v hv).1,
      (LinearMap.congr_fun (hop (1 / 2)).2 v).trans (hU' v hv).2.1,
      (congrArg₂ (· - ·) (LinearMap.congr_fun (hop 1).1 v)
        (LinearMap.congr_fun (hop 0).1 v)).trans (hU' v hv).2.2⟩)
    (fun v h1 h2 => hker v ((LinearMap.congr_fun (hop (1 / 2)).1 v).symm.trans h1)
      ((LinearMap.congr_fun (hop (1 / 2)).2 v).symm.trans h2))
    (fun t ht ht' => eq_zero_of_fibreOp_crossing B hβ he₀ he₁ hF hΦ hG hH hk hne hf ht ht')
  filter_upwards [h] with ε hε
  exact (RegularRealisation.flow_eq_iff _ |>.mpr hε).trans hdim

end Gauge.SeifertFlow

end
