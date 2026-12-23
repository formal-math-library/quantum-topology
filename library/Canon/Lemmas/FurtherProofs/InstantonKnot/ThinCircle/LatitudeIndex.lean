/-
The dimensions of the solutions of low energy on sums along the circles of latitude.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.LatitudeSolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.PlaneIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.SumIndex

/-!
# The dimensions of the solutions of low energy

A solution of low energy on the family of sums along the circles of latitude is joined from a
critical connection and the solution on the plane.  The index of the linearised equation there is at
least that on the plane, which is `-1`.  With the parameter of the family the dimension is not
negative.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.sigmaCompactSpace`: manifolds with ends.
* `FurtherProofs.InstantonKnot.LatitudeSum.IsThin.exists_hasDimension`: **the dimension**.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Filter Manifold MeasureTheory Kirby
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Manifolds with finitely many cylindrical ends are countable unions of compact sets. -/
theorem IsEndSystem.sigmaCompactSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M (n + 1)}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J}
    (h : IsEndSystem τ Φ) : SigmaCompactSpace M :=
  ⟨⟨fun m : ℕ => {x | τ x ≤ m}, fun m => h.isCompact_le m, eq_univ_of_forall fun x =>
    mem_iUnion.2 (exists_nat_ge (τ x))⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {N : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}

namespace LatitudeSum

variable [I.Boundaryless] [T2Space M] [MeasurableSpace ProjectivePlane]
  [BorelSpace ProjectivePlane] [ConnectedSpace N.Slice] {D : LatitudeSum W}

/-- The index at a joined connection. -/
private theorem neg_one_le_index (hN : N.term.IsRegular) {s r r₁ σ η C θ : ℝ}
    {B' : ProjectivePlane → FormSpace} (hB' : (D.tube s).IsOnlySolution (D.side s)
      (D.sideTerm r s) B' (D.width / 4) r₁ η C θ) (hσ : D.sum.radius 0 ≤ σ)
    (hσ' : σ < D.sum.radius 1) {B : {B // N.term.IsCritical B}} {A : M → FormSpace}
    (hA : F.IsConnection A) (h : D.sum.IsJoined (D.metric s) (D.side s) A B.1 B' σ)
    (hAB : ∀ p ∉ (D.tube s).core σ, (D.metric s).components A (D.sum.inner p) = B' p) {R : ℝ}
    (hR : (∀ k, (W.toEnd (.inl k)).IsConstantAfter A (⟦B⟧ : N.CriticalClass) R) ∧
      ∀ k, (W.toEnd (.inr k)).IsConstantAfter A (⟦B⟧ : N.CriticalClass) R)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C' : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C') :
    -1 ≤ (D.fixedTerm.sliceDeriv hA hb hC 0).toLinearMap.index := by
  have : SigmaCompactSpace M := W.isEndSystem.sigmaCompactSpace
  have hw := D.radius_lt
  have h12 : D.sum.radius 1 < D.sum.radius 2 := D.sum.strictMono_radius (by decide)
  have h2 : 0 < D.sum.radius 2 := D.sum.radius_pos.trans (D.sum.strictMono_radius (by decide))
  obtain ⟨w, hw, hwA⟩ := h.outer.symm
  have h3 := (D.isOver r).fixedTerm_eq
  obtain ⟨R', hR'⟩ : ∃ R, ∀ k, (W.toEnd k).IsSliceTermAfter D.fixedTerm.toFun R := by
    rw [← h3]
    exact (D.isOver r).isAdapted
  have hf : (D.fixedTerm.sliceDeriv hA hb hC 0).IsFredholm := by
    rw [← h3]
    exact (W.isFredholm_sliceDeriv (D.isOver r).isAdapted (Sum.forall.2 ⟨fun _ => hN, fun _ => hN⟩)
      hA (x := SliceDatum.limits ⟦B⟧ ⟦B⟧) (Sum.forall.2 hR) hA hb hb hC (.refl T A)).1
  obtain ⟨T₁, F₁, V, hT, hV, hVc, h3⟩ := (D.isSplit_fixedTerm s).exists_index_le (D.map_tube s)
    Real.pi_pos one_ne_zero (by linarith) hN B.2 hB'.isConnection (fun p hp => hB'.curvature_eq_zero
      ((D.tube s).core_mono (by linarith) hp)) hσ hσ' hA hAB hw (fun q hq => (hwA q hq).symm) hR' hb
        hC hf
  rw [D.index_imaginaryForms (by simpa using hT.trans (D.frame.isPositive_stretch _)) hV hVc] at h3
  exact h3

/-- A solution of low energy is a transform of a connection which is constant far out and at which
the index is at least that on the plane. -/
private theorem IsThin.exists_isGaugeEquivalent (hD : D.IsThin) (hN : N.term.IsRegular)
    {B : {B // N.term.IsCritical B}} {r : ℝ} (hr : 0 < r) {z : ℝ × (M → FormSpace)}
    (hz : D.IsLow r z) (hrz : r ≤ Real.sin (Real.pi * z.1.sigmoid) / 2) {y : N.CriticalClass}
    (hy : z.2 ∈ W.between (fun _ => (⟦B⟧ : N.CriticalClass)) fun _ => y) :
    ∃ A R, F.IsGaugeEquivalent z.2 A ∧ F.theory.IsField A ∧
      (∀ k, (W.toEnd k).IsConstantAfter A (SliceDatum.limits (⟦B⟧ : N.CriticalClass) ⟦B⟧ k) R) ∧
      ∀ (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) ⦃C : ℝ≥0⦄
        (hC : F.imaginaryForms.IsEmbedded C),
          -1 ≤ (D.fixedTerm.sliceDeriv hA hb hC 0).toLinearMap.index := by
  obtain ⟨s, A⟩ := z
  obtain ⟨r₁, hr₁, hr₁', η, hη, C, hκ, hD⟩ := hD
  have hw := D.radius_lt
  have h00 := D.sum.radius_pos
  have h12 : D.sum.radius 1 < D.sum.radius 2 := D.sum.strictMono_radius (by decide)
  obtain ⟨B', hB'⟩ := hD s r ⟨hr, hrz⟩
  obtain ⟨-, h1⟩ := hz.isJoined hr hr₁ hr₁' hB' hy
  set σ := (16 * r₁ + D.sum.radius 1) / 2 with hσ
  have h2 := h1.isGaugeEquivalentOn (D.isSplit hr s) (D.map_tube s) (by linarith) (by linarith)
  obtain ⟨A₂, -, h3, -, h4, h5, R, hR⟩ := exists_isLow hr hB' (by linarith)
    (by linarith : 16 * r₁ < σ) (by linarith) (by rw [D.map_tube]; exact h2)
  refine ⟨A₂, R, ?_, h3.isSolution.isField, Sum.forall.2 hR, fun hA hb C₀ hC =>
    neg_one_le_index hN hB' (by linarith) (by linarith) hA h4 h5 hR hb hC⟩
  have h6 : {v : ℝ × EuclideanSpace ℝ (Fin 3) | ‖v.2‖ ≤ 16 * r₁} ⊆ {v | ‖v.2‖ ≤ σ} :=
    fun v hv => le_trans hv (by linarith : 16 * r₁ ≤ σ)
  exact (h4.isGaugeEquivalent (D.isSplit hr s) (D.map_tube s) Real.pi_pos (by linarith)
    (by linarith) (by linarith) (fun w => hB'.exists_extension (by linarith) (by linarith)
      (by linarith)) ⟨h1.outer, h1.inner.mono (compl_subset_compl.2 (image_mono h6))⟩
        (.refl _)).symm

/-- **The dimension of a solution of low energy** is not negative. -/
theorem IsThin.exists_hasDimension (hD : D.IsThin) (hN : N.term.IsRegular)
    {B : {B // N.term.IsCritical B}} {r : ℝ} (hr : 0 < r) {z : ℝ × (M → FormSpace)}
    (hz : D.IsLow r z) (hrz : r ≤ Real.sin (Real.pi * z.1.sigmoid) / 2) {y : N.CriticalClass}
    (hy : z.2 ∈ W.between (fun _ => (⟦B⟧ : N.CriticalClass)) fun _ => y) :
    ∃ d : ℤ, 0 ≤ d ∧ ((D.family r).problem fun _ _ => ()).HasDimension z d := by
  have : SigmaCompactSpace M := W.isEndSystem.sigmaCompactSpace
  obtain ⟨A, R, ⟨u, hu, rfl⟩, hA, hR, h1⟩ := hD.exists_isGaugeEquivalent hN hr hz hrz hy
  obtain ⟨C₀, hC₀⟩ : ∃ C, F.imaginaryForms.IsEmbedded C :=
    let ⟨_, h⟩ := W.isEndSystem.exists_isSobolevPiece_univ
    ⟨_, F.imaginaryForms.isEmbedded h⟩
  have h2 := h1 hA.1 hA.2 hC₀
  rw [← (D.isOver r).fixedTerm_eq] at h2
  refine ⟨_, ?_, W.hasDimension_of_memLp (P := D.family r) (D.isOver r).isAdapted
    (Sum.forall.2 ⟨fun _ => hN, fun _ => hN⟩) hA.1 hR hA.2 hC₀ hz.isSolution.isField
    ⟨u, hu, .refl T _⟩ ((D.isOver r).posDef z.1)
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) (hz.isSolution.equation_eq_zero ▸ .zero)⟩
  rw [Module.finrank_self, Module.finrank_zero_of_subsingleton]
  push_cast
  linarith

end LatitudeSum

end FurtherProofs.InstantonKnot
