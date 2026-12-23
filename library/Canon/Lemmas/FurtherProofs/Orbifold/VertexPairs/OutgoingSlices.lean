/-
The components of a crossing of a three-orbifold, as slices with regular terms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SmoothTermSum
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FramedTwisted
import Canon.Lemmas.FurtherProofs.Orbifold.Join.CoveredCrossing
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.MainComponent
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.SmallComponents

/-!
# The slices of a crossing

A connected three-orbifold is cut along the boundaries of balls round its vertices, which come in
pairs, and glued again crosswise.  The main component has no vertices.  The other ones are pairs of
balls, and all their flat connections are gauge equivalent and non-degenerate.

## Main results

* `FurtherProofs.Orbifold.Join.IsCoveredCrossing.isTwistedAt`: the fibres at the singular points.
* `FurtherProofs.Orbifold.QuaternionBundle.AreVertexCollars.isRegular_slice`: **the slices**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function
open FurtherProofs.WebHomology (Turnover)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- **The fibres over the singular points** of a crossing are twisted, if those of the given bundle
are. -/
theorem Join.IsCoveredCrossing.isTwistedAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {Y Y' : Type} [TopologicalSpace Y] [T2Space Y] [OrbifoldSpace I Y]
    [TopologicalSpace Y'] [OrbifoldSpace I Y'] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {S : Type} [TopologicalSpace S]
    [CompactSpace S] [OrbifoldSpace I' S] {n : ℕ} {T : MetricFrame I Y (n + 1)}
    {T' : MetricFrame I Y' (n + 1)} {TS : MetricFrame I' S n} {G : QuaternionBundle TS}
    {F : QuaternionBundle T} {F' : QuaternionBundle T'}
    {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'}
    {Ψ : Y ≃ Y'} {r : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {r' : Y' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h : IsCoveredCrossing G F F' u v Ψ r r') (hF : ∀ y ∈ singularSet I Y, F.IsTwistedAt y) {y : Y'}
    (hy : y ∈ singularSet I Y') : F'.IsTwistedAt y := by
  obtain ⟨z, rfl⟩ := Ψ.surjective y
  have hΨ := h.isFrameCrossing
  by_cases hz : ∀ b s, u b (0, s) ≠ z
  · have : Nonempty Y := ⟨z⟩
    obtain ⟨j, hj, hjΨ, hjF⟩ := h.agreesAt hz
    rw [← hjΨ.eq_of_nhds] at hy ⊢
    obtain ⟨e, he, -⟩ := hjF.isPositive z hj
    refine hjF.symm.isCovered.isTwistedAt (j.map_source hj) ?_
    rw [j.left_inv hj]
    exact hF z (he.mem_singularSet_iff.1 hy)
  · push Not at hz
    obtain ⟨b, s, rfl⟩ := hz
    rw [hΨ.apply_of_nonpos b 0 s le_rfl] at hy ⊢
    have hs := hΨ.isPair.mem_source b (0, s)
    have hs' := hΨ.isPair'.mem_source b (0, s)
    obtain ⟨e, he, -⟩ := hΨ.isPositive b _ hs
    obtain ⟨e', he', -⟩ := hΨ.isPositive' b _ hs'
    have h1 := (h.isCovered b).isTwistedAt hs
      (hF _ (he.mem_singularSet_iff.2 (he'.mem_singularSet_iff.1 hy)))
    refine (h.symm.isCovered b).symm.isTwistedAt ((v b).map_source hs') ?_
    rwa [(v b).left_inv hs']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : SliceDatum I} [ConnectedSpace N.Slice] {ι : Type} [Finite ι]
  {φ : Bool × ι → PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I
    (EuclideanSpace ℝ (Fin 3)) (Cover I N.Slice) ∞} {R : Bool × ι → ℝ}
  {u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Turnover) N.Slice} {a : ℝ → ℝ}
  [OrbifoldSpace (𝓡 2) (Σ _ : ι, Turnover)] {S : MetricFrame (𝓡 2) (Σ _ : ι, Turnover) 2}
  {G : QuaternionBundle S} {Y : Type} [TopologicalSpace Y] [OrbifoldSpace I Y]
  {T : MetricFrame I Y 3} {F : QuaternionBundle T}
  {v : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Turnover) Y} {Ψ : N.Slice ≃ Y}
  {r : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {r' : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {κ : Type} {N' : κ → SliceDatum I}
  [∀ k, ConnectedSpace (N' k).Slice] {p : ∀ k, OpenPartialHomeomorph (N' k).Slice Y} {k₀ : κ}

/-- **The slices of a crossing.**  The main component `k₀` has no vertices.  On the others all flat
connections are gauge equivalent and non-degenerate. -/
theorem QuaternionBundle.AreVertexCollars.isRegular_slice (h : N.bundle.AreVertexCollars φ R u a)
    (hΨ : Join.IsCoveredCrossing G N.bundle F u v Ψ r r')
    (hv : ∀ x, ¬IsDoubleAt I (lift x : Cover I N.Slice) → ∃ k, proj (φ k 0) = x)
    (ht : ∀ x ∈ singularSet I N.Slice, N.bundle.IsTwistedAt x) {TS : MetricFrame (𝓡 2) Turnover 2}
    (hS : ∀ i, TS.IsPositive S (summand (fun _ => Turnover) i)) (hp : ∀ k, (p k).source = univ)
    (hpd : Pairwise (Disjoint on fun k => (p k).target)) (hpu : ⋃ k, (p k).target = univ)
    (hpF : ∀ k, (N' k).bundle.AgreesAlong F.toMetricBundle (p k)) {x : N.Slice}
    (hx : ∀ i, x ∉ ballPair (fun k => φ k) R i) (hxp : Ψ x ∈ (p k₀).target)
    (hs : (N' k₀).term.IsSmoothTerm) (hr : (N' k₀).term.IsRegular)
    (h0 : ∀ k, k ≠ k₀ → (N' k).term = 0) (k : κ) :
    (N' k).term.IsSmoothTerm ∧ (N' k).term.IsRegular ∧
      (IsLocallyDouble I (N' k).Slice ∨ Subsingleton (N' k).CriticalClass) := by
  have hps (y) : y ∈ (p k).source := hp k ▸ mem_univ y
  have hc : IsClosed (p k).target := by
    have h1 : (p k).target = (⋃ (l) (_ : l ≠ k), (p l).target)ᶜ := by
      ext y
      rw [mem_compl_iff, mem_iUnion₂, not_exists]
      refine ⟨fun hy l ⟨hl, hy'⟩ => disjoint_left.1 (hpd hl) hy' hy, fun hy => ?_⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hpu.ge (mem_univ y))
      obtain rfl : l = k := by_contra fun h => hy l ⟨h, hl⟩
      exact hl
    rw [h1]
    exact (isOpen_biUnion fun l _ => (p l).open_target).isClosed_compl
  by_cases hk : k = k₀
  · subst hk
    refine ⟨hs, hr, .inl ((h.isLocallyDouble_or_exists_target_eq hΨ.isFrameCrossing hv (hp k) hc
      (hpF k).isPositive).resolve_right ?_)⟩
    rintro ⟨i, hi⟩
    rw [hi, Ψ.injective.mem_set_image] at hxp
    exact hx i hxp
  · obtain ⟨i, hi⟩ := h.exists_target_eq hΨ.isFrameCrossing (hp k) hc hx
      (disjoint_right.1 (hpd hk) hxp)
    have h1 : (N' k).bundle.IsRigidOver univ := h.isRigidOver_univ hΨ.isFrameCrossing
      IsNearlyDouble.isSharp IsNearlyDouble.isSharp (by simp [summand]) (fun _ => rfl) (hS i) (hp k)
        (hpF k).isPositive hi fun y hy => by
          obtain ⟨e, he, -⟩ := (hpF k).isPositive y (hps y)
          exact (hpF k).isCovered.isTwistedAt (hps y)
            (hΨ.isTwistedAt ht (he.mem_singularSet_iff.2 hy))
    have h2 := h0 k hk
    refine ⟨?_, SliceDatum.isRegular_of_isRigidOver h1 h2,
      .inr (SliceDatum.subsingleton_criticalClass h1 h2)⟩
    rw [h2]
    exact SliceTerm.isSmoothTerm_ofField .zero

end FurtherProofs.Orbifold
