/-
The variation of a loop sum along a polar family, given the faces of the pieces.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Extension.GraphForm
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.ColourVariation
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.Pieces
import Canon.Lemmas.FurtherNotions.SelfLoops.LooplessSum

/-!
# The variation of a loop sum

Finitely many pieces, each inside the domain of one parallel section and away from a point at
infinity of its own, cover the configurations of a closed manifold.  So if the coloured edges on
every face have the shape of a face and the block of all vertices of a piece gives a multiple of a
three-form at its place, the loop sum of the slices of a polar family varies by the multiple of
the time integral of the form.

## Main definitions

* `Gauge.AxelrodSinger.IsFullFaceValue`: the values of the full faces of one parametrised piece.

## Main results

* `Gauge.AxelrodSinger.IsPolarFamily.sub_eq_mul_of_isLooplessSum`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory Module Manifold Jacobi Jacobi.PointClusters Jacobi.Diagram
open scoped Manifold ContDiff Topology Interval Classical
open FurtherNotions.SelfLoops (IsLooplessSum)
open Manifold3.KKT (BlockMap pieceBox pieceWeight placeSign IsPieceSupported IsSmoothOnTuples)

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- On a piece with all places at one point the scalar form `γ` gives on the block of all vertices,
for the weights of the piece and the connected graphs, the multiples `coef` of the three-form `β`
at the place. -/
def IsFullFaceValue {m : ℕ} [NeZero m] (o : Manifold.Orientation (𝓡 3) M) (f₀ : E3 → M)
    (z : Fin m → M) (ε : ℝ) {f : BlockMap (place f₀ z)} (φ : (Fin m → M) → ℝ)
    (γ : Fin m → Fin m → ℝ × (Fin m → E3) →
      (ℝ × (Fin m → E3)) →L[ℝ] (ℝ × (Fin m → E3)) →L[ℝ] ℝ)
    (coef : Diagram (Fin m) Empty → ℝ) (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ)
    (t : ℝ) : Prop :=
  ∀ D : Diagram (Fin m) Empty, D.IsLoopFree → D.Connected →
    f.graphFace (pieceWeight f₀ z ε φ) γ t D =
      coef D * (placeSign o f₀ (z 0) * ∫ p, pieceWeight f₀ z ε φ (fun _ => p) *
        β (placeMap f₀ (z 0) p) (fun i =>
          mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ (z 0)) p (EuclideanSpace.single i 1)))

variable [T2Space M] [CompactSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {B : LinearMap.BilinForm ℝ E} {o : Manifold.Orientation (𝓡 3) M}
  {τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
  {Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {b : Basis (Fin (finrank ℝ E)) ℝ E} {n : ℕ}

/-- **The loop sum of a polar family varies by the full faces.** -/
theorem IsPolarFamily.sub_eq_mul_of_isLooplessSum (h : IsPolarFamily Θ B τ α Ω ρ)
    (hd : IsFamilyData o τ α) (hBs : ∀ x y, B x y = B y x)
    (hinv : IsInvariantUnderAdjointAction I G B)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) {r₀ r₁ t₀ t₁ : ℝ}
    (h₀ : IsLooplessSum I o B (familySlice Ω t₀) (n + 1) r₀)
    (h₁ : IsLooplessSum I o B (familySlice Ω t₁) (n + 1) r₁)
    {γ : ∀ (f₀ : E3 → M) (z : Fin (2 * (n + 1)) → M), BlockMap (place f₀ z) →
      Fin (2 * (n + 1)) → Fin (2 * (n + 1)) → ℝ × (Fin (2 * (n + 1)) → E3) →
      (ℝ × (Fin (2 * (n + 1)) → E3)) →L[ℝ] (ℝ × (Fin (2 * (n + 1)) → E3)) →L[ℝ] ℝ}
    {tr : ∀ (_ : M → P.E) (f₀ : E3 → M) (z : Fin (2 * (n + 1)) → M), BlockMap (place f₀ z) →
      Fin (finrank ℝ E) → Fin (finrank ℝ E) → Fin (2 * (n + 1)) →
      ℝ × (Fin (2 * (n + 1)) → E3) →
      (ℝ × (Fin (2 * (n + 1)) → E3)) →L[ℝ] (ℝ × (Fin (2 * (n + 1)) → E3)) →L[ℝ] ℝ}
    (hshape : ∀ (f₀ : E3 → M) (z : Fin (2 * (n + 1)) → M) (ε : ℝ) (U : Set M) (s : M → P.E),
      IsEndParametrisation o f₀ → IsRadius f₀ 1 z ε → (∀ v, z v ≠ f₀ 0) →
      (∀ v, ∀ u ∈ Metric.closedBall (placeCentre f₀ (z v)) ε, placeMap f₀ (z v) u ∈ U) →
      IsParallelSection Θ U s → ∀ f : BlockMap (place f₀ z), f.Nontrivial →
      HasColourShape f (structureConstant I (G := G) B b)
        (pairFaceForms Ω B (⇑b) s f₀ z f τ α ρ) (γ f₀ z f) (tr s f₀ z f)
        [[t₀, t₁]] (pieceBox f₀ z ε))
    {coef : Diagram (Fin (2 * (n + 1))) Empty → ℝ}
    {β : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ}
    (hβ : ∀ t, ContinuousInCharts (𝓡 3) (β t))
    (hfull : ∀ (f₀ : E3 → M) (z : Fin (2 * (n + 1)) → M) (ε : ℝ) (φ : (Fin (2 * (n + 1)) → M) → ℝ)
      (U : Set M) (s : M → P.E),
      IsEndParametrisation o f₀ → IsRadius f₀ 1 z ε → ε ≤ 1 / 2 → (∀ v, z v ≠ f₀ 0) →
      (∀ v, ∀ u ∈ Metric.closedBall (placeCentre f₀ (z v)) ε, placeMap f₀ (z v) u ∈ U) →
      IsParallelSection Θ U s → IsSmoothOnTuples φ → IsPieceSupported f₀ z ε φ → (∀ v, z v = z 0) →
      Nonempty (Fin (finrank ℝ E)) →
      ∀ f : BlockMap (place f₀ z), f.IsFullFace → ∀ t ∈ [[t₀, t₁]],
        IsFullFaceValue (f := f) o f₀ z ε φ (γ f₀ z f) coef (β t) t) :
    r₁ - r₀ = -((-1) ^ (n + 1) / namingCount (n + 1) *
      ∑ D ∈ Vacuum.connected (2 * (n + 1)), colourWeight I G D B b * coef D) *
        ∫ t in t₀..t₁, Manifold.integral (𝓡 3) o (β t) := by
  obtain ⟨J₀, hJ₀, rfl⟩ := h₀
  obtain ⟨J₁, hJ₁, rfl⟩ := h₁
  have hloop : ∀ D : Diagram (Fin (2 * (n + 1))) Empty, D.HasNoLoop ↔ D.IsLoopFree := fun D =>
    Iff.rfl
  have hset : {D : Diagram (Fin (2 * (n + 1))) Empty | D.Connected ∧ D.HasNoLoop} =
      ↑(Vacuum.connected (2 * (n + 1))) := by
    ext D
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Vacuum.mem_connected, hloop, and_comm]
  rw [hset, finsum_mem_coe_finset, finsum_mem_coe_finset, ← mul_sub, ← Finset.sum_sub_distrib]
  obtain ⟨q, hq⟩ : ∃ q : M → P.E, ∀ y, P.proj (q y) = y := P.surjective_proj.hasRightInverse
  choose U s hs hrange using fun z : Fin (2 * (n + 1)) → M =>
    exists_isParallelSection_finite Θ (finite_range z) hq
  obtain ⟨N, f₀, z, ε, w, he, hz, hzU, hw1, hws, hwK⟩ :
      ∃ (N : ℕ) (f₀ : Fin N → E3 → M) (z : Fin N → Fin (2 * (n + 1)) → M) (ε : Fin N → ℝ)
        (w : Fin N → (Fin (2 * (n + 1)) → M) → ℝ),
        (∀ k, IsEndParametrisation o (f₀ k) ∧ IsRadius (f₀ k) 1 (z k) (ε k) ∧ ε k ≤ 1 / 2) ∧
        (∀ k v, z k v ≠ f₀ k 0) ∧
        (∀ k v, ∀ u ∈ Metric.closedBall (placeCentre (f₀ k) (z k v)) (ε k),
          placeMap (f₀ k) (z k v) u ∈ U (z k)) ∧
        (∀ x, ∑ k, w k x = 1) ∧ (∀ k, IsSmoothOnTuples (w k)) ∧
        ∀ k, IsPieceSupported (f₀ k) (z k) (ε k) (w k) := by
    rcases isEmpty_or_nonempty M with hM | hM
    · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun k => k.elim0, fun k => k.elim0,
        fun k => k.elim0, fun x => isEmptyElim (x 0), fun k => k.elim0, fun k => k.elim0⟩
    exact exists_pieces_within o (fun z _ => U z)
      fun z v => (hs z).1.mem_nhds (hrange z ⟨v, rfl⟩)
  have hmem : ∀ D, D ∈ Vacuum.connected (2 * (n + 1)) → D.IsLoopFree ∧ D.Connected := fun D =>
    Vacuum.mem_connected.1
  rw [h.sum_sub_eq_full (f₀ := f₀) (z := z) (ε := ε) (w := w) hd hBs hinv hb (fun k => (he k).1)
    (fun k => (he k).2.1) (fun k => (he k).2.2) hz hzU (fun k => hs (z k)) hw1 hws hwK
    isCompact_uIcc (even_two_mul _) Subset.rfl (fun D => Vacuum.mem_connected)
    (fun D hD => (hloop D).2 (hmem D hD).1)
    (fun D hD => hJ₀ D (hmem D hD).2 ((hloop D).2 (hmem D hD).1))
    (fun D hD => hJ₁ D (hmem D hD).2 ((hloop D).2 (hmem D hD).1))
    (fun k f hf => hshape _ _ _ _ _ (he k).1 (he k).2.1 (hz k) (hzU k) (hs (z k)) f hf) hβ
    (fun k hk hne f hf t ht D hD => hfull _ _ _ _ _ _ (he k).1 (he k).2.1 (he k).2.2 (hz k) (hzU k)
      (hs (z k)) (hws k) (hwK k) hk hne f hf t ht D (hmem D hD).1 (hmem D hD).2)]
  ring

end Gauge.AxelrodSinger

end
