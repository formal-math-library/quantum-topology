/-
The variation of a loop sum along a polar family is a multiple of the square of the curvature.
-/
import Canon.Gauge.FramedFlatBundle
import Canon.Lemmas.Gauge.AxelrodSinger.Faces.FullFace
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.AlgebraWeight
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.LoopVariation
import Canon.Lemmas.Jacobi.Vacuum.LogConnected

/-!
# The variation of a loop sum along a polar family

On every face the coloured edges of a polar family have the shape of a face, and the scalar part
gives on the block of all vertices a multiple, given by the graph alone, of the square of the
curvature of the one-form of the family.  In an orthonormal basis the weights of the graphs are
those of the abstract Lie algebra.  So the loop sum varies by a number times the time integral of
the square of the curvature, the number depending only on the Lie algebra with its form and on
the degree.

## Main results

* `Gauge.AxelrodSinger.IsPolarFamily.isFullFaceValue_faceAngularForms`: the full faces.
* `Gauge.AxelrodSinger.exists_variation`: the variation.
-/

open Set MeasureTheory Module Manifold Jacobi Jacobi.PointClusters Jacobi.Diagram
open scoped Manifold ContDiff Topology Interval Classical
open FurtherNotions.SelfLoops (IsLooplessSum)
open Manifold3.KKT (BlockMap pieceBox pieceWeight
  IsPieceSupported IsSmoothOnTuples)

noncomputable section

namespace Gauge.AxelrodSinger

section FullFace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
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
  {b : Basis (Fin (finrank ℝ E)) ℝ E}

omit [CompactSpace M] [FiniteDimensional ℝ E] in
/-- **The full faces of a polar family** give the coefficients of the graphs times the square of
the curvature. -/
theorem IsPolarFamily.isFullFaceValue_faceAngularForms {m : ℕ} [NeZero m]
    (h : IsPolarFamily Θ B τ α Ω ρ) (hd : IsFamilyData o τ α)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (ξ : Fin (finrank ℝ E))
    {f₀ : E3 → M} {z : Fin m → M} {ε : ℝ} {φ : (Fin m → M) → ℝ} {U : Set M} {s : M → P.E}
    (he : IsEndParametrisation o f₀) (hε : IsRadius f₀ 1 z ε) (hε2 : ε ≤ 1 / 2)
    (hz : ∀ v, z v ≠ f₀ 0)
    (hzU : ∀ v, ∀ u ∈ Metric.closedBall (placeCentre f₀ (z v)) ε, placeMap f₀ (z v) u ∈ U)
    (hs : IsParallelSection Θ U s) (hφs : IsSmoothOnTuples φ)
    (hφK : IsPieceSupported f₀ z ε φ) {f : BlockMap (place f₀ z)} (hf : f.IsFullFace) (t : ℝ) :
    IsFullFaceValue (f := f) o f₀ z ε φ (faceAngularForms f₀ z f τ α) faceAnomalyCoefficient
      (curvatureSquareForm α t) t := by
  intro D hD _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  have hloop := (Vacuum.isLoopFree_iff D).1 hD
  have hk : 2 ≤ k + 1 := by
    by_contra hlt
    exact hloop (0, 0) (Fin.ext (by omega))
  have hint := h.integrable_faceAngularForms hd (ι := Unit) (f₀ := fun _ => f₀) (z := fun _ => z)
    (ε := fun _ => ε) (w := fun _ => φ) (U := fun _ => U) (s := fun _ => s) (J := {t}) hb
    (fun _ => he) (fun _ => hε) (fun _ => hε2) (fun _ => hz) (fun _ => hzU) (fun _ => hs)
    (fun _ => hφs) (fun _ => hφK) isCompact_singleton ξ hD () hf (hf.nontrivial hk) (t := t) rfl
  exact graphFace_faceAngularForms f hf.first_some he le_rfl hε hz (fun _ _ => Iff.rfl)
    (fun _ hx => Manifold3.KKT.mem_closedBall_of_mem_pieceBox hx) hd hD t
    (Manifold3.KKT.tsupport_pieceWeight he le_rfl hε hφK).2 hint

end FullFace

/-- **The variation of the loop sums.**  For a Lie algebra with a form and a degree `l` there is
one number `K` such that along every polar family, for every group with this Lie algebra and
invariant inner product and every flat bundle, the loop sum changes by `K` times the time integral
of the square of the curvature of the one-form of the family. -/
theorem exists_variation {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Module.Finite ℝ 𝔤]
    (B : LinearMap.BilinForm ℝ 𝔤) (l : ℕ) :
    ∃ K : ℝ, ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (G : Type) [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
      [LieGroup 𝓘(ℝ, E) ∞ G] (e : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ 𝔤)
      (B₀ : LinearMap.BilinForm ℝ E),
      (∀ x y : E, B₀ x y = B (e x) (e y)) →
      (B₀.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B₀ x x) ∧ IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B₀) →
      ∀ (X : FramedFlatBundle 𝓘(ℝ, E) G)
        (τ : ℝ → (p : X.manifold.carrier) →
          EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
        (α : ℝ × X.manifold.carrier →
          ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (Ω : ℝ → X.bundle.E → X.bundle.E →
          (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
            [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
        (ρ : ℝ × X.bundle.E →
          (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) (r₀ r₁ : ℝ),
        IsFamilyData X.manifold.orientation τ α →
        IsPolarFamily (⟨X.form, X.mem_connections, X.isFlat⟩ :
          X.bundle.flatConnections 𝓘(ℝ, E) (𝓡 X.dim) X.isSmooth) B₀ τ α Ω ρ →
        IsLooplessSum 𝓘(ℝ, E) X.manifold.orientation B₀ (familySlice Ω 0) l r₀ →
        IsLooplessSum 𝓘(ℝ, E) X.manifold.orientation B₀ (familySlice Ω 1) l r₁ →
        r₁ - r₀ = K * ∫ t in (0 : ℝ)..1,
          Manifold.integral (𝓡 3) X.manifold.orientation (curvatureSquareForm α t) := by
  cases l with
  | zero =>
    refine ⟨0, fun E _ _ _ G _ _ _ _ _ _ e B₀ _ _ X τ α Ω ρ r₀ r₁ _ _ h₀ h₁ => ?_⟩
    obtain ⟨J₀, -, rfl⟩ := h₀
    obtain ⟨J₁, -, rfl⟩ := h₁
    have hempty : {D : Diagram (Fin (2 * 0)) Empty | D.Connected ∧ D.HasNoLoop} = ∅ :=
      Set.eq_empty_of_forall_notMem fun D hD => Finset.notMem_empty D
        (Vacuum.connected_zero ▸ Vacuum.mem_connected.2 ⟨hD.2, hD.1⟩)
    rw [hempty, finsum_mem_empty, finsum_mem_empty]
    ring
  | succ n =>
    obtain ⟨a, ha⟩ := exists_algebraWeight B (2 * (n + 1))
    refine ⟨-((-1) ^ (n + 1) / namingCount (n + 1) * ∑ D ∈ Vacuum.connected (2 * (n + 1)),
      a D * faceAnomalyCoefficient D),
      fun E _ _ _ G _ _ _ _ _ _ e B₀ hB₀ hB X τ α Ω ρ r₀ r₁ hd h h₀ h₁ => ?_⟩
    obtain ⟨b, hb, hw⟩ := ha E G e B₀ hB₀ hB.1 hB.2.1
    have hBs : ∀ x y, B₀ x y = B₀ y x := fun x y => hB.1.eq x y
    rw [h.sub_eq_mul_of_isLooplessSum hd hBs hB.2.2 hb h₀ h₁
      (γ := fun f₀ z f => faceAngularForms f₀ z f τ α)
      (tr := fun s f₀ z f => faceTensorForms f₀ z f (⇑b) s ρ)
      (fun f₀ z ε U s he hε hz hzU hs f _ =>
        h.hasColourShape_pairFaceForms f he le_rfl hε hz hzU (fun _ _ => Iff.rfl)
          (fun _ hx => Manifold3.KKT.mem_closedBall_of_mem_pieceBox hx) hs hd hb _)
      (coef := faceAnomalyCoefficient) (β := curvatureSquareForm α)
      (fun t => (isSmoothForm_curvatureSquareForm hd.smooth_form t).continuousInCharts)
      fun f₀ z ε φ U s he hε hε2 hz hzU hs hφs hφK _ hne f hf t _ =>
        h.isFullFaceValue_faceAngularForms hd hb hne.some he hε hε2 hz hzU hs hφs hφK hf t]
    simp only [hw]

end Gauge.AxelrodSinger

end
