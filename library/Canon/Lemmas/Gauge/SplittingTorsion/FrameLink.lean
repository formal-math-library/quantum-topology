/-
The systems of frames of a flat connection and the representation given by its holonomy.
-/
import Canon.Lemmas.Gauge.Holonomy.AdjointFrames
import Canon.Lemmas.Gauge.ReidemeisterTorsion.InnerProduct

/-!
# Systems of frames for an invariant inner product

For every invariant inner product the torsion of a system of frames of a flat `SU(2)`-connection
is that of the local system of its adjoint holonomy, a representation in `SO(3)`.

## Main definitions and results

* `Gauge.SplittingTorsion.adjointHolonomy`: the representation in `SO(3)`.
* `Gauge.IsTransport.value_eq_value_adjointHolonomy`: the torsions agree.
-/

namespace Gauge

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open IsReidemeisterTorsion

open Matrix (specialUnitaryGroup specialOrthogonalGroup)

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace SplittingTorsion

variable {M : Type u} [TopologicalSpace M]

/-- The adjoint holonomy of a path transport: the representation in `SO(3)` by which the
holonomy acts on the Lie algebra. -/
def adjointHolonomy (τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)) (x₀ : M) :
    FundamentalGroup M x₀ →* specialOrthogonalGroup (Fin 3) ℝ :=
  adjointRotation.comp (τ.holonomyHom x₀)

/-- A representation in `SO(3)` as one in `GL(3, ℝ)`. -/
def toGeneralLinearGroup {G : Type*} [Group G] (ρ : G →* specialOrthogonalGroup (Fin 3) ℝ) :
    G →* Matrix.GeneralLinearGroup (Fin 3) ℝ :=
  ((specialOrthogonalGroup (Fin 3) ℝ).subtype.comp ρ).toHomUnits

/-- In `GL(3, ℝ)` the adjoint holonomy is the adjoint representation of the holonomy. -/
theorem toGeneralLinearGroup_adjointHolonomy
    (τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)) (x₀ : M) :
    toGeneralLinearGroup (adjointHolonomy τ x₀) =
      adjointRepresentation.comp (τ.holonomyHom x₀) :=
  MonoidHom.ext fun _ => Units.ext <| by
    simp only [toGeneralLinearGroup, adjointHolonomy, adjointRepresentation, MonoidHom.comp_apply,
      MonoidHom.coe_toHomUnits]

end SplittingTorsion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : Connection I M (specialUnitaryGroup (Fin 2) ℂ)}
  {B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)}
  {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)} {T : TriangulationB M} {r : ℕ}

/-- For an invariant inner product a system of frames becomes, on scaling, one for the form
`-Re tr (X Y)`, with the same transition matrices. -/
theorem IsReidemeisterTorsion.IsFrameSystem.exists_traceForm
    {e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin 2) (Fin 2) ℂ}
    {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
    (hB : IsInvariantInnerProduct (specialUnitaryGroup (Fin 2) ℂ) B)
    (hFS : IsFrameSystem A B T e g) : ∃ e', IsFrameSystem A (traceForm 2) T e' g := by
  obtain ⟨c, hc, hBc⟩ := exists_pos_forall_eq_mul_traceForm hB
  have ha : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  refine ⟨fun s j => Real.sqrt c • e s j,
    fun s hs => ⟨((hFS.smul_frame ha).1 s hs).1, ((hFS.smul_frame ha).1 s hs).2.1,
      fun x hx i j => ?_⟩, (hFS.smul_frame ha).2⟩
  have h := (hFS.1 s hs).2.2 x hx i j
  rw [hBc _ (hFS.apply_mem_span hs i hx) _ (hFS.apply_mem_span hs j hx)] at h
  simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, Real.mul_self_sqrt hc.le, h]

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- The rank of a system of frames of a flat `SU(2)`-connection on a non-empty manifold is
three. -/
theorem IsReidemeisterTorsion.IsFrameSystem.rank_eq_three [Nonempty M]
    {e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin 2) (Fin 2) ℂ}
    {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsFlat) (hB : IsInvariantInnerProduct (specialUnitaryGroup (Fin 2) ℂ) B)
    (hFS : IsFrameSystem A B T e g) : r = 3 := by
  obtain ⟨e', he'⟩ := hFS.exists_traceForm hB
  exact he'.rank_eq_of_hasLocalFrames fun x => exists_isParallelFrameOn A hA x

variable {e : Finset (Fin T.numVertices) → Fin 3 → M → Matrix (Fin 2) (Fin 2) ℂ}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin 3) (Fin 3) ℝ}
  {x₀ : M}

/-- **The torsion of the adjoint holonomy.**  For an invariant inner product the value of a
system of frames is that of the local system of the adjoint holonomy. -/
theorem IsTransport.value_eq_value_adjointHolonomy (hA : A.IsFlat) (hτ : IsTransport A τ)
    (hB : IsInvariantInnerProduct (specialUnitaryGroup (Fin 2) ℂ) B)
    (hFS : IsFrameSystem A B T e g) (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    value (k := 0) (faces T) g 0 = value (k := 0) (faces T) (twistRepresentation T
      (SplittingTorsion.toGeneralLinearGroup (SplittingTorsion.adjointHolonomy τ x₀)) γ) 0 := by
  obtain ⟨e', he⟩ := hFS.exists_traceForm hB
  rw [SplittingTorsion.toGeneralLinearGroup_adjointHolonomy]
  exact hτ.value_eq_value_twistRepresentation hA he γ

/-- The Laplacians of a system of frames and of the local system of the adjoint holonomy have the
same determinants. -/
theorem IsTransport.det_laplacian_eq_adjointHolonomy (hA : A.IsFlat) (hτ : IsTransport A τ)
    (hB : IsInvariantInnerProduct (specialUnitaryGroup (Fin 2) ℂ) B)
    (hFS : IsFrameSystem A B T e g) (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (q : ℕ) :
    (laplacian (faces T) g q).det = (laplacian (faces T) (twistRepresentation T
      (SplittingTorsion.toGeneralLinearGroup (SplittingTorsion.adjointHolonomy τ x₀)) γ)
        q).det := by
  obtain ⟨e', he⟩ := hFS.exists_traceForm hB
  rw [SplittingTorsion.toGeneralLinearGroup_adjointHolonomy]
  exact hτ.det_laplacian_eq_twistRepresentation hA he γ q

end

end Gauge
