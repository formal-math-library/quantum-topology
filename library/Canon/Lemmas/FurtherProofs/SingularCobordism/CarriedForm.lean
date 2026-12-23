/-
Self-dual two-forms along isometries of four-orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.SingularCobordism.FormOver

/-!
# Two-forms along isometries

Two isometric four-orbifolds lie over the same manifold.  A two-form on this manifold has components
in the frames of both, and these correspond along the isometry.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.IsFormOver.productMatrix_mul`: **the components
  correspond.**
-/

open scoped Manifold ContDiff Matrix Quaternion Topology
open Filter Manifold Set
open FurtherProofs.InstantonKnot (fieldForm productMatrix)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {M : Type*}
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] {T : MetricFrame I X 4}
  {T' : MetricFrame I' X' 4} {S : InstantonKnot.MetricFrame J M 4}
  {C : M → Matrix (Fin 4) (Fin 4) ℝ} {r : X → M} {r' : X' → M} {w : X → PiLp 2 fun _ : Fin 3 => ℝ}
  {w' : X' → PiLp 2 fun _ : Fin 3 => ℝ} {O : Set X} {O' : Set X'} {Q : QuaternionBundle T}
  {Q' : QuaternionBundle T'} {j : OpenPartialHomeomorph X X'} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {B : X → Matrix (Fin 4) (Fin 4) ℝ} {b : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {x : X}

/-- **The components of a two-form correspond** along an isometry. -/
theorem MetricFrame.IsFormOver.productMatrix_mul (h : T.IsFormOver S C r w O)
    (h' : T'.IsFormOver S C r' w' O') (hj : T.IsIsometry T' j) (hB : Q.IsBundleMap Q' j U B b)
    (hr : ∀ x ∈ j.source, r x = r' (j x)) (hx : x ∈ j.source) (hxO : x ∈ O) (hjx : j x ∈ O')
    (hxr : lift x ∈ (regular : Set (Cover I X)))
    (hr' : MDifferentiableAt I' J (r' ∘ proj : Cover I' X' → M) (lift (j x))) :
    productMatrix (fieldForm (w x)) * B x = B x * productMatrix (fieldForm (w' (j x))) := by
  obtain ⟨e, W, D, c, he⟩ := hB.exists_lift hx
  have h1 : r ∘ proj =ᶠ[𝓝 (lift x : Cover I X)] (r' ∘ proj) ∘ e := by
    filter_upwards [e.open_source.mem_nhds he.lift_mem_source] with y hy
    simp only [Function.comp_apply, he.proj_apply hy]
    exact hr _ (he.proj_mem_source hy)
  have h2 : T.cover.derivMatrix S (r ∘ proj) (lift x) =
      B x * T'.cover.derivMatrix S (r' ∘ proj) (lift (j x)) := by
    rw [InstantonKnot.MetricFrame.derivMatrix_congr h1, InstantonKnot.MetricFrame.derivMatrix_comp
      (T' := T'.cover) (he.apply_lift ▸ hr') ((he.contMDiffAt he.lift_mem_source).mdifferentiableAt
        (by simp)), he.derivMatrix_eq, he.apply_lift]
  have h3 := h (lift x) hxr (by rwa [proj_lift])
  have h4 := h' (lift (j x)) (he.apply_lift ▸ (he.mem_regular_iff he.lift_mem_source).2 hxr)
    (by rwa [proj_lift])
  rw [proj_lift] at h3 h4
  have h5 := (Matrix.mem_orthogonalGroup_iff' _ _).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 (hB.mem_specialOrthogonalGroup hj hx)).1
  rw [h3, h4, h2, hr x hx]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, h5, Matrix.mul_one]

end FurtherProofs.Orbifold
