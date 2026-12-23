/-
Moves of a bifold in the coordinates of the charts, with their changes of frames.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Bundle
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FrameChange

/-!
# Changes of frames along moves

Near each point a move of a bifold is a change of charts.  So it carries the coordinates of tangent
vectors by the derivative of this change of charts, and a bifold bundle has a change of frames along
it, also at the singular points.

## Main results

* `FurtherProofs.Orbifold.Official.exists_isFrameChange_move`: the change of frames along a move.
* `FurtherProofs.Orbifold.Official.coordinates_mfderiv_move`: the coordinates of tangent vectors.
* `FurtherProofs.Orbifold.Official.formValue_mfderiv_move`: the law of a one-form along a move.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.ConvexCharts
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot.Official (formValue formValue_apply coordinates)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}

theorem mem_image_chart (y : Over A) :
    y ∈ (overAtlas A).chart y.index '' (overAtlas A).domain y.index :=
  ⟨y.coord, y.coord_mem, Over.mk_coord y⟩

/-- The inverse of a chart of the manifold over the bifold. -/
theorem inv_mk {i : charts A} {x : Coord n} (hx : x ∈ A.domain i) :
    inv (overAtlas A) i (Over.mk i x) = x := by
  refine inv_chart (A := overAtlas A) (i := i) (fun x hx y hy e => ?_) hx
  rw [← Over.coord_mk (i := i) hx, ← Over.coord_mk (i := i) hy]
  exact congrArg Over.coord e

theorem inv_index (y : Over A) : inv (overAtlas A) y.index y = y.coord := by
  conv_lhs => rw [← Over.mk_coord y]
  rw [Over.index_mk, inv_mk y.coord_mem]

theorem coordinates_over (y : Over A) (v : Coord n) : coordinates (overAtlas A) y.index y v =
    mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) Over.coord y v := by
  have h1 : inv (overAtlas A) y.index =ᶠ[𝓝 y] Over.coord := by
    rw [EventuallyEq, Over.nhds_eq, eventually_map]
    filter_upwards [(A.isOpen_domain _).mem_nhds y.coord_mem] with x hx
    rw [inv_mk hx, Over.coord_mk hx]
  exact congrArg (fun L : Coord n →L[ℝ] Coord n => L v) h1.mfderiv_eq

theorem formValue_over (b : FrameOneForm (overAtlas A)) (y : Over A) (v : Coord n) :
    formValue b y.index y v =
      ∑ μ, coordinates (overAtlas A) y.index y v μ • b y.index y.coord μ := by
  rw [← inv_index]
  exact formValue_apply b y.index y v

section Move

variable {m : Move 𝓘(ℝ, Coord n) (Bifold A)} {y z : Over A}

/-- **The coordinates of a tangent vector** which a move carries. -/
theorem coordinates_mfderiv_move (hy : y ∈ (move m).source) (hz : move m y = z)
    {U : Set (Coord n)} {ψ : Coord n → Coord n} (hl : A.IsLift y.index z.index U ψ)
    (hyU : y.coord ∈ U) (hψ : ∀ x ∈ U, move m (Over.mk y.index x) = Over.mk z.index (ψ x))
    (v : Coord n) : coordinates (overAtlas A) z.index z
      (mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) (move m) y v) =
        fderiv ℝ ψ y.coord (coordinates (overAtlas A) y.index y v) := by
  subst hz
  have h1 : Over.coord ∘ move m =ᶠ[𝓝 y] ψ ∘ Over.coord := by
    rw [EventuallyEq, Over.nhds_eq, eventually_map]
    filter_upwards [hl.1.mem_nhds hyU] with x hx
    rw [Function.comp_apply, Function.comp_apply, hψ x hx, Over.coord_mk (hl.2.2.1 hx),
      Over.coord_mk (hl.2.1 hx)]
  have h2 (y : Over A) : MDifferentiableAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) Over.coord y :=
    Over.contMDiff_coord.mdifferentiable (by simp) y
  have h3 := mfderiv_comp y (h2 (move m y)) (((contMDiffOn_move m).contMDiffAt
    ((move m).open_source.mem_nhds hy)).mdifferentiableAt (by simp))
  rw [h1.mfderiv_eq, mfderiv_comp y ((hl.2.2.2.1.contDiffAt (hl.1.mem_nhds
    hyU)).differentiableAt (by simp)).mdifferentiableAt (h2 y), mfderiv_eq_fderiv] at h3
  exact (coordinates_over _ _).trans ((congrArg (fun L : Coord n →L[ℝ] Coord n => L v)
    h3.symm).trans (congrArg (fderiv ℝ ψ y.coord) (coordinates_over y v).symm))

private theorem sum_mul_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (w : Fin n → ℝ)
    (J : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → V) :
    ∑ ν, (∑ μ, w μ * J ν μ) • b ν = ∑ μ, w μ • ∑ ν, J ν μ • b ν := by
  simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

/-- **The law of a one-form along a move**, for the values on tangent vectors. -/
theorem formValue_mfderiv_move (hy : y ∈ (move m).source) (hz : move m y = z)
    {U : Set (Coord n)} {ψ : Coord n → Coord n} (hl : A.IsLift y.index z.index U ψ)
    (hyU : y.coord ∈ U) (hψ : ∀ x ∈ U, move m (Over.mk y.index x) = Over.mk z.index (ψ x))
    {b b' : FrameOneForm (overAtlas A)} {R : End3} (h : ∀ μ, (∑ ν, jacobian ψ y.coord ν μ •
      b' z.index z.coord ν) * R = R * b y.index y.coord μ) (v : Coord n) :
    formValue b' z.index z (mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) (move m) y v) * R =
      R * formValue b y.index y v := by
  set w := coordinates (overAtlas A) y.index y v
  have h1 (ν : Fin n) : fderiv ℝ ψ y.coord w ν = ∑ μ, w μ * jacobian ψ y.coord ν μ := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w]
    simp [map_sum, jacobian]
  have h2 : formValue b' z.index z (mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) (move m) y v) =
      ∑ μ, w μ • ∑ ν, jacobian ψ y.coord ν μ • b' z.index z.coord ν := by
    refine (formValue_over b' z _).trans ((Finset.sum_congr rfl fun ν _ => congrArg (· • _)
      ((congrArg (fun u : Coord n => u ν) (coordinates_mfderiv_move hy hz hl hyU hψ v)).trans
        (h1 ν))).trans (sum_mul_smul _ _ _))
  rw [h2, formValue_over, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => by rw [smul_mul_end3, h, mul_smul_end3]

/-- **Near each point a move is a change of charts with a change of frames.** -/
theorem exists_isFrameChange_move (P : BifoldBundle A) (hy : y ∈ (move m).source)
    (hz : move m y = z) : ∃ U ψ h, IsFrameChange P y.index z.index U ψ h ∧ y.coord ∈ U ∧
      ψ y.coord = z.coord ∧ h y.coord = rotation P m y ∧
        ∀ x ∈ U, move m (Over.mk y.index x) = Over.mk z.index (ψ x) := by
  subst hz
  obtain ⟨U, ψ, hl, hyU, hψ⟩ := exists_isLift_move hy
  obtain ⟨h, hh⟩ := exists_isFrameChange P hl
  refine ⟨U, ψ, h, hh, hyU, ?_, ?_, fun x hx => (hψ x hx).2⟩
  · have h1 := congrArg Over.coord (hψ _ hyU).2
    rw [Over.mk_coord, Over.coord_mk (hl.2.2.1 hyU)] at h1
    exact h1.symm
  · have := neBot_isFree (A.axes y.index) y.coord
    have h1 : Tendsto (Over.mk y.index) (𝓝[{x | IsFree (A.axes y.index) x}] y.coord)
        (𝓝[regular] y) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [Over.nhds_eq]
        exact tendsto_map.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds ((A.isOpen_domain _).mem_nhds y.coord_mem)] with x hx hxd
        rw [mem_regular_iff, Over.index_mk, Over.coord_mk hxd]
        exact hx
    refine tendsto_nhds_unique (hh.tendsto hyU) (((tendsto_transition P hy).comp h1).congr' ?_)
    filter_upwards [nhdsWithin_le_nhds (hl.1.mem_nhds hyU)] with x hx
    rw [Function.comp_apply, (hψ x hx).2, Over.index_mk, Over.index_mk, Over.coord_mk (hl.2.1 hx),
      Over.coord_mk (hl.2.2.1 hx)]

end Move

end FurtherProofs.Orbifold.Official
