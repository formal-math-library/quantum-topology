/-
Forms on the manifold over a bifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Moves

/-!
# Forms on the manifold over a bifold

The charts on the manifold over a bifold are disjoint.  So all sections and one-forms with values
in the adjoint bundle of a bifold bundle are those of the trivial bundle on the manifold, and the
function of a section is given by its components.

## Main results

* `FurtherProofs.Orbifold.Official.isZeroForm_over`,
  `FurtherProofs.Orbifold.Official.isOneForm_overForm`: sections and one-forms.
* `FurtherProofs.Orbifold.Official.toSection_over`: the function of a section.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis
open InstantonWeb.FlatModel (zero_smul_end)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}
  {P : BifoldBundle A} {b : FrameOneForm A} {γ : FrameZeroForm A}

/-- The charts on the manifold over the bifold are disjoint. -/
theorem eq_of_isLift_over {i j : charts A} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (hl : (overAtlas A).IsLift i j U ψ) {r : Coord n} (hr : r ∈ U) : j = i ∧ ψ r = r := by
  have h : Over.mk j (ψ r) = Over.mk i r := hl.2.2.2.2 r hr
  exact ⟨(Over.index_mk j _).symm.trans ((congrArg Over.index h).trans (Over.index_mk i r)),
    (Over.coord_mk (hl.2.2.1 hr)).symm.trans ((congrArg Over.coord h).trans
      (Over.coord_mk (hl.2.1 hr)))⟩

theorem isZeroForm_over (hγ : P.IsZeroForm γ) : (overBundle A).IsZeroForm fun i => γ i.1 :=
  ⟨fun i => hγ.1 i.1, fun i => hγ.2.1 i.1, fun i => hγ.2.2.1 i.1,
    fun (i j : charts A) U ψ hl r hr _ => by
      obtain ⟨rfl, h⟩ := eq_of_isLift_over hl hr
      show γ j (ψ r) * 1 = 1 * γ j r
      rw [h, mul_one, one_mul]⟩

theorem isOneForm_overForm (hb : P.IsOneForm b) : (overBundle A).IsOneForm (overForm b) :=
  ⟨fun i => hb.1 i.1, fun i => hb.2.1 i.1, fun i => hb.2.2.1 i.1,
    fun (i j : charts A) U ψ hl r hr _ μ => by
      obtain ⟨rfl, h⟩ := eq_of_isLift_over hl hr
      have h1 : jacobian ψ r = 1 := by
        have h2 : ψ =ᶠ[𝓝 r] id :=
          eventually_of_mem (hl.1.mem_nhds hr) fun x hx => (eq_of_isLift_over hl hx).2
        ext ν μ
        simp [jacobian, h2.fderiv_eq, Matrix.one_apply]
      show (∑ ν, jacobian ψ r ν μ • b j (ψ r) ν) * 1 = 1 * b j r μ
      rw [h, h1, mul_one, one_mul]
      simp [Matrix.one_apply, zero_smul_end]⟩

/-- **The function of a section** on the manifold over the bifold. -/
theorem toSection_over (g : BifoldMetric A) (hA : ∀ i, Convex ℝ (A.domain i)) (γ : FrameZeroForm A)
    (y : Over A) : InstantonKnot.Official.toSection (I := 𝓘(ℝ, Coord n)) (overMetric g)
      (isOriented_overAtlas A) (fun i => hA i.1) (fun i => γ i.1) y =
        spinValue (γ y.index y.coord) := by
  have h := ConvexCharts.inv_spec (InstantonKnot.Official.mem_baseChart (I := 𝓘(ℝ, Coord n))
    (overMetric g) (isOriented_overAtlas A) (fun i => hA i.1) y)
  exact congrArg₂ (fun (k : charts A) x => spinValue (γ k x))
    ((Over.index_mk _ _).symm.trans (congrArg Over.index h.2))
      ((Over.coord_mk h.1).symm.trans (congrArg Over.coord h.2))

end FurtherProofs.Orbifold.Official
