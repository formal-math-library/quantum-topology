/-
Parallel sections over an open part of a bifold without singular points.
-/
import Canon.Lemmas.GaugeAnalysis.Irreducible.AbelianLift
import Canon.Lemmas.FurtherProofs.BifoldPart.Marking

/-!
# Parallel sections over open parts of a bifold

A section of the adjoint bundle of a bifold restricts to an open part without singular points.  If
it is parallel over the part for a marked connection which is flat there, the theory of parallel
sections over manifolds applies to it.

## Main definitions

* `FurtherProofs.BifoldPart.zeroForm`: the restriction of a section.
* `FurtherProofs.BifoldPart.flatSection`: a parallel section over the part.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb TopologicalSpace
open InstantonWeb.FlatModel (star_zero_end)

noncomputable section

namespace FurtherProofs.BifoldPart

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S w : Set M} {A : BifoldAtlas n I M S} {O : Opens M}
  (hO : Disjoint (O : Set M) S)

variable (A O) in
/-- The restriction of the components of a section. -/
def zeroForm (u : FrameZeroForm A) : FrameZeroForm (atlas A O hO) :=
  fun p : Piece A O => p.domain.indicator (u p.index)

theorem zeroForm_apply (u : FrameZeroForm A) {p : Piece A O} {x : Coord n} (hx : x ∈ p.domain) :
    zeroForm A O hO u p x = u p.index x :=
  indicator_of_mem hx _

/-- **The restriction of a section.** -/
theorem isZeroForm_zeroForm {P : BifoldBundle A} {u : FrameZeroForm A} (hu : P.IsZeroForm u) :
    (bundle hO P).IsZeroForm (zeroForm A O hO u) := by
  refine ⟨fun p => ((hu.1 p.index).mono fun _ hx => (p.isRegularPoint hx).1).congr fun _ hx =>
    zeroForm_apply hO u hx, fun p x hx => indicator_of_notMem hx _, fun (p : Piece A O) x => ?_,
    fun p q U ψ h r hr _ => ?_⟩
  · by_cases hx : x ∈ p.domain
    · rw [zeroForm_apply hO u hx, hu.2.2.1]
    · have h : zeroForm A O hO u p x = 0 := indicator_of_notMem hx _
      rw [h, neg_zero]
      exact star_zero_end
  · rw [zeroForm_apply hO u (h.2.1 hr), zeroForm_apply hO u (h.2.2.1 hr)]
    exact hu.2.2.2 _ _ U ψ (isLift_of_atlas hO h) r hr (p.isRegularPoint (h.2.1 hr)).2

variable {A : BifoldAtlas 3 I M S} {O : Opens M} (hO : Disjoint (O : Set M) S)
  {c : MarkedConnection A univ w}

/-- **A parallel section** over an open part without singular points. -/
def flatSection {u : FrameZeroForm A} (hu : c.bundle.IsZeroForm u)
    (hpar : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ O → ∀ μ, covDeriv c.form u i x μ = 0)
    (hflat : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ O → ∀ μ ν, curvature c.form i x μ ν = 0) :
    GaugeAnalysis.FlatSection (markedConnection hO c) where
  toSection := zeroForm A O hO u
  isZeroForm := isZeroForm_zeroForm hO hu
  parallel p x hx μ := by
    have h1 : zeroForm A O hO u p =ᶠ[𝓝 x] u p.index :=
      eventually_of_mem (p.isOpen_domain.mem_nhds hx) fun y hy => zeroForm_apply hO u hy
    refine Eq.trans ?_ (hpar p.index x (p.isRegularPoint hx).1 (p.chart_mem hx) μ)
    rw [covDeriv, covDeriv, pderiv, pderiv, h1.fderiv_eq, h1.eq_of_nhds]
    rw [show (markedConnection hO c).form p x = c.form p.index x from oneForm_apply hO c.form hx]
  flat p x hx μ ν := by
    have h1 (ν : Fin 3) : (fun y => (markedConnection hO c).form p y ν) =ᶠ[𝓝 x]
        fun y => c.form p.index y ν :=
      eventually_of_mem (p.isOpen_domain.mem_nhds hx) fun y hy =>
        congrFun (oneForm_apply hO c.form hy) ν
    refine Eq.trans ?_ (hflat p.index x (p.isRegularPoint hx).1 (p.chart_mem hx) μ ν)
    rw [curvature, curvature, pderiv, pderiv, pderiv, pderiv, (h1 μ).fderiv_eq, (h1 ν).fderiv_eq]
    rw [show (markedConnection hO c).form p x = c.form p.index x from oneForm_apply hO c.form hx]

end FurtherProofs.BifoldPart
