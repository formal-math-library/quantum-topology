/-
Parallel symbols on subbundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Prod
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Restrict
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Symbol

/-!
# Parallel symbols on subbundles

A parallel symbol which carries a subbundle to a subbundle is a parallel symbol between these.

## Main definition

* `FurtherProofs.InstantonKnot.pairsIn V₀ V₀'`: pairs of vectors in two subspaces.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsInvariant.prod`: the sum of two subbundles.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.restrict`: symbols on subbundles.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The pairs of vectors in two subspaces. -/
def pairsIn (V₀ : Submodule ℝ V) (W₀ : Submodule ℝ W) : Submodule ℝ (WithLp 2 (V × W)) where
  carrier := {p | p.fst ∈ V₀ ∧ p.snd ∈ W₀}
  add_mem' hp hq := ⟨add_mem hp.1 hq.1, add_mem hp.2 hq.2⟩
  zero_mem' := ⟨zero_mem V₀, zero_mem W₀⟩
  smul_mem' c _ hp := ⟨V₀.smul_mem c hp.1, W₀.smul_mem c hp.2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : MetricBundle T V} {F' : MetricBundle T W}
  {V₀ : Submodule ℝ V} {W₀ : Submodule ℝ W}

/-- The sum of two subbundles. -/
theorem MetricBundle.IsInvariant.prod [FiniteDimensional ℝ W] (h : F.IsInvariant V₀)
    (h' : F'.IsInvariant W₀) : (F.prod F').IsInvariant (pairsIn V₀ W₀) where
  turn_mem k x _ hp := ⟨h.turn_mem k x hp.1, h'.turn_mem k x hp.2⟩
  form_mem k i x _ hp := ⟨h.form_mem k i x hp.1, h'.form_mem k i x hp.2⟩

/-- **A parallel symbol on subbundles.** -/
theorem IsParallelSymbol.restrict [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {γ : Fin n → V →L[ℝ] W} (hγ : IsParallelSymbol F F' γ) (h : F.IsInvariant V₀)
    (h' : F'.IsInvariant W₀) (h₀ : ∀ i, ∀ p ∈ V₀, γ i p ∈ W₀) :
    IsParallelSymbol (MetricBundle.restrict h) (MetricBundle.restrict h')
      fun i => (γ i).restrict (h₀ i) where
  turn hk i p := Subtype.ext <| (hγ.turn hk i p).trans (by simp; rfl)
  form hk i j p := Subtype.ext <| (hγ.form hk i j p).trans (by simp; rfl)

end FurtherProofs.InstantonKnot
