/-
Two changes of charts of a bifold, and stabilisers of order two.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Lifts

/-!
# Two changes of charts

As changes of charts of a bifold have inverses near each point, two of them differ by a third one,
and stabilisers of order two correspond along them.

## Main results

* `InstantonWeb.BifoldAtlas.IsLift.exists_quotient`: two changes of charts.
* `InstantonWeb.BifoldAtlas.IsLift.exists_stabiliser`: stabilisers of order two.
-/

open scoped Manifold Topology
open Set Filter InstantonWeb.FlatModel

namespace InstantonWeb.BifoldAtlas.IsLift

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {i j k : A.Index} {U V : Set (Coord n)}
  {φ ψ : Coord n → Coord n} {x : Coord n}

/-- **Two changes of charts** differ by a third one. -/
theorem exists_quotient (h : A.IsLift i j U φ) (h' : A.IsLift i k V ψ) (hx : x ∈ U) (hx' : x ∈ V) :
    ∃ W θ, A.IsLift j k W θ ∧ φ x ∈ W ∧ ∀ᶠ y in 𝓝 x, θ (φ y) = ψ y := by
  obtain ⟨W, θ, hθ, hxW, hθx, -, e⟩ := h.exists_inverse hx
  exact ⟨_, _, h'.comp hθ, ⟨hxW, by rwa [mem_preimage, hθx]⟩, e.mono fun y hy => congrArg ψ hy⟩

/-- **Stabilisers of order two** correspond along a change of charts. -/
theorem exists_stabiliser (h : A.IsLift i j U φ) (hx : x ∈ U) {s : Fin n → ℤˣ}
    (hs : s ∈ signGroup (A.axes i)) (hs1 : s ≠ 1) (hsx : signAct s x = x)
    (hst : ∀ s' ∈ signGroup (A.axes i), signAct s' x = x → s' = 1 ∨ s' = s) :
    ∃ t ∈ signGroup (A.axes j), t ≠ 1 ∧ signAct t (φ x) = φ x ∧
      (∀ t' ∈ signGroup (A.axes j), signAct t' (φ x) = φ x → t' = 1 ∨ t' = t) ∧
        ∀ᶠ y in 𝓝 x, φ (signAct s y) = signAct t (φ y) := by
  obtain ⟨t, ht, htx, e⟩ := h.exists_signAct_comp hx hs hsx
  refine ⟨t, ht, fun h2 => hs1 (h.eq_of_comp_eventuallyEq hx hs (one_mem_signGroup _) hsx
    (signAct_one x) (e.mono fun y hy => ?_)), htx, fun t' ht' htx' => ?_, e⟩
  · rw [hy, h2, signAct_one, signAct_one]
  · obtain ⟨s', hs', hsx', e'⟩ := h.exists_signAct_of_comp hx ht' htx'
    obtain rfl | rfl := hst s' hs' hsx'
    · exact .inl (h.eq_of_eventuallyEq hx ht' (one_mem_signGroup _) (e'.mono fun y hy => by
        rw [← hy, signAct_one, signAct_one]))
    · exact .inr (h.eq_of_eventuallyEq hx ht' ht (e.mp (e'.mono fun y hy hy' => hy.symm.trans hy')))

end InstantonWeb.BifoldAtlas.IsLift
