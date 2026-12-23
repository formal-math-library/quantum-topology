/-
Closed curves that meet in transverse double points only are in general position.
-/
import Canon.Goldman.LoopBracket
import Canon.Lemmas.Goldman.Diagram.System
import Canon.Lemmas.Goldman.Loops.Branch

/-!
# Curves in general position

Two immersed closed curves on a Hausdorff surface which cross transversally wherever they meet have
finitely many crossings: each crossing is isolated, and the circle is compact. The surface may have
a boundary and need not be orientable.

## Main results

* `Goldman.eventually_ne_of_linearIndependent`: a transversal crossing of two curves is isolated.
* `Goldman.meetsInGeneralPosition_iff`: curves are in general position when they are immersions that
  meet in transverse double points only.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- Two curves that cross transversally at a point do not meet for other parameters nearby. -/
theorem eventually_ne_of_linearIndependent {J : ModelWithCorners ℝ E H} {S : Type*}
    [TopologicalSpace S] [ChartedSpace H S] {c d : ℝ → S} {t t' : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) J c t) (hd : MDifferentiableAt 𝓘(ℝ, ℝ) J d t')
    (h : c t = d t') (hi : LinearIndependent ℝ ![pathVelocity J c t, pathVelocity J d t']) :
    ∀ᶠ q : ℝ × ℝ in 𝓝[≠] (t, t'), c q.1 ≠ d q.2 := by
  have key : ∀ (g : ℝ → S) (s : ℝ), MDifferentiableAt 𝓘(ℝ, ℝ) J g s → g s = c t →
      HasDerivAt (fun x => extChartAt J (c t) (g x)) (pathVelocity J g s) s := by
    intro g s hg hs
    have h1 := hg.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, Function.comp_id, id_eq, modelWithCornersSelf_coe,
      Set.range_id, hs] at h1
    exact HasFDerivAt.hasDerivAt (F := E) (h1.hasFDerivAt univ_mem)
  have h1 := (key c t hc rfl).hasFDerivAt.comp (t, t') (hasFDerivAt_fst (𝕜 := ℝ))
  have h2 := (key d t' hd h.symm).hasFDerivAt.comp (t, t') (hasFDerivAt_snd (𝕜 := ℝ))
  refine ((h1.sub h2).eventually_ne (c := 0) ?_).mono fun q hq he => hq ?_
  · refine (LinearMap.exists_antilipschitzWith _ (LinearMap.ker_eq_bot'.2 fun q hq => ?_)).imp
      fun _ h => h.2
    have h3 : q.1 • pathVelocity J c t - q.2 • pathVelocity J d t' = 0 := hq
    have h4 := LinearIndependent.pair_iff.1 hi q.1 (-q.2) (by rw [neg_smul, ← sub_eq_add_neg, h3])
    exact Prod.ext h4.1 (neg_eq_zero.1 h4.2)
  · exact sub_eq_zero.2 (congrArg (extChartAt J (c t)) he)

/-- **General position.** On a Hausdorff surface two closed curves are in general position exactly
when both are immersions, they cross transversally wherever they meet and each point where they meet
is a simple point of both. The points where they meet are then finitely many. -/
theorem meetsInGeneralPosition_iff {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} {S : Type*}
    [TopologicalSpace S] [ChartedSpace H S] [T2Space S] {α β : C^∞⟮𝓡 1, Circle; J, S⟯} :
    MeetsInGeneralPosition α β ↔
      (∀ s, circleVelocity α s ≠ 0) ∧ (∀ t, circleVelocity β t ≠ 0) ∧
        ∀ s t, α s = β t →
          LinearIndependent ℝ ![circleVelocity α s, circleVelocity β t] ∧
            (∀ s', α s' = α s → s' = s) ∧ ∀ t', β t' = β t → t' = t := by
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.1, ?_, h.2.2⟩⟩
  refine IsCompact.finite (isClosed_eq (α.contMDiff.continuous.comp continuous_fst)
    (β.contMDiff.continuous.comp continuous_snd)).isCompact
    (isDiscrete_iff_nhdsNE.2 fun q hq => ?_)
  obtain ⟨s, t⟩ := q
  have hd : ∀ (γ : C^∞⟮𝓡 1, Circle; J, S⟯) (s : Circle),
      MDifferentiableAt 𝓘(ℝ, ℝ) J (fun u : ℝ => γ (s * Circle.exp u)) 0 := fun γ s =>
    (γ.contMDiff.comp (contMDiff_const.mul contMDiff_circleExp)).mdifferentiableAt (by simp)
  have h1 := eventually_ne_of_linearIndependent (hd α s) (hd β t)
    (by simpa only [Circle.exp_zero, mul_one] using (show α s = β t from hq)) (h.2.2 s t hq).1
  rw [inf_principal_eq_bot, mem_nhdsWithin_iff_eventually, nhds_prod_eq,
    ← map_mul_circleExp_nhds s, ← map_mul_circleExp_nhds t, Filter.prod_map_map_eq, eventually_map,
    ← nhds_prod_eq]
  filter_upwards [eventually_nhdsWithin_iff.1 h1] with u hu hne
  exact hu fun h0 => hne (by rw [show u = (0, 0) from h0]; simp)

end Goldman

end
