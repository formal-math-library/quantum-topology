/-
Continuous families of homeomorphisms of a space with a point at infinity.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UnitInterval

/-!
# Families of homeomorphisms

A family of homeomorphisms which depends continuously on a time in `[0, 1]` can be reversed if the
space is compact, and families with bounded displacements extend to the point at infinity.

## Main definitions and results

* `FurtherProofs.DiscPair.IsFamily`: the continuous families of homeomorphisms.
* `FurtherProofs.DiscPair.IsFamily.symm`, `FurtherProofs.DiscPair.IsFamily.trans`.
* `FurtherProofs.DiscPair.isFamily_onePointCongr`: the extension to infinity.
-/

noncomputable section

open Set Topology Filter

namespace FurtherProofs.DiscPair

/-- The homeomorphisms `Θ t` depend continuously on the time `t`, together with the point. -/
def IsFamily {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (Θ : unitInterval → X ≃ₜ Y) :
    Prop :=
  Continuous fun p : unitInterval × X => Θ p.1 p.2

section Compact

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem IsFamily.trans {Θ : unitInterval → X ≃ₜ Y} {Ξ : unitInterval → Y ≃ₜ Z} (h : IsFamily Θ)
    (h' : IsFamily Ξ) : IsFamily fun t => (Θ t).trans (Ξ t) :=
  Continuous.comp (g := fun p : unitInterval × Y => Ξ p.1 p.2) h' (continuous_fst.prodMk h)

theorem isFamily_const (e : X ≃ₜ Y) : IsFamily fun _ => e :=
  e.continuous.comp continuous_snd

/-- **The reversed family.** -/
theorem IsFamily.symm [CompactSpace X] [T2Space Y] {Θ : unitInterval → X ≃ₜ Y} (h : IsFamily Θ) :
    IsFamily fun t => (Θ t).symm := by
  let e : unitInterval × X ≃ unitInterval × Y :=
    { toFun := fun p => (p.1, Θ p.1 p.2)
      invFun := fun p => (p.1, (Θ p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have he : Continuous e := continuous_fst.prodMk h
  exact continuous_snd.comp (he.homeoOfEquivCompactToT2 (f := e)).symm.continuous

end Compact

/-- **Families with bounded displacements** extend to the point at infinity. -/
theorem isFamily_onePointCongr {V : Type*} [NormedAddCommGroup V] [ProperSpace V]
    {G : ℝ → V ≃ₜ V} {C : ℝ}
    (hG : ContinuousOn (fun p : ℝ × V => G p.1 p.2) (Icc 0 1 ×ˢ univ))
    (hC : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, dist (G u x) x ≤ C) :
    IsFamily fun t : unitInterval => (G t).onePointCongr := by
  have hG' : Continuous fun p : unitInterval × V => G p.1 p.2 :=
    hG.comp_continuous (f := fun p : unitInterval × V => ((p.1 : ℝ), p.2)) (by fun_prop)
      fun p => ⟨p.1.2, mem_univ _⟩
  refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
  induction x with
  | infty =>
    refine (OnePoint.hasBasis_nhds_infty (X := V)).tendsto_right_iff.2 fun K hK => ?_
    obtain ⟨R, hR⟩ := hK.2.isBounded.subset_closedBall (0 : V)
    have h1 : ((↑) '' (Metric.closedBall (0 : V) (R + C))ᶜ ∪ {OnePoint.infty} : Set (OnePoint V)) ∈
        𝓝 OnePoint.infty :=
      (OnePoint.hasBasis_nhds_infty (X := V)).mem_of_mem
        ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
    filter_upwards [(continuous_snd (X := unitInterval)).continuousAt.eventually_mem h1]
    rintro ⟨u, x⟩ (⟨x, hx, rfl⟩ | hx)
    · refine .inl ⟨G u x, fun h => hx ?_, rfl⟩
      have h2 := hR h
      rw [Metric.mem_closedBall] at h2 ⊢
      have h3 := hC u u.2 x
      rw [dist_comm] at h3
      linarith [dist_triangle x (G u x) 0]
    · refine .inr ?_
      rw [mem_singleton_iff] at hx ⊢
      simp only at hx
      rw [hx]
      rfl
  | coe x =>
    have h1 : IsOpenEmbedding
        (Prod.map (id : unitInterval → unitInterval) ((↑) : V → OnePoint V)) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    exact (h1.continuousAt_iff (x := (t, x))).1 (OnePoint.continuous_coe.comp hG').continuousAt

end FurtherProofs.DiscPair

end
