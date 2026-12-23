/-
A gauge transformation between two singular models of a link with an arc.
-/
import Canon.Lemmas.InstantonFloer.GaugeExtension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.Combination
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.LocalUnique
import Canon.Lemmas.FurtherProofs.SingularModel.ModelMap
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Gauge transformations between singular models

Two singular models of a link with an arc are gauge equivalent near each point of the link and the
arc.  The local gauge transformations are put together by a partition of unity to a function without
zeros near the link and the arc, which is divided by its norm and continued to the complement.

## Main result

* `FurtherProofs.InstantonKnot.Model.exists_mem_gaugeGroup_eq_sum`
-/

open scoped ContDiff Quaternion
open Metric Set SingularInstanton GaugeAnalysis.HopfFlat FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot.Model

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A A' : Form}

/-- A combination without zeros on the link and the arc. -/
theorem exists_forall_isNonzero (hA : IsSingularModel Γ A) (hA' : IsSingularModel Γ A') :
    ∃ s, ∀ x ∈ Γ.singularSet, IsCombination Γ A A' s x ∧ IsNonzero Γ s x := by
  classical
  choose! R hR e f h using fun x hx => exists_isIntertwinerPair_near (x := x) hA hA' hx
  obtain ⟨J, hJ, hJS⟩ := (SingularModel.isCompact_singularSet Γ).elim_nhds_subcover
    (fun x => ball x (R x / 3)) fun x hx => ball_mem_nhds x (div_pos (hR x hx) three_pos)
  suffices H : ∀ J : Finset ℍ[ℝ], (∀ x ∈ J, x ∈ Γ.singularSet) → ∃ s,
      (∀ x ∈ Γ.singularSet, IsCombination Γ A A' s x) ∧
      ∀ x ∈ Γ.singularSet, (∃ j ∈ J, x ∈ ball j (R j / 3)) → IsNonzero Γ s x by
    obtain ⟨s, hs, hs'⟩ := H J hJ
    exact ⟨s, fun x hx => ⟨hs x hx, hs' x hx (by simpa using hJS hx)⟩⟩
  intro J
  induction J using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨0, fun x hx => ⟨1, one_pos, Empty, inferInstance, fun i => i.elim,
      fun i => i.elim, fun i => i.elim, fun i => i.elim, fun _ _ => rfl⟩, by simp⟩
  | insert j J hj ih =>
    intro hJ
    obtain ⟨s, hs, hs'⟩ := ih fun x hx => hJ x (Finset.mem_insert_of_mem hx)
    have hjS := hJ j (Finset.mem_insert_self j J)
    have hRj := hR j hjS
    let χ : ContDiffBump j := ⟨R j / 3, R j / 2, by positivity, by linarith⟩
    obtain ⟨t, ht, ht'⟩ := exists_isNonzero hA.2.1 hA'.2.1 hs (h j hjS) χ.contDiff (by
      rw [χ.tsupport_eq]
      exact closedBall_subset_ball (half_lt_self hRj))
    refine ⟨t, ht, fun x hx hx' => ht' x hx ?_⟩
    rw [Finset.exists_mem_insert] at hx'
    refine hx'.imp (fun h => ?_) (hs' x hx)
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall h)]
    exact one_ne_zero

/-- **A gauge transformation between two singular models**, up to a smooth form over the orbifold.
Near the link and the arc it is a combination of intertwiners with smooth real coefficients. -/
theorem exists_mem_gaugeGroup_eq_sum (hA : IsSingularModel Γ A) (hA' : IsSingularModel Γ A') :
    ∃ g ∈ gaugeGroup Γ.complement, ∀ x ∈ Γ.singularSet, ∃ r > 0, ∃ (ι : Type) (_ : Fintype ι)
      (c : ι → ℍ[ℝ] → ℝ) (u : ι → ℍ[ℝ] → ℍ[ℝ]), (∀ i, ContDiffOn ℝ ∞ (c i) (ball x r)) ∧
      (∀ i, IsIntertwiner (radialForm A) (radialForm A') (conePart Γ x r) (u i)) ∧
      ∀ y ∈ Γ.complement ∩ ball x r, g y = ∑ i, c i y • u i y := by
  by_contra hG
  obtain ⟨s, hs⟩ := exists_forall_isNonzero hA hA'
  have hS := SingularModel.isCompact_singularSet Γ
  have hc := fun x hx => (hs x hx).1.normalize hA.2.1 hA'.2.1 (hs x hx).2
  -- near the link and the arc there are no zeros
  choose! R hR hsR using fun x hx => (hc x hx).exists_contDiffOn
  choose! δ hδ hs0 using fun x hx => (hs x hx).2
  choose! ρ hρ hρs using fun x hx => Metric.mem_nhdsWithin_iff.1 (hs0 x hx)
  obtain ⟨ε, hε, hεS⟩ := hS.exists_thickening_subset_open
    (t := ⋃ x ∈ Γ.singularSet, ball x (min (R x) (ρ x)))
    (isOpen_biUnion fun _ _ => isOpen_ball) fun x hx =>
      mem_biUnion hx (mem_ball_self (lt_min (hR x hx) (hρ x hx)))
  have hΓ : Γ.complement = sphere 0 1 \ Γ.singularSet := by
    rw [Γ.complement_eq_inter, inter_comm]
    rfl
  obtain ⟨g, hg, η, hη, hgs⟩ := exists_mem_gaugeGroup_eq_near hS.isClosed hε
      (g := fun y => ‖s y‖⁻¹ • s y) (by
    rw [← hΓ]
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hεS hy.2)
      exact (ContDiffAt.comp (f := fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) y ((hsR x hx).contDiffAt
        (isOpen_conePart.mem_nhds (mem_conePart hy.1 (ball_subset_ball (min_le_left _ _) hyx))))
        (contDiffAt_inv_norm_smul (ne_zero_of_mem_cone (fun _ h => h.1) hy.1))).contDiffWithinAt
    · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hεS hy.2)
      have h1 := (hδ x hx).trans_le (hρs x hx
        ⟨ball_subset_ball (min_le_right _ _) hyx, mem_cone (fun _ h => h.1) hy.1⟩)
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne'])
  refine hG ⟨g, hΓ ▸ hg, fun x hx => ?_⟩
  by_contra hG
  obtain ⟨r, hr, ι, _, c, u, hcr, hu, hsr⟩ := hc x hx
  have h1 := ball_subset_ball (x := x) (min_le_left r η)
  refine hG ⟨min r η, lt_min hr hη, ι, inferInstance, c, u, fun i => (hcr i).mono h1,
    fun i => (hu i).mono (conePart_mono h1), fun y hy => ?_⟩
  rw [hgs y ⟨hΓ ▸ hy.1, ?_⟩]
  · exact hsr y (mem_conePart hy.1 (h1 hy.2))
  · exact mem_thickening_iff.2 ⟨x, hx, ball_subset_ball (min_le_right _ _) hy.2⟩

end FurtherProofs.InstantonKnot.Model
