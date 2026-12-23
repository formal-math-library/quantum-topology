/-
Isotopy of isotopies is transitive.
-/
import Canon.Lemmas.Lasagna.DiffeoIsotopy.FamilyIsotopy

/-!
# Isotopy of isotopies is transitive

Two isotopies of isotopies, each run on its own half of the parameter and resting near both ends of
it, join smoothly, as both rest at the middle isotopy there.

## Main result

* `KhovanovStudies.LasagnaBraid.isIsotopic_trans`: **transitivity.**
-/

noncomputable section

open Set Filter Knot
open scoped Manifold ContDiff Topology

namespace KhovanovStudies.LasagnaBraid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {L L' : Link I M n}

/-- **Isotopy of isotopies is transitive.** -/
theorem isIsotopic_trans {f g k : Link.Isotopy L L'} (hfg : f.IsIsotopic g)
    (hgk : g.IsIsotopic k) : f.IsIsotopic k := by
  obtain ⟨F, rfl, hF1, hF⟩ := hfg
  obtain ⟨G, hG0, rfl, hG⟩ := hgk
  let w : ℝ → ℝ := fun c => Link.Isotopy.profile c
  have hw : ∀ c : ℝ, ContDiff ℝ ∞ fun u : ℝ => w (2 * u - c) := fun c =>
    Link.Isotopy.contDiff_profile.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨fun u => if u < 1 / 2 then F (w (2 * u - 0)) else G (w (2 * u - 1)), ?_, ?_, fun i => ?_⟩
  · simp [w, Link.Isotopy.profile_of_le]
  · norm_num [w, Link.Isotopy.profile_of_ge]
  intro p
  have hrun : ∀ (P : ℝ → Link.Isotopy L L') (c : ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) I ∞
        (fun x : ℝ × ℝ × ℝ => (P x.1).toFun x.2.1 i x.2.2) →
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) I ∞
        (fun x : ℝ × ℝ × ℝ => (P (w (2 * x.1 - c))).toFun x.2.1 i x.2.2) p := fun P c hP =>
    (hP.comp (((contMDiff_iff_contDiff.2 (hw c)).comp contMDiff_fst).prodMk
      contMDiff_snd)).contMDiffAt
  have hfst : ContinuousAt (fun x : ℝ × ℝ × ℝ => x.1) p := continuous_fst.continuousAt
  rcases lt_or_ge p.1 (1 / 2) with hp | hp
  · refine (hrun F 0 (hF i)).congr_of_eventuallyEq ?_
    filter_upwards [hfst.eventually (Iio_mem_nhds hp)] with x hx
    exact congrArg (fun P : Link.Isotopy L L' => P.toFun x.2.1 i x.2.2) (if_pos hx)
  refine (hrun G 1 (hG i)).congr_of_eventuallyEq ?_
  filter_upwards [hfst.eventually (Ioi_mem_nhds (show (1 : ℝ) / 3 < p.1 by linarith))] with x hx
  refine congrArg (fun P : Link.Isotopy L L' => P.toFun x.2.1 i x.2.2) ?_
  split_ifs with hlt
  · simp only [w] at hx ⊢
    rw [Link.Isotopy.profile_of_ge (by linarith), Link.Isotopy.profile_of_le (by linarith), hF1,
      hG0]
  · rfl

end KhovanovStudies.LasagnaBraid

end
