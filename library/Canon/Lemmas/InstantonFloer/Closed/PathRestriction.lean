/-
Smooth paths of connections over the closed unit interval.
-/
import Canon.InstantonFloer.Closed.Grading
import Canon.Lemmas.Analysis.Seeley.Cylinder

/-!
# Smooth paths of connections over the closed interval

## Main results

* `InstantonFloer.Closed.exists_isPath_eqOn_iff`: a family of connections is smooth on
  `[0, 1] × M`, up to the ends of the interval, exactly if it is the restriction of a smooth path
  of connections with all real times.
-/

open scoped Manifold ContDiff Quaternion
open Set

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M] {A A' : Form M}

/-- **Paths of connections over the closed interval** (`InstantonFloer.Closed.IsPath`): the families
of connections from `A` to `A'` that are smooth on `[0, 1] × M`, up to the ends of the interval,
are the restrictions of the paths with all real times. -/
theorem exists_isPath_eqOn_iff {B : ℝ → Form M} :
    (∃ B', IsPath A A' B' ∧ EqOn B' B (Icc 0 1)) ↔
      B 0 = A ∧ B 1 = A' ∧ (∀ t ∈ Icc (0 : ℝ) 1, IsConnection (B t)) ∧
        ∀ a, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => B p.1 a p.2)
          (Icc 0 1 ×ˢ univ) := by
  refine ⟨fun ⟨B', ⟨h0, h1, hB, hs⟩, he⟩ => ⟨(he (by simp)).symm.trans h0,
    (he (by simp)).symm.trans h1, fun t ht => he ht ▸ hB t, fun a =>
      (hs a).contMDiffOn.congr fun p hp => by rw [he hp.1]⟩, fun ⟨h0, h1, hB, hs⟩ => ?_⟩
  choose F hF hFB using fun a => SeeleyExtension.exists_contMDiff_eqOn_Icc_prod zero_lt_one (hs a)
  let J : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] := ⟨⟨fun q => q.im, Quaternion.im_add⟩, fun c q => Quaternion.im_smul q c⟩
  have him : ContDiff ℝ ∞ J := J.toContinuousLinearMap.contDiff
  let B' : ℝ → Form M := fun t a x => J (F a (t, x))
  have hs' (a : Fin 3) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × M => B' p.1 a p.2 := him.comp_contMDiff (hF a)
  have he : EqOn B' B (Icc 0 1) := fun t ht => funext₂ fun a x => by
    have h : (B t a x).im = B t a x := Quaternion.ext _ _ ((hB t ht a).2 x).symm rfl rfl rfl
    exact (congrArg J (hFB a ⟨ht, mem_univ _⟩)).trans h
  exact ⟨B', ⟨(he (by simp)).trans h0, (he (by simp)).trans h1, fun t a =>
    ⟨(hs' a).comp (contMDiff_const.prodMk contMDiff_id), fun x => rfl⟩, hs'⟩, he⟩

end InstantonFloer.Closed
