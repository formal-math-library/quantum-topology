/-
Paths of pairs with limits as fields on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.PathLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Asymptotic

/-!
# Paths with limits on the cylinder

A path of pairs on a slice which converges exponentially to limits is a field on the cylinder with
these limits at the two ends.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.isAsymptotic_pathEquiv`.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable (D : SliceDatum) {c : ℝ → D.Slice → ℝ} {z : ℝ → MonopoleFloer.Field D.Slice}
  {x y : MonopoleFloer.Field D.Slice} {δ : ℝ}

/-- **Paths with limits** are fields on the cylinder with these limits at the ends. -/
theorem isAsymptotic_pathEquiv (hc : ∀ t, 1 < |t| → c t = 0) (hz : IsSmoothFamily z)
    (hx : IsSmoothField x) (hδ : 0 < δ) (h : ∀ k, ∃ K : ℝ, ∀ t > (1 : ℝ),
      pathNormNat D.frame k (fun s => z (t + s) - y) ≤ K * Real.exp (-δ * t) ∧
      pathNormNat D.frame k (fun s => z (s - t - 1) - x) ≤ K * Real.exp (-δ * t)) :
    (D.cylinder.toEnd (.inl ())).IsAsymptotic (D.pathEquiv (c, z)) x 0 δ ∧
      (D.cylinder.toEnd (.inr ())).IsAsymptotic (D.pathEquiv (c, z)) y 0 δ := by
  have h1 (a : ℝ) : D.pathEquiv.symm (fun p => D.pathEquiv (c, z) (translate D.Slice a p)) =
      (fun t => c (t + a), fun t => z (t + a)) := by
    rw [D.pathEquiv_symm_translate, Equiv.symm_apply_apply]
  have h2 {K s : ℝ} : K * Real.exp (-δ * (s + 1)) ≤ |K| * Real.exp (-δ * s) :=
    mul_le_mul (le_abs_self K) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (abs_nonneg K)
  refine ⟨⟨fun t (ht : 0 < -1 * t) => (congrFun (congrArg Prod.fst (h1 (-1))) t).trans
    (hc _ (lt_abs.2 (.inr (by linarith)))), fun m => ?_⟩,
    ⟨fun t (ht : 0 < 1 * t) => (congrFun (congrArg Prod.fst (h1 1)) t).trans
      (hc _ (lt_abs.2 (.inl (by linarith)))), fun m => ?_⟩⟩
  · obtain ⟨K, hK⟩ := h m
    refine ⟨|K|, fun s hs => ?_⟩
    have h3 := isSmoothFamily_comp hz
      ((contDiff_id.sub (contDiff_const (c := s + 1))).sub (contDiff_const (c := 1)))
    have h4 : IsSmoothFamily fun t => z (t - (s + 1) - 1) - x :=
      ⟨h3.1.sub (hx.1.comp contMDiff_snd), h3.2.sub (hx.2.comp contMDiff_snd)⟩
    refine (congrArg (pathNormNat D.frame m) (funext fun t => ?_)).trans_le
      ((pathNormNat_reverse D.isLocalFrameOn m h4).trans_le
        ((hK (s + 1) (by linarith)).2.trans h2))
    refine congrArg (· - x) ((congrFun (congrArg Prod.snd (h1 (-1))) _).trans (congrArg z ?_))
    show -1 * (s + t) + -1 = 1 - t - (s + 1) - 1
    ring
  · obtain ⟨K, hK⟩ := h m
    refine ⟨|K|, fun s hs => ?_⟩
    refine (congrArg (pathNormNat D.frame m) (funext fun t => ?_)).trans_le
      ((hK (s + 1) (by linarith)).1.trans h2)
    refine congrArg (· - y) ((congrFun (congrArg Prod.snd (h1 1)) _).trans (congrArg z ?_))
    show 1 * (s + t) + 1 = s + 1 + t
    ring

end FurtherProofs.MonopoleKnot.SliceDatum
