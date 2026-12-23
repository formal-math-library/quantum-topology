/-
The annulus that leads from a closed component of a Kirby tangle to a parallel of it.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.AdaptedTube
import Canon.Lemmas.Kirby.EmbeddedTangle.GraphIsotopy

/-!
# The annulus of a parallel

An annulus leads from a closed component of a Kirby tangle to a parallel of it.  A tube that begins
in the direction of the framing gives coordinates near it.

## Main results

* `Kirby.CubeTangle.IsParallel.eq_of_apply_eq`: the annulus is embedded.
* `Kirby.CubeTangle.IsParallel.isSlab`: the coordinates.
-/

open Set Function Filter Metric Topology Manifold TangleB
open scoped ContDiff

noncomputable section

namespace Kirby.CubeTangle

variable {X Y : Finset ℝ} {K : CubeTangle X Y} {a : ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The parallels of a closed component are disjoint from each other. -/
theorem IsParallel.eq_of_apply_eq (ha : K.IsParallel a) {t t' u u' : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1) (h : a (t, u) = a (t', u')) :
    u = u' ∧ ∃ n : ℤ, t' = t + n * 4 := by
  obtain ⟨n, hn, hn'⟩ := exists_sub_mem_Ico ha.2.1 t
  obtain ⟨m, hm, hm'⟩ := exists_sub_mem_Ico ha.2.1 t'
  obtain ⟨h1, h2⟩ := Prod.mk.inj (ha.1.2.1 (mk_mem_prod hn hu) (mk_mem_prod hm hu')
    ((hn' t u).trans (h.trans (hm' t' u').symm)))
  exact ⟨h2, m - n, by push_cast; linarith⟩

/-- The derivative in the coordinates of a slab. -/
theorem fderiv_turn {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hA : ContDiff ℝ ∞ A) (t u : ℝ) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun v : ℝ × ℝ × ℝ => A (v.1, v.2.2, -v.2.1)) (t, 0, u) v =
      fderiv ℝ A (t, u, 0) (v.1, v.2.2, -v.2.1) := by
  have h : HasFDerivAt (fun v : ℝ × ℝ × ℝ => A (v.1, v.2.2, -v.2.1)) _ (t, 0, u) :=
    HasFDerivAt.comp (t, (0 : ℝ), u)
      (by simpa using (hA.differentiable (by simp) (t, u, 0)).hasFDerivAt)
      (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.snd.prodMk hasFDerivAt_snd.fst.neg))
  rw [h.fderiv]
  rfl

/-- A tube around the annulus, which begins in the direction of the blackboard framing up to
multiples of the velocities, gives coordinates near any part of it that does not run round it. -/
theorem IsParallel.isSlab (ha : K.IsParallel a) {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hA : ContDiff ℝ ∞ A) (hAa : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, A (t, u, 0) = a (t, u) ∧
      ∃ c : ℝ, fderiv ℝ A (t, u, 0) (0, 0, 1) = (0, -1, 0) + c • fderiv ℝ a (t, u) (1, 0))
    {R : Set (ℝ × ℝ)} {α : ℝ} (hR : R ⊆ Ico α (α + 4) ×ˢ Icc 0 1) :
    IsSlab (fun v => A (v.1, v.2.2, -v.2.1)) R := by
  refine ⟨hA.comp (by fun_prop), fun q hq q' hq' h => ?_, fun q hq => ?_⟩
  · simp only [neg_zero, (hAa _ _ (hR hq).2).1, (hAa _ _ (hR hq').2).1] at h
    obtain ⟨h3, n, h5⟩ := ha.eq_of_apply_eq (hR hq).2 (hR hq').2 h
    obtain ⟨h6, h7⟩ := (hR hq).1
    obtain ⟨h8, h9⟩ := (hR hq').1
    have hn : n = 0 := by
      have h10 : (n : ℝ) < 1 := by linarith
      have h11 : (-1 : ℝ) < n := by linarith
      norm_cast at h10 h11
      omega
    rw [hn, Int.cast_zero, zero_mul, add_zero] at h5
    exact Prod.ext h5.symm h3
  · obtain ⟨-, hu⟩ := hR hq
    obtain ⟨t, u⟩ := q
    have had := ha.1.1.differentiable (by simp)
    have hAd := hA.differentiable (by simp)
    have h1 : ∀ v : ℝ × ℝ, fderiv ℝ A (t, u, 0) (v.1, v.2, 0) = fderiv ℝ a (t, u) v := fun v => by
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => A (q.1, q.2, 0)) _ (t, u) :=
        (hAd (t, u, 0)).hasFDerivAt.comp (t, u) (hasFDerivAt_fst.prodMk
          (hasFDerivAt_snd.prodMk (hasFDerivAt_const (0 : ℝ) _)))
      have h3 := (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (zero_lt_one (α := ℝ)))) (t, u)
        ⟨mem_univ _, hu⟩
      exact DFunLike.congr_fun (h3.eq h2.hasFDerivWithinAt
        ((had _).hasFDerivAt.hasFDerivWithinAt.congr (fun q hq => (hAa q.1 q.2 hq.2).1)
          (hAa t u hu).1)) v
    obtain ⟨c, hc⟩ := (hAa t u hu).2
    refine fun h0 => (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne' ((Submodule.eq_bot_iff _).2
      fun v hv => ?_)
    have h3 : fderiv ℝ A (t, u, 0) (v.1, v.2.2, -v.2.1) = 0 := (fderiv_turn hA t u v).symm.trans hv
    have h4 : fderiv ℝ (pieceSlab a) (t, 0, u) (v.1 - v.2.1 * c, v.2.1, v.2.2) = 0 := by
      have h5 : (v.1, v.2.2, -v.2.1) = (v.1, v.2.2, 0) + -v.2.1 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
        simp
      have h6 : (v.1 - v.2.1 * c, v.2.2) = (v.1, v.2.2) - (v.2.1 * c) • ((1 : ℝ), (0 : ℝ)) := by
        simp
      rw [h5, map_add, map_smul, hc, h1 (v.1, v.2.2)] at h3
      rw [fderiv_pieceSlab ha.1.1, h6, map_sub, map_smul, ← h3]
      ext <;> simp <;> ring
    obtain ⟨h5, h6, h7⟩ : v.1 - v.2.1 * c = 0 ∧ v.2.1 = 0 ∧ v.2.2 = 0 := by
      simpa only [Prod.mk_eq_zero] using (LinearMap.equivOfDetNeZero _ (det_fderiv_pieceSlab_ne_zero
        ha.1.1 (ha.injective_fderiv t hu))).injective (h4.trans (map_zero _).symm)
    rw [h6, zero_mul, sub_zero] at h5
    exact Prod.ext h5 (Prod.ext h6 h7)

end Kirby.CubeTangle

end
