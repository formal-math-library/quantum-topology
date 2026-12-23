/-
Discs with stretched collars against systems of chains.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.DiscChain
import Canon.Lemmas.Knot.AlexanderOne.Chain.Pushoff

/-!
# Stretched discs against chains

When the heights of a disc above time `-1/16` are stretched, but not beyond the tops of the
chains, and its curve misses their starts at all offsets but zero, its common points with their
cores are still the crossings of its movie with their branches.

## Main results

* `Knot.AlexanderOne.Chain.DiscMovie.exists_crossing_chain_stretch`
* `Knot.AlexanderOne.Chain.DiscMovie.depthPoint_stretch_eventuallyEq`
-/

open scoped Topology InnerProductSpace
open Set Real Function Filter Metric

noncomputable section

namespace Knot.AlexanderOne.Chain

namespace DiscMovie

variable {D : DiscMovie} {S : ChainSystem} {g : ℝ → ℝ}

/-- Where the height is at most that of time `-1/16` the stretched disc is the disc. -/
theorem depthPoint_stretch_eventuallyEq (hg : ∀ h, h ≤ D.base - D.slope / 16 → g h = h)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : (D.map (p, 0)).2 < D.base - D.slope / 16) :
    (fun q => depthPoint ((D.map (q, 0)).1, g (D.map (q, 0)).2)) =ᶠ[𝓝 p]
      fun q => depthPoint (D.map (q, 0)) := by
  filter_upwards [(continuous_snd.comp (D.contDiff_map.continuous.comp
    (continuous_id.prodMk continuous_const))).continuousAt.eventually (Iio_mem_nhds hp)] with q hq
  simp only [Function.comp_apply, id_eq] at hq
  rw [hg _ hq.le]

/-- **Common points of a stretched disc and a chain are crossings.** -/
theorem exists_crossing_chain_stretch (hS : D.FitsSystem S)
    (hg : ∀ h, h ≤ D.base - D.slope / 16 → g h = h)
    (habove : ∀ h, D.base - D.slope / 16 < h → h ≤ D.base → D.base - D.slope / 16 < g h)
    {R : ℝ} (hle : ∀ h, h ≤ D.base → g h ≤ R)
    (htop : ∀ i (p : Fin (S.chain i).pieces), R < D.base + D.slope + (S.chain i).raise p)
    (hoffs : ∀ i (p : Fin (S.chain i).pieces) (a s t : ℝ), a ≠ 0 → |a| ≤ 1 →
      D.curve 0 s ≠ (S.chain i).curve p 0 t + a • (S.chain i).field p 0 t)
    (hb : ∀ i, (S.chain i).slope < (S.chain i).base) {i : Fin S.count}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≤ 1)
    {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : depthPoint ((D.map (p, 0)).1, g (D.map (p, 0)).2) = (S.chain i).depthMap (u, 0)) :
    ∃ B : S.Branch, B.1.1 = i ∧ ∃ x ∈ crossings D.movie (S.movie B) (-1 / 2) 0,
      p = polarPoint (1 + D.slope * x.1) x.2.1 ∧ S.branchPoint B x.1 x.2.2 = u := by
  have hA := D.slope_pos
  set Q := S.chain i
  have hQb : Q.base = D.base := hS.base_eq i
  have hQA : Q.slope = D.slope := hS.slope_eq i
  have hh : (D.map (p, 0)).2 ≤ D.base := by
    rw [D.map_zero_snd]
    rcases hp.lt_or_eq with hp | hp
    · exact (D.heightAt_lt_base hp).le
    · rw [hp, D.heightAt_of_ge (by linarith)]
      linarith
  have hgpos : 0 < g (D.map (p, 0)).2 := by
    rcases le_or_gt (D.map (p, 0)).2 (D.base - D.slope / 16) with hl | hl
    · rw [hg _ hl, D.map_zero_snd]
      exact D.heightAt_pos _
    · linarith [habove _ hl hh, D.slope_le]
  have he := eq_of_depthPoint_eq
    (q := ((D.map (p, 0)).1, g (D.map (p, 0)).2)) hgpos (Q.point_zero_snd_pos (hb i) u) h
  obtain ⟨hfst, hsnd⟩ := Prod.ext_iff.1 he
  simp only at hfst hsnd
  rcases le_or_gt (D.map (p, 0)).2 (D.base - D.slope / 16) with hl | hl
  · rw [hg _ hl] at hsnd
    obtain ⟨B, hB, x, hx, -, hp', hu⟩ := exists_crossing_chain hS hp (Prod.ext hfst hsnd)
    exact ⟨B, hB, x, hx, hp', hu⟩
  exfalso
  -- the disc is over its curve, and the core has stopped moving
  have hgt := habove _ hl hh
  obtain ⟨s, hs⟩ : ∃ s, p = polarPoint ‖p‖ s := ⟨_, (polarPoint_norm_arg p).symm⟩
  rw [D.map_zero_snd] at hl
  have hr : 1 - 15 / 32 * D.slope < ‖p‖ := by
    by_contra! hle'
    have := D.heightAt_mono hle'
    rw [D.heightAt_of_ge (show 1 - 15 / 32 * D.slope ≤ _ from le_rfl)] at this
    linarith
  rw [D.heightAt_of_ge hr.le] at hl
  have ht : -1 / 8 ≤ D.time ‖p‖ := by
    by_contra! ht
    linarith [D.time_le_iff.1 ht.le]
  rw [hs, D.map_polarPoint (by linarith), D.movie_of_ge ht] at hfst
  set c := levelTime (Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2)) with hc
  have hc16 : -1 / 8 ≤ c := by
    by_contra! hc'
    rw [Q.point_zero_snd_of_le (show c ≤ 1 / 2 by linarith), ← hc, hQb, hQA] at hsnd
    rw [hsnd] at hgt
    nlinarith
  obtain ⟨q, hq⟩ := Q.exists_near (MovieChain.abs_coord_le u) (show -3 / 8 ≤ c by linarith)
  rw [Q.point_zero_of_near hq, branch_of_ge hc16] at hfst
  set a := Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2) - 2 * (q : ℝ) with ha
  rcases eq_or_ne a 0 with ha0 | ha0
  · have hc1 : c = 1 := by
      rw [hc, levelTime, show Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2) = 2 * (q : ℕ) by
        simpa [ha, sub_eq_zero] using ha0,
        show π * (2 * ((q : ℕ) : ℝ)) = ((q : ℕ) : ℝ) * (2 * π) by ring, cos_nat_mul_two_pi]
    rw [Q.point_zero_of_near hq, ← hc, hc1, height_one] at hsnd
    simp only [hQb, hQA] at hsnd
    linarith [hle _ hh, htop i q]
  · exact hoffs i q a s _ ha0 hq.le hfst

end DiscMovie

end Knot.AlexanderOne.Chain
