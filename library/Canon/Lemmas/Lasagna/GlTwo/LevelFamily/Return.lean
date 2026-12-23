/-
Path cobordisms run backwards, and paths of regular parameters drawn back on themselves.
-/
import Canon.Lemmas.Knot.Cobordism.Reverse
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Path
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.RegularPath

/-!
# Paths drawn back

The cobordism of a path run backwards is the reverse of its cobordism.  A path through regular
parameters can be drawn back on itself, so its cobordism followed by the reverse is isotopic to the
cylinder.

## Main results

* `LevelFamily.IsTransversal.reverse`, `LevelFamily.IsPathCobordism.reverse`: paths run backwards.
* `LevelFamily.IsPathCobordism.isotopicB_stack_reverse`: the cylinder is the cobordism followed by
  its reverse.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna.GlTwo.LevelFamily

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q} {γ : ℝ → Q}
  {L M : SpaceLink} {S : Knot.LinkCobordism L.2 M.2}

/-- The equations pulled back by the path run backwards. -/
theorem fderiv_comp_pathPoint_one_sub (hγ : ContDiff ℝ ∞ γ) {U : Set (Q × R3)}
    {g : Q × R3 → ℝ × ℝ} (hg : W.IsEquation U g) {z : R3 × ℝ}
    (hz : pathPoint (fun t => γ (1 - t)) z ∈ U) (v : R3 × ℝ) :
    fderiv ℝ (g ∘ pathPoint fun t => γ (1 - t)) z v =
      fderiv ℝ (g ∘ pathPoint γ) (Knot.timeFlip z) (v.1, -v.2) := by
  have hz' : pathPoint γ (Knot.timeFlip z) ∈ U := by
    rw [Knot.timeFlip_apply]
    exact hz
  have hd : deriv (fun t => γ (1 - t)) z.2 = -deriv γ (1 - z.2) := deriv_comp_const_sub γ 1 z.2
  have hγ' : ContDiff ℝ ∞ fun t => γ (1 - t) := hγ.comp (contDiff_const.sub contDiff_id)
  rw [fderiv_comp_pathPoint hγ' hg hz, fderiv_comp_pathPoint hγ hg hz', hd, Knot.timeFlip_apply]
  simp [pathPoint]

/-- A transversal path run backwards is transversal. -/
theorem IsTransversal.reverse (hγ : W.IsTransversal γ) : W.IsTransversal fun t => γ (1 - t) := by
  obtain ⟨ε, hε, hb, ht⟩ := hγ.2.1
  refine ⟨hγ.1.comp (contDiff_const.sub contDiff_id),
    ⟨ε, hε, fun t h => (ht (1 - t) (by linarith)).trans (ht (1 - 0) (by linarith)).symm,
      fun t h => (hb (1 - t) (by linarith)).trans (hb (1 - 1) (by linarith)).symm⟩,
    fun t => hγ.2.2.1 _, fun U g hg z hz y => ?_⟩
  obtain ⟨v, hv⟩ := hγ.2.2.2 U g hg (Knot.timeFlip z) (by rw [Knot.timeFlip_apply]; exact hz) y
  refine ⟨(v.1, -v.2), ?_⟩
  rw [fderiv_comp_pathPoint_one_sub hγ.1 hg hz.1, neg_neg]
  exact hv

/-- **The cobordism of the path run backwards** is the reverse. -/
theorem IsPathCobordism.reverse (h : W.IsPathCobordism γ S) (hγ : ContDiff ℝ ∞ γ) :
    W.IsPathCobordism (L := M) (M := L) (fun t => γ (1 - t)) S.reverse := by
  refine ⟨?_, fun V φ hφ r hr U g hg hU a b ha hb => ?_⟩
  · show {p : R3 × ℝ | (p.1, 1 - p.2) ∈ S.carrier} = _
    rw [h.1]
    rfl
  have hψ := Knot.LinkCobordism.isPositiveChart_reverse hφ
  rw [Knot.LinkCobordism.reverse_reverse] at hψ
  have hφd := hφ.differentiableAt hr
  set ψ := Knot.timeFlip ∘ φ ∘ Prod.swap
  have hψr : ψ r.swap = Knot.timeFlip (φ r) := by simp [ψ]
  have hd : ∀ v : ℝ × ℝ, fderiv ℝ ψ r.swap v =
      ((fderiv ℝ φ r v.swap).1, -(fderiv ℝ φ r v.swap).2) := fun v => by
    have h1 : HasFDerivAt (φ ∘ Prod.swap) ((fderiv ℝ φ r).comp
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))) r.swap :=
      HasFDerivAt.comp r.swap (by rw [Prod.swap_swap]; exact hφd.hasFDerivAt)
        (hasFDerivAt_snd.prodMk hasFDerivAt_fst)
    have h2 := (Knot.contDiff_timeFlip.differentiable (by simp)
      ((φ ∘ Prod.swap) r.swap)).hasFDerivAt.comp r.swap h1
    rw [show fderiv ℝ ψ r.swap = _ from h2.fderiv, Knot.fderiv_timeFlip]
    exact Prod.ext rfl (neg_one_mul _)
  have key := h.2 _ ψ hψ r.swap (by simpa using hr) U g hg
    (by rw [hψr, Knot.timeFlip_apply]; exact hU) (a.1, -a.2) (b.1, -b.2)
    (by rw [hψr, ← fderiv_comp_pathPoint_one_sub hγ hg hU, ha])
    (by rw [hψr, ← fderiv_comp_pathPoint_one_sub hγ hg hU, hb])
  rw [hd, hd] at key
  refine lt_of_lt_of_eq key ?_
  simp [frameDet, minor, stCoord]
  ring

/-- A smooth function that is the absolute value outside the interval from `-e` to `e` and is
smaller than `e` in it. -/
theorem exists_smooth_abs {e : ℝ} (he : 0 < e) :
    ∃ A : ℝ → ℝ, ContDiff ℝ ∞ A ∧ (∀ x, e ≤ |x| → A x = |x|) ∧ ∀ x, |x| < e → |A x| < e := by
  refine ⟨fun x => x * (2 * Knot.smoothStep (-e) e x - 1), contDiff_id.mul
    ((contDiff_const.mul (Knot.contDiff_smoothStep _ _)).sub contDiff_const), fun x hx => ?_,
    fun x hx => ?_⟩
  · rcases le_abs.1 hx with h | h
    · simp only [Knot.smoothStep_of_ge (show -e < e by linarith) h, abs_of_nonneg (he.le.trans h)]
      ring
    · simp only [Knot.smoothStep_of_le (show -e < e by linarith) (show x ≤ -e by linarith),
        abs_of_nonpos (show x ≤ 0 by linarith)]
      ring
  · have h0 := Knot.smoothStep_nonneg (-e) e x
    have h1 := Knot.smoothStep_le_one (-e) e x
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg x)
      (abs_le.2 ⟨by linarith, by linarith⟩)) hx

/-- **A path through regular parameters can be drawn back**: its cobordism followed by the reverse
is isotopic to the cylinder. -/
theorem IsPathCobordism.isotopicB_stack_reverse (h : W.IsPathCobordism γ S)
    (hγ : W.IsTransversal γ) (hreg : ∀ t, W.IsRegular (γ t)) :
    (Knot.LinkCobordism.cylinder L.2).IsotopicB (S.stack S.reverse) := by
  obtain ⟨ε, hε, hb, ht⟩ := hγ.2.1
  set e := min ε (1 / 2)
  have he : 0 < e := lt_min hε (by norm_num)
  have he1 : e ≤ ε := min_le_left _ _
  have he2 : e ≤ 1 / 2 := min_le_right _ _
  obtain ⟨A, hA, hA1, hA2⟩ := exists_smooth_abs he
  -- the path goes up to `s` and back
  let H : ℝ → ℝ → Q := fun s t => γ (Real.smoothTransition s * (1 - A (2 * t - 1)))
  have hH : ContDiff ℝ ∞ fun p : ℝ × ℝ => H p.1 p.2 :=
    hγ.1.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (contDiff_const.sub
      (hA.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const))))
  have h0 : H 0 = fun _ => γ 0 := by funext t; simp [H, Real.smoothTransition.zero]
  have h1 : H 1 = pathJoin γ fun t => γ (1 - t) := by
    funext t
    have hj : pathJoin γ (fun t => γ (1 - t)) t = γ (1 - |2 * t - 1|) := by
      unfold pathJoin
      split_ifs with h'
      · rw [abs_of_nonpos (by linarith)]
        ring_nf
      · rw [abs_of_nonneg (by linarith)]
    rw [hj]
    show γ (Real.smoothTransition 1 * (1 - A (2 * t - 1))) = _
    rw [Real.smoothTransition.one, one_mul]
    rcases le_or_gt e |2 * t - 1| with h' | h'
    · rw [hA1 _ h']
    · exact (ht _ (by linarith [(abs_lt.1 (hA2 _ h')).2])).trans (ht _ (by linarith)).symm
  have hends : ∀ s t, t < e / 2 ∨ 1 - e / 2 < t → H s t = γ 0 := fun s t h' => by
    have hx : 1 - e < |2 * t - 1| := by
      rcases h' with h' | h'
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
      · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    refine hb _ ?_
    rw [hA1 _ (by linarith)]
    have hs := Real.smoothTransition.nonneg s
    have hs' := Real.smoothTransition.le_one s
    rcases le_total |2 * t - 1| 1 with h2 | h2 <;> nlinarith
  refine isotopicB_of_homotopy hH (fun s _ => isTransversal_of_isRegular
    (hH.comp (contDiff_const.prodMk contDiff_id)) ⟨e / 2, by linarith, fun t h' => ?_,
      fun t h' => ?_⟩ fun t => hreg _) ⟨e / 2, by linarith, fun s t => ⟨fun h' => ?_,
      fun h' => ?_⟩⟩ _ _ ?_ ?_
  · rw [hends s t (Or.inl h'), hends s 0 (Or.inl (by linarith))]
  · rw [hends s t (Or.inr h'), hends s 1 (Or.inr (by linarith))]
  · rw [hends s t (Or.inl h'), h0]
  · rw [hends s t (Or.inr h'), h0]
  · rw [h0]
    exact isPathCobordism_cylinder (hreg 0) (h.isLevelLink_zero hγ)
  · rw [h1]
    exact h.stack (h.reverse hγ.1) hγ hγ.reverse (by rw [sub_zero])

end Lasagna.GlTwo.LevelFamily

end
