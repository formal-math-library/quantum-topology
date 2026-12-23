/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LegBase
import Canon.Lemmas.FurtherTheorems.SLnInjective.PictureLift
import Canon.Lemmas.FurtherTheorems.SLnInjective.RowLegs

/-!
# Webs with standard ends at a wall have windows

If some ends of a web on a wall are straight and next to each other, then the web has windows in
which other level legs can be plugged in, in any order of heights.

## Main results

* `FurtherTheorems.SLnInjective.HasLegs.exists_isBase`: the windows.
-/

open Set Real Skein Skein.KRel Skein.WallTangle Skein.WebPicture
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n m : ℕ} {κ : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}

/-- **Windows at standard ends.**  A web with standard ends at a wall is run through by edges that
follow there the level legs with the lines and heights of these ends, in a smaller half-box. -/
theorem HasLegs.exists_isBase [T2Space S] {W : FramedWeb (𝓡∂ 2) S n} {p : Fin m ⊕ κ → S × ℝ}
    {d : Fin m ⊕ κ → Bool} (hL : HasLegs o W p d ψ f) (h : HasEnds W p d) :
    ∃ (ψ' : EuclideanHalfSpace 2 → S) (f' : ℝ → ℝ) (nC nE : ℕ)
      (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (loc : Fin m → Fin nE × Bool) (δ : Fin m → ℝ) (x : κ → Fin nE × Bool),
      IsBase o ψ' f' n c e loc δ (strandPos m) ∧ range ψ' ⊆ range ψ ∧
      W.frames = webFrames c e ∧ W.vertices = webVertices e ∧
      Function.Injective (Sum.elim loc x) ∧
      range (Sum.elim loc x) = {y | (endFrame e y).proj.1 ∈ (𝓡∂ 2).boundary S} ∧
      (∀ i, (endFrame e (Sum.elim loc x i)).proj = p i ∧ d i = !(Sum.elim loc x i).2) ∧
      (∀ i, p (.inl i) =
        Prod.map ψ' f' (halfPoint 0 (strandPos m i), 3 * strandPos m i)) ∧
      ∀ (st : Fin m → Fin n) (j : Fin nE), EqOn (windowEdge ψ' f' e loc δ
        (levelTangle (fun i => (loc i).2) (strandPos m) (strandPos m)
          (fun i => 3 * strandPos m i) st) j) (e j) (Icc 0 1) := by
  obtain ⟨g, hg, hg', hgid, hg5⟩ := exists_squeeze
  have h0 : g 0 = 0 := hgid 0 (by norm_num)
  have hm := strictMono_of_deriv_pos hg'
  have hg3 : g 3 ≤ 3 := (hm.monotone (by norm_num)).trans hg5
  have hψ := hL.halfDisc
  have hf := hL.height
  set ψ' := ψ ∘ halfPlaneStretch g with hψ'def
  set f' : ℝ → ℝ := fun z => f (z / 3) with hf'def
  have hψ' : IsOrientedHalfDisc o ψ' := hψ.comp_halfPlaneStretch hg hg' h0 hg3
  have hf' : IsHeightChange f' := isHeightChange_div_three hf
  -- the legs in the old chart
  have hproj : ∀ i, ∀ u, 0 ≤ u → (legCurve ψ' f' (strandPos m i) (3 * strandPos m i) u).proj =
      Prod.map ψ f (halfPoint (g (4 * u)) (strandPos m i),
        strandPos m i * smoothTransition (5 / 2 - g (4 * u))) := fun i u hu =>
    map_stagePoint_eq hg' hgid _ (by linarith)
  have hball : ∀ i, ∀ t ∈ Icc (0 : ℝ) 3, (halfPoint t (strandPos m i),
      strandPos m i * smoothTransition (5 / 2 - t)) ∈ standardHalfBall := fun i t ht => by
    have h1 := abs_lt.1 (SLnTriangle.abs_strandPos_lt_one i)
    refine ⟨fun k => ?_, abs_le.1 ?_⟩
    · rw [coe_halfPoint ht.1]
      fin_cases k
      · exact abs_le.2 ⟨by simp; linarith [ht.1], ht.2⟩
      · exact abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
    · rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (smoothTransition.le_one _)).trans
        ((SLnTriangle.abs_strandPos_lt_one i).le.trans (by norm_num))
  have hball' : ∀ u ∈ Icc (0 : ℝ) (5 / 4), g (4 * u) ∈ Icc (0 : ℝ) 3 := fun u hu =>
    ⟨h0 ▸ hm.monotone (show 0 ≤ 4 * u by linarith [hu.1]),
      (hm.monotone (show 4 * u ≤ 5 by linarith [hu.2])).trans hg5⟩
  have hstrand : ∀ i, ∀ z ∈ wallStrand (strandPos m i) (strandPos m i) (strandPos m i),
      ∃ t, 0 ≤ t ∧ z.1 = (halfPoint t (strandPos m i),
        strandPos m i * smoothTransition (5 / 2 - t)) := by
    rintro i _ ⟨t, ht, a, b, c, -, -, rfl⟩
    exact ⟨t, ht, by simp [halfCurve]⟩
  have hleg : ∀ i, p (.inl i) = Prod.map ψ' f' (halfPoint 0 (strandPos m i),
      3 * strandPos m i) := fun i => by
    rw [← proj_legCurve_zero, hproj i 0 le_rfl, hL.leg, mul_zero, h0, sub_zero,
      smoothTransition.one_of_one_le (by norm_num), mul_one, wallPoint]
  have habs : ∀ i, |strandPos m i| ≤ 1 := fun i => (SLnTriangle.abs_strandPos_lt_one i).le
  have hball'' : ∀ i, ∀ u ∈ Icc (0 : ℝ) (5 / 4), (halfPoint (g (4 * u)) (strandPos m i),
      strandPos m i * smoothTransition (5 / 2 - g (4 * u))) ∈ standardHalfBall := fun i u hu =>
    hball i _ (hball' u hu)
  have hsub : ∀ i, oriented (d (.inl i)) (framedPoints
      (legCurve ψ' f' (strandPos m i) (3 * strandPos m i)) (Icc 0 (5 / 4))) ⊆ W.frames := by
    intro i
    rw [framedPoints_legCurve hψ hf hg hg' hgid hg3, ← image_oriented]
    refine (image_mono fun z hz => ?_).trans (hL.frames.superset.trans inter_subset_left)
    have hAb : ∀ z ∈ wallStrand (strandPos m i) (strandPos m i) (strandPos m i) ∩
        pairsOver {p | p.1.1 0 ≤ g 5}, z.1 ∈ standardHalfBall := fun z hz => by
      obtain ⟨t, ht, hzt⟩ := hstrand i z hz.1
      have h1 : z.1.1.1 0 ≤ g 5 := hz.2
      rw [hzt, coe_halfPoint ht] at h1
      exact hzt ▸ hball i t ⟨ht, (show t ≤ g 5 from h1).trans hg5⟩
    have h1 : z ∈ oriented (d (.inl i))
        (wallStrand (strandPos m i) (strandPos m i) (strandPos m i)) ∧
          z.1 ∈ standardHalfBall := by
      cases hdi : d (.inl i) <;> rw [hdi] at hz
      exacts [⟨hz.1, hAb (⟨z.1, -z.2.1, z.2.2⟩ : TangentPair _ _) hz⟩, ⟨hz.1, hAb z hz⟩]
    exact ⟨mem_iUnion.2 ⟨i, h1.1⟩, h1.2⟩
  have hinj : ∀ i i', ∀ u ∈ Icc (0 : ℝ) (5 / 4), ∀ u' ∈ Icc (0 : ℝ) (5 / 4),
      (legCurve ψ' f' (strandPos m i) (3 * strandPos m i) u).proj =
        (legCurve ψ' f' (strandPos m i') (3 * strandPos m i') u').proj → i = i' :=
    fun i i' u hu u' hu' he => by
    rw [hproj i u hu.1, hproj i' u' hu'.1] at he
    have h1 := congrArg (fun q : EuclideanHalfSpace 2 × ℝ => q.1.1 1)
      (injOn_prodMap hψ hf (hball'' i u hu) (hball'' i' u' hu') he)
    simp only [coe_halfPoint (hball' u hu).1, coe_halfPoint (hball' u' hu').1] at h1
    exact (show StrictMono (strandPos m) from fun _ _ h => SLnTriangle.strandPos_lt h).injective h1
  have hbox : ∀ y ∈ box, Prod.map ψ' f' (modelPoint y) ∈ W.carrier → ∃ i, (legCurve ψ' f'
      (strandPos m i) (3 * strandPos m i) (y.1 0 / 4)).proj = Prod.map ψ' f' (modelPoint y) := by
    rintro y hy ⟨P, hP, he⟩
    have hy1 : (modelPoint y).1.1 = y.1 := congrArg Prod.fst (coe_modelPoint hy.1)
    have hrb : ((halfPlaneStretch g (modelPoint y).1, y.2 / 3) : EuclideanHalfSpace 2 × ℝ) ∈
        standardHalfBall := by
      refine ⟨(halfPlaneStretch_mem_standardHalfDisc hg' h0 hg3 fun k => hy1 ▸ hy.2.1 k).1, ?_⟩
      have := abs_le.1 hy.2.2
      constructor <;> simp only <;> linarith
    obtain ⟨z, ⟨hz, hzb⟩, hzP⟩ := hL.frames.subset ⟨hP, _, hrb, he.symm⟩
    obtain ⟨i, hzi⟩ := mem_iUnion.1 hz
    obtain ⟨t₀, ht₀, hzt⟩ : ∃ t, 0 ≤ t ∧ z.1 = (halfPoint t (strandPos m i),
        strandPos m i * smoothTransition (5 / 2 - t)) := by
      cases hdi : d (.inl i) <;> rw [hdi] at hzi
      exacts [hstrand i ⟨z.1, -z.2.1, z.2.2⟩ hzi, hstrand i z hzi]
    have h1 : z.1 = (halfPlaneStretch g (modelPoint y).1, y.2 / 3) :=
      injOn_prodMap hψ hf hzb hrb ((congrArg Sigma.fst hzP).trans he)
    have h2 : t₀ = g (y.1 0) := by
      have h3 := congrArg (fun q : EuclideanHalfSpace 2 × ℝ => q.1.1 0) (hzt.symm.trans h1)
      simp only [coe_halfPoint ht₀, halfPlaneStretch_val_zero hg' h0, hy1] at h3
      exact h3
    refine ⟨i, ?_⟩
    rw [hproj i _ (div_nonneg hy.1 four_pos.le), mul_div_cancel₀ _ four_ne_zero, ← h2, ← hzt]
    exact (congrArg Sigma.fst hzP).trans he
  obtain ⟨nC, nE, c, e, -, loc, δ, x, hB, h1, h2, -, h3, h4, h5, h6⟩ := h.exists_isBase hψ' hf'
    (fun i => (habs i).trans (by norm_num))
    (fun i => by rw [abs_mul, abs_of_pos three_pos]; linarith [habs i]) (by norm_num) hleg hsub
    (fun i u hu => by
      rw [hproj i u hu.1.le]
      exact hL.vertices _ (hball'' i u (Ioc_subset_Icc_self hu))) hinj hbox fun k hk => by
    have h1 : ψ' 0 = ψ 0 := congrArg ψ (halfPlane_ext
      ((halfPlaneStretch_val_zero hg' h0 0).trans h0) rfl)
    rintro ⟨z, hz, he⟩
    have hfm := (strictMono_of_deriv_pos hf.2).monotone
    refine hL.noEndBetween _ ⟨h.mem_carrier _, hL.notMem k⟩ (h.fst_mem_boundary _) (h1 ▸ hk) _ rfl _
      rfl ?_
    rw [← he]
    exact ⟨hfm (by linarith [hz.1]), hfm (by linarith [hz.2])⟩
  exact ⟨ψ', f', nC, nE, c, e, loc, δ, x, hB, range_comp_subset_range _ _, h1, h2, h3, h4, h5, hleg,
    h6⟩

end FurtherTheorems.SLnInjective
