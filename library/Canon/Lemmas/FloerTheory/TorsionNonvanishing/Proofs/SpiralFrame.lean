/-
The spiral triangle at a crossing of a wound circle with a lower circle.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SpiralFactor
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Windings
import Canon.Lemmas.FloerAnalysis.ISO.BandPair

/-!
# Spiral triangles of a frame

In the middle of a dual band the wound translate falls from its crossing with a lower circle on
the rising piece to its crossing with the dual circle.  The triangle with the radius and the dual
circle spirals round the near part, meets no other upper circle, and is a factor of the triangle
from the crossing to that of the dual circle with the same radius.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.exists_spiralTriangle`: the factor.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.Surgery

namespace WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  (F : WindFrame X d k)

/-- The near parts are positive. -/
theorem isPositiveAt_nearBand (i : Fin k) : IsPositiveAt (F.nearBand i) 0 := by
  have hA : HasFDerivAt (fun p : ℝ × ℝ => (p.1, 1 / 4 * p.2 + -3 / 4))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (0, 0) :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul _).add_const _)
  set p₀ : ℝ × ℝ := (0, 1 / 4 * 0 + -3 / 4) with hp₀
  have h := ((F.isBand_dual i).hasFDerivAt_bandDeriv p₀).comp ((0, 0) : ℝ × ℝ) hA
  have hpos := F.dual_pos i p₀ (by norm_num [hp₀, abs_lt])
  have e : bandDeriv (F.dual i) p₀ (0, 1 / 4) =
      (1 / 4 : ℝ) • bandDeriv (F.dual i) p₀ (0, 1) := by
    rw [← map_smul]
    simp
  have hs : (fun r => chartAt ℂ (F.nearBand i (0, 0)) (F.nearBand i r)) =
      (chartAt ℂ (F.dual i p₀) ∘ F.dual i) ∘ fun p : ℝ × ℝ => (p.1, 1 / 4 * p.2 + -3 / 4) := rfl
  rw [IsPositiveAt, HS.bandArea, hs, h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', _root_.smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul,
    mul_zero, mul_one, e]
  simp only [signedArea, Complex.real_smul, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hpos ⊢
  nlinarith

omit [RiemannSurface X] in
/-- The angles of the radii of a near part are countable. -/
theorem countable_nearLevel (i : Fin k) : (⋃ a, F.nearLevel i a).Countable := by
  refine countable_iUnion fun a => ?_
  have : DiscreteTopology (F.nearLevel i a) := discreteTopology_subtype_iff'.2 fun x hx => by
    obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1 ((F.isRadial_near i).discrete a x hx)
    exact ⟨U, hUo, Subset.antisymm (fun y hy => hU y hy.1 hy.2)
      (singleton_subset_iff.2 ⟨hxU, hx⟩)⟩
  exact countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)

/-- **The spiral triangle.**  Where the wound angle falls from the crossing with the dual circle
to that with the radius `L` of a lower circle on the rising piece, the triangle is a factor of
the lower circles, the circles of `A` and those of a set that leaves out its index. -/
theorem exists_spiralTriangle {A A' : Finset (Fin k)} {n : ℤ} {h h' : Fin d → ℝ → ℝ}
    (hh : F.IsSmallTranslate n h) (hs' : ∀ j, ContDiff ℝ ∞ (h' j))
    (hper : ∀ j, Periodic (h' j) (2 * π)) (hb' : ∀ j s, |h' j s| < 1) {i : Fin k} (hi : i ∈ A)
    (hi' : i ∉ A') (h0 : ∀ s, h' (F.idx i) s = 0) {a : Fin d} {L t : ℝ}
    (hLa : L ∈ F.nearLevel i a) (ht : t ∈ Piece.rise.heights) (hLt : F.windAngle n h i t = L)
    (hmono : ∀ u ∈ uIcc (-3 / 4) t, deriv (F.windAngle n h i) u < 0) :
    ∃ Ψ : ℂ → X, IsTriangleFactor (circleSet F.lower) (circleSet (F.family A n h))
        (circleSet (F.family A' n h')) Ψ ∧
      HasFactorTurns (F.lower a) (F.family A n h (F.idx i)) (F.family A' n h' (F.idx i)) Ψ ∧
      Ψ '' closedBall 0 1 ⊆ F.dual i '' {p | p.2 ∈ uIcc (-3 / 4) t} ∧
      Ψ (-Complex.I) = F.dual i (L, t) ∧
      Ψ (-1) = F.dual i (F.windAngle n h i (-3 / 4), -3 / 4) ∧
      Ψ Complex.I = F.dual i (L, -3 / 4) := by
  obtain ⟨ht1, ht2⟩ := ht
  simp only [Piece.lo, Piece.hi] at ht1 ht2
  set θ : ℝ := 4 * t + 3 with hθ
  set e : ℝ → ℝ := fun u => 1 / 4 * u + -3 / 4 with he
  have heθ : e θ = t := by simp only [he, hθ]; ring
  have he0 : e 0 = -3 / 4 := by simp [he]
  have hθ1 : |θ| < 1 := abs_lt.2 ⟨by rw [hθ]; linarith, by rw [hθ]; linarith⟩
  have hθ0 : θ ≠ 0 := fun h00 => by
    have e1 : t = -3 / 4 := by rw [← heθ, h00, he0]
    have e2 := hh.abs_windAngle_sub_lt (i := i) (t := t) (by rw [e1]; norm_num [abs_lt])
    rw [hLt, e1, turnShift, turns_half, mul_zero, sub_zero] at e2
    have e3 := F.near_gap i a L hLa 0
    rw [Int.cast_zero, zero_mul, sub_zero] at e3
    exact lt_asymm e2 e3
  have hmap : ∀ u ∈ uIcc 0 θ, e u ∈ uIcc (-3 / 4) t := fun u hu => by
    rw [← he0, ← heθ]
    rcases mem_uIcc.1 hu with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact mem_uIcc.2 (Or.inl ⟨by simp only [he]; linarith, by simp only [he]; linarith⟩)
    · exact mem_uIcc.2 (Or.inr ⟨by simp only [he]; linarith, by simp only [he]; linarith⟩)
  have he40 : ∀ u : ℝ, |u| < 1 / 2 → e u ∈ Ioo (-39 / 40 : ℝ) (39 / 40) := fun u hu => by
    obtain ⟨a1, a2⟩ := abs_lt.1 hu
    constructor <;> simp only [he] <;> linarith
  have hu2 : ∀ u ∈ uIcc 0 θ, |u| < 1 / 2 := fun u hu =>
    (show |u| ≤ |θ| by simpa using abs_sub_left_of_mem_uIcc hu).trans_lt
      (abs_lt.2 ⟨by rw [hθ]; linarith, by rw [hθ]; linarith⟩)
  set C : ℝ → ℝ := fun u => F.windAngle n h i (e u) with hC
  have hsm : ContDiffOn ℝ ∞ C (Ioo (-(1 / 2)) (1 / 2)) := by
    have hw : ContDiffOn ℝ ∞ (F.windAngle n h i) (Ioo (-39 / 40) (39 / 40)) :=
      (hh.contDiffOn_radius i).add (contDiff_const.mul (contDiff_turns n)).contDiffOn
    exact hw.comp (by fun_prop : ContDiff ℝ ∞ e).contDiffOn
      fun u hu => he40 u (abs_lt.2 hu)
  have hd : ∀ u ∈ uIcc 0 θ, HasDerivAt C (deriv (F.windAngle n h i) (e u) * (1 / 4)) u :=
    fun u hu => by
    have hde : HasDerivAt e (1 / 4) u := by
      simpa [he] using ((hasDerivAt_id u).const_mul (1 / 4 : ℝ)).add_const (-3 / 4)
    exact (hh.differentiableAt_windAngle (abs_lt.2
      ⟨by linarith [(he40 u (hu2 u hu)).1], (he40 u (hu2 u hu)).2⟩)).hasDerivAt.comp u hde
  have hB := hh.isCurveFamily A
  have hC' := F.isCurveFamily_family A' n hs' hper hb'
  have hlow := F.isCurveFamily_lower
  have hown : ∀ {A : Finset (Fin k)} {h : Fin d → ℝ → ℝ}, (∀ j s, |h j s| < 1) →
      ∀ {p : ℝ × ℝ}, |p.2| < 1 → ∀ {j}, F.dual i p ∈ range (F.family A n h j) → j = F.idx i :=
    by
      rintro A h hlt p hp j ⟨_, hu⟩
      exact F.eq_idx_of_windBand_eq_dual (hlt j _) hp hu
  have hnear : ∀ p : ℝ × ℝ, F.nearBand i p = F.dual i (p.1, e p.2) := fun p => rfl
  have hgraph : range (F.family A' n h' (F.idx i)) = range fun s => F.nearBand i (s, 0) := by
    rw [family, F.windBand_of_notMem n hi',
      range_graphCircle ((F.isBand_nearBand i).periodic_graph (hper _))]
    simp only [h0]
  have he1 : ∀ p : ℝ × ℝ, |p.2| < 1 → |e p.2| < 1 := fun p hp =>
    abs_subBand_lt (by norm_num) (by norm_num) hp
  have h1 : ∀ p : ℝ × ℝ, p.2 ∈ uIcc 0 θ → |p.2| < 1 := fun p hp =>
    (hu2 _ hp).trans (by norm_num)
  obtain ⟨Ψ, hF, hT, him, hx, hy, hv⟩ := exists_spiralFactor (F.isBand_nearBand i)
    (F.isPositiveAt_nearBand i) (C := C) (L := L) (θ := θ) hθ0 hθ1
    (fun u hu => (hd u hu).differentiableAt)
    ((hsm.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).mono
      fun u hu => abs_lt.1 (hu2 u hu))
    (fun u hu => by rw [(hd u hu).deriv]; nlinarith [hmono _ (hmap u hu)])
    (by simp only [hC, heθ, hLt]) (F.countable_nearLevel i)
    (A := circleSet F.lower) (B := circleSet (F.family A n h))
    (C₀ := circleSet (F.family A' n h'))
    (fun p hp hm => by
      obtain ⟨m, hm⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨m, ((F.isRadial_near i).mem_iff m p (h1 p hp)).1 hm⟩)
    (fun p hp hm => by
      obtain ⟨m, hm⟩ := mem_iUnion.1 hm
      rw [hnear] at hm
      obtain rfl := hown hh.abs_lt (p := (p.1, e p.2)) (he1 p (h1 p hp)) hm
      exact (hh.dual_mem_family_iff hi (p := (p.1, e p.2)) (abs_lt.2
        ⟨by linarith [(he40 _ (hu2 _ hp)).1], (he40 _ (hu2 _ hp)).2⟩)).1 hm)
    (fun p hp hm => by
      obtain ⟨m, hm⟩ := mem_iUnion.1 hm
      obtain rfl := hown hb' (p := (p.1, e p.2)) (he1 p (h1 p hp)) hm
      rw [hgraph] at hm
      obtain ⟨s, hs⟩ := hm
      exact ((F.isBand_nearBand i).injective (s, 0) p (by simp) (h1 p hp) hs).1.symm)
    (hlow.contMDiff a) (hlow.injective a) (fun σ => hlow.velocity_ne_zero a σ)
    (fun u hu => ((F.isRadial_near i).mem_iff a (L, u) hu).2 hLa)
    (hB.contMDiff _) (hB.injective _) (fun σ => hB.velocity_ne_zero _ σ)
    (fun u hu => by
      filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.1 (hu2 u hu))] with v hv
      rw [hnear]
      exact (hh.dual_mem_family_iff hi (p := (C v, e v)) (abs_lt.2
        ⟨by linarith [(he40 v (abs_lt.2 hv)).1], (he40 v (abs_lt.2 hv)).2⟩)).2 ⟨0, by simp [hC]⟩)
    (hC'.contMDiff _) (hC'.injective _) (fun σ => hC'.velocity_ne_zero _ σ)
    (fun s => by rw [hgraph]; exact mem_range_self s)
  refine ⟨Ψ, hF, hT, him.trans ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(p.1, e p.2), hmap _ hp, rfl⟩
  · rw [hx, hnear, heθ]
  · rw [hy, hnear]
    simp only [hC, he0]
  · rw [hv, hnear, he0]

end WindFrame

end FloerTheory.TorsionNonvanishing

end
