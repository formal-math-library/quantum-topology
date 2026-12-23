/-
A curve that crosses a presented sphere changes side.
-/
import Canon.Lemmas.Analysis.SmoothPush
import Canon.Lemmas.Knot.SumPrinciple.CrossesAt
import Canon.Lemmas.Knot.SumPrinciple.SphereSides
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Crossings of a presented sphere

Let `S` be a set of `ℝ³` whose complement is the union of two disjoint open sets `A` and `B`,
both of which have every point of `S` in their closure: the two sides of `S`.  A presented sphere
is of this kind (`Knot.IsPresentedSphere.exists_sides`).

A curve `j` *crosses* `S` at the parameter `t₀` (`Knot.CrossesAt S j t₀`) when, in a smooth
chart `κ` that flattens `S` to the plane `x = 0`, its velocity at `t₀` has nonzero first
coordinate.  The curve then changes side at `t₀` (`Knot.exists_switch_of_chart`,
`Knot.CrossesAt.exists_switch`).  It follows that a curve which crosses `S` at `t₀` and does not
meet `S` again on a parameter interval around `t₀` has the two ends of the interval on different
sides (`Knot.CrossesAt.mem_sides`); in particular the two ends cannot be joined off `S`
(`Knot.IsPresentedSphere.false_of_crossesAt`), and a closed curve cannot cross a presented
sphere exactly once.

For a curve with a framed chart the two arcs `cos t < 0` and `cos t > 0` lie on the two sides,
namely on the sides of the two half-spaces of the chart (`Knot.IsFramedChart.forall_mem_sides`,
`Knot.IsPresentedSphere.exists_sides_of_isFramedChart`).
-/

open Set Metric Topology
open scoped ContDiff

namespace Knot

/-- A real function that vanishes at `t₀` and has nonzero derivative there changes sign at
`t₀`. -/
theorem exists_forall_neg_pos_of_hasDerivAt {f : ℝ → ℝ} {d t₀ : ℝ} (hf : HasDerivAt f d t₀)
    (h0 : f t₀ = 0) (hd : d ≠ 0) :
    ∃ ε > 0, ((∀ t ∈ Ioo (t₀ - ε) t₀, f t < 0) ∧ ∀ t ∈ Ioo t₀ (t₀ + ε), 0 < f t) ∨
      ((∀ t ∈ Ioo (t₀ - ε) t₀, 0 < f t) ∧ ∀ t ∈ Ioo t₀ (t₀ + ε), f t < 0) := by
  -- the case of a positive derivative
  have key : ∀ {g : ℝ → ℝ} {e : ℝ}, HasDerivAt g e t₀ → g t₀ = 0 → 0 < e →
      ∃ ε > 0, (∀ t ∈ Ioo (t₀ - ε) t₀, g t < 0) ∧ ∀ t ∈ Ioo t₀ (t₀ + ε), 0 < g t := by
    intro g e hg hg0 he
    have hslope : ∀ᶠ t in 𝓝[≠] t₀, 0 < slope g t₀ t :=
      (hasDerivAt_iff_tendsto_slope.1 hg).eventually (lt_mem_nhds he)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope
    obtain ⟨ε, hε, h⟩ := hslope
    refine ⟨ε, hε, fun t ht => ?_, fun t ht => ?_⟩
    · have hdist : dist t t₀ < ε := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      have h1 := h hdist (ne_of_lt ht.2)
      rw [slope_def_field, hg0, sub_zero] at h1
      have hneg : t - t₀ < 0 := by linarith [ht.2]
      by_contra hnot
      exact absurd h1 (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (not_lt.1 hnot) hneg.le))
    · have hdist : dist t t₀ < ε := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      have h1 := h hdist (ne_of_gt ht.1)
      rw [slope_def_field, hg0, sub_zero] at h1
      have hpos : 0 < t - t₀ := by linarith [ht.1]
      exact (div_pos_iff_of_pos_right hpos).1 h1
  rcases lt_or_gt_of_ne hd with hd | hd
  · obtain ⟨ε, hε, h1, h2⟩ := key (g := fun t => -f t) hf.fun_neg (by simp [h0]) (neg_pos.2 hd)
    exact ⟨ε, hε, Or.inr ⟨fun t ht => neg_neg_iff_pos.1 (h1 t ht), fun t ht => neg_pos.1 (h2 t ht)⟩⟩
  · obtain ⟨ε, hε, h1, h2⟩ := key hf h0 hd
    exact ⟨ε, hε, Or.inl ⟨h1, h2⟩⟩

section Crossing

variable {S A B Z : Set (EuclideanSpace ℝ (Fin 3))}
  {κ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {c v : EuclideanSpace ℝ (Fin 3)} {j : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}

/-- **A crossing, read in the chart.**  Let `κ` be a smooth injective map of `ℝ³` with positive
Jacobian determinant, and let the curve `j` pass at the parameter `t₀` through the image `κ c`
of a point `c` of the plane `x = 0`, with velocity the image under the derivative of `κ` of a
vector `v` whose first coordinate is not zero.  Then near `t₀` the curve is the image under `κ`
of a curve `g` whose first coordinate changes sign at `t₀`. -/
theorem exists_lift_of_chart (hκ : ContDiff ℝ ∞ κ) (hκi : Function.Injective κ)
    (hκd : ∀ x, 0 < (fderiv ℝ κ x).det) (hc : κ c = j t₀) (hc0 : c 0 = 0)
    (hv : fderiv ℝ κ c v = deriv j t₀) (hv0 : v 0 ≠ 0) :
    ∃ ε > 0, ∃ g : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), j t = κ (g t)) ∧
      (((∀ t ∈ Ioo (t₀ - ε) t₀, g t 0 < 0) ∧ ∀ t ∈ Ioo t₀ (t₀ + ε), 0 < g t 0) ∨
        ((∀ t ∈ Ioo (t₀ - ε) t₀, 0 < g t 0) ∧ ∀ t ∈ Ioo t₀ (t₀ + ε), g t 0 < 0)) := by
  have hdet : ∀ x, (fderiv ℝ κ x).det ≠ 0 := fun x => (hκd x).ne'
  -- the velocity of `j` at `t₀` does not vanish, so `j` is differentiable there
  have hvne : v ≠ 0 := by
    intro h
    rw [h] at hv0
    exact hv0 rfl
  have hd : deriv j t₀ ≠ 0 := by
    have h1 : (fderiv ℝ κ c).toContinuousLinearEquivOfDetNeZero (hdet c) v = deriv j t₀ := by
      rw [← hv]
      rfl
    rw [← h1]
    exact ((fderiv ℝ κ c).toContinuousLinearEquivOfDetNeZero (hdet c)).map_ne_zero_iff.2 hvne
  have hj : HasDerivAt j (deriv j t₀) t₀ := (differentiableAt_of_deriv_ne_zero hd).hasDerivAt
  -- the inverse chart
  have hσκ : ∀ x, Function.invFun κ (κ x) = x := Function.leftInverse_invFun hκi
  have hσs : ContDiffAt ℝ ∞ (Function.invFun κ) (j t₀) :=
    hc ▸ SmoothPush.contDiffAt_invFun hκ hκi hdet c
  have hσd : HasFDerivAt (Function.invFun κ) (fderiv ℝ (Function.invFun κ) (j t₀)) (j t₀) :=
    (hσs.differentiableAt (by simp)).hasFDerivAt
  have hg : HasDerivAt (fun t => Function.invFun κ (j t))
      (fderiv ℝ (Function.invFun κ) (j t₀) (deriv j t₀)) t₀ := hσd.comp_hasDerivAt t₀ hj
  -- the velocity of the lift is `v`
  have hchain : fderiv ℝ (Function.invFun κ) (j t₀) (deriv j t₀) = v := by
    have h2 : HasFDerivAt (Function.invFun κ) (fderiv ℝ (Function.invFun κ) (j t₀)) (κ c) := by
      rw [hc]
      exact hσd
    have h1 : HasFDerivAt (fun x => Function.invFun κ (κ x))
        ((fderiv ℝ (Function.invFun κ) (j t₀)).comp (fderiv ℝ κ c)) c :=
      h2.comp c ((hκ.differentiable (by simp)) c).hasFDerivAt
    have h3 : HasFDerivAt (fun x => Function.invFun κ (κ x))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) c := by
      have h4 : (fun x => Function.invFun κ (κ x)) = id := funext hσκ
      rw [h4]
      exact hasFDerivAt_id c
    have h5 := congrArg
      (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v) (h1.unique h3)
    rw [← hv]
    simpa using h5
  rw [hchain] at hg
  -- its first coordinate changes sign
  have hf : HasDerivAt (fun t => Function.invFun κ (j t) 0) (v 0) t₀ :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t₀ hg
  have hf0 : Function.invFun κ (j t₀) 0 = 0 := by
    rw [← hc, hσκ]
    exact hc0
  obtain ⟨ε₁, hε₁, hsign⟩ := exists_forall_neg_pos_of_hasDerivAt hf hf0 hv0
  -- near `t₀` the curve stays in the image of the chart
  have hrange : ∀ᶠ t in 𝓝 t₀, j t ∈ range κ :=
    hj.continuousAt.eventually
      ((SmoothPush.isOpenMap_of_det_ne_zero hκ hdet).isOpen_range.mem_nhds ⟨c, hc⟩)
  obtain ⟨ε₂, hε₂, hr⟩ := Metric.eventually_nhds_iff.1 hrange
  have hm₁ : min ε₁ ε₂ ≤ ε₁ := min_le_left _ _
  have hm₂ : min ε₁ ε₂ ≤ ε₂ := min_le_right _ _
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t => Function.invFun κ (j t), fun t ht => ?_, ?_⟩
  · have hdist : dist t t₀ < ε₂ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    obtain ⟨x, hx⟩ := hr hdist
    show j t = κ (Function.invFun κ (j t))
    rw [← hx, hσκ]
  · rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨fun t ht => h1 t ⟨by linarith [ht.1], ht.2⟩,
        fun t ht => h2 t ⟨ht.1, by linarith [ht.2]⟩⟩
    · exact Or.inr ⟨fun t ht => h1 t ⟨by linarith [ht.1], ht.2⟩,
        fun t ht => h2 t ⟨ht.1, by linarith [ht.2]⟩⟩

/-- **A crossing changes side.**  Let the complement of `S` be the union of two disjoint open
sets `A` and `B` whose closures contain `S`, and let `κ` be a smooth injective map of `ℝ³` with
positive Jacobian determinant under which `S` corresponds to the plane `x = 0`.  If the curve
`j` passes at `t₀` through the image of a point `c` of that plane, with velocity the image under
the derivative of `κ` of a vector whose first coordinate is not zero, then just before `t₀` the
curve is on one side and just after `t₀` on the other. -/
theorem exists_switch_of_chart (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hABS : A ∪ B = Sᶜ) (hSA : S ⊆ closure A) (hSB : S ⊆ closure B) (hκ : ContDiff ℝ ∞ κ)
    (hκi : Function.Injective κ) (hκd : ∀ x, 0 < (fderiv ℝ κ x).det)
    (hκS : ∀ x, κ x ∈ S ↔ x 0 = 0) (hc : κ c = j t₀) (hc0 : c 0 = 0)
    (hv : fderiv ℝ κ c v = deriv j t₀) (hv0 : v 0 ≠ 0) :
    ∃ ε > 0, ((∀ t ∈ Ioo (t₀ - ε) t₀, j t ∈ A) ∧ ∀ t ∈ Ioo t₀ (t₀ + ε), j t ∈ B) ∨
      ((∀ t ∈ Ioo (t₀ - ε) t₀, j t ∈ B) ∧ ∀ t ∈ Ioo t₀ (t₀ + ε), j t ∈ A) := by
  obtain ⟨ε, hε, g, hg, hsign⟩ := exists_lift_of_chart hκ hκi hκd hc hc0 hv hv0
  have hleft : ∀ t ∈ Ioo (t₀ - ε) t₀, t ∈ Ioo (t₀ - ε) (t₀ + ε) :=
    fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  have hright : ∀ t ∈ Ioo t₀ (t₀ + ε), t ∈ Ioo (t₀ - ε) (t₀ + ε) :=
    fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hneg : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), g t 0 < 0 →
      j t ∈ κ '' {x : EuclideanSpace ℝ (Fin 3) | x 0 < 0} :=
    fun t ht h => ⟨g t, h, (hg t ht).symm⟩
  have hpos : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), 0 < g t 0 →
      j t ∈ κ '' {x : EuclideanSpace ℝ (Fin 3) | 0 < x 0} :=
    fun t ht h => ⟨g t, h, (hg t ht).symm⟩
  refine ⟨ε, hε, ?_⟩
  rcases image_halfSpaces_subset_sides hA hB hAB hABS hSA hSB hκ.continuous
      (SmoothPush.isOpenMap_of_det_ne_zero hκ fun x => (hκd x).ne') hκS with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hsign with ⟨s1, s2⟩ | ⟨s1, s2⟩
  · exact Or.inl ⟨fun t ht => h1 (hneg t (hleft t ht) (s1 t ht)),
      fun t ht => h2 (hpos t (hright t ht) (s2 t ht))⟩
  · exact Or.inr ⟨fun t ht => h2 (hpos t (hleft t ht) (s1 t ht)),
      fun t ht => h1 (hneg t (hright t ht) (s2 t ht))⟩
  · exact Or.inr ⟨fun t ht => h1 (hneg t (hleft t ht) (s1 t ht)),
      fun t ht => h2 (hpos t (hright t ht) (s2 t ht))⟩
  · exact Or.inl ⟨fun t ht => h2 (hpos t (hleft t ht) (s1 t ht)),
      fun t ht => h1 (hneg t (hright t ht) (s2 t ht))⟩

/-- **The two ends of a stretch with one crossing are on different sides.**  Let the complement
of `S` be the union of two disjoint open sets `A` and `B` whose closures contain `S`, and let
the curve `j` cross `S` at the parameter `t₀`, in a chart `κ` as in
`Knot.exists_switch_of_chart`.  If `j` does not meet `S` at any other parameter of the interval
`[u, w]` around `t₀`, then `j u` and `j w` are on different sides. -/
theorem mem_sides_of_crossing (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hABS : A ∪ B = Sᶜ) (hSA : S ⊆ closure A) (hSB : S ⊆ closure B) (hκ : ContDiff ℝ ∞ κ)
    (hκi : Function.Injective κ) (hκd : ∀ x, 0 < (fderiv ℝ κ x).det)
    (hκS : ∀ x, κ x ∈ S ↔ x 0 = 0) (hc : κ c = j t₀) (hc0 : c 0 = 0)
    (hv : fderiv ℝ κ c v = deriv j t₀) (hv0 : v 0 ≠ 0) {u w : ℝ} (hu : u < t₀) (hw : t₀ < w)
    (hj : ContinuousOn j (Icc u w)) (hjS : ∀ t ∈ Icc u w, j t ∈ S → t = t₀) :
    (j u ∈ A ∧ j w ∈ B) ∨ (j u ∈ B ∧ j w ∈ A) := by
  obtain ⟨ε, hε, hsw⟩ := exists_switch_of_chart hA hB hAB hABS hSA hSB hκ hκi hκd hκS hc hc0 hv hv0
  -- parameters just before and just after the crossing
  obtain ⟨δ, hδ0, hδε, hδu, hδw⟩ : ∃ δ, 0 < δ ∧ δ < ε ∧ u < t₀ - δ ∧ t₀ + δ < w := by
    have e1 : min (ε / 2) (min ((t₀ - u) / 2) ((w - t₀) / 2)) ≤ ε / 2 := min_le_left _ _
    have e2 : min (ε / 2) (min ((t₀ - u) / 2) ((w - t₀) / 2)) ≤ (t₀ - u) / 2 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have e3 : min (ε / 2) (min ((t₀ - u) / 2) ((w - t₀) / 2)) ≤ (w - t₀) / 2 :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    refine ⟨min (ε / 2) (min ((t₀ - u) / 2) ((w - t₀) / 2)),
      lt_min (by linarith) (lt_min (by linarith) (by linarith)), ?_, ?_, ?_⟩ <;> linarith
  have hp : t₀ - δ ∈ Ioo (t₀ - ε) t₀ := ⟨by linarith, by linarith⟩
  have hq : t₀ + δ ∈ Ioo t₀ (t₀ + ε) := ⟨by linarith, by linarith⟩
  -- the two stretches off the crossing lie in the complement of `S`
  have h1 : IsPreconnected (j '' Icc u (t₀ - δ)) :=
    isPreconnected_Icc.image _ (hj.mono (Icc_subset_Icc le_rfl (by linarith)))
  have h2 : IsPreconnected (j '' Icc (t₀ + δ) w) :=
    isPreconnected_Icc.image _ (hj.mono (Icc_subset_Icc (by linarith) le_rfl))
  have h1S : j '' Icc u (t₀ - δ) ⊆ Sᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hts
    have := hjS t ⟨ht.1, by linarith [ht.2]⟩ hts
    linarith [ht.2]
  have h2S : j '' Icc (t₀ + δ) w ⊆ Sᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hts
    have := hjS t ⟨by linarith [ht.1], ht.2⟩ hts
    linarith [ht.1]
  have hu1 : j u ∈ j '' Icc u (t₀ - δ) := ⟨u, left_mem_Icc.2 hδu.le, rfl⟩
  have hp1 : j (t₀ - δ) ∈ j '' Icc u (t₀ - δ) := ⟨t₀ - δ, right_mem_Icc.2 hδu.le, rfl⟩
  have hq2 : j (t₀ + δ) ∈ j '' Icc (t₀ + δ) w := ⟨t₀ + δ, left_mem_Icc.2 hδw.le, rfl⟩
  have hw2 : j w ∈ j '' Icc (t₀ + δ) w := ⟨w, right_mem_Icc.2 hδw.le, rfl⟩
  -- the argument for either order of the two sides
  have key : ∀ U V : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U → IsOpen V → Disjoint U V →
      U ∪ V = Sᶜ → j (t₀ - δ) ∈ U → j (t₀ + δ) ∈ V → j u ∈ U ∧ j w ∈ V := by
    intro U V hU hV hUV hUVS hpU hqV
    exact ⟨h1.subset_left_of_subset_union hU hV hUV (hUVS ▸ h1S) ⟨_, hp1, hpU⟩ hu1,
      h2.subset_right_of_subset_union hU hV hUV (hUVS ▸ h2S) ⟨_, hq2, hqV⟩ hw2⟩
  rcases hsw with ⟨s1, s2⟩ | ⟨s1, s2⟩
  · exact Or.inl (key A B hA hB hAB hABS (s1 _ hp) (s2 _ hq))
  · exact Or.inr (key B A hB hA hAB.symm (by rw [union_comm]; exact hABS) (s1 _ hp) (s2 _ hq))

/-- **A single crossing separates.**  Let the complement of `S` be the union of two disjoint
open sets whose closures contain `S`, and let the curve `j` cross `S` at the parameter `t₀`, in
a chart `κ` as in `Knot.exists_switch_of_chart`.  If `j` does not meet `S` at any other
parameter of the interval `[u, w]` around `t₀`, then no preconnected set that misses `S`
contains both `j u` and `j w`. -/
theorem false_of_crossing_of_sides (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hABS : A ∪ B = Sᶜ) (hSA : S ⊆ closure A) (hSB : S ⊆ closure B) (hκ : ContDiff ℝ ∞ κ)
    (hκi : Function.Injective κ) (hκd : ∀ x, 0 < (fderiv ℝ κ x).det)
    (hκS : ∀ x, κ x ∈ S ↔ x 0 = 0) (hc : κ c = j t₀) (hc0 : c 0 = 0)
    (hv : fderiv ℝ κ c v = deriv j t₀) (hv0 : v 0 ≠ 0) {u w : ℝ} (hu : u < t₀) (hw : t₀ < w)
    (hj : ContinuousOn j (Icc u w)) (hjS : ∀ t ∈ Icc u w, j t ∈ S → t = t₀)
    (hZ : IsPreconnected Z) (hZS : Disjoint Z S) (huZ : j u ∈ Z) (hwZ : j w ∈ Z) : False := by
  have hZS' : Z ⊆ A ∪ B := by
    rw [hABS]
    exact fun x hx hxS => Set.disjoint_left.1 hZS hx hxS
  rcases mem_sides_of_crossing hA hB hAB hABS hSA hSB hκ hκi hκd hκS hc hc0 hv hv0 hu hw hj hjS
    with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hZ.subset_or_subset hA hB hAB hZS' with hZA | hZB
  · exact Set.disjoint_left.1 hAB (hZA hwZ) h2
  · exact Set.disjoint_left.1 hAB h1 (hZB huZ)
  · exact Set.disjoint_left.1 hAB (hZA huZ) h1
  · exact Set.disjoint_left.1 hAB h2 (hZB hwZ)

/-- **A single crossing of a presented sphere separates.**  Let the curve `j` cross the
presented sphere `S` at the parameter `t₀`: in a smooth injective chart `κ` with positive
Jacobian determinant that flattens `S` to the plane `x = 0`, the curve passes through the image
of a point `c` of the plane with velocity the image of a vector whose first coordinate is not
zero.  If `j` does not meet `S` at any other parameter of the interval `[u, w]` around `t₀`,
then no preconnected set that misses `S` contains both `j u` and `j w`.  In particular a closed
curve cannot cross a presented sphere exactly once. -/
theorem IsPresentedSphere.false_of_crossing (hS : IsPresentedSphere S) (hκ : ContDiff ℝ ∞ κ)
    (hκi : Function.Injective κ) (hκd : ∀ x, 0 < (fderiv ℝ κ x).det)
    (hκS : ∀ x, κ x ∈ S ↔ x 0 = 0) (hc : κ c = j t₀) (hc0 : c 0 = 0)
    (hv : fderiv ℝ κ c v = deriv j t₀) (hv0 : v 0 ≠ 0) {u w : ℝ} (hu : u < t₀) (hw : t₀ < w)
    (hj : ContinuousOn j (Icc u w)) (hjS : ∀ t ∈ Icc u w, j t ∈ S → t = t₀)
    (hZ : IsPreconnected Z) (hZS : Disjoint Z S) (huZ : j u ∈ Z) (hwZ : j w ∈ Z) : False := by
  obtain ⟨A, B, hA, hB, -, -, hAB, hABS, hcA, hcB, -⟩ := hS.exists_sides
  exact false_of_crossing_of_sides hA hB hAB hABS (hcA ▸ subset_union_right)
    (hcB ▸ subset_union_right) hκ hκi hκd hκS hc hc0 hv hv0 hu hw hj hjS hZ hZS huZ hwZ

end Crossing

/-! ### Curves that cross in the sense of `Knot.CrossesAt` -/

section CrossesAt

variable {S A B Z : Set (EuclideanSpace ℝ (Fin 3))} {j : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}

/-- A curve that crosses a set at a parameter has nonzero velocity there. -/
theorem CrossesAt.deriv_ne_zero (h : CrossesAt S j t₀) : deriv j t₀ ≠ 0 := by
  obtain ⟨κ, c, v, hκ, -, -, hv, hv0⟩ := h
  have hvne : v ≠ 0 := by
    intro h0
    rw [h0] at hv0
    exact hv0 rfl
  have h1 : (fderiv ℝ κ c).toContinuousLinearEquivOfDetNeZero (hκ.det_pos c).ne' v =
      deriv j t₀ := by
    rw [← hv]
    rfl
  rw [← h1]
  exact ((fderiv ℝ κ c).toContinuousLinearEquivOfDetNeZero
    (hκ.det_pos c).ne').map_ne_zero_iff.2 hvne

/-- A curve that crosses a set at a parameter is differentiable there. -/
theorem CrossesAt.differentiableAt (h : CrossesAt S j t₀) : DifferentiableAt ℝ j t₀ :=
  differentiableAt_of_deriv_ne_zero h.deriv_ne_zero

/-- **A crossing changes side.**  Let the complement of `S` be the union of two disjoint open
sets `A` and `B` whose closures contain `S`.  A curve that crosses `S` at `t₀` is on one side
just before `t₀` and on the other side just after `t₀`. -/
theorem CrossesAt.exists_switch (h : CrossesAt S j t₀) (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hABS : A ∪ B = Sᶜ) (hSA : S ⊆ closure A) (hSB : S ⊆ closure B) :
    ∃ ε > 0, ((∀ t ∈ Ioo (t₀ - ε) t₀, j t ∈ A) ∧ ∀ t ∈ Ioo t₀ (t₀ + ε), j t ∈ B) ∨
      ((∀ t ∈ Ioo (t₀ - ε) t₀, j t ∈ B) ∧ ∀ t ∈ Ioo t₀ (t₀ + ε), j t ∈ A) := by
  obtain ⟨κ, c, v, hκ, hc0, hc, hv, hv0⟩ := h
  exact exists_switch_of_chart hA hB hAB hABS hSA hSB hκ.contDiff hκ.injective hκ.det_pos
    hκ.mem_iff hc hc0 hv hv0

/-- **The two ends of a stretch with one crossing are on different sides.**  Let the complement
of `S` be the union of two disjoint open sets `A` and `B` whose closures contain `S`, and let
the curve `j` cross `S` at `t₀`.  If `j` does not meet `S` at any other parameter of the
interval `[u, w]` around `t₀`, then `j u` and `j w` are on different sides. -/
theorem CrossesAt.mem_sides (h : CrossesAt S j t₀) (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hABS : A ∪ B = Sᶜ) (hSA : S ⊆ closure A) (hSB : S ⊆ closure B)
    {u w : ℝ} (hu : u < t₀) (hw : t₀ < w) (hj : ContinuousOn j (Icc u w))
    (hjS : ∀ t ∈ Icc u w, j t ∈ S → t = t₀) :
    (j u ∈ A ∧ j w ∈ B) ∨ (j u ∈ B ∧ j w ∈ A) := by
  obtain ⟨κ, c, v, hκ, hc0, hc, hv, hv0⟩ := h
  exact mem_sides_of_crossing hA hB hAB hABS hSA hSB hκ.contDiff hκ.injective hκ.det_pos
    hκ.mem_iff hc hc0 hv hv0 hu hw hj hjS

/-- **A single crossing of a presented sphere separates.**  Let the curve `j` cross the
presented sphere `S` at `t₀` and meet `S` at no other parameter of the interval `[u, w]` around
`t₀`.  Then no preconnected set that misses `S` contains both `j u` and `j w`. -/
theorem IsPresentedSphere.false_of_crossesAt (hS : IsPresentedSphere S) (h : CrossesAt S j t₀)
    {u w : ℝ} (hu : u < t₀) (hw : t₀ < w) (hj : ContinuousOn j (Icc u w))
    (hjS : ∀ t ∈ Icc u w, j t ∈ S → t = t₀) (hZ : IsPreconnected Z) (hZS : Disjoint Z S)
    (huZ : j u ∈ Z) (hwZ : j w ∈ Z) : False := by
  obtain ⟨κ, c, v, hκ, hc0, hc, hv, hv0⟩ := h
  exact hS.false_of_crossing hκ.contDiff hκ.injective hκ.det_pos hκ.mem_iff hc hc0 hv hv0 hu hw
    hj hjS hZ hZS huZ hwZ

end CrossesAt

/-! ### The two arcs of a curve with a framed chart -/

/-- Every parameter at which the cosine is negative lies in an open interval on which the
cosine is negative and which contains a parameter at which the cosine is as small as we
please. -/
theorem exists_Ioo_cos_neg {t η : ℝ} (ht : Real.cos t < 0) (hη : 0 < η) :
    ∃ a b s, t ∈ Ioo a b ∧ s ∈ Ioo a b ∧ (∀ r ∈ Ioo a b, Real.cos r < 0) ∧
      |Real.cos s| < η := by
  have hπ := Real.pi_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  -- the number of full turns before `t`, counted from `π / 2`
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℤ, (m : ℝ) * (2 * Real.pi) ≤ t - Real.pi / 2 ∧
      t - Real.pi / 2 < ((m : ℝ) + 1) * (2 * Real.pi) := by
    refine ⟨⌊(t - Real.pi / 2) / (2 * Real.pi)⌋, ?_, ?_⟩
    · have h := Int.floor_le ((t - Real.pi / 2) / (2 * Real.pi))
      rwa [le_div_iff₀ h2π] at h
    · have h := Int.lt_floor_add_one ((t - Real.pi / 2) / (2 * Real.pi))
      rwa [div_lt_iff₀ h2π] at h
  have hcos : ∀ r : ℝ, Real.cos (r - m * (2 * Real.pi)) = Real.cos r :=
    fun r => Real.cos_sub_int_mul_two_pi r m
  have hx1 : Real.pi / 2 < t - m * (2 * Real.pi) := by
    rcases (show Real.pi / 2 ≤ t - m * (2 * Real.pi) by linarith).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : Real.cos (t - m * (2 * Real.pi)) = 0 := by
        rw [← h]
        exact Real.cos_pi_div_two
      rw [hcos] at h0
      linarith
  have hx2 : t - m * (2 * Real.pi) < 3 * Real.pi / 2 := by
    by_contra hnot
    have hnot := not_lt.1 hnot
    have h1 : 0 ≤ Real.cos (t - m * (2 * Real.pi) - 2 * Real.pi) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    rw [Real.cos_sub_two_pi, hcos] at h1
    linarith
  -- a parameter just after the zero of the cosine
  have hδ0 : 0 < min (η / 2) 1 := lt_min (by linarith) one_pos
  have hδη : min (η / 2) 1 < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ1 : min (η / 2) 1 ≤ 1 := min_le_right _ _
  have hδπ : min (η / 2) 1 < Real.pi := by linarith [Real.two_le_pi]
  refine ⟨Real.pi / 2 + m * (2 * Real.pi), 3 * Real.pi / 2 + m * (2 * Real.pi),
    min (η / 2) 1 + Real.pi / 2 + m * (2 * Real.pi), ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, fun r hr => ?_, ?_⟩
  · rw [← hcos r]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hr.1]) (by linarith [hr.2])
  · rw [Real.cos_add_int_mul_two_pi, Real.cos_add_pi_div_two, abs_neg,
      abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ)]
    exact lt_trans (Real.sin_lt hδ0) hδη

/-- Every parameter at which the cosine is positive lies in an open interval on which the
cosine is positive and which contains a parameter at which the cosine is as small as we
please. -/
theorem exists_Ioo_cos_pos {t η : ℝ} (ht : 0 < Real.cos t) (hη : 0 < η) :
    ∃ a b s, t ∈ Ioo a b ∧ s ∈ Ioo a b ∧ (∀ r ∈ Ioo a b, 0 < Real.cos r) ∧
      |Real.cos s| < η := by
  obtain ⟨a, b, s, hta, hsa, hneg, hs⟩ :=
    exists_Ioo_cos_neg (t := t + Real.pi) (by rw [Real.cos_add_pi]; linarith) hη
  refine ⟨a - Real.pi, b - Real.pi, s - Real.pi, ⟨by linarith [hta.1], by linarith [hta.2]⟩,
    ⟨by linarith [hsa.1], by linarith [hsa.2]⟩, fun r hr => ?_, ?_⟩
  · have h := hneg (r + Real.pi) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rw [Real.cos_add_pi] at h
    linarith
  · rw [Real.cos_sub_pi, abs_neg]
    exact hs

section FramedChart

variable {S A B : Set (EuclideanSpace ℝ (Fin 3))} {j : ℝ → EuclideanSpace ℝ (Fin 3)}
  {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- Let the complement of `S` be the union of two disjoint open sets `A` and `B`, and let `τ` be
a framed chart of the continuous curve `j` at `S` that sends the half-space `x < 0` into `A` and
the half-space `x > 0` into `B`.  Then the arc `cos t < 0` of `j` lies in `A` and the arc
`cos t > 0` lies in `B`. -/
theorem IsFramedChart.forall_mem_of_image_subset (h : IsFramedChart S j τ) (hj : Continuous j)
    (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B) (hABS : A ∪ B = Sᶜ)
    (h1 : τ '' {x | x 0 < 0} ⊆ A) (h2 : τ '' {x | 0 < x 0} ⊆ B) :
    (∀ t, Real.cos t < 0 → j t ∈ A) ∧ ∀ t, 0 < Real.cos t → j t ∈ B := by
  obtain ⟨-, -, -, -, ⟨η, hη, hjτ⟩, hjS⟩ := h
  constructor
  · intro t ht
    obtain ⟨a, b, s, hta, hsa, hneg, hs⟩ := exists_Ioo_cos_neg ht hη
    have hpre : IsPreconnected (j '' Ioo a b) := isPreconnected_Ioo.image _ hj.continuousOn
    have hsub : j '' Ioo a b ⊆ A ∪ B := by
      rw [hABS]
      rintro _ ⟨r, hr, rfl⟩ hrS
      have h0 := hjS r hrS
      linarith [hneg r hr]
    have hsA : j s ∈ A := by
      rw [hjτ s hs]
      exact h1 ⟨unknotCurve s, hneg s hsa, rfl⟩
    exact hpre.subset_left_of_subset_union hA hB hAB hsub ⟨_, ⟨s, hsa, rfl⟩, hsA⟩ ⟨t, hta, rfl⟩
  · intro t ht
    obtain ⟨a, b, s, hta, hsa, hpos, hs⟩ := exists_Ioo_cos_pos ht hη
    have hpre : IsPreconnected (j '' Ioo a b) := isPreconnected_Ioo.image _ hj.continuousOn
    have hsub : j '' Ioo a b ⊆ A ∪ B := by
      rw [hABS]
      rintro _ ⟨r, hr, rfl⟩ hrS
      have h0 := hjS r hrS
      linarith [hpos r hr]
    have hsB : j s ∈ B := by
      rw [hjτ s hs]
      exact h2 ⟨unknotCurve s, hpos s hsa, rfl⟩
    exact hpre.subset_right_of_subset_union hA hB hAB hsub ⟨_, ⟨s, hsa, rfl⟩, hsB⟩ ⟨t, hta, rfl⟩

/-- **The two arcs of a curve with a framed chart lie on the two sides.**  Let the complement of
`S` be the union of two disjoint open sets `A` and `B` whose closures contain `S`, and let `τ`
be a framed chart of the continuous curve `j` at `S`.  Then the arc `cos t < 0` of `j` lies on
the side of the image of the half-space `x < 0`, the arc `cos t > 0` lies on the side of the
image of the half-space `x > 0`, and these two sides are different. -/
theorem IsFramedChart.forall_mem_sides (h : IsFramedChart S j τ) (hj : Continuous j)
    (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B) (hABS : A ∪ B = Sᶜ)
    (hSA : S ⊆ closure A) (hSB : S ⊆ closure B) :
    (τ '' {x | x 0 < 0} ⊆ A ∧ τ '' {x | 0 < x 0} ⊆ B ∧ (∀ t, Real.cos t < 0 → j t ∈ A) ∧
        ∀ t, 0 < Real.cos t → j t ∈ B) ∨
      (τ '' {x | x 0 < 0} ⊆ B ∧ τ '' {x | 0 < x 0} ⊆ A ∧ (∀ t, Real.cos t < 0 → j t ∈ B) ∧
        ∀ t, 0 < Real.cos t → j t ∈ A) := by
  have hτo : IsOpenMap τ := SmoothPush.isOpenMap_of_det_ne_zero h.1 fun x => (h.2.2.1 x).ne'
  rcases image_halfSpaces_subset_sides hA hB hAB hABS hSA hSB h.1.continuous hτo h.2.2.2.1 with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2, h.forall_mem_of_image_subset hj hA hB hAB hABS h1 h2⟩
  · exact Or.inr ⟨h1, h2, h.forall_mem_of_image_subset hj hB hA hAB.symm
      (by rw [union_comm]; exact hABS) h1 h2⟩

/-- **The sides of a presented sphere along a curve with a framed chart.**  Let `τ` be a framed
chart of the continuous curve `j` at the presented sphere `S`.  Then the two sides of `S` can be
named `A` and `B` so that `A` contains the image of the half-space `x < 0` and the arc
`cos t < 0` of `j`, and `B` contains the image of the half-space `x > 0` and the arc
`cos t > 0` of `j`. -/
theorem IsPresentedSphere.exists_sides_of_isFramedChart (hS : IsPresentedSphere S)
    (h : IsFramedChart S j τ) (hj : Continuous j) :
    ∃ A B : Set (EuclideanSpace ℝ (Fin 3)), IsOpen A ∧ IsOpen B ∧ IsConnected A ∧
      IsConnected B ∧ Disjoint A B ∧ A ∪ B = Sᶜ ∧ closure A = A ∪ S ∧ closure B = B ∪ S ∧
      τ '' {x | x 0 < 0} ⊆ A ∧ τ '' {x | 0 < x 0} ⊆ B ∧ (∀ t, Real.cos t < 0 → j t ∈ A) ∧
      ∀ t, 0 < Real.cos t → j t ∈ B := by
  obtain ⟨A, B, hA, hB, hAc, hBc, hAB, hABS, hcA, hcB, -⟩ := hS.exists_sides
  rcases h.forall_mem_sides hj hA hB hAB hABS (hcA ▸ subset_union_right)
    (hcB ▸ subset_union_right) with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact ⟨A, B, hA, hB, hAc, hBc, hAB, hABS, hcA, hcB, h1, h2, h3, h4⟩
  · exact ⟨B, A, hB, hA, hBc, hAc, hAB.symm, by rw [union_comm]; exact hABS, hcB, hcA, h1, h2,
      h3, h4⟩

end FramedChart

end Knot
