/-
The wound circles of the small translates as arcs in the dual bands.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Domains
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.SmallTranslates
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Windings

/-!
# A wound circle as an arc

In the outer half of its dual band a wound translate is the graph of its wound angle, at the
angle on the upper circle of the translate before the twist.  The start of each tip radius is in
the region of the basepoint for all circles of a winding: it is outside the bands of the upper
circles and outside the windings, and the translates of the dual circles stay above it.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate.disjoint_family`: no circles off the
  bands.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate.mem_component_start`: the starts.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate.isWoundArc`: the arc.
* `FloerTheory.TorsionNonvanishing.WindFrame.eventually_exists_isWoundArc`: all wound circles of
  the translates by small heights with small slopes are arcs.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand bandDeriv)

namespace WindFrame.IsSmallTranslate

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {d k : ℕ} {F : WindFrame X d k}
  {A : Finset (Fin k)} {n : ℤ} {h : Fin d → ℝ → ℝ} (hh : F.IsSmallTranslate n h) {i : Fin k}

include hh

/-- **Off the bands there are no circles of a winding**, if its dual circles stay above their
lowest height. -/
theorem disjoint_family (hlow : ∀ j ∉ A, ∀ s, -9 / 10 < h (F.idx j) s) {C : Set X}
    (hb : ∀ j (p : ℝ × ℝ), |p.2| < 1 → F.band j p ∉ C)
    (hd : ∀ j (p : ℝ × ℝ), |p.2| < 39 / 40 → F.dual j p ∉ C) :
    Disjoint C (circleSet (F.family A n h)) := by
  refine disjoint_left.2 fun p hp hp' => ?_
  obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hp'
  set q : ℝ × ℝ := (Complex.arg u, h j (Complex.arg u))
  have hu : F.family A n h j u = F.windBand A n j q := rfl
  rw [hu] at hp
  by_cases hj : j ∈ range F.idx
  · obtain ⟨a, rfl⟩ := hj
    by_cases ha : a ∈ A
    · rw [F.windBand_of_mem n ha, comp_apply] at hp
      by_cases hq : ∀ r : ℝ × ℝ, |r.2| < 19 / 20 → F.dual a r ≠ F.band (F.idx a) q
      · rw [F.twist_eq_self n a hq] at hp
        exact hb _ q (hh.abs_lt _ _) hp
      · push Not at hq
        obtain ⟨r, hr, he⟩ := hq
        rw [← he, F.twist_dual n a (hr.trans (by norm_num))] at hp
        exact hd a (r.1 + turnShift n r.2, r.2) (hr.trans (by norm_num)) hp
    · rw [F.windBand_of_notMem n ha] at hp
      have h₁ := hlow a ha (Complex.arg u)
      have h₂ := _root_.abs_lt.1 (hh.abs_lt (F.idx a) (Complex.arg u))
      exact hd a (q.1, 1 / 4 * q.2 + -3 / 4)
        (_root_.abs_lt.2 ⟨by simp only [q]; linarith, by simp only [q]; linarith⟩) hp
  · rw [F.windBand_of_notMem_range A n hj] at hp
    exact hb _ q (hh.abs_lt _ _) hp

/-- **The tips start in the region of the basepoint.** -/
theorem mem_component_start (hlow : ∀ j ∉ A, ∀ s, -9 / 10 < h (F.idx j) s) (i : Fin k) :
    F.dual i (F.tip i, -39 / 40) ∈
      connectedComponentIn (circleSet F.lower ∪ circleSet (F.family A n h))ᶜ F.z := by
  obtain ⟨C, hC, hz, hi, hl, hb, hd⟩ := F.tip_joined i
  exact hC.subset_connectedComponentIn hz
    (subset_compl_iff_disjoint_right.2 (hl.union_right (hh.disjoint_family hlow hb hd))) hi

/-- **A wound circle is an arc**, at an angle on the translate which grows with the height. -/
theorem isWoundArc [RiemannSurface X] (hlow : ∀ j ∉ A, ∀ s, -9 / 10 < h (F.idx j) s) (hi : i ∈ A)
    {ρ : ℝ → ℝ} (hρ : ∀ t ∈ outerHeights, DifferentiableAt ℝ ρ t ∧ 0 < deriv ρ t ∧
      F.band (F.idx i) (ρ t, h (F.idx i) (ρ t)) = F.dual i (F.translateRadius h i t, t)) :
    F.IsWoundArc (F.family A n h) n i (F.windAngle n h i) ρ := by
  have habs : ∀ t ∈ outerHeights, |t| < 39 / 40 := fun t ht =>
    _root_.abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun t ht => hh.differentiableAt_windAngle (habs t ht), fun t ht => (hρ t ht).1,
    fun t ht => (hρ t ht).2.1, fun t ht => ?_, fun t ht => hh.abs_windAngle_sub_lt (habs t ht),
    fun j u p hp hu => ?_, hh.mem_component_start hlow i⟩
  · rw [F.family_exp A n (hh.periodic _), F.windBand_of_mem n hi, comp_apply, (hρ t ht).2.2,
      F.twist_dual n i (q := (F.translateRadius h i t, t)) ((habs t ht).trans (by norm_num))]
    rfl
  · obtain rfl := F.eq_idx_of_windBand_eq_dual (A := A) (n := n)
      (p := (Complex.arg u, h j (Complex.arg u))) (hh.abs_lt j _)
      ((habs _ hp).trans (by norm_num)) hu
    exact ⟨rfl, (hh.dual_mem_family_iff hi (habs _ hp)).1 ⟨u, hu⟩⟩

end WindFrame.IsSmallTranslate

namespace WindFrame

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  (F : WindFrame X d k)

/-- **The wound circles of small translates are arcs.** -/
theorem eventually_exists_isWoundArc :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (n : ℤ) (h : Fin d → ℝ → ℝ), F.IsSmallTranslate n h →
      (∀ j s, |h j s| ≤ δ) → (∀ j s, |deriv (h j) s| ≤ δ) → ∀ (A : Finset (Fin k)), ∀ i ∈ A,
      ∃ ρ, F.IsWoundArc (F.family A n h) n i (F.windAngle n h i) ρ := by
  filter_upwards [eventually_all.2 fun i => F.eventually_translate_bounds i one_pos,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with δ hp hδ n h hh hlt hslope A i hi
  obtain ⟨⟨ρ, hρ⟩, -⟩ := hp i h (hh.contDiff _) (hh.periodic _) (hlt _) (hslope _)
  refine ⟨ρ, hh.isWoundArc (fun j _ s => by linarith [(abs_le.1 (hlt (F.idx j) s)).1, hδ.2]) hi
    fun t ht => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hρ t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  exact ⟨h₁.differentiableAt (by simp), h₂, h₃⟩

end WindFrame

end FloerTheory.TorsionNonvanishing
