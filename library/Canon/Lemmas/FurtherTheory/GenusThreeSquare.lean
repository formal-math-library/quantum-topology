/-
Cut systems of genus three that share the curve of the middle handle.
-/
import Canon.Lemmas.Surface.DualCurveComplement
import Canon.Lemmas.Surface.GenusThreeSwap
import Canon.Lemmas.Surface.GenusTwoCrossings
import Canon.Lemmas.Surface.StandardHalfTurn
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Surface.CutSystem

/-!
# The first and third handle of genus three

On `Surface.standard 3` the small circle about the second hole, one of the two curves of the first
handle and one of the two curves of the third handle form a cut system.

## Main results

* `FurtherTheory.GenusThreeSquare.exists_system`: the cut systems.
* `FurtherTheory.GenusThreeSquare.first_leftEnd`, `FurtherTheory.GenusThreeSquare.third_middle`:
  the intersection numbers one in the two handles.
-/

noncomputable section

open Topology Set Surface Surface.GenusThree
open scoped Manifold ContDiff

namespace FurtherTheory.GenusThreeSquare

/-- The small circle below about a hole, parametrised. -/
def smallLoop (i : Fin 3) : C(Circle, standard 3) :=
  have hd : ∀ z : Circle, dist ((centre i : ℂ) + (1 / 5 : ℝ) * z) (centre i : ℂ) = 1 / 5 :=
    fun z => by simp [dist_eq_norm, Circle.norm_coe]
  ⟨fun z => lift false ⟨_, (prof_pos_small i (hd z)).le⟩,
    (continuous_lift false).comp (by fun_prop)⟩

/-- The image of the parametrisation. -/
theorem range_smallLoop (i : Fin 3) : range (smallLoop i) = small i := by
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨?_, by simp [smallLoop, dist_eq_norm, Circle.norm_coe]⟩
    have h := prof_pos_small i (w := (centre i : ℂ) + (1 / 5 : ℝ) * z)
      (by simp [dist_eq_norm, Circle.norm_coe])
    show (0 : ℝ) < (if false then (1 : ℝ) else -1) * (smallLoop i z : EuclideanSpace ℝ (Fin 3)) 2
    simpa [smallLoop, height_lift] using Real.sqrt_pos.2 h
  · rintro ⟨hq, hq'⟩
    refine ⟨⟨(proj q - centre i) / (1 / 5 : ℝ), mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
    · rw [norm_div, ← dist_eq_norm, hq', Complex.norm_real]; norm_num
    · show lift false ⟨_, _⟩ = q
      conv_rhs => rw [← lift_proj (s := false) hq.le]
      congr 1
      exact Subtype.ext (by push_cast; ring)

/-- About its centre a small circle turns once. -/
theorem holeAngle_smallLoop (i : Fin 3) (z : Circle) : holeAngle 3 i (smallLoop i z) = z := by
  have hv : holeVector 3 i (smallLoop i z) = ((1 / 5 : ℝ) : ℂ) * z := by
    apply Complex.ext <;> fin_cases i <;>
      simp [holeVector, holeCentre, smallLoop, lift, centre] <;> ring
  apply Circle.ext
  show holeVector 3 i (smallLoop i z) / (‖holeVector 3 i (smallLoop i z)‖ : ℂ) = z
  rw [hv, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (by norm_num)]
  exact mul_div_cancel_left₀ _ (by norm_num)

/-- A small circle is a simple closed curve. -/
theorem isSimpleClosedCurve_small (i : Fin 3) : IsSimpleClosedCurve (small i) :=
  isSimpleClosedCurve_circle (by norm_num) fun _ h => prof_pos_small i h

/-- The section between the outer seam and the first hole. -/
def leftEnd : Set (standard 3) := GenusThree.axisSection (-1) (-7 / 9)

/-- That section is a simple closed curve. -/
theorem isSimpleClosedCurve_leftEnd : IsSimpleClosedCurve leftEnd :=
  GenusThree.isSimpleClosedCurve_axisSection (m := -8 / 9) (h := 1 / 9) (by norm_num) (by norm_num)
    (by norm_num)
    (R := fun x => (1 - x) * (-(x + 5 / 9)) * ((x - 2 / 3) ^ 2 - 1 / 81) * (x ^ 2 - 1 / 81))
    (by fun_prop) (fun x h1 h2 => mul_pos (mul_pos (mul_pos (by linarith) (by linarith))
      (by nlinarith)) (by nlinarith))
    (fun x => by simp only [GenusThree.prof]; ring)

/-- The first small circle crosses the section before its hole once. -/
theorem crossOnce_first : CrossOnce (small 0) leftEnd :=
  crossOnce_circle_axisSection (σ := -1) (by norm_num) (by norm_num)
    (fun _ h => prof_pos_small 0 h) (by simp [centre]; norm_num) (by simp [centre]; norm_num)

/-- The second small circle crosses the section before its hole once. -/
theorem crossOnce_second : CrossOnce (small 1) (middle 0) :=
  crossOnce_circle_axisSection (σ := -1) (by norm_num) (by norm_num)
    (fun _ h => prof_pos_small 1 h) (by simp [centre]; norm_num) (by simp [centre]; norm_num)

/-- The third small circle crosses the section after its hole once. -/
theorem crossOnce_third : CrossOnce (small 2) (middle 2) :=
  crossOnce_circle_axisSection (σ := 1) (by norm_num) (by norm_num)
    (fun _ h => prof_pos_small 2 h) (by simp [centre]; norm_num) (by simp [centre]; norm_num)

/-- The intersection number at the first handle is one. -/
theorem first_leftEnd : geometricIntersection (small 0) leftEnd = 1 := by
  refine GenusTwo.geometricIntersection_eq_one crossOnce_first (range_smallLoop 0 ▸
    one_le_geometricIntersection_of_ne_neg_one (holeAngle 3 0) (smallLoop 0) ?_ ?_)
  · intro q hq h
    have h' : holeVector 3 0 q / (‖holeVector 3 0 q‖ : ℂ) = -1 := congrArg Subtype.val h
    have hn := norm_pos_iff.2 (holeVector_ne_zero 3 0 q)
    rw [div_eq_iff (by exact_mod_cast hn.ne')] at h'
    have hre := congrArg Complex.re h'
    have him := congrArg Complex.im h'
    simp only [neg_mul, one_mul, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, neg_zero] at hre him
    generalize ‖holeVector 3 0 q‖ = n at hn hre
    simp [holeVector, holeCentre] at hre him
    obtain ⟨b1, b2, -, -⟩ := (prof_sign (proj q)).1.1 (prof_proj_nonneg q)
    simp only [proj, him] at b1 b2
    exact hq ⟨him, by nlinarith, by nlinarith⟩
  · rintro hn
    exact Circle.not_nullhomotopic_id (by
      rwa [show (holeAngle 3 0).comp (smallLoop 0) = ContinuousMap.id Circle from
        ContinuousMap.ext (holeAngle_smallLoop 0)] at hn)

/-- The intersection number at the third handle is one. -/
theorem third_middle : geometricIntersection (small 2) (middle 2) = 1 := by
  refine GenusTwo.geometricIntersection_eq_one crossOnce_third (range_smallLoop 2 ▸
    one_le_geometricIntersection_of_ne_neg_one
      ⟨fun q => -holeAngle 3 2 q, (holeAngle 3 2).continuous.neg⟩ (smallLoop 2) ?_ ?_)
  · intro q hq h
    have h₀ := congrArg Neg.neg h
    simp only [ContinuousMap.coe_mk, neg_neg] at h₀
    have h' : holeVector 3 2 q / (‖holeVector 3 2 q‖ : ℂ) = 1 := congrArg Subtype.val h₀
    have hn := norm_pos_iff.2 (holeVector_ne_zero 3 2 q)
    rw [div_eq_iff (by exact_mod_cast hn.ne'), one_mul] at h'
    have hre := congrArg Complex.re h'
    have him := congrArg Complex.im h'
    simp only [Complex.ofReal_re, Complex.ofReal_im] at hre him
    generalize ‖holeVector 3 2 q‖ = n at hn hre
    simp [holeVector, holeCentre] at hre him
    obtain ⟨b1, -, -, b4⟩ := (prof_sign (proj q)).1.1 (prof_proj_nonneg q)
    simp only [proj, him] at b1 b4
    exact hq ⟨him, by nlinarith, by nlinarith⟩
  · intro hn
    refine Circle.not_nullhomotopic_id ?_
    have hn' := hn.comp_right (⟨fun z : Circle => -z, continuous_neg⟩ : C(Circle, Circle))
    convert hn' using 1
    ext z
    simp [holeAngle_smallLoop]

/-- Simple closed curves are closed. -/
theorem isClosed_scc {C : Set (standard 3)} (hC : IsSimpleClosedCurve C) : IsClosed C := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  exact (isCompact_range hγ.continuous).isClosed

/-- Every point has a chart to the plane. -/
theorem exists_plane_chart (x : standard 3) :
    ∃ e : OpenPartialHomeomorph (standard 3) ℂ, x ∈ e.source :=
  ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).transHomeomorph
      (Complex.orthonormalBasisOneI.repr.symm.toHomeomorph),
    mem_chart_source (EuclideanSpace ℝ (Fin 2)) x⟩

/-- Different small circles are disjoint. -/
theorem disjoint_small_small {i j : Fin 3} (h : i ≠ j) : Disjoint (small i) (small j) := by
  refine disjoint_circle (Or.inr (Or.inr ?_))
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num [centre]

/-- The sections of the first and third handle are disjoint. -/
theorem disjoint_sections : Disjoint leftEnd (middle 2) :=
  disjoint_left.2 fun q h h' => by
    have := h.2.2; have := h'.2.1; linarith

/-- The other small circles miss the first section. -/
theorem disjoint_small_leftEnd {i : Fin 3} (h : i ≠ 0) : Disjoint (small i) leftEnd := by
  refine disjoint_circle_axisSection ?_ ?_ <;>
    fin_cases i <;> first | exact absurd rfl h | norm_num [centre]

/-- The other small circles miss the last section. -/
theorem disjoint_small_middle {i : Fin 3} (h : i ≠ 2) : Disjoint (small i) (middle 2) := by
  refine disjoint_circle_axisSection ?_ ?_ <;>
    fin_cases i <;> first | exact absurd rfl h | norm_num [centre]

/-- The second small circle with two curves that have duals off what precedes them does not
separate. -/
theorem isConnected_compl_triple {x x' y y' : Set (standard 3)} (hx : IsSimpleClosedCurve x)
    (hx' : IsSimpleClosedCurve x') (hy : IsSimpleClosedCurve y) (hy' : IsSimpleClosedCurve y')
    (h1x : Disjoint (small 1) x) (h1x' : Disjoint x' (small 1))
    (h1y : Disjoint (small 1 ∪ x) y) (h1y' : Disjoint y' (small 1 ∪ x))
    (hc : CrossOnce x x') (hc' : CrossOnce y y') (hne : ((small 1 ∪ x) ∪ y)ᶜ.Nonempty) :
    IsConnected ((small 1 ∪ x) ∪ y)ᶜ := by
  have := Hyperelliptic.connectedSpace_standard 3
  have h1 := isClosed_scc (isSimpleClosedCurve_small 1)
  refine ⟨hne, isPreconnected_compl_union_of_crossOnce exists_plane_chart
    (h1.union (isClosed_scc hx)) ?_ hy hy' h1y h1y' hc'⟩
  exact isPreconnected_compl_union_of_crossOnce exists_plane_chart h1
    (isPreconnected_compl_of_crossOnce exists_plane_chart (isSimpleClosedCurve_small 1)
      (GenusThree.isSimpleClosedCurve_middle 0) crossOnce_second) hx hx' h1x h1x' hc

/-- A point over the axis off all five curves. -/
theorem exists_off :
    ∃ q : standard 3, q ∉ small 0 ∪ small 1 ∪ small 2 ∪ leftEnd ∪ middle 2 := by
  have hw : 0 ≤ GenusThree.prof ((1 / 3 : ℝ) : ℂ) := by norm_num [GenusThree.prof]
  refine ⟨lift true ⟨_, hw⟩, ?_⟩
  have hs : ∀ i, lift true ⟨((1 / 3 : ℝ) : ℂ), hw⟩ ∉ small i := fun i h => by
    have h1 : 0 < (if false then (1 : ℝ) else -1) *
      (lift true ⟨((1 / 3 : ℝ) : ℂ), hw⟩ : EuclideanSpace ℝ (Fin 3)) 2 := h.1
    simp [height_lift] at h1
    exact absurd h1 (not_lt.2 (Real.sqrt_nonneg _))
  rintro ((((h | h) | h) | h) | h)
  · exact hs 0 h
  · exact hs 1 h
  · exact hs 2 h
  · have := h.2.2; simp [lift] at this; linarith
  · have : (7 / 9 : ℝ) ≤ _ := h.2.1; simp [lift] at this; linarith

/-- The small circle of the second hole, one curve of the first handle and one of the third. -/
theorem exists_system {x x' y y' : Set (standard 3)} (hx : IsSimpleClosedCurve x)
    (hx' : IsSimpleClosedCurve x') (hy : IsSimpleClosedCurve y) (hy' : IsSimpleClosedCurve y')
    (h1x : Disjoint (small 1) x) (h1x' : Disjoint (small 1) x')
    (h1y : Disjoint (small 1) y) (h1y' : Disjoint (small 1) y') (hxy : Disjoint x y)
    (hxy' : Disjoint x y') (hx'y : Disjoint x' y)
    (hix : geometricIntersection x x' = 1) (hiy : geometricIntersection y y' = 1)
    (hc : CrossOnce x x') (hc' : CrossOnce y y')
    (hsub : small 1 ∪ x ∪ y ⊆ small 0 ∪ small 1 ∪ small 2 ∪ leftEnd ∪ middle 2) :
    ∃ s : CutSystem (standard 3) 3, s.curves =
      {CurveClass.mk x hx, CurveClass.mk y hy,
        CurveClass.mk (small 1) (isSimpleClosedCurve_small 1)} := by
  have hne : ∀ {a b d : Set (standard 3)} (ha : IsSimpleClosedCurve a) (hb : IsSimpleClosedCurve b)
      (hd : IsSimpleClosedCurve d), geometricIntersection a d = 1 →
      Disjoint b d → CurveClass.mk a ha ≠ CurveClass.mk b hb := by
    intro a b d ha hb hd h1 h0 e
    have h := congrArg (fun u => u.intersection (CurveClass.mk d hd)) e
    simp only [CurveClass.intersection_mk, h1,
      geometricIntersection_eq_zero_of_disjoint_self h0] at h
    exact one_ne_zero h
  refine ⟨⟨_, ⟨Fin.elim0, ∅, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, rfl,
    ⟨(Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr (by simp))⟩⟩, ?_, ![x, y, small 1],
    fun i => ?_, fun i j hij => ?_, ?_, ?_⟩, rfl⟩
  · rw [ncard_insert_of_notMem, ncard_pair (hne hy (isSimpleClosedCurve_small 1) hy' hiy h1y')]
    rintro (h | h)
    exacts [hne hx hy hx' hix hx'y.symm h, hne hx (isSimpleClosedCurve_small 1) hx' hix h1x' h]
  · fin_cases i
    exacts [hx, hy, isSimpleClosedCurve_small 1]
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact hxy
      | exact hxy.symm
      | exact h1x
      | exact h1x.symm
      | exact h1y
      | exact h1y.symm
  · rw [show (⋃ i, (![x, y, small 1] : Fin 3 → Set (standard 3)) i) = small 1 ∪ x ∪ y by
      ext q; simp [Fin.exists_fin_succ]; tauto]
    obtain ⟨q, hq⟩ := exists_off
    exact isConnected_compl_triple hx hx' hy hy' h1x h1x'.symm
      (disjoint_union_left.2 ⟨h1y, hxy⟩) (disjoint_union_right.2 ⟨h1y'.symm, hxy'.symm⟩) hc hc'
      ⟨q, fun h => hq (hsub h)⟩
  · ext c
    constructor
    · rintro (h | h | h)
      exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, (mem_singleton_iff.1 h).symm⟩]
    · rintro ⟨i, rfl⟩
      fin_cases i
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

end FurtherTheory.GenusThreeSquare
