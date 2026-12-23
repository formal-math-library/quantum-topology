/-
The two angles of the torus of the standard handle and the powers of a function without zeros.
-/
import Canon.Lemmas.Lasagna.Twist.Handle.Torus
import Canon.Lemmas.Topology.CircleLog
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Instances.Int

/-!
# Powers on the torus

A function without zeros on the product of two circles is the product of powers of the two
coordinates and an exponential.  On the torus of the standard handle the coordinates are the
directions of the horizontal and of the meridional part of a point.

## Main definitions and results

* `Lasagna.StandardHandle.horizDir`, `Lasagna.StandardHandle.meridDir`: the two directions.
* `Lasagna.exists_powers_circle`: functions without zeros on the product of circles.
* `Lasagna.StandardHandle.exists_powers`: functions without zeros on the torus.
-/

open scoped ContDiff Topology
open Set Metric Function

noncomputable section

namespace Lasagna

/-- **Powers on the product of two circles.** -/
theorem exists_powers_circle {F : Circle × Circle → ℂ} (hF : Continuous F) (h0 : ∀ p, F p ≠ 0) :
    ∃ (a b : ℤ) (l : Circle × Circle → ℂ), Continuous l ∧
      ∀ p : Circle × Circle, F p = (p.1 : ℂ) ^ a * (p.2 : ℂ) ^ b * Complex.exp (l p) := by
  set E : ℝ × ℝ → Circle × Circle := Prod.map Circle.exp Circle.exp with hE
  have hEc : Continuous E := Circle.exp.continuous.prodMap Circle.exp.continuous
  have hq : Topology.IsQuotientMap E :=
    ((isLocalHomeomorph_circleExp.isOpenMap).prodMap
      isLocalHomeomorph_circleExp.isOpenMap).isQuotientMap hEc
        (Circle.exp_surjective.prodMap Circle.exp_surjective)
  obtain ⟨L, hL, hLe⟩ := CircleLog.exists_continuous_log (F ∘ E) (hF.comp hEc) fun q => h0 _
  have hper : ∀ d : ℝ × ℝ, (∀ q, E (q + d) = E q) →
      ∃ k : ℤ, ∀ q, L (q + d) = L q + k * (2 * Real.pi * Complex.I) := fun d hd => by
    have key : ∀ q, ∃ k : ℤ, L (q + d) = L q + k * (2 * Real.pi * Complex.I) := fun q => by
      refine Complex.exp_eq_exp_iff_exists_int.1 ?_
      simp only [hLe, comp_apply, hd q]
    choose k hk using key
    have hc : Continuous fun q => ((k q : ℤ) : ℝ) := by
      have : Continuous fun q => ((L (q + d) - L q).im / (2 * Real.pi)) := by fun_prop
      refine this.congr fun q => ?_
      rw [hk q]
      simp
    have hck : Continuous k := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 hc
    exact ⟨k 0, fun q => (PreconnectedSpace.constant inferInstance hck : k q = k 0) ▸ hk q⟩
  have hp : ∀ x : ℝ, Circle.exp (x + 2 * Real.pi) = Circle.exp x := fun x => by
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
  obtain ⟨a, ha⟩ := hper (2 * Real.pi, 0) fun q => by
    simp [hE, Prod.map, hp]
  obtain ⟨b, hb⟩ := hper (0, 2 * Real.pi) fun q => by
    simp [hE, Prod.map, hp]
  -- the periodic part of the logarithm
  set M : ℝ × ℝ → ℂ := fun q => L q - (a * (q.1 : ℂ) + b * (q.2 : ℂ)) * Complex.I with hM
  have hM1 : ∀ q, M (q + (2 * Real.pi, 0)) = M q := fun q => by
    simp only [hM, ha q, Prod.fst_add, Prod.snd_add, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, add_zero]
    ring
  have hM2 : ∀ q, M (q + (0, 2 * Real.pi)) = M q := fun q => by
    simp only [hM, hb q, Prod.fst_add, Prod.snd_add, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, add_zero]
    ring
  have hMi : ∀ q q', E q = E q' → M q = M q' := by
    intro q q' h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
    have e1 : Periodic M (2 * Real.pi, 0) := hM1
    have e2 : Periodic M (0, 2 * Real.pi) := hM2
    rw [show q = q' + m • (2 * Real.pi, (0 : ℝ)) + n • ((0 : ℝ), 2 * Real.pi) from
      Prod.ext (by simp [hm]) (by simp [hn])]
    exact (e2.zsmul n _).trans (e1.zsmul m q')
  let σ : Circle × Circle → ℝ × ℝ := fun p => ((p.1 : ℂ).arg, (p.2 : ℂ).arg)
  have hσ : ∀ p, E (σ p) = p := fun p => Prod.ext (Circle.exp_arg p.1) (Circle.exp_arg p.2)
  refine ⟨a, b, M ∘ σ, hq.continuous_iff.2 ?_, fun p => ?_⟩
  · exact (hL.sub (by fun_prop)).congr fun q => hMi q _ (hσ (E q)).symm
  · have h := hLe (σ p)
    simp only [comp_apply, hσ] at h
    rw [comp_apply, ← h]
    conv_rhs => rw [← hσ p]
    simp only [hE, Prod.map, hM, Circle.coe_exp, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    rw [show σ (Circle.exp (σ p).1, Circle.exp (σ p).2) = σ p from congrArg σ (hσ p)]
    ring

namespace StandardHandle

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The horizontal part of a point. -/
def horiz (y : E4) : ℂ := ⟨y 0, y 1⟩

/-- The meridional part of a point. -/
def merid (y : E4) : ℂ := ⟨radial y - 4, y 2⟩

theorem continuous_horiz : Continuous horiz :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((contDiff_coord 0).continuous.prodMk (contDiff_coord 1).continuous)

theorem continuous_merid : Continuous merid :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((contDiff_radial.continuous.sub continuous_const).prodMk (contDiff_coord 2).continuous)

theorem horiz_ne_zero {y : E4} (hy : y ∈ torusSet) : horiz y ≠ 0 :=
  FoamCat.FlatSpotTorus.horiz_ne_zero (y := (y 0, y 1, y 2)) hy.2

theorem merid_ne_zero {y : E4} (hy : y ∈ torusSet) : merid y ≠ 0 :=
  FoamCat.FlatSpotTorus.merid_ne_zero (y := (y 0, y 1, y 2)) hy.2

/-- The direction of the horizontal part. -/
def horizDir (y : E4) : ℂ := horiz y / ‖horiz y‖

/-- The direction of the meridional part. -/
def meridDir (y : E4) : ℂ := merid y / ‖merid y‖

/-- **Powers on the torus.**  A function without zeros on the torus is a product of powers of the
two directions and an exponential. -/
theorem exists_powers {f : E4 → ℂ} (hf : ContinuousOn f torusSet) (h0 : ∀ y ∈ torusSet, f y ≠ 0) :
    ∃ (a b : ℤ) (l : E4 → ℂ), ContinuousOn l torusSet ∧
      ∀ y ∈ torusSet, f y = horizDir y ^ a * meridDir y ^ b * Complex.exp (l y) := by
  classical
  set Θ := FoamCat.FlatSpotTorus.anglesHomeomorph
  let up : FoamCat.FlatSpotTorus.torus → torusSet := fun q =>
    ⟨!₂[q.1.1, q.1.2.1, q.1.2.2, 0], ⟨by simp, by
      show torusEq _ = 0
      rw [torusEq_eq]
      simpa using (show FoamCat.FlatSpotTorus.torusFun q.1 = 0 from q.2)⟩⟩
  let down : torusSet → FoamCat.FlatSpotTorus.torus := fun y =>
    ⟨(y.1 0, y.1 1, y.1 2), y.2.2⟩
  have hdu : ∀ y, up (down y) = y := fun y => Subtype.ext (by
    ext i; fin_cases i <;> simp [up, down, y.2.1])
  have hupc : Continuous up := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hdownc : Continuous down :=
    ((((contDiff_coord 0).continuous.comp continuous_subtype_val).prodMk
      (((contDiff_coord 1).continuous.comp continuous_subtype_val).prodMk
        ((contDiff_coord 2).continuous.comp continuous_subtype_val)))).subtype_mk _
  obtain ⟨a, b, l, hl, hle⟩ := exists_powers_circle
    (F := fun p => f (up (Θ.symm p)).1)
    (hf.comp_continuous (continuous_subtype_val.comp (hupc.comp Θ.symm.continuous))
      fun p => (up (Θ.symm p)).2)
    fun p => h0 _ (up (Θ.symm p)).2
  refine ⟨a, b, fun y => if h : y ∈ torusSet then l (Θ (down ⟨y, h⟩)) else 0, ?_, fun y hy => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hl.comp (Θ.continuous.comp hdownc)).congr fun y => by simp
  · have h := hle (Θ (down ⟨y, hy⟩))
    rw [Homeomorph.symm_apply_apply, hdu] at h
    simp only [dif_pos hy]
    rw [h]
    have e1 : ((Θ (down ⟨y, hy⟩)).1 : ℂ) = horizDir y :=
      FoamCat.FlatSpotTorus.coe_exp_arg (horiz_ne_zero hy)
    have e2 : ((Θ (down ⟨y, hy⟩)).2 : ℂ) = meridDir y :=
      FoamCat.FlatSpotTorus.coe_exp_arg (merid_ne_zero hy)
    rw [e1, e2]

/-- A direction off the negative real axis is the exponential of its argument. -/
theorem dir_eq_exp {z : ℂ} (h : z ≠ 0) :
    z / ‖z‖ = Complex.exp ((z.arg : ℂ) * Complex.I) := by
  rw [← FoamCat.FlatSpotTorus.coe_exp_arg h, Circle.coe_exp]

theorem horizDir_ne_zero {y : E4} (hy : y ∈ torusSet) : horizDir y ≠ 0 :=
  div_ne_zero (horiz_ne_zero hy) (by simpa using horiz_ne_zero hy)

theorem meridDir_ne_zero {y : E4} (hy : y ∈ torusSet) : meridDir y ≠ 0 :=
  div_ne_zero (merid_ne_zero hy) (by simpa using merid_ne_zero hy)

theorem continuousOn_horizDir : ContinuousOn horizDir torusSet :=
  continuous_horiz.continuousOn.div
    (Complex.continuous_ofReal.comp continuous_horiz.norm).continuousOn
    fun y hy => by simpa using horiz_ne_zero hy

theorem continuousOn_meridDir : ContinuousOn meridDir torusSet :=
  continuous_merid.continuousOn.div
    (Complex.continuous_ofReal.comp continuous_merid.norm).continuousOn
    fun y hy => by simpa using merid_ne_zero hy

end StandardHandle

end Lasagna

end
