/-
The height along curves and knots of Euclidean 3-space: generic directions, shears, explicit
examples, extrema, and the independence of the direction.
-/
import Canon.Knot.Basic
import Canon.Knot.Standard
import Canon.Lemmas.Analysis.EuclideanDeriv
import Canon.Lemmas.Analysis.NondegenerateCritical
import Canon.Lemmas.Analysis.PlaneRotation
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.Kontsevich.HumpCurve
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The height along knots of `ℝ³`

Lemmas on the height, the third coordinate, along parametrized curves and knots in `ℝ³`.  They are
stated for coordinates of curves and plain real functions, independently of the notions of Morse
link and of bridge number.

## Contents

* Generic heights on space curves
* Shears of links
* Heights on standard knots
* Extrema of a coordinate along a link
* Maxima of the height on explicit knots
* The direction of the height
-/

section

/-!
## Generic heights on space curves

Let `(x, y, z)` be the coordinates of a regular curve of class `C²` in space.  For all slopes
`(a, b)` outside a null set of the plane, the sheared height `z + a x + b y` has only
non-degenerate critical points along the curve.  This is an instance of Sard's theorem: the bad
slopes are critical values of maps between planes.

The statements are about plain real functions, so that they apply to any model of curves.
-/

open MeasureTheory Set

namespace Knot

namespace GenericHeight


/-- Chart lemma (Sard): the slopes `(a, b)` for which `a p + b q + r` has a degenerate critical
point at a parameter where `p' ≠ 0` form a null set of the plane. -/
theorem volume_bad_chart {p q r : ℝ → ℝ} (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
    (hr : ContDiff ℝ 2 r) :
    volume {ab : ℝ × ℝ | ∃ t, deriv p t ≠ 0 ∧
      ab.1 * deriv p t + ab.2 * deriv q t + deriv r t = 0 ∧
      ab.1 * deriv (deriv p) t + ab.2 * deriv (deriv q) t + deriv (deriv r) t = 0} = 0 := by
  have hp1 : Differentiable ℝ (deriv p) := by
    have := (contDiff_succ_iff_deriv (n := 1)).1 hp
    exact this.2.2.differentiable (by norm_num)
  have hq1 : Differentiable ℝ (deriv q) := by
    have := (contDiff_succ_iff_deriv (n := 1)).1 hq
    exact this.2.2.differentiable (by norm_num)
  have hr1 : Differentiable ℝ (deriv r) := by
    have := (contDiff_succ_iff_deriv (n := 1)).1 hr
    exact this.2.2.differentiable (by norm_num)
  set Φ : ℝ × ℝ → ℝ × ℝ := fun tb =>
    (-(tb.2 * deriv q tb.1 + deriv r tb.1) / deriv p tb.1, tb.2) with hΦ
  set s : Set (ℝ × ℝ) := {tb | deriv p tb.1 ≠ 0 ∧
    (-(tb.2 * deriv q tb.1 + deriv r tb.1) / deriv p tb.1) * deriv (deriv p) tb.1
      + tb.2 * deriv (deriv q) tb.1 + deriv (deriv r) tb.1 = 0} with hs
  have hsub : {ab : ℝ × ℝ | ∃ t, deriv p t ≠ 0 ∧
      ab.1 * deriv p t + ab.2 * deriv q t + deriv r t = 0 ∧
      ab.1 * deriv (deriv p) t + ab.2 * deriv (deriv q) t + deriv (deriv r) t = 0} ⊆ Φ '' s := by
    rintro ⟨a, b⟩ ⟨t, ht, h1, h2⟩
    have ha : a = -(b * deriv q t + deriv r t) / deriv p t := by
      field_simp
      simp only at h1
      linarith
    refine ⟨(t, b), ⟨ht, ?_⟩, ?_⟩
    · simp only
      rw [← ha]
      exact h2
    · simp only [hΦ]
      rw [← ha]
  have hdiff : ∀ tb ∈ s, DifferentiableAt ℝ Φ tb := by
    intro tb htb
    have ht : deriv p tb.1 ≠ 0 := htb.1
    have h1 : DifferentiableAt ℝ (fun tb : ℝ × ℝ => deriv q tb.1) tb :=
      DifferentiableAt.comp (𝕜 := ℝ) (g := deriv q) (f := Prod.fst) tb (hq1 _)
        differentiableAt_fst
    have h2 : DifferentiableAt ℝ (fun tb : ℝ × ℝ => deriv r tb.1) tb :=
      DifferentiableAt.comp (𝕜 := ℝ) (g := deriv r) (f := Prod.fst) tb (hr1 _)
        differentiableAt_fst
    have h3 : DifferentiableAt ℝ (fun tb : ℝ × ℝ => deriv p tb.1) tb :=
      DifferentiableAt.comp (𝕜 := ℝ) (g := deriv p) (f := Prod.fst) tb (hp1 _)
        differentiableAt_fst
    have h4 : DifferentiableAt ℝ (fun tb : ℝ × ℝ => tb.2) tb := differentiableAt_snd
    have h5 : DifferentiableAt ℝ
        (fun tb : ℝ × ℝ => -(tb.2 * deriv q tb.1 + deriv r tb.1) / deriv p tb.1) tb := by
      have h6 : DifferentiableAt ℝ
          (fun tb : ℝ × ℝ => -(tb.2 * deriv q tb.1 + deriv r tb.1)) tb := ((h4.mul h1).add h2).neg
      simp only [div_eq_mul_inv]
      exact h6.mul (h3.inv ht)
    exact DifferentiableAt.prodMk h5 h4
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  refine measure_mono_null hsub ?_
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun tb => fderiv ℝ Φ tb)
    (fun tb htb => (hdiff tb htb).hasFDerivAt.hasFDerivWithinAt) ?_
  rintro ⟨t, b⟩ ⟨ht, hcond⟩
  have hd := hdiff (t, b) ⟨ht, hcond⟩
  -- the derivative kills the vector `(1, 0)`
  have hker : fderiv ℝ Φ (t, b) (1, 0) = 0 := by
    have hcurve : HasDerivAt (fun u : ℝ => (u, b)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t b)
    have hcomp : HasDerivAt (fun u : ℝ => Φ (u, b)) (fderiv ℝ Φ (t, b) (1, 0)) t :=
      hd.hasFDerivAt.comp_hasDerivAt t hcurve
    have hexp : HasDerivAt (fun u : ℝ => Φ (u, b))
        ((-(b * deriv (deriv q) t + deriv (deriv r) t) * deriv p t
          - (-(b * deriv q t + deriv r t)) * deriv (deriv p) t) / (deriv p t) ^ 2, 0) t := by
      have hA : HasDerivAt (fun u : ℝ => -(b * deriv q u + deriv r u) / deriv p u)
          ((-(b * deriv (deriv q) t + deriv (deriv r) t) * deriv p t
          - (-(b * deriv q t + deriv r t)) * deriv (deriv p) t) / (deriv p t) ^ 2) t :=
        ((((hq1 t).hasDerivAt.const_mul b).add (hr1 t).hasDerivAt).neg).div (hp1 t).hasDerivAt ht
      exact hA.prodMk (hasDerivAt_const t b)
    rw [hcomp.unique hexp]
    have : (-(b * deriv (deriv q) t + deriv (deriv r) t) * deriv p t
          - (-(b * deriv q t + deriv r t)) * deriv (deriv p) t) / (deriv p t) ^ 2 = 0 := by
      simp only at hcond
      field_simp
      field_simp at hcond
      linarith
    rw [this]
    rfl
  have : (fderiv ℝ Φ (t, b) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).det = 0 := by
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hbot
    have hmem : ((1 : ℝ), (0 : ℝ)) ∈ LinearMap.ker (fderiv ℝ Φ (t, b) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) := by
      simpa using hker
    rw [hbot] at hmem
    simp at hmem
  exact this

/-- For a regular curve `(x, y, z)` of class `C²`, the slopes `(a, b)` for which the sheared
height `z + a x + b y` has a degenerate critical point along the curve form a null set of the
plane. -/
theorem volume_bad {x y z : ℝ → ℝ} (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hz : ContDiff ℝ 2 z) (hne : ∀ t, deriv x t ≠ 0 ∨ deriv y t ≠ 0 ∨ deriv z t ≠ 0) :
    volume {ab : ℝ × ℝ | ∃ t, ab.1 * deriv x t + ab.2 * deriv y t + deriv z t = 0 ∧
      ab.1 * deriv (deriv x) t + ab.2 * deriv (deriv y) t + deriv (deriv z) t = 0} = 0 := by
  set B₁ : Set (ℝ × ℝ) := {ab : ℝ × ℝ | ∃ t, deriv x t ≠ 0 ∧
      ab.1 * deriv x t + ab.2 * deriv y t + deriv z t = 0 ∧
      ab.1 * deriv (deriv x) t + ab.2 * deriv (deriv y) t + deriv (deriv z) t = 0} with hB₁
  set B₂ : Set (ℝ × ℝ) := {ab : ℝ × ℝ | ∃ t, deriv y t ≠ 0 ∧
      ab.1 * deriv y t + ab.2 * deriv x t + deriv z t = 0 ∧
      ab.1 * deriv (deriv y) t + ab.2 * deriv (deriv x) t + deriv (deriv z) t = 0} with hB₂
  have h1 : volume B₁ = 0 := volume_bad_chart hx hy hz
  have h2 : volume B₂ = 0 := volume_bad_chart hy hx hz
  have h2' : volume (Prod.swap ⁻¹' B₂) = 0 :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.preimage_null h2
  refine measure_mono_null ?_ ((measure_union_null_iff).2 ⟨h1, h2'⟩)
  rintro ⟨a, b⟩ ⟨t, e1, e2⟩
  by_cases hxt : deriv x t = 0
  · by_cases hyt : deriv y t = 0
    · exfalso
      simp only [hxt, hyt, mul_zero, zero_add] at e1
      rcases hne t with h | h | h
      · exact h hxt
      · exact h hyt
      · exact h e1
    · right
      refine ⟨t, hyt, ?_, ?_⟩
      · simp only [Prod.fst_swap, Prod.snd_swap]; linarith
      · simp only [Prod.fst_swap, Prod.snd_swap]; linarith
  · left
    exact ⟨t, hxt, e1, e2⟩

/-- For finitely many regular curves `(x i, y i, z i)` of class `C²` there are slopes `(a, b)`
such that every critical point of each sheared height `z i + a x i + b y i` is non-degenerate. -/
theorem exists_shear_nondegenerate {n : ℕ} {x y z : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ 2 (x i))
    (hy : ∀ i, ContDiff ℝ 2 (y i)) (hz : ∀ i, ContDiff ℝ 2 (z i))
    (hne : ∀ i t, deriv (x i) t ≠ 0 ∨ deriv (y i) t ≠ 0 ∨ deriv (z i) t ≠ 0) :
    ∃ a b : ℝ, ∀ i t, a * deriv (x i) t + b * deriv (y i) t + deriv (z i) t = 0 →
      a * deriv (deriv (x i)) t + b * deriv (deriv (y i)) t + deriv (deriv (z i)) t ≠ 0 := by
  set B : Fin n → Set (ℝ × ℝ) := fun i => {ab | ∃ t,
    ab.1 * deriv (x i) t + ab.2 * deriv (y i) t + deriv (z i) t = 0 ∧
    ab.1 * deriv (deriv (x i)) t + ab.2 * deriv (deriv (y i)) t + deriv (deriv (z i)) t = 0}
    with hB
  have hBnull : volume (⋃ i, B i) = 0 :=
    (measure_iUnion_null_iff).2 fun i => volume_bad (hx i) (hy i) (hz i) (hne i)
  have hne' : ((⋃ i, B i)ᶜ).Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hcon
    rw [hcon] at hBnull
    exact ((isOpen_univ (X := ℝ × ℝ)).measure_pos (volume : Measure (ℝ × ℝ))
      Set.univ_nonempty).ne' hBnull
  obtain ⟨⟨a, b⟩, hab⟩ := hne'
  exact ⟨a, b, fun i t e1 e2 => hab (Set.mem_iUnion.2 ⟨i, t, e1, e2⟩)⟩

end GenericHeight

end Knot


end

section

/-!
## Shears of links

The shear `(x, y, z) ↦ (x, y, z + a x + b y)` is a linear automorphism of `ℝ³` for all real `a`
and `b`, and the shears `(u a, u b)`, `u ∈ ℝ`, join it to the identity.  Hence every link is
isotopic to its image under a shear.  Since a generic shear puts a link in general position with
respect to the third coordinate, every link is isotopic to a link on which the third coordinate has
only non-degenerate critical points.

### Main results

* `Knot.shearMap a b`: the shear, as a continuous linear equivalence.
* `Knot.Link.shear L a b`: the image of the link `L` under the shear.
* `Knot.Link.isotopic_shear`: a link is isotopic to its image under a shear.
* `Knot.Link.exists_isotopic_nondegenerate`: every link in `ℝ³` is isotopic to a link on which the
  third coordinate has only non-degenerate critical points.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The shear `(x, y, z) ↦ (x, y, z + a x + b y)` of `ℝ³`. -/
def shearMap (a b : ℝ) : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => p + (a * p 0 + b * p 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
      map_add' := fun p q => by
        ext i
        fin_cases i
        · simp
        · simp
        · simp
          ring
      map_smul' := fun c p => by
        ext i
        fin_cases i
        · simp
        · simp
        · simp
          ring
      invFun := fun p => p - (a * p 0 + b * p 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
      left_inv := fun p => by
        ext i
        fin_cases i <;> simp
      right_inv := fun p => by
        ext i
        fin_cases i <;> simp }

theorem shearMap_apply (a b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    shearMap a b p = p + (a * p 0 + b * p 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := rfl

@[simp] theorem shearMap_apply_zero (a b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    shearMap a b p 0 = p 0 := by
  simp [shearMap_apply]

@[simp] theorem shearMap_apply_one (a b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    shearMap a b p 1 = p 1 := by
  simp [shearMap_apply]

@[simp] theorem shearMap_apply_two (a b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    shearMap a b p 2 = p 2 + a * p 0 + b * p 1 := by
  simp [shearMap_apply]
  ring

/-- The shear with slopes `(0, 0)` is the identity. -/
theorem shearMap_zero (p : EuclideanSpace ℝ (Fin 3)) : shearMap 0 0 p = p := by
  simp [shearMap_apply]

namespace Link

variable {n : ℕ}

/-- The image of a link in `ℝ³` under the shear `(x, y, z) ↦ (x, y, z + a x + b y)`. -/
def shear (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (a b : ℝ) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  L.map (shearMap a b) (shearMap a b).contDiff.contMDiff (shearMap a b).injective (fun x => by
    rw [mfderiv_eq_fderiv, (shearMap a b).fderiv]
    exact (shearMap a b).injective)

@[simp] theorem shear_apply (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (a b : ℝ) (i : Fin n) (t : ℝ) : L.shear a b i t = shearMap a b (L i t) := rfl

/-- A link in `ℝ³` is isotopic to its image under a shear: the shears with slopes `(u a, u b)`
give the isotopy. -/
theorem isotopic_shear (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (a b : ℝ) : L.IsotopicB (L.shear a b) := by
  refine isotopic_of_curveFamily L (L.shear a b)
    (fun u i t => shearMap (u * a) (u * b) (L i t)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    have hL : ContDiff ℝ ∞ fun p : ℝ × ℝ => L i p.2 := (L.contDiff i).comp contDiff_snd
    have h0 : ContDiff ℝ ∞ fun p : ℝ × ℝ => L i p.2 0 :=
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hL
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => L i p.2 1 :=
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hL
    have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 := contDiff_fst
    simp only [shearMap_apply]
    exact hL.add ((((hu.mul contDiff_const).mul h0).add ((hu.mul contDiff_const).mul h1)).smul
      contDiff_const)
  · intro u _ i t
    simp only [L.periodic i t]
  · intro u _ i t
    have h : HasDerivAt (fun s => shearMap (u * a) (u * b) (L i s))
        (shearMap (u * a) (u * b) (deriv (L i) t)) t :=
      (shearMap (u * a) (u * b)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        ((L.contDiff i).differentiable (by simp) t).hasDerivAt
    rw [h.deriv]
    intro h0
    exact L.deriv_ne_zero i t ((shearMap (u * a) (u * b)).injective (by rw [h0, map_zero]))
  · intro u _ i j s t h
    exact L.injective ((shearMap (u * a) (u * b)).injective h)
  · intro i t
    simp [shearMap_zero]
  · intro i t
    simp

/-- Every link in `ℝ³` is isotopic to a link in general position with respect to the third
coordinate: one on each component of which the third coordinate has only non-degenerate critical
points.  The isotopy is a shear. -/
theorem exists_isotopic_nondegenerate
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n, L.IsotopicB L' ∧
      ∀ i t, deriv (fun s => L' i s 2) t = 0 → deriv (deriv fun s => L' i s 2) t ≠ 0 := by
  have hc : ∀ (i : Fin n) (j : Fin 3), ContDiff ℝ ∞ fun s => L i s j := fun i j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp (L.contDiff i)
  have hc2 : ∀ (i : Fin n) (j : Fin 3), ContDiff ℝ 2 fun s => L i s j := fun i j =>
    (hc i j).of_le (by norm_cast)
  have hd : ∀ (i : Fin n) (j : Fin 3), Differentiable ℝ fun s => L i s j := fun i j =>
    (hc i j).differentiable (by simp)
  have hdd : ∀ (i : Fin n) (j : Fin 3), Differentiable ℝ (deriv fun s => L i s j) := fun i j =>
    ((contDiff_succ_iff_deriv (n := 1)).1 (hc2 i j)).2.2.differentiable (by norm_num)
  have hne : ∀ i t, deriv (fun s => L i s 0) t ≠ 0 ∨ deriv (fun s => L i s 1) t ≠ 0 ∨
      deriv (fun s => L i s 2) t ≠ 0 := by
    intro i t
    by_contra hcon
    simp only [not_or, not_not] at hcon
    apply L.deriv_ne_zero i t
    have hdiff : DifferentiableAt ℝ (L i) t := (L.contDiff i).differentiable (by simp) t
    ext j
    rw [deriv_euclidean_apply hdiff j]
    fin_cases j
    · exact hcon.1
    · exact hcon.2.1
    · exact hcon.2.2
  obtain ⟨a, b, hab⟩ := GenericHeight.exists_shear_nondegenerate
    (x := fun i s => L i s 0) (y := fun i s => L i s 1) (z := fun i s => L i s 2)
    (fun i => hc2 i 0) (fun i => hc2 i 1) (fun i => hc2 i 2) hne
  refine ⟨L.shear a b, L.isotopic_shear a b, fun i t => ?_⟩
  have hfun : (fun s => L.shear a b i s 2) =
      fun s => L i s 2 + a * L i s 0 + b * L i s 1 := by
    funext s
    simp
  have hderiv : deriv (fun s => L i s 2 + a * L i s 0 + b * L i s 1) =
      fun s => deriv (fun s => L i s 2) s + a * deriv (fun s => L i s 0) s
        + b * deriv (fun s => L i s 1) s := by
    funext s
    exact ((((hd i 2) s).hasDerivAt.add (((hd i 0) s).hasDerivAt.const_mul a)).add
      (((hd i 1) s).hasDerivAt.const_mul b)).deriv
  have hderiv2 : deriv (fun s => deriv (fun s => L i s 2) s + a * deriv (fun s => L i s 0) s
        + b * deriv (fun s => L i s 1) s) t =
      deriv (deriv fun s => L i s 2) t + a * deriv (deriv fun s => L i s 0) t
        + b * deriv (deriv fun s => L i s 1) t :=
    ((((hdd i 2) t).hasDerivAt.add (((hdd i 0) t).hasDerivAt.const_mul a)).add
      (((hdd i 1) t).hasDerivAt.const_mul b)).deriv
  rw [hfun, hderiv, hderiv2]
  intro h1 h2
  exact hab i t (by linarith) (by linarith)

end Link

end Knot

end

end

section

/-!
## Heights on standard knots

The height of a point of `ℝ³` is its third coordinate.  This section computes the height and its
first two derivatives along some explicit knots, for use in examples of Morse knots and of bridge
numbers.  Everything is stated for plain real functions and coordinates of curves.

* `Knot.sin_nondegenerate`, `Knot.sin_three_nondegenerate`: the functions `sin t` and `sin 3t` have
  only non-degenerate critical points.
* `Knot.isLocalMax_sin_iff`, `Knot.isLocalMin_sin_iff`: the local extrema of the sine.
* `Knot.mapEquiv_rotX_unknot_apply`: the quarter turn about the first axis takes the plane circle to
  the vertical circle `(cos t, 0, sin t)`.
* `Knot.cubicCircle`: the knot `(cos t, sin t, sin³ t)`, on which the height has a degenerate
  critical point.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-! ### The sine -/

/-- The critical points of the sine are non-degenerate. -/
theorem sin_nondegenerate (t : ℝ) (h : deriv (fun s => Real.sin s) t = 0) :
    deriv (deriv fun s => Real.sin s) t ≠ 0 := by
  simp only [Real.deriv_sin, Real.deriv_cos'] at h ⊢
  intro h1
  have h2 := Real.sin_sq_add_cos_sq t
  have h3 : Real.sin t = 0 := by linarith
  rw [h, h3] at h2
  norm_num at h2

/-- The sine has a local maximum exactly at the points where its value is `1`. -/
theorem isLocalMax_sin_iff (t : ℝ) : IsLocalMax (fun s => Real.sin s) t ↔ Real.sin t = 1 := by
  constructor
  · intro h
    have h0 : deriv (fun s => Real.sin s) t = 0 := h.deriv_eq_zero
    simp only [Real.deriv_sin] at h0
    have h2 := Real.sin_sq_add_cos_sq t
    rw [h0] at h2
    have h3 : (Real.sin t - 1) * (Real.sin t + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · have hm : Real.sin t = -1 := by linarith
      have hmin : IsLocalMin (fun s => Real.sin s) t :=
        Filter.Eventually.of_forall fun s => by
          change Real.sin t ≤ Real.sin s
          rw [hm]
          exact Real.neg_one_le_sin s
      have hconst : (fun s => Real.sin s) =ᶠ[nhds t] fun _ => Real.sin t := by
        filter_upwards [h, hmin] with s h5 h6
        exact le_antisymm h5 h6
      have hd : deriv (deriv fun s => Real.sin s) t = deriv (deriv fun _ : ℝ => Real.sin t) t :=
        hconst.deriv.deriv_eq
      simp only [Real.deriv_sin, Real.deriv_cos', deriv_const'] at hd
      rw [hm] at hd
      norm_num at hd
  · intro h
    exact Filter.Eventually.of_forall fun s => by
      change Real.sin s ≤ Real.sin t
      rw [h]
      exact Real.sin_le_one s

/-- The sine has a local minimum exactly at the points where its value is `-1`. -/
theorem isLocalMin_sin_iff (t : ℝ) : IsLocalMin (fun s => Real.sin s) t ↔ Real.sin t = -1 := by
  have h1 : IsLocalMin (fun s => Real.sin s) t ↔ IsLocalMax (fun s => Real.sin s) (-t) := by
    constructor
    · intro h
      have h2 : IsLocalMax (fun s => -Real.sin s) t := h.neg
      have h3 : Filter.Tendsto (fun s : ℝ => -s) (nhds (-t)) (nhds t) := by
        have := (continuous_neg (G := ℝ)).tendsto (-t)
        rwa [neg_neg] at this
      have h4 := h3.eventually h2
      filter_upwards [h4] with s hs
      simpa [Real.sin_neg] using hs
    · intro h
      have h3 : Filter.Tendsto (fun s : ℝ => -s) (nhds t) (nhds (-t)) :=
        (continuous_neg (G := ℝ)).tendsto t
      have h4 := h3.eventually h
      filter_upwards [h4] with s hs
      have : Real.sin (-s) ≤ Real.sin (-t) := hs
      rw [Real.sin_neg, Real.sin_neg] at this
      change Real.sin t ≤ Real.sin s
      linarith
  rw [h1, isLocalMax_sin_iff, Real.sin_neg]
  constructor <;> intro h <;> linarith

/-! ### The function `sin 3t` -/

/-- The derivative of `sin 3t`. -/
theorem deriv_sin_three : deriv (fun s : ℝ => Real.sin (3 * s)) = fun t => 3 * Real.cos (3 * t) :=
  funext fun t => (hasDerivAt_sin_mul 3 t).deriv

/-- The second derivative of `sin 3t`. -/
theorem deriv_deriv_sin_three (t : ℝ) :
    deriv (deriv fun s : ℝ => Real.sin (3 * s)) t = -(9 * Real.sin (3 * t)) := by
  rw [deriv_sin_three]
  have h := ((hasDerivAt_cos_mul 3 t).const_mul 3).deriv
  rw [h]
  ring

/-- The critical points of `sin 3t` are non-degenerate. -/
theorem sin_three_nondegenerate (t : ℝ) (h : deriv (fun s : ℝ => Real.sin (3 * s)) t = 0) :
    deriv (deriv fun s : ℝ => Real.sin (3 * s)) t ≠ 0 := by
  rw [deriv_deriv_sin_three]
  rw [deriv_sin_three] at h
  intro h1
  have h2 := Real.sin_sq_add_cos_sq (3 * t)
  have h3 : Real.sin (3 * t) = 0 := by linarith
  have h4 : Real.cos (3 * t) = 0 := by linarith
  rw [h3, h4] at h2
  norm_num at h2

/-- The parameter `π / 6` is a critical point of `sin 3t`. -/
theorem deriv_sin_three_pi_div_six :
    deriv (fun s : ℝ => Real.sin (3 * s)) (Real.pi / 6) = 0 := by
  rw [deriv_sin_three]
  have e : 3 * (Real.pi / 6) = Real.pi / 2 := by ring
  simp only [e, Real.cos_pi_div_two, mul_zero]

/-- The parameter `5π / 6` is a critical point of `sin 3t`. -/
theorem deriv_sin_three_five_pi_div_six :
    deriv (fun s : ℝ => Real.sin (3 * s)) (5 * Real.pi / 6) = 0 := by
  rw [deriv_sin_three]
  have e : 3 * (5 * Real.pi / 6) = Real.pi / 2 + 2 * Real.pi := by ring
  simp only [e, Real.cos_add_two_pi, Real.cos_pi_div_two, mul_zero]

/-- The function `sin 3t` takes the value `1` at `π / 6`. -/
theorem sin_three_pi_div_six : Real.sin (3 * (Real.pi / 6)) = 1 := by
  have e : 3 * (Real.pi / 6) = Real.pi / 2 := by ring
  rw [e, Real.sin_pi_div_two]

/-- The function `sin 3t` takes the value `1` at `5π / 6`. -/
theorem sin_three_five_pi_div_six : Real.sin (3 * (5 * Real.pi / 6)) = 1 := by
  have e : 3 * (5 * Real.pi / 6) = Real.pi / 2 + 2 * Real.pi := by ring
  rw [e, Real.sin_add_two_pi, Real.sin_pi_div_two]

/-- The points of the trefoil with parameters `π / 6` and `5π / 6`, two of its three highest
points, are distinct: they are `(1, √3, 1)` and `(1, -√3, 1)`. -/
theorem leftTrefoil_pi_div_six_ne :
    leftTrefoil 0 (Real.pi / 6) ≠ leftTrefoil 0 (5 * Real.pi / 6) := by
  intro h
  have h1 : (2 + Real.cos (3 * (Real.pi / 6))) * Real.sin (2 * (Real.pi / 6)) =
      (2 + Real.cos (3 * (5 * Real.pi / 6))) * Real.sin (2 * (5 * Real.pi / 6)) :=
    congrFun (congrArg WithLp.ofLp h) 1
  have e1 : 3 * (Real.pi / 6) = Real.pi / 2 := by ring
  have e2 : 3 * (5 * Real.pi / 6) = Real.pi / 2 + 2 * Real.pi := by ring
  have e3 : 2 * (Real.pi / 6) = Real.pi / 3 := by ring
  have e4 : 2 * (5 * Real.pi / 6) = -(Real.pi / 3) + 2 * Real.pi := by ring
  rw [e1, e2, e3, e4, Real.cos_add_two_pi, Real.cos_pi_div_two, Real.sin_add_two_pi,
    Real.sin_neg] at h1
  have hpos : 0 < Real.sin (Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

/-! ### The vertical circle -/

/-- The quarter turn about the first coordinate axis takes the plane circle `(cos t, sin t, 0)` to
the vertical circle `(cos t, 0, sin t)`. -/
theorem mapEquiv_rotX_unknot_apply (t : ℝ) :
    unknot.mapEquiv (rotX (Real.pi / 2)) 0 t = !₂[Real.cos t, 0, Real.sin t] := by
  change rotX (Real.pi / 2) (unknotCurve t) = _
  rw [rotX_apply]
  ext j
  fin_cases j <;> simp [unknotCurve]

/-! ### A circle with an inflection point of the height -/

/-- The closed curve `t ↦ (cos t, sin t, sin³ t)`: the unit circle of the plane `z = 0` lifted to
the graph of `(x, y) ↦ y³`. -/
def cubicCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos t, Real.sin t, Real.sin t ^ 3]

theorem contDiff_cubicCurve : ContDiff ℝ ∞ cubicCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin
  · exact Real.contDiff_sin.pow 3

theorem periodic_cubicCurve : Function.Periodic cubicCurve (2 * Real.pi) := by
  intro t
  simp only [cubicCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of the lifted circle. -/
theorem hasDerivAt_cubicCurve (t : ℝ) :
    HasDerivAt cubicCurve
      (!₂[-Real.sin t, Real.cos t, 3 * Real.sin t ^ 2 * Real.cos t] : EuclideanSpace ℝ (Fin 3))
      t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t
  · exact (Real.hasDerivAt_sin t).pow 3

theorem deriv_cubicCurve_ne_zero (t : ℝ) : deriv cubicCurve t ≠ 0 := by
  rw [(hasDerivAt_cubicCurve t).deriv]
  intro h
  have h0 : -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h) 1
  have h2 := Real.sin_sq_add_cos_sq t
  have h3 : Real.sin t = 0 := by linarith
  rw [h1, h3] at h2
  norm_num at h2

theorem cubicCurve_injective {s t : ℝ} (h : cubicCurve s = cubicCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  exists_int_sub_eq_of_cos_eq_of_sin_eq (congrFun (congrArg WithLp.ofLp h) 0)
    (congrFun (congrArg WithLp.ofLp h) 1)

/-- The knot `t ↦ (cos t, sin t, sin³ t)`, a trivial knot on which the height `sin³ t` has
isolated critical points, two of them degenerate (at `t = 0` and `t = π`). -/
def cubicCircle : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => cubicCurve) (fun _ => contDiff_cubicCurve)
    (fun _ => periodic_cubicCurve) (fun _ => deriv_cubicCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, cubicCurve_injective h⟩)

/-- The derivative of `sin³ t`. -/
theorem deriv_sin_cube :
    deriv (fun s : ℝ => Real.sin s ^ 3) = fun t => 3 * Real.sin t ^ 2 * Real.cos t :=
  funext fun t => ((Real.hasDerivAt_sin t).pow 3).deriv

/-- The second derivative of `sin³ t`. -/
theorem deriv_deriv_sin_cube (t : ℝ) :
    deriv (deriv fun s : ℝ => Real.sin s ^ 3) t =
      6 * Real.sin t * Real.cos t ^ 2 - 3 * Real.sin t ^ 3 := by
  rw [deriv_sin_cube]
  have h : HasDerivAt (fun t => 3 * Real.sin t ^ 2 * Real.cos t)
      (3 * (2 * Real.sin t ^ 1 * Real.cos t) * Real.cos t +
        3 * Real.sin t ^ 2 * -Real.sin t) t :=
    (((Real.hasDerivAt_sin t).pow 2).const_mul 3).mul (Real.hasDerivAt_cos t)
  rw [h.deriv]
  ring

/-- The zeros of the sine are isolated. -/
theorem eventually_sin_ne_zero (t : ℝ) : ∀ᶠ s in nhdsWithin t {t}ᶜ, Real.sin s ≠ 0 := by
  by_cases h : Real.sin t = 0
  · have hc : Real.cos t ≠ 0 := by
      intro hc
      have h2 := Real.sin_sq_add_cos_sq t
      rw [h, hc] at h2
      norm_num at h2
    exact (Real.hasDerivAt_sin t).eventually_ne hc
  · exact (Real.continuous_sin.continuousAt.eventually_ne h).filter_mono nhdsWithin_le_nhds

/-- The zeros of the cosine are isolated. -/
theorem eventually_cos_ne_zero (t : ℝ) : ∀ᶠ s in nhdsWithin t {t}ᶜ, Real.cos s ≠ 0 := by
  by_cases h : Real.cos t = 0
  · have hc : -Real.sin t ≠ 0 := by
      intro hc
      have h2 := Real.sin_sq_add_cos_sq t
      have h3 : Real.sin t = 0 := by linarith
      rw [h, h3] at h2
      norm_num at h2
    exact (Real.hasDerivAt_cos t).eventually_ne hc
  · exact (Real.continuous_cos.continuousAt.eventually_ne h).filter_mono nhdsWithin_le_nhds

/-- The critical points of `sin³ t` are isolated. -/
theorem eventually_deriv_sin_cube_ne_zero (t : ℝ) :
    ∀ᶠ s in nhdsWithin t {t}ᶜ, deriv (fun s : ℝ => Real.sin s ^ 3) s ≠ 0 := by
  rw [deriv_sin_cube]
  filter_upwards [eventually_sin_ne_zero t, eventually_cos_ne_zero t] with s h1 h2
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h1)) h2

end Knot

end

end

section

/-!
## Extrema of a coordinate along a link

Along each component of a link in `ℝ³` every coordinate is a smooth periodic function of the
parameter.  It therefore attains its maximum and its minimum, and when its critical points are
non-degenerate its local maxima lie at finitely many points of the component.  Everything is stated
for the coordinate functions `fun s => L i s j` themselves.

* `Knot.Link.exists_forall_coord_le`, `Knot.Link.exists_forall_coord_ge`: a coordinate attains its
  maximum and its minimum along a component.
* `Knot.Link.exists_isLocalMax_coord`: hence it has a local maximum.
* `Knot.Link.finite_setOf_isLocalMax_coord`: if its critical points are non-degenerate, the points
  of the component at which it has a local maximum are finite in number.
* `Knot.Link.coord_lt_of_nondegenerate`: if its critical points are non-degenerate, it is
  not constant: its minimum is smaller than its maximum.
* `Knot.Link.encard_setOf_isLocalMin_coord_eq`: if its critical points are non-degenerate, it has
  a local minimum at as many points of the component as it has a local maximum.
* `Knot.Link.encard_critical_coord_eq_two_mul`: and twice as many critical parameters in a
  period.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

variable {n : ℕ}

/-- Each coordinate of a component of a link in `ℝ³` is a smooth function of the parameter. -/
theorem contDiff_coord (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (j : Fin 3) : ContDiff ℝ ∞ fun s => L i s j :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp (L.contDiff i)

/-- Each coordinate of a component of a link in `ℝ³` has period `2π`. -/
theorem periodic_coord (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (j : Fin 3) : Function.Periodic (fun s => L i s j) (2 * Real.pi) := fun s => by
  change L i (s + 2 * Real.pi) j = L i s j
  rw [L.periodic i s]

/-- Each coordinate attains its maximum along each component of a link, at a parameter of
`[0, 2π)`. -/
theorem exists_forall_coord_le
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (j : Fin 3) : ∃ t ∈ Set.Ico 0 (2 * Real.pi), ∀ s, L i s j ≤ L i t j := by
  obtain ⟨t, ht, h⟩ := NondegenerateCritical.exists_forall_le_of_periodic
    (L.contDiff_coord i j).continuous Real.two_pi_pos (L.periodic_coord i j) 0
  rw [zero_add] at ht
  exact ⟨t, ht, h⟩

/-- Each coordinate attains its minimum along each component of a link, at a parameter of
`[0, 2π)`. -/
theorem exists_forall_coord_ge
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (j : Fin 3) : ∃ t ∈ Set.Ico 0 (2 * Real.pi), ∀ s, L i t j ≤ L i s j := by
  obtain ⟨t, ht, h⟩ := NondegenerateCritical.exists_forall_ge_of_periodic
    (L.contDiff_coord i j).continuous Real.two_pi_pos (L.periodic_coord i j) 0
  rw [zero_add] at ht
  exact ⟨t, ht, h⟩

/-- Each coordinate has a local maximum along each component of a link. -/
theorem exists_isLocalMax_coord
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (j : Fin 3) : ∃ t, IsLocalMax (fun s => L i s j) t := by
  obtain ⟨t, -, h⟩ := L.exists_forall_coord_le i j
  exact ⟨t, Filter.Eventually.of_forall h⟩

/-- Each coordinate has a local minimum along each component of a link. -/
theorem exists_isLocalMin_coord
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (j : Fin 3) : ∃ t, IsLocalMin (fun s => L i s j) t := by
  obtain ⟨t, -, h⟩ := L.exists_forall_coord_ge i j
  exact ⟨t, Filter.Eventually.of_forall h⟩

/-- A local maximum of a periodic function stays one after a shift of the parameter by a
period. -/
theorem isLocalMax_sub_of_periodic {h : ℝ → ℝ} {c : ℝ} (hp : Function.Periodic h c) {t : ℝ}
    (ht : IsLocalMax h t) : IsLocalMax h (t - c) := by
  have h1 : Filter.Tendsto (fun s : ℝ => s + c) (nhds (t - c)) (nhds t) := by
    have h2 := (continuous_add_const c).tendsto (t - c)
    rwa [sub_add_cancel] at h2
  have h3 := h1.eventually ht
  filter_upwards [h3] with s hs
  have h4 : h (s + c) ≤ h t := hs
  rw [hp s] at h4
  rw [hp.sub_eq t]
  exact h4

/-- If the critical points of a coordinate along a component of a link are non-degenerate, then
the points of the component at which the coordinate has a local maximum are finite in number. -/
theorem finite_setOf_isLocalMax_coord
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (j : Fin 3)
    (hM : ∀ t, deriv (fun s => L i s j) t = 0 → deriv (deriv fun s => L i s j) t ≠ 0) :
    {p | ∃ t, L i t = p ∧ IsLocalMax (fun s => L i s j) t}.Finite := by
  have hfin := NondegenerateCritical.finite_isLocalMax
    ((L.contDiff_coord i j).of_le (by norm_cast)) hM 0 (2 * Real.pi)
  refine (hfin.image (L i)).subset ?_
  rintro p ⟨t, rfl, ht⟩
  have hpos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  refine ⟨toIcoMod hpos 0 t, ⟨?_, ?_⟩, ?_⟩
  · have := toIcoMod_mem_Ico hpos 0 t
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  · rw [toIcoMod]
    exact isLocalMax_sub_of_periodic ((L.periodic_coord i j).zsmul _) ht
  · rw [toIcoMod]
    exact (L.periodic i).sub_zsmul_eq _

/-- If the critical points of a coordinate along a component of a link are non-degenerate, the
coordinate is not constant along the component: it is smaller at a point of minimum than at a
point of maximum. -/
theorem coord_lt_of_nondegenerate
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (j : Fin 3)
    (hM : ∀ t, deriv (fun s => L i s j) t = 0 → deriv (deriv fun s => L i s j) t ≠ 0)
    {a b : ℝ} (ha : ∀ s, L i a j ≤ L i s j) (hb : ∀ s, L i s j ≤ L i b j) :
    L i a j < L i b j := by
  refine lt_of_le_of_ne (ha b) fun hab => ?_
  have hconst : (fun s => L i s j) = fun _ => L i a j := by
    funext s
    exact le_antisymm (hab ▸ hb s) (ha s)
  have h0 := hM a
  rw [hconst] at h0
  simp at h0

/-- A local minimum of a periodic function stays one after a shift of the parameter by a
period. -/
theorem isLocalMin_sub_of_periodic {h : ℝ → ℝ} {c : ℝ} (hp : Function.Periodic h c) {t : ℝ}
    (ht : IsLocalMin h t) : IsLocalMin h (t - c) := by
  have h1 : Filter.Tendsto (fun s : ℝ => s + c) (nhds (t - c)) (nhds t) := by
    have h2 := (continuous_add_const c).tendsto (t - c)
    rwa [sub_add_cancel] at h2
  have h3 := h1.eventually ht
  filter_upwards [h3] with s hs
  have h4 : h t ≤ h (s + c) := hs
  rw [hp s] at h4
  rw [hp.sub_eq t]
  exact h4

/-- Counting points of a component of a link amounts to counting parameters in `[0, 2π)`: for a
property of parameters that is invariant under shifts by multiples of `2π`, the points of the
component with a parameter having the property are as many as such parameters in `[0, 2π)`. -/
theorem encard_setOf_apply_eq
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (P : ℝ → Prop) (hP : ∀ t (k : ℤ), P t → P (t - k • (2 * Real.pi))) :
    {p | ∃ t, L i t = p ∧ P t}.encard =
      {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ P t}.encard := by
  have hpos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have himage : L i '' {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ P t} =
      {p | ∃ t, L i t = p ∧ P t} := by
    ext p
    constructor
    · rintro ⟨t, ⟨-, ht⟩, rfl⟩
      exact ⟨t, rfl, ht⟩
    · rintro ⟨t, rfl, ht⟩
      have hmem := toIcoMod_mem_Ico hpos 0 t
      rw [zero_add] at hmem
      exact ⟨toIcoMod hpos 0 t, ⟨hmem, hP t _ ht⟩, (L.periodic i).sub_zsmul_eq _⟩
  have hinj : Set.InjOn (L i) {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ P t} := by
    intro s hs t ht hst
    obtain ⟨-, k, hk⟩ := L.injective hst
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hgt
      · have h3 : k ≤ -1 := by omega
        have h4 : (k : ℝ) ≤ -1 := by exact_mod_cast h3
        nlinarith [hs.1.1, hs.1.2, ht.1.1, ht.1.2]
      · have h3 : 1 ≤ k := by omega
        have h4 : (1 : ℝ) ≤ k := by exact_mod_cast h3
        nlinarith [hs.1.1, hs.1.2, ht.1.1, ht.1.2]
    rw [hk0, Int.cast_zero, zero_mul] at hk
    linarith
  rw [← himage, hinj.encard_image]

/-- The points of a component at which a coordinate has a local maximum are as many as the
parameters in `[0, 2π)` at which it has one. -/
theorem encard_setOf_isLocalMax_coord
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (j : Fin 3) :
    {p | ∃ t, L i t = p ∧ IsLocalMax (fun s => L i s j) t}.encard =
      {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ IsLocalMax (fun s => L i s j) t}.encard :=
  L.encard_setOf_apply_eq i _ fun _ k ht =>
    isLocalMax_sub_of_periodic ((L.periodic_coord i j).zsmul k) ht

/-- The points of a component at which a coordinate has a local minimum are as many as the
parameters in `[0, 2π)` at which it has one. -/
theorem encard_setOf_isLocalMin_coord
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (j : Fin 3) :
    {p | ∃ t, L i t = p ∧ IsLocalMin (fun s => L i s j) t}.encard =
      {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ IsLocalMin (fun s => L i s j) t}.encard :=
  L.encard_setOf_apply_eq i _ fun _ k ht =>
    isLocalMin_sub_of_periodic ((L.periodic_coord i j).zsmul k) ht

/-- If the critical points of a coordinate along a component of a link are non-degenerate, the
coordinate has a local minimum at as many points of the component as it has a local maximum. -/
theorem encard_setOf_isLocalMin_coord_eq
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (j : Fin 3)
    (hM : ∀ t, deriv (fun s => L i s j) t = 0 → deriv (deriv fun s => L i s j) t ≠ 0) :
    {p | ∃ t, L i t = p ∧ IsLocalMin (fun s => L i s j) t}.encard =
      {p | ∃ t, L i t = p ∧ IsLocalMax (fun s => L i s j) t}.encard := by
  rw [L.encard_setOf_isLocalMin_coord i j, L.encard_setOf_isLocalMax_coord i j]
  have h := NondegenerateCritical.encard_isLocalMax_eq_encard_isLocalMin
    ((L.contDiff_coord i j).of_le (by norm_cast)) hM (L.periodic_coord i j) Real.two_pi_pos 0
  rw [zero_add] at h
  exact h.symm

/-- If the critical points of a coordinate along a component of a link are non-degenerate, the
coordinate has twice as many critical parameters in `[0, 2π)` as points of the component at
which it has a local maximum. -/
theorem encard_critical_coord_eq_two_mul
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (j : Fin 3)
    (hM : ∀ t, deriv (fun s => L i s j) t = 0 → deriv (deriv fun s => L i s j) t ≠ 0) :
    {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ deriv (fun s => L i s j) t = 0}.encard =
      2 * {p | ∃ t, L i t = p ∧ IsLocalMax (fun s => L i s j) t}.encard := by
  rw [L.encard_setOf_isLocalMax_coord i j]
  have h := NondegenerateCritical.encard_critical_eq_two_mul
    ((L.contDiff_coord i j).of_le (by norm_cast)) hM (L.periodic_coord i j) Real.two_pi_pos 0
  rw [zero_add] at h
  exact h

end Link

end Knot


end

section

/-!
## Maxima of the height on explicit knots

The maxima of the height (the third coordinate) on a knot `K` in `ℝ³` are the points `K 0 t` at
whose parameter `t` the function `fun s => K 0 s 2` has a local maximum.  This section determines
them on two trivial knots, in terms of these plain functions:

* `Knot.setOf_isLocalMax_rotX_unknot`: on the vertical circle `(cos t, 0, sin t)` the only maximum
  is the top point `(0, 0, 1)`;
* `Knot.setOf_isLocalMin_rotX_unknot`: its only minimum is the bottom point `(0, 0, -1)`;
* `Knot.exists_hump`: the hump `(cos t, 0, sin t + cos² t - 1/2)` is a knot isotopic to the plane
  circle, the critical points of the height on it are non-degenerate, and it has exactly two
  maxima.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The height along the vertical circle `(cos t, 0, sin t)` is `sin t`. -/
theorem coord_two_rotX_unknot :
    (fun s => unknot.mapEquiv (rotX (Real.pi / 2)) 0 s 2) = fun s => Real.sin s := by
  funext s
  rw [mapEquiv_rotX_unknot_apply]
  rfl

/-- On the vertical circle `(cos t, 0, sin t)` the height has a local maximum at the top point
`(0, 0, 1)` only. -/
theorem setOf_isLocalMax_rotX_unknot :
    {p | ∃ t, unknot.mapEquiv (rotX (Real.pi / 2)) 0 t = p ∧
      IsLocalMax (fun s => unknot.mapEquiv (rotX (Real.pi / 2)) 0 s 2) t} = {!₂[0, 0, 1]} := by
  rw [coord_two_rotX_unknot]
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, rfl, ht⟩
    rw [isLocalMax_sin_iff] at ht
    have hc : Real.cos t = 0 := by
      have h2 := Real.sin_sq_add_cos_sq t
      rw [ht] at h2
      have h3 : Real.cos t ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 h3
    rw [mapEquiv_rotX_unknot_apply, ht, hc]
  · rintro rfl
    refine ⟨Real.pi / 2, ?_, ?_⟩
    · rw [mapEquiv_rotX_unknot_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]
    · rw [isLocalMax_sin_iff, Real.sin_pi_div_two]

/-- On the vertical circle `(cos t, 0, sin t)` the height has a local minimum at the bottom point
`(0, 0, -1)` only. -/
theorem setOf_isLocalMin_rotX_unknot :
    {p | ∃ t, unknot.mapEquiv (rotX (Real.pi / 2)) 0 t = p ∧
      IsLocalMin (fun s => unknot.mapEquiv (rotX (Real.pi / 2)) 0 s 2) t} = {!₂[0, 0, -1]} := by
  rw [coord_two_rotX_unknot]
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, rfl, ht⟩
    rw [isLocalMin_sin_iff] at ht
    have hc : Real.cos t = 0 := by
      have h2 := Real.sin_sq_add_cos_sq t
      rw [ht] at h2
      have h3 : Real.cos t ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 h3
    rw [mapEquiv_rotX_unknot_apply, ht, hc]
  · rintro rfl
    refine ⟨-(Real.pi / 2), ?_, ?_⟩
    · rw [mapEquiv_rotX_unknot_apply, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
    · rw [isLocalMin_sin_iff, Real.sin_neg, Real.sin_pi_div_two]

/-- The top and the bottom point of the vertical circle are distinct. -/
theorem top_ne_bottom :
    (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ≠ !₂[0, 0, -1] := by
  intro h
  have h2 : (1 : ℝ) = -1 := congrFun (congrArg WithLp.ofLp h) 2
  norm_num at h2

/-- The hump `(cos t, 0, sin t + cos² t - 1/2)` is a knot isotopic to the plane circle, the
critical points of the height on it are non-degenerate, and the height has exactly two maxima on
it, at the parameters `π / 6` and `5π / 6`. -/
theorem exists_hump :
    ∃ H : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, H 0 t = !₂[Real.cos t, 0, Real.sin t + Real.cos t ^ 2 - 1 / 2]) ∧
      unknot.IsotopicB H ∧
      (∀ t, deriv (fun s => H 0 s 2) t = 0 → deriv (deriv fun s => H 0 s 2) t ≠ 0) ∧
      {p | ∃ t, H 0 t = p ∧ IsLocalMax (fun s => H 0 s 2) t}.encard = 2 := by
  have hpi := Real.pi_pos
  let H : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
    Link.ofContDiff (fun _ => Kontsevich.humpCurve) (fun _ => Kontsevich.contDiff_humpCurve)
      (fun _ => Kontsevich.periodic_humpCurve) (fun _ => Kontsevich.deriv_humpCurve_ne_zero)
      (fun i j _ _ h => ⟨Subsingleton.elim i j, Kontsevich.humpCurve_injective h⟩)
  have hh : (fun s => H 0 s 2) = Kontsevich.humpHeight := rfl
  refine ⟨H, fun t => rfl, ?_, ?_, ?_⟩
  · exact Link.isotopic_of_curveFamily unknot H (fun u _ t => Kontsevich.humpFamily u t)
      (fun _ => Kontsevich.contDiff_humpFamily) (fun u _ _ => Kontsevich.periodic_humpFamily u)
      (fun u _ _ t => Kontsevich.deriv_humpFamily_ne_zero u t)
      (fun u _ i j s t h => ⟨Subsingleton.elim i j, Kontsevich.humpFamily_injective h⟩)
      (fun i t => by rw [Kontsevich.humpFamily_zero]; rfl)
      (fun i t => by rw [Kontsevich.humpFamily_one]; rfl)
  · intro t h
    rw [hh] at h ⊢
    exact Kontsevich.deriv_deriv_humpHeight_ne_zero h
  · rw [hh]
    have hset : {p | ∃ t, H 0 t = p ∧ IsLocalMax Kontsevich.humpHeight t} =
        {H 0 (Real.pi / 6), H 0 (5 * Real.pi / 6)} := by
      ext p
      constructor
      · rintro ⟨t, rfl, ht⟩
        have hpos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
        have hsmem : toIcoMod hpos 0 t ∈ Set.Ico 0 (2 * Real.pi) := by
          have := toIcoMod_mem_Ico hpos 0 t
          rwa [zero_add] at this
        have hHs : H 0 (toIcoMod hpos 0 t) = H 0 t := by
          rw [toIcoMod]
          exact (H.periodic 0).sub_zsmul_eq _
        have hmax : IsLocalMax Kontsevich.humpHeight (toIcoMod hpos 0 t) := by
          rw [toIcoMod]
          exact Link.isLocalMax_sub_of_periodic (Kontsevich.periodic_humpHeight.zsmul _) ht
        have hcrit : toIcoMod hpos 0 t ∈
            {s | s ∈ Set.Ico 0 (2 * Real.pi) ∧ deriv Kontsevich.humpHeight s = 0} :=
          ⟨hsmem, hmax.deriv_eq_zero⟩
        rw [Kontsevich.critical_humpHeight_Ico] at hcrit
        rcases hcrit with h | h | h | h
        · left
          rw [← hHs, h]
        · rw [h] at hmax
          exact absurd hmax Kontsevich.not_isLocalMax_humpHeight_pi_div_two
        · right
          rw [← hHs, h]
          rfl
        · rw [h] at hmax
          exact absurd hmax Kontsevich.not_isLocalMax_humpHeight_three_pi_div_two
      · rintro (rfl | rfl)
        · exact ⟨Real.pi / 6, rfl, Kontsevich.isLocalMax_humpHeight_pi_div_six⟩
        · exact ⟨5 * Real.pi / 6, rfl, Kontsevich.isLocalMax_humpHeight_five_pi_div_six⟩
    rw [hset, Set.encard_pair]
    intro h
    have h0 : Real.cos (Real.pi / 6) = Real.cos (5 * Real.pi / 6) :=
      congrFun (congrArg WithLp.ofLp h) 0
    have e : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
    rw [e, Real.cos_pi_sub] at h0
    have hc : 0 < Real.cos (Real.pi / 6) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    linarith

end Knot


end

section

/-!
## The direction of the height

Every unit vector `v` of `ℝ³` is carried to the vertical unit vector `(0, 0, 1)` by a rotation
that is the end of a smooth path of rotations starting at the identity.  Such a rotation moves
every link by an isotopy, and it turns the function `⟪v, ·⟫` on a knot into the third coordinate
on the rotated knot.  So counting the maxima of `⟪v, ·⟫` on the knots of an isotopy class gives
the same numbers for every direction `v`.

* `Knot.Link.isotopic_mapEquiv_of_isometry_path`: a link is isotopic to its image under the end
  of a smooth path of linear isometries starting at the identity.
* `Knot.exists_isometry_apply_eq_vertical`: the rotation for a unit vector `v`.
* `Knot.exists_isotopic_direction_iff`: a knot is isotopic to a knot with `n` maxima of `⟪v, ·⟫`
  and only non-degenerate critical points if and only if the same holds for the third coordinate.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

/-- A link is isotopic to its image under the end of a smooth path of linear isometries that
starts at the identity. -/
theorem isotopic_mapEquiv_of_isometry_path {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (L : Link 𝓘(ℝ, E) E n) (R : ℝ → E ≃ₗᵢ[ℝ] E)
    (h0 : R 0 = LinearIsometryEquiv.refl ℝ E)
    (hR : ContDiff ℝ ∞ fun q : ℝ × E => R q.1 q.2) :
    L.IsotopicB (L.mapEquiv (R 1).toContinuousLinearEquiv) := by
  have h := L.isotopic_mapEquiv_of_family (fun u => (R u).toContinuousLinearEquiv) hR
  have e : L.mapEquiv (R 0).toContinuousLinearEquiv = L := by
    ext1 i t
    rw [mapEquiv_apply, h0]
    rfl
  rwa [e] at h

end Link

/-- Every unit vector of `ℝ³` is carried to the vertical unit vector `(0, 0, 1)` by a linear
isometry under which every link is isotopic to its image. -/
theorem exists_isometry_apply_eq_vertical (v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ = 1) :
    ∃ A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      A v = EuclideanSpace.single 2 1 ∧
      ∀ {n : ℕ} (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
        L.IsotopicB (L.mapEquiv A.toContinuousLinearEquiv) := by
  have he : ‖(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have hw : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  by_cases hne : v = -EuclideanSpace.single 2 1
  · have h1 : v ≠ -(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
      rw [hne]
      intro h
      have h2 := congrFun (congrArg WithLp.ofLp h) 0
      simp at h2
    have h2 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) ≠
        -EuclideanSpace.single 2 1 := by
      intro h
      have h2 := congrFun (congrArg WithLp.ofLp h) 0
      simp at h2
    obtain ⟨R₁, h10, h11, h1s, -, -⟩ := InnerProductGeometry.exists_rotation_path hw hv h1
    obtain ⟨R₂, h20, h21, h2s, -, -⟩ := InnerProductGeometry.exists_rotation_path he hw h2
    refine ⟨(R₁ 1).trans (R₂ 1), ?_, fun L => ?_⟩
    · rw [LinearIsometryEquiv.trans_apply, h11, h21]
    · have i1 := L.isotopic_mapEquiv_of_isometry_path R₁ h10 h1s
      have i2 := (L.mapEquiv (R₁ 1).toContinuousLinearEquiv).isotopic_mapEquiv_of_isometry_path
        R₂ h20 h2s
      exact i1.trans i2
  · obtain ⟨R, h0, h1, hs, -, -⟩ := InnerProductGeometry.exists_rotation_path he hv hne
    exact ⟨R 1, h1, fun L => L.isotopic_mapEquiv_of_isometry_path R h0 hs⟩

/-- For a linear isometry `A` carrying the unit vector `v` to the vertical unit vector, the third
coordinate of `A x` is the inner product of `v` and `x`. -/
theorem isometry_apply_two {A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} (hA : A v = EuclideanSpace.single 2 1)
    (x : EuclideanSpace ℝ (Fin 3)) : (A x) 2 = inner ℝ v x := by
  have h : inner ℝ (A v) (A x) = inner ℝ v x := A.inner_map_map v x
  rw [hA, EuclideanSpace.inner_single_left] at h
  simpa using h

/-- **The direction of the height does not matter.**  For a unit vector `v` of `ℝ³`, a knot is
isotopic to a knot on which the function `⟪v, ·⟫` has only non-degenerate critical points and
exactly `n` local maxima if and only if it is isotopic to a knot on which the third coordinate
has only non-degenerate critical points and exactly `n` local maxima. -/
theorem exists_isotopic_direction_iff
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ = 1) (n : ℕ) :
    (∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1, K.IsotopicB K' ∧
      (∀ t, deriv (fun s => inner ℝ v (K' 0 s)) t = 0 →
        deriv (deriv fun s => inner ℝ v (K' 0 s)) t ≠ 0) ∧
      {p | ∃ t, K' 0 t = p ∧ IsLocalMax (fun s => inner ℝ v (K' 0 s)) t}.encard = n) ↔
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1, K.IsotopicB K' ∧
      (∀ t, deriv (fun s => K' 0 s 2) t = 0 → deriv (deriv fun s => K' 0 s 2) t ≠ 0) ∧
      {p | ∃ t, K' 0 t = p ∧ IsLocalMax (fun s => K' 0 s 2) t}.encard = n := by
  obtain ⟨A, hA, hiso⟩ := exists_isometry_apply_eq_vertical v hv
  constructor
  · rintro ⟨K', h1, h2, h3⟩
    have hcoord : (fun s => K'.mapEquiv A.toContinuousLinearEquiv 0 s 2) =
        fun s => inner ℝ v (K' 0 s) := funext fun s => isometry_apply_two hA (K' 0 s)
    refine ⟨K'.mapEquiv A.toContinuousLinearEquiv, h1.trans (hiso K'), ?_, ?_⟩
    · rw [hcoord]
      exact h2
    · rw [hcoord, ← h3]
      have himage : {p | ∃ t, K'.mapEquiv A.toContinuousLinearEquiv 0 t = p ∧
          IsLocalMax (fun s => inner ℝ v (K' 0 s)) t} =
          A '' {p | ∃ t, K' 0 t = p ∧ IsLocalMax (fun s => inner ℝ v (K' 0 s)) t} := by
        ext p
        constructor
        · rintro ⟨t, rfl, ht⟩
          exact ⟨K' 0 t, ⟨t, rfl, ht⟩, rfl⟩
        · rintro ⟨q, ⟨t, rfl, ht⟩, rfl⟩
          exact ⟨t, rfl, ht⟩
      rw [himage, A.injective.injOn.encard_image]
  · rintro ⟨K'', h1, h2, h3⟩
    have hback : (K''.mapEquiv A.symm.toContinuousLinearEquiv).mapEquiv
        A.toContinuousLinearEquiv = K'' := by
      ext1 i t
      exact A.apply_symm_apply (K'' i t)
    have hiso' : K''.IsotopicB (K''.mapEquiv A.symm.toContinuousLinearEquiv) := by
      have h := hiso (K''.mapEquiv A.symm.toContinuousLinearEquiv)
      rw [hback] at h
      exact h.symm
    have hcoord : (fun s => inner ℝ v (K''.mapEquiv A.symm.toContinuousLinearEquiv 0 s)) =
        fun s => K'' 0 s 2 := by
      funext s
      rw [← isometry_apply_two hA]
      exact congrFun (congrArg WithLp.ofLp (A.apply_symm_apply (K'' 0 s))) 2
    refine ⟨K''.mapEquiv A.symm.toContinuousLinearEquiv, h1.trans hiso', ?_, ?_⟩
    · rw [hcoord]
      exact h2
    · rw [hcoord, ← h3]
      have himage : {p | ∃ t, K''.mapEquiv A.symm.toContinuousLinearEquiv 0 t = p ∧
          IsLocalMax (fun s => K'' 0 s 2) t} =
          A.symm '' {p | ∃ t, K'' 0 t = p ∧ IsLocalMax (fun s => K'' 0 s 2) t} := by
        ext p
        constructor
        · rintro ⟨t, rfl, ht⟩
          exact ⟨K'' 0 t, ⟨t, rfl, ht⟩, rfl⟩
        · rintro ⟨q, ⟨t, rfl, ht⟩, rfl⟩
          exact ⟨t, rfl, ht⟩
      rw [himage, A.symm.injective.injOn.encard_image]

end Knot


end
