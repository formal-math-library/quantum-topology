/-
The covering of the product of the plane without two points and a surface, with its ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Slices
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CoverEnd

/-!
# The covering of the product of a pair of pants and a surface

Let `α₀` and `α₁` be maps of a closed surface `R` to the circle.  The functions `z α₀` and
`(1 - z) α₁` on the product of the plane without the points `0` and `1` and of `R` have square roots
on a covering, which is a framed manifold with a twist.  Its three ends are products with the
coverings of the product of the circle and `R` which belong to the functions `x⁻¹ α₀` and `α₁`, to
`α₀` and `x⁻¹ α₁`, and to `x α₀` and `x α₁`.

## Main definitions

* `FurtherProofs.PropertyP.pantsRoots α`: the functions on the product.
* `FurtherProofs.PropertyP.endRoots α`: the functions on the slices of the ends.
* `FurtherProofs.PropertyP.endScale`: the square roots of their ratios.

## Main results

* `FurtherProofs.PropertyP.exists_isProductEnd_pants`
-/

open scoped Manifold ContDiff Topology
open Set Real

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Type*} [TopologicalSpace R]

/-- The functions `z α₀` and `(1 - z) α₁` on the product of the plane without the points `0` and
`1` and a surface. -/
def pantsRoots (α : Fin 2 → C(R, Circle)) : RootData (Fin 2) (PantsProduct R) where
  toFun i w := ![(w.proj.1 : ℂ), 1 - w.proj.1] i * α i w.proj.2
  continuous_toFun i := by
    refine Continuous.mul ?_ (continuous_subtype_val.comp ((α i).continuous.comp
      (continuous_snd.comp PantsProduct.continuous_proj)))
    have h : Continuous fun w : PantsProduct R => (w.proj.1 : ℂ) :=
      continuous_subtype_val.comp (continuous_fst.comp PantsProduct.continuous_proj)
    fin_cases i
    exacts [h, continuous_const.sub h]
  ne_zero i w := by
    refine mul_ne_zero ?_ (Circle.coe_ne_zero _)
    have h := mem_pants.1 w.proj.1.2
    fin_cases i
    exacts [h.1, sub_ne_zero.2 h.2.symm]

/-- The windings of the functions about the ends. -/
def endDegree : Fin 3 → Fin 2 → ℤ := ![![-1, 0], ![0, -1], ![1, 1]]

/-- The functions on the slices of the ends. -/
def endRoots (α : Fin 2 → C(R, Circle)) : RootData (Fin 2) (EndSlices R) where
  toFun i y := (y.proj.1 ^ endDegree y.index i * α i y.proj.2 : Circle)
  continuous_toFun i := by
    refine continuous_subtype_val.comp (Continuous.mul ?_ ((α i).continuous.comp
      (continuous_snd.comp EndSlices.continuous_proj)))
    refine continuous_iff_continuousAt.2 fun y => ?_
    have h : ContinuousAt (fun y' : EndSlices R => y'.proj.1 ^ endDegree y.index i) y :=
      ((continuous_fst.comp EndSlices.continuous_proj).zpow _).continuousAt
    refine h.congr ?_
    filter_upwards [y.eventually_index_eq] with y' hy'
    rw [hy']
  ne_zero _ _ := Circle.coe_ne_zero _

/-- The square roots of the ratios of the functions. -/
def endScale (i : Fin 2) (p : ℝ × EndSlices R) : ℂ :=
  let r : ℂ := (Real.exp (-(π * (p.1 + 2))) / 2 : ℝ)
  let v := (1 - endPoint (p.1 + 2) p.2.proj.1) ^ (2⁻¹ : ℂ)
  ![![r, v], ![v, r], ![r⁻¹, Complex.I * r⁻¹ * v]] p.2.index i

theorem endPoint_eq (t : ℝ) (x : Circle) :
    endPoint t x = (Real.exp (-(π * t)) / 2 : ℝ) ^ 2 * (x : ℂ)⁻¹ := by
  rw [endPoint, Circle.coe_inv, ← Complex.ofReal_pow, div_pow, ← Real.exp_nat_mul]
  congr 4
  · push_cast
    ring_nf
  · norm_num

/-- The functions in the coordinates of the ends. -/
theorem pantsMap_eq_scale {r v w x : ℂ} (hr : r ≠ 0) (hx : x ≠ 0) (hw : w = r ^ 2 * x⁻¹)
    (hv : v ^ 2 = 1 - w) (k : Fin 3) (i : Fin 2) : ![pantsMap k w, 1 - pantsMap k w] i =
      (![![r, v], ![v, r], ![r⁻¹, Complex.I * r⁻¹ * v]] k i) ^ 2 * x ^ endDegree k i := by
  fin_cases k <;> fin_cases i
  · simpa [pantsMap, endDegree] using hw
  · simp [pantsMap, endDegree, hv]
  · simp [pantsMap, endDegree, hv]
  · simpa [pantsMap, endDegree] using hw
  · simp [pantsMap, endDegree, hw, mul_comm]
  · simp [pantsMap, endDegree, mul_pow, hv, hw]
    field_simp
    ring

/-- The functions of the product and of its ends differ by squares. -/
theorem pantsRoots_pantsTube (α : Fin 2 → C(R, Circle)) (i : Fin 2) (p : ℝ × EndSlices R)
    (hp : 0 < p.1) : (pantsRoots α).toFun i (pantsTube p) =
      endScale i p ^ 2 * (endRoots α).toFun i p.2 := by
  have h1 : ((pantsTube p).proj.1 : ℂ) = pantsMap p.2.index (endPoint (p.1 + 2) p.2.proj.1) :=
    coe_pantsEnd p.2.index (p := (p.1, p.2.proj.1)) hp
  have h2 := pantsMap_eq_scale (Complex.ofReal_ne_zero.2 (by positivity)) (Circle.coe_ne_zero _)
    (endPoint_eq (p.1 + 2) p.2.proj.1) (Complex.cpow_ofNat_inv_pow _ _) p.2.index i
  show ![((pantsTube p).proj.1 : ℂ), 1 - (pantsTube p).proj.1] i * α i p.2.proj.2 =
    _ ^ 2 * (p.2.proj.1 ^ endDegree p.2.index i * α i p.2.proj.2 : Circle)
  rw [h1, h2, Circle.coe_mul, Circle.coe_zpow, ← mul_assoc]
  rfl

theorem continuousOn_endScale (i : Fin 2) :
    ContinuousOn (endScale i : ℝ × EndSlices R → ℂ) {p | 0 < p.1} := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : ContinuousAt (fun p : ℝ × EndSlices R => endPoint (p.1 + 2) p.2.proj.1) p :=
    (contMDiff_endPoint.continuous.comp ((continuous_fst.add continuous_const).prodMk
      (continuous_fst.comp (EndSlices.continuous_proj.comp continuous_snd)))).continuousAt
  have h2 : ContinuousAt (fun p : ℝ × EndSlices R =>
      (1 - endPoint (p.1 + 2) p.2.proj.1) ^ (2⁻¹ : ℂ)) p := by
    refine (continuousAt_const.sub h1).cpow continuousAt_const (Or.inl ?_)
    have h3 := (Complex.re_le_norm (endPoint (p.1 + 2) p.2.proj.1)).trans
      (norm_endPoint_le (add_nonneg (le_of_lt hp) zero_le_two) p.2.proj.1)
    show 0 < (1 - endPoint (p.1 + 2) p.2.proj.1).re
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have h3 : ContinuousAt (fun p : ℝ × EndSlices R =>
      ((Real.exp (-(π * (p.1 + 2))) / 2 : ℝ) : ℂ)) p := by fun_prop
  have h4 : ((Real.exp (-(π * (p.1 + 2))) / 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by positivity)
  have h5 : ∀ k, ContinuousAt (fun p : ℝ × EndSlices R =>
      let r : ℂ := (Real.exp (-(π * (p.1 + 2))) / 2 : ℝ)
      let v := (1 - endPoint (p.1 + 2) p.2.proj.1) ^ (2⁻¹ : ℂ)
      ![![r, v], ![v, r], ![r⁻¹, Complex.I * r⁻¹ * v]] k i) p := fun k => by
    fin_cases k <;> fin_cases i
    exacts [h3, h2, h2, h3, h3.inv₀ h4, (continuousAt_const.mul (h3.inv₀ h4)).mul h2]
  refine (h5 p.2.index).congr ?_
  filter_upwards [continuous_snd.continuousAt.eventually p.2.eventually_index_eq] with q hq
  show _ = ![![_, _], ![_, _], ![_, _]] q.2.index i
  rw [hq]

section Manifold

variable [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] [Nonempty R] {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- **The ends of the covering** of the product of the plane without two points and a surface. -/
theorem exists_isProductEnd_pants (α : Fin 2 → C(R, Circle)) (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) :
    ∃ j : OpenPartialHomeomorph (ℝ × (endRoots α).Cover) (pantsRoots α).Cover,
      ⇑j = RootData.liftTube (pantsRoots_pantsTube α) ∧
        IsProductEnd (Fin 2 → ℤˣ) ((endRoots α).liftFrame (endSlicesFrame n u))
          ((pantsRoots α).liftFrame (pantsProductFrame n u))
          (fun x => pantsTime ((pantsRoots α).proj x).proj.1)
          (fun y => endRotation n ((endRoots α).proj y)) j :=
  RootData.exists_isProductEnd_of_mfderiv (pantsRoots_pantsTube α) continuousOn_endScale
    (fun _ hp => (contMDiffAt_pantsTube hp).contMDiffWithinAt) injOn_pantsTube
    (isLocalFrameOn_pantsProductFrame hn) (isLocalFrameOn_endSlicesFrame hn)
    (contMDiff_endRotation hn) (endRotation_mem hn) (fun _ i hp => mfderiv_pantsTube hn hp i)
    (contMDiff_pantsTime.continuous.comp (continuous_fst.comp PantsProduct.continuous_proj))
    (fun _ hp => pantsTime_pantsTube hp) fun _ hw => exists_pantsTube_eq hw

end Manifold

end FurtherProofs.PropertyP
