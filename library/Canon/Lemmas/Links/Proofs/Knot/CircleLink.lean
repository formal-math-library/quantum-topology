import Canon.Knot.Standard
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Surface.LevelLink

/-!
# Links of plane round circles and the trivial link

`Surface.LevelLink.circleLink` is a family of disjoint round circles in an open subset of the plane.
Placed in the plane `z = 0` of `ℝ³`, such a link is the trivial link `Knot.trivialLink`: for the
circles of radius `1/4` about the points `0, 1, …, n - 1` the two are equal, and for any other
circles, nested ones included, they are isotopic.

## Main definitions and results

* `Published.Links.CircleLink.inSpace`: a link of an open subset of the plane as a link of `ℝ³`, in
  the plane `z = 0`.
* `Published.Links.CircleLink.inSpace_circleLink_isotopicB`: disjoint round circles form a trivial
  link.
* `Published.Links.CircleLink.inSpace_circleLink_eq_trivialLink`: the standard trivial link is a
  link of round circles.
-/

open scoped Manifold ContDiff
open Real (cos sin)

noncomputable section

namespace Published.Links.CircleLink

variable (U : TopologicalSpace.Opens ℂ) {n : ℕ}

/-- The linear inclusion `w ↦ (re w, im w, 0)` of the complex plane as the plane `z = 0` of
`ℝ³`. -/
def planeMap : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[z.re, z.im, 0]
      map_add' := fun z w => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun a z => by
        ext i
        fin_cases i <;> simp }

theorem planeMap_injective : Function.Injective planeMap := fun _ _ h =>
  Complex.ext (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h)
    (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h)

/-- The inclusion of an open subset of the plane in `ℝ³`, as a part of the plane `z = 0`. -/
def inclusion (z : U) : EuclideanSpace ℝ (Fin 3) := planeMap z

theorem contMDiff_inclusion :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (inclusion U) :=
  planeMap.contDiff.contMDiff.comp contMDiff_subtype_val

theorem inclusion_injective : Function.Injective (inclusion U) := fun _ _ h =>
  Subtype.ext (planeMap_injective h)

theorem mfderiv_inclusion_injective (z : U) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (inclusion U) z) := by
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (inclusion U) z =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) planeMap (z : ℂ)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → ℂ) z) :=
    mfderiv_comp z planeMap.differentiableAt.mdifferentiableAt
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) z)
  rw [h, Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv, planeMap.fderiv]
  exact planeMap_injective

/-- A link of an open subset of the plane as a link of `ℝ³`, in the plane `z = 0`. -/
def inSpace (L : Knot.Link 𝓘(ℝ, ℂ) U n) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  L.map (inclusion U) (contMDiff_inclusion U) (inclusion_injective U)
    (mfderiv_inclusion_injective U)

variable (c : Fin n → ℂ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
  (hS : ∀ i, Metric.sphere (c i) (r i) ⊆ U)
  (hd : ∀ i j, i ≠ j → Disjoint (Metric.sphere (c i) (r i)) (Metric.sphere (c j) (r j)))

/-- The round circles of a link `Surface.LevelLink.circleLink`, placed in the plane `z = 0`. -/
theorem inSpace_circleLink_apply (i : Fin n) (t : ℝ) :
    inSpace U (Surface.LevelLink.circleLink U c r hr hS hd) i t =
      !₂[(c i).re + r i * cos t, (c i).im + r i * sin t, 0] := by
  change !₂[(c i + r i * Complex.exp (t * Complex.I)).re,
    (c i + r i * Complex.exp (t * Complex.I)).im, (0 : ℝ)] = _
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- **Disjoint round circles form a trivial link.** A family of pairwise disjoint round circles
`Surface.LevelLink.circleLink` in an open subset of the plane, placed in the plane `z = 0` of `ℝ³`,
is isotopic to the standard trivial link `Knot.trivialLink` with the same number of components. The
circles may be nested: they are lifted to different heights, moved and shrunk, and put back. -/
theorem inSpace_circleLink_isotopicB :
    (inSpace U (Surface.LevelLink.circleLink U c r hr hS hd)).IsotopicB (Knot.trivialLink n) := by
  set L := inSpace U (Surface.LevelLink.circleLink U c r hr hS hd) with hL
  have hLa : ∀ i t, L i t = !₂[(c i).re + r i * cos t, (c i).im + r i * sin t, 0] :=
    inSpace_circleLink_apply U c r hr hS hd
  set R : ℝ → Fin n → ℝ := fun u i => (1 - u) * r i + u / 4 with hRdef
  have hR : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < R u i := fun u hu i => by
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · simpa [hRdef] using hr i
    · have := mul_nonneg (sub_nonneg.2 hu.2) (hr i).le
      simp only [hRdef]
      linarith
  set Γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun u i t =>
    !₂[(1 - u) * (c i).re + u * (i : ℕ) + R u i * cos t, (1 - u) * (c i).im + R u i * sin t,
      u * (1 - u) * (i : ℕ)] with hΓ
  have h0 : ∀ i t, Γ 0 i t = L i t := fun i t => by simp [hΓ, hRdef, hLa]
  have h1 : ∀ i t, Γ 1 i t = Knot.trivialLink n i t := fun i t => by
    change _ = Knot.latticeCircle i t
    simp [hΓ, hRdef, Knot.latticeCircle, div_eq_inv_mul]
  refine Knot.Link.isotopic_of_curveFamily L (Knot.trivialLink n) Γ (fun i => ?_)
    (fun u _ i t => ?_) (fun u hu i t => ?_) (fun u hu i j s t he => ?_) h0 h1
  · refine contDiff_euclidean.2 fun k => ?_
    fin_cases k <;> simp [hΓ, hRdef] <;> fun_prop
  · simp [hΓ]
  · have hd : HasDerivAt (Γ u i)
        (!₂[R u i * -sin t, R u i * cos t, 0] : EuclideanSpace ℝ (Fin 3)) t := by
      refine Knot.hasDerivAt_euclidean_iff.2 fun k => ?_
      fin_cases k
      · exact ((Real.hasDerivAt_cos t).const_mul (R u i)).const_add _
      · exact ((Real.hasDerivAt_sin t).const_mul (R u i)).const_add _
      · exact hasDerivAt_const t _
    rw [hd.deriv]
    intro h0'
    have e1 : R u i * -sin t = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h0'
    have e2 : R u i * cos t = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h0'
    have hs := neg_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left (hR u hu i).ne')
    have hc := (mul_eq_zero.1 e2).resolve_left (hR u hu i).ne'
    simpa [hs, hc] using Real.sin_sq_add_cos_sq t
  · rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · rw [h0, h0] at he
      exact L.injective he
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · rw [h1, h1] at he
      exact (Knot.trivialLink n).injective he
    have e2 : u * (1 - u) * (i : ℕ) = u * (1 - u) * (j : ℕ) :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) he
    obtain rfl : i = j :=
      Fin.ext (by exact_mod_cast mul_left_cancel₀ (mul_pos hu0 (sub_pos.2 hu1)).ne' e2)
    have e0 : (1 - u) * (c i).re + u * (i : ℕ) + R u i * cos s =
        (1 - u) * (c i).re + u * (i : ℕ) + R u i * cos t :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) he
    have e1 : (1 - u) * (c i).im + R u i * sin s = (1 - u) * (c i).im + R u i * sin t :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) he
    exact ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq
      (mul_left_cancel₀ (hR u hu i).ne' (add_left_cancel e0))
      (mul_left_cancel₀ (hR u hu i).ne' (add_left_cancel e1))⟩

/-- **The standard trivial link is a link of round circles.** The circles of radius `1/4` about the
points `0, 1, …, n - 1`, placed in the plane `z = 0`, are the link `Knot.trivialLink n`, with its
parametrization. -/
theorem inSpace_circleLink_eq_trivialLink (hc : ∀ i, c i = (i : ℕ)) (hr' : ∀ i, r i = 1 / 4) :
    inSpace U (Surface.LevelLink.circleLink U c r hr hS hd) = Knot.trivialLink n := by
  refine Knot.Link.ext fun i t => ?_
  rw [inSpace_circleLink_apply]
  change _ = Knot.latticeCircle i t
  simp [hc, hr', Knot.latticeCircle, div_eq_inv_mul]

end Published.Links.CircleLink
