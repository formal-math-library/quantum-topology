/-
Reflections of the projective plane in its coordinate lines.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.PlaneChart

/-!
# Reflections of the projective plane

Complex conjugation reverses the orientation of each coordinate line and keeps that of the plane.
In the affine chart about the opposite vertex it is the half turn of the plane of the imaginary
parts, so it may be turned back to the identity off a neighbourhood of the line.

## Main definitions

* `FurtherProofs.InstantonKnot.Circuit.conjugate`: complex conjugation.
* `FurtherProofs.InstantonKnot.Circuit.planeTurn k u`: the imaginary parts are turned by an angle
  which depends on the distance to the line `k`.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.planeTurn_planeTurn`: it has an inverse of the same kind.
* `FurtherProofs.InstantonKnot.Circuit.contMDiff_planeEquiv`: it is smooth.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter
open Kirby (ProjectivePlane toR4)
open Kirby.ProjectivePlane

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

/-! ### Complex conjugation -/

/-- Complex conjugation of homogeneous coordinates. -/
def conjugateMap : (Fin 3 → ℂ) →ₛₗ[starRingEnd ℂ] (Fin 3 → ℂ) where
  toFun v i := conj (v i)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_mul _ _ _

theorem conjugateMap_conjugateMap (v : Fin 3 → ℂ) : conjugateMap (conjugateMap v) = v :=
  funext fun _ => Complex.conj_conj _

/-- Complex conjugation. -/
def conjugate : ProjectivePlane → ProjectivePlane :=
  Projectivization.map conjugateMap (Function.LeftInverse.injective conjugateMap_conjugateMap)

theorem conjugateMap_ne_zero {v : Fin 3 → ℂ} (hv : v ≠ 0) : conjugateMap v ≠ 0 := fun h => hv (by
  rw [← conjugateMap_conjugateMap v, h, map_zero])

theorem conjugate_mk {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    conjugate (mk ⟨v, hv⟩) = mk ⟨conjugateMap v, conjugateMap_ne_zero hv⟩ := rfl

theorem conjugate_conjugate (p : ProjectivePlane) : conjugate (conjugate p) = p := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := surjective_mk p
  rw [conjugate_mk, conjugate_mk]
  exact congrArg mk (Subtype.ext (conjugateMap_conjugateMap v))

theorem pairing_conjugate (p : ProjectivePlane) (i j : Fin 3) :
    pairing (conjugate p) (i, j) = conj (pairing p (i, j)) := by
  obtain ⟨x, hx, rfl, h⟩ := exists_unit p
  have h' : ∑ j, ‖conjugateMap x j‖ ^ 2 = 1 := by
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (Complex.norm_conj _)
  rw [conjugate_mk, pairing_mk _ h', pairing_mk hx h, map_mul]
  rfl

theorem share_conjugate (k : Fin 3) (p : ProjectivePlane) : share k (conjugate p) = share k p := by
  rw [share, pairing_conjugate, Complex.conj_re]
  rfl

/-! ### Turns of the imaginary parts -/

/-- The imaginary parts of two complex numbers are turned by the phase `c`. -/
def imagTurn (c : ℂ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[x 0, c.re * x 1 - c.im * x 3, x 2, c.im * x 1 + c.re * x 3]

theorem contDiff_imagTurn :
    ContDiff ℝ ∞ fun q : ℂ × EuclideanSpace ℝ (Fin 4) => imagTurn q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℂ × EuclideanSpace ℝ (Fin 4) => q.1.re :=
    Complex.reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun q : ℂ × EuclideanSpace ℝ (Fin 4) => q.1.im :=
    Complex.imCLM.contDiff.comp contDiff_fst
  have h3 (i : Fin 4) : ContDiff ℝ ∞ fun q : ℂ × EuclideanSpace ℝ (Fin 4) => q.2 i :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.comp contDiff_snd
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [h3 0, (h1.mul (h3 1)).sub (h2.mul (h3 3)), h3 2, (h2.mul (h3 1)).add (h1.mul (h3 3))]

theorem imagTurn_imagTurn (c d : ℂ) (x : EuclideanSpace ℝ (Fin 4)) :
    imagTurn c (imagTurn d x) = imagTurn (c * d) x := by
  ext i
  fin_cases i <;> simp [imagTurn] <;> ring

theorem imagTurn_one (x : EuclideanSpace ℝ (Fin 4)) : imagTurn 1 x = x := by
  ext i
  fin_cases i <;> simp [imagTurn]

theorem norm_imagTurn (c : Circle) (x : EuclideanSpace ℝ (Fin 4)) : ‖imagTurn c x‖ = ‖x‖ := by
  have h : (c : ℂ).re * (c : ℂ).re + (c : ℂ).im * (c : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four,
    Fin.sum_univ_four]
  simp only [imagTurn]
  simp
  linear_combination (x 1 ^ 2 + x 3 ^ 2) * h

/-- In an affine chart complex conjugation is a half turn. -/
theorem conjugate_chartInv (k : Fin 3) (x : EuclideanSpace ℝ (Fin 4)) :
    conjugate (chartInv k x) = chartInv k (imagTurn (-1) x) := by
  refine (conjugate_mk _).trans (congrArg mk (Subtype.ext (funext fun i => ?_)))
  show conj (vec k (toR4.symm x) i) = vec k (toR4.symm (imagTurn (-1) x)) i
  rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
  · rw [vec_self, vec_self, map_one]
  · rw [vec_succAbove, vec_succAbove]
    fin_cases j <;> apply Complex.ext <;> simp [imagTurn, Kirby.toR4_symm_apply]

theorem contMDiff_conjugate : ContMDiff (𝓡 4) (𝓡 4) ∞ conjugate := fun p => by
  have hp := (exists_mem_affine p).choose_spec
  have h1 : ContDiff ℝ ∞ (imagTurn (-1)) :=
    contDiff_imagTurn.comp (contDiff_const.prodMk contDiff_id)
  refine (((contMDiff_chartInv (index p)).comp h1.contMDiff).contMDiffAt.comp p
    (contMDiffAt_chartFun hp)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_affine _).mem_nhds hp] with q hq
  exact (congrArg conjugate (chartInv_chartFun hq)).symm.trans (conjugate_chartInv _ _)

/-- The part of the coordinate `k` in an affine chart. -/
theorem share_chartInv (k : Fin 3) (x : EuclideanSpace ℝ (Fin 4)) :
    share k (chartInv k x) = (1 + ‖x‖ ^ 2)⁻¹ := by
  have h1 : ∑ l, vec k (toR4.symm x) l * conj (vec k (toR4.symm x) l) = (1 + ‖x‖ ^ 2 : ℝ) := by
    have h2 := Kirby.norm_toR4_sq (toR4.symm x)
    rw [toR4.apply_symm_apply] at h2
    rw [Fin.sum_univ_succAbove _ k, Fin.sum_univ_two, vec_self, vec_succAbove, vec_succAbove, h2]
    simp [Complex.mul_conj']
  have h2 : pairing (chartInv k x) (k, k) = vec k (toR4.symm x) k * conj (vec k (toR4.symm x) k) /
      ∑ l, vec k (toR4.symm x) l * conj (vec k (toR4.symm x) l) := rfl
  rw [share, h2, h1, vec_self, map_one, mul_one, one_div, ← Complex.ofReal_inv, Complex.ofReal_re]

theorem share_ne_zero_iff {k : Fin 3} {p : ProjectivePlane} : share k p ≠ 0 ↔ p ∈ affine k := by
  obtain ⟨x, hx, rfl, h⟩ := exists_unit p
  rw [share_mk hx h, mk_mem_affine, pow_ne_zero_iff two_ne_zero, norm_ne_zero_iff]

/-! ### Turns of the plane -/

open Classical in
/-- The imaginary parts in the affine chart `k` are turned by the phase `u s` where the squared
length of the coordinate `k` is `s`. -/
def planeTurn (k : Fin 3) (u : ℝ → Circle) (p : ProjectivePlane) : ProjectivePlane :=
  if p ∈ affine k then chartInv k (imagTurn (u (share k p)) (chartFun k p)) else conjugate p

variable {k : Fin 3} {u : ℝ → Circle} {p : ProjectivePlane}

theorem planeTurn_of_mem (hp : p ∈ affine k) :
    planeTurn k u p = chartInv k (imagTurn (u (share k p)) (chartFun k p)) := if_pos hp

theorem planeTurn_of_notMem (hp : p ∉ affine k) : planeTurn k u p = conjugate p := if_neg hp

/-- The distance to the line does not change. -/
theorem share_planeTurn (k : Fin 3) (u : ℝ → Circle) (p : ProjectivePlane) :
    share k (planeTurn k u p) = share k p := by
  by_cases hp : p ∈ affine k
  · rw [planeTurn_of_mem hp, share_chartInv, norm_imagTurn, ← share_chartInv, chartInv_chartFun hp]
  · rw [planeTurn_of_notMem hp, share_conjugate]

theorem planeTurn_mem_affine_iff : planeTurn k u p ∈ affine k ↔ p ∈ affine k := by
  rw [← share_ne_zero_iff, share_planeTurn, share_ne_zero_iff]

/-- A map of this kind has an inverse of the same kind. -/
theorem planeTurn_planeTurn (k : Fin 3) (u : ℝ → Circle) (p : ProjectivePlane) :
    planeTurn k (fun s => (u s)⁻¹) (planeTurn k u p) = p := by
  by_cases hp : p ∈ affine k
  · rw [planeTurn_of_mem (planeTurn_mem_affine_iff.2 hp), share_planeTurn, planeTurn_of_mem hp,
      chartFun_chartInv, imagTurn_imagTurn, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one,
      imagTurn_one, chartInv_chartFun hp]
  · rw [planeTurn_of_notMem (planeTurn_mem_affine_iff.not.2 hp), planeTurn_of_notMem hp,
      conjugate_conjugate]

/-- The turns of the plane are bijective. -/
def planeEquiv (k : Fin 3) (u : ℝ → Circle) : Equiv.Perm ProjectivePlane where
  toFun := planeTurn k u
  invFun := planeTurn k fun s => (u s)⁻¹
  left_inv := planeTurn_planeTurn k u
  right_inv p := by
    have h := planeTurn_planeTurn k (fun s => (u s)⁻¹) p
    simp only [inv_inv] at h
    exact h

/-- Where the phase is one nothing moves. -/
theorem planeTurn_eq_self (hp : p ∈ affine k) (h : u (share k p) = 1) : planeTurn k u p = p := by
  rw [planeTurn_of_mem hp, h, Circle.coe_one, imagTurn_one, chartInv_chartFun hp]

/-- Where the phase is minus one the map is complex conjugation. -/
theorem planeTurn_eq_conjugate (h : (u (share k p) : ℂ) = -1) : planeTurn k u p = conjugate p := by
  by_cases hp : p ∈ affine k
  · rw [planeTurn_of_mem hp, h, ← conjugate_chartInv, chartInv_chartFun hp]
  · exact planeTurn_of_notMem hp

section Smooth

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {u : Λ → ℝ → Circle}
  (hu : ContDiff ℝ ∞ fun q : Λ × ℝ => (u q.1 q.2 : ℂ))
  (h0 : ∀ l, ∀ᶠ q in 𝓝 (l, (0 : ℝ)), (u q.1 q.2 : ℂ) = -1)
include hu h0

/-- **The maps are smooth**, also in a parameter, if they are complex conjugation near the line. -/
theorem contMDiff_planeEquiv : ContMDiff (𝓘(ℝ, Λ).prod (𝓡 4)) (𝓡 4) ∞
    fun q : Λ × ProjectivePlane => planeEquiv k (u q.1) q.2 := fun q => by
  have h1 : ContMDiff (𝓘(ℝ, Λ).prod (𝓡 4)) 𝓘(ℝ, Λ × ℝ) ∞
      fun q : Λ × ProjectivePlane => (q.1, share k q.2) :=
    contMDiff_fst.prodMk_space ((contMDiff_share k).comp contMDiff_snd)
  by_cases hq : q.2 ∈ affine k
  · have h2 : ContMDiffAt (𝓘(ℝ, Λ).prod (𝓡 4)) (𝓡 4) ∞ (fun q : Λ × ProjectivePlane =>
        imagTurn (u q.1 (share k q.2)) (chartFun k q.2)) q :=
      contDiff_imagTurn.contMDiff.contMDiffAt.comp q
        ((hu.contMDiff.comp h1).contMDiffAt.prodMk_space
          ((contMDiffAt_chartFun hq).comp q contMDiffAt_snd))
    refine ((contMDiff_chartInv k).contMDiffAt.comp q h2).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually ((isOpen_affine k).mem_nhds hq)]
      with p hp using planeTurn_of_mem hp
  · have h2 : share k q.2 = 0 := not_not.1 (share_ne_zero_iff.not.2 hq)
    refine (contMDiff_conjugate.comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [h1.continuous.continuousAt.eventually (h2 ▸ h0 q.1)] with p hp
    exact planeTurn_eq_conjugate hp

theorem contMDiff_planeEquiv_symm : ContMDiff (𝓘(ℝ, Λ).prod (𝓡 4)) (𝓡 4) ∞
    fun q : Λ × ProjectivePlane => (planeEquiv k (u q.1)).symm q.2 :=
  contMDiff_planeEquiv (u := fun l s => (u l s)⁻¹)
    (by simp only [Circle.coe_inv_eq_conj]; exact Complex.conjCLE.contDiff.comp hu)
    fun l => (h0 l).mono fun s hs => by rw [Circle.coe_inv_eq_conj, hs, map_neg, map_one]

end Smooth

end FurtherProofs.InstantonKnot.Circuit
