/-
Smooth square roots of inner products of space.
-/
import Canon.InstantonFloer.Webs.Web

/-!
# Square roots of inner products

An inner product of space is the standard one in coordinates which depend smoothly on it: the basis
of the coordinates is made orthonormal, vector by vector.

## Main result

* `FoamBifolds.exists_smooth_root`
-/

open scoped ContDiff RealInnerProductSpace
open InstantonWeb

noncomputable section

namespace FoamBifolds

/-- The vector `v` is made a unit vector for the form `Γ`. -/
def unitVector (Γ : Space →L[ℝ] Space →L[ℝ] ℝ) (v : Space) : Space := (√(Γ v v))⁻¹ • v

/-- The standard basis of space is made orthonormal for the form `Γ`. -/
def unitFrame (Γ : Space →L[ℝ] Space →L[ℝ] ℝ) : Fin 3 → Space :=
  let e (i : Fin 3) : Space := EuclideanSpace.single i 1
  let u := unitVector Γ (e 0)
  let v := unitVector Γ (e 1 - Γ (e 1) u • u)
  ![u, v, unitVector Γ (e 2 - Γ (e 2) u • u - Γ (e 2) v • v)]

/-- Inner products have square roots which depend smoothly on them. -/
theorem exists_smooth_root : ∃ F : (Space →L[ℝ] Space →L[ℝ] ℝ) → Space →L[ℝ] Space, ∀ Γ,
    (∀ v w, Γ v w = Γ w v) → (∀ v, v ≠ 0 → 0 < Γ v v) →
      ContDiffAt ℝ ∞ F Γ ∧ ∀ v w, ⟪F Γ v, F Γ w⟫ = Γ v w := by
  let e (i : Fin 3) : Space := EuclideanSpace.single i 1
  refine ⟨fun Γ => ∑ i, (Γ (unitFrame Γ i)).smulRight (e i), fun Γ hs hp => ?_⟩
  let u := unitVector Γ (e 0)
  let f := e 1 - Γ (e 1) u • u
  let v := unitVector Γ f
  let g := e 2 - Γ (e 2) u • u - Γ (e 2) v • v
  let w := unitVector Γ g
  have hf0 : f ≠ 0 := fun h => by
    simpa [f, u, e, unitVector] using congrArg (fun x : Space => x 1) h
  have hg0 : g ≠ 0 := fun h => by
    simpa [g, v, f, u, e, unitVector] using congrArg (fun x : Space => x 2) h
  have he0 : e 0 ≠ 0 := fun h => by simpa [e] using congrArg (fun x : Space => x 0) h
  constructor
  · have hu {f : (Space →L[ℝ] Space →L[ℝ] ℝ) → Space} (hf : ContDiffAt ℝ ∞ f Γ) (h0 : f Γ ≠ 0) :
        ContDiffAt ℝ ∞ (fun Γ => unitVector Γ (f Γ)) Γ :=
      ((((contDiffAt_id.clm_apply hf).clm_apply hf).sqrt (hp _ h0).ne').inv
        (Real.sqrt_pos.2 (hp _ h0)).ne').smul hf
    have hg {f g : (Space →L[ℝ] Space →L[ℝ] ℝ) → Space} (hf : ContDiffAt ℝ ∞ f Γ)
        (hg : ContDiffAt ℝ ∞ g Γ) : ContDiffAt ℝ ∞ (fun Γ => Γ (f Γ) (g Γ) • g Γ) Γ :=
      ((contDiffAt_id.clm_apply hf).clm_apply hg).smul hg
    have h0 := hu (contDiffAt_const (c := e 0)) he0
    have h1 := hu (contDiffAt_const.sub (hg (contDiffAt_const (c := e 1)) h0)) hf0
    have h2 := hu ((contDiffAt_const.sub (hg (contDiffAt_const (c := e 2)) h0)).sub
      (hg contDiffAt_const h1)) hg0
    have h3 (i : Fin 3) : ContDiffAt ℝ ∞ (fun Γ => unitFrame Γ i) Γ := by
      fin_cases i
      exacts [h0, h1, h2]
    exact .sum fun i _ => (contDiffAt_id.clm_apply (h3 i)).smulRight contDiffAt_const
  · have hu {x : Space} (hx : x ≠ 0) : Γ (unitVector Γ x) (unitVector Γ x) = 1 ∧
        x = √(Γ x x) • unitVector Γ x := by
      have h1 := Real.sqrt_pos.2 (hp x hx)
      have h2 := Real.sq_sqrt (hp x hx).le
      refine ⟨?_, by rw [unitVector, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]⟩
      simp only [unitVector, map_smul, smul_apply, smul_eq_mul]
      field_simp
      exact h2.symm
    have huu : Γ u u = 1 := (hu he0).1
    have hvv : Γ v v = 1 := (hu hf0).1
    have hww : Γ w w = 1 := (hu hg0).1
    have h0 {x y : Space} (h : Γ x y = 0) : Γ x (unitVector Γ y) = 0 := by
      rw [unitVector, map_smul, h, smul_zero]
    have huv : Γ u v = 0 := h0 (by
      rw [map_sub, map_smul, huu, hs u, smul_eq_mul, mul_one, sub_self])
    have huw : Γ u w = 0 := h0 (by
      rw [map_sub, map_sub, map_smul, map_smul, huu, huv, hs u]
      simp)
    have hvw : Γ v w = 0 := h0 (by
      rw [map_sub, map_sub, map_smul, map_smul, hvv, hs v u, huv, hs v]
      simp)
    let D := Γ - ((Γ u).smulRight (Γ u) + (Γ v).smulRight (Γ v) + (Γ w).smulRight (Γ w))
    have hDu : D u = 0 := by simp [D, huu, hs v u, huv, hs w u, huw]
    have hDv : D v = 0 := by simp [D, huv, hvv, hs w v, hvw]
    have hDw : D w = 0 := by simp [D, huw, hvw, hww]
    have hD (i : Fin 3) : D (e i) = 0 := by
      have h1 {x : Space} (hx : x ≠ 0) (h : D (unitVector Γ x) = 0) : D x = 0 := by
        rw [(hu hx).2, map_smul, h, smul_zero]
      have h2 := h1 hf0 hDv
      have h3 := h1 hg0 hDw
      rw [map_sub, map_smul, hDu, smul_zero, sub_zero] at h2
      rw [map_sub, map_sub, map_smul, map_smul, hDu, hDv, smul_zero, smul_zero, sub_zero,
        sub_zero] at h3
      fin_cases i
      exacts [h1 he0 hDu, h2, h3]
    intro x y
    have h4 : D x y = 0 := by
      have h5 := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
      simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] at h5
      rw [← h5, map_sum]
      simp only [map_smul, show ∀ i, D (EuclideanSpace.single i 1) = 0 from hD]
      simp
    have h6 : Γ x y = Γ u x * Γ u y + Γ v x * Γ v y + Γ w x * Γ w y := by
      simpa [D, sub_eq_zero] using h4
    rw [h6, PiLp.inner_apply, Fin.sum_univ_three]
    simp [Fin.sum_univ_three, e, show unitFrame Γ 0 = u from rfl, show unitFrame Γ 1 = v from rfl,
      show unitFrame Γ 2 = w from rfl]
    ring

end FoamBifolds
