/-
The collar of a fibre next to a given one.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ProductCollar

/-!
# Parallel fibres

A collar of a fibre of a map to the circle contains collars of the fibres next to it.

## Main results

* `FurtherProofs.PropertyP.IsCollar.shift`: the collar of a parallel fibre.
* `FurtherProofs.PropertyP.IsProductCollar.shift`: it is a product if the given one is.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Shift

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {a b E : N → ℂ} {J : S × ℝ → N} {r δ : ℝ}

/-- The angle from the parallel fibre at the angle `-2 * δ`. -/
def shiftAngle (E : N → ℂ) (δ : ℝ) (y : N) : ℂ := E y * Complex.exp (2 * δ * Complex.I)

/-- The collar of this parallel fibre. -/
def shiftCollar (J : S × ℝ → N) (δ : ℝ) (p : S × ℝ) : N := J (p.1, p.2 - 2 * δ)

theorem IsCircleMap.shift (hE : IsCircleMap E) (δ : ℝ) : IsCircleMap (shiftAngle E δ) := by
  have h := hE.mul (IsCircleMap.exp (f := fun _ => 2 * δ) contMDiff_const)
  push_cast at h
  exact h

theorem isLocalDiffeomorph_shift (c : ℝ) : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ))
    ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ fun p : S × ℝ => (p.1, p.2 - c) :=
  ({ toFun := fun p => (p.1, p.2 - c)
     invFun := fun p => (p.1, p.2 + c)
     left_inv := fun p => by simp
     right_inv := fun p => by simp
     contMDiff_toFun := contMDiff_fst.prodMk
      ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_snd)
     contMDiff_invFun := contMDiff_fst.prodMk
      ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_snd) } :
    Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) (S × ℝ) ∞).isLocalDiffeomorph

theorem mfderiv_shift (c : ℝ) (p : S × ℝ) : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (fun p : S × ℝ => (p.1, p.2 - c)) p = .id ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t - c) p.2 _ :=
    ((hasFDerivAt_id p.2).sub_const c).hasMFDerivAt
  refine ((hasMFDerivAt_id (I := 𝓡 2) p.1).prodMap h1).mfderiv.trans ?_
  rw [mfderiv_id, h1.mfderiv]
  rfl

theorem IsCollar.shift (hE : IsCircleMap E) (hJ : IsCollar E J r) (hr : r ≤ Real.pi) (hδ : 0 < δ)
    (hδr : 2 * δ < r) : IsCollar (shiftAngle E δ) (shiftCollar J δ) (r - 2 * δ) := by
  have h1 : ∀ {t}, t ∈ Ioo (-(r - 2 * δ)) (r - 2 * δ) → t - 2 * δ ∈ Ioo (-r) r := fun ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨by linarith, hJ.contMDiff.comp (isLocalDiffeomorph_shift _).contMDiff,
    fun p hp p' hp' h => ?_, fun s t ht => ?_, fun s t ht => ?_, fun x hx => ?_⟩
  · have h2 := hJ.injOn (show (p.1, p.2 - 2 * δ) ∈ univ ×ˢ Ioo (-r) r from ⟨trivial, h1 hp.2⟩)
      (show (p'.1, p'.2 - 2 * δ) ∈ univ ×ˢ Ioo (-r) r from ⟨trivial, h1 hp'.2⟩) h
    exact Prod.ext (Prod.ext_iff.1 h2).1 (sub_left_injective (Prod.ext_iff.1 h2).2)
  · exact (isLocalDiffeomorph_shift (2 * δ) (s, t)).comp _ _ (hJ.isLocalDiffeomorphAt s _ (h1 ht))
  · rw [shiftAngle, shiftCollar, hJ.apply_eq s _ (h1 ht), ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · have h2 := abs_lt.1 hx
    have h3 : Complex.arg (E x) = Complex.arg (shiftAngle E δ x) - 2 * δ := by
      have h3 := Complex.norm_mul_exp_arg_mul_I (shiftAngle E δ x)
      rw [(hE.shift δ).norm_eq_one, Complex.ofReal_one, one_mul] at h3
      have h4 : E x = Complex.exp ((Complex.arg (shiftAngle E δ x) - 2 * δ : ℝ) * Complex.I) := by
        have h5 : Complex.exp (2 * δ * Complex.I) * Complex.exp (-(2 * δ * Complex.I)) = 1 := by
          rw [← Complex.exp_add]
          simp
        push_cast
        rw [sub_mul, sub_eq_add_neg, Complex.exp_add, h3, shiftAngle, mul_assoc, h5, mul_one]
      rw [h4, Complex.arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    obtain ⟨s, hs⟩ := hJ.exists_eq x (by rw [h3]; exact abs_lt.2 (h1 h2))
    exact ⟨s, by rw [shiftCollar, ← h3, hs]⟩

variable [IsManifold (𝓡 2) ∞ S] {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]}
  {n : Fin 3 → S → ℝ} {u : Fin 3 → (s : S) → TangentSpace (𝓡 2) s}

theorem IsProductCollar.shift (h : IsProductCollar J r n u f v a b) (hJ : IsCollar E J r)
    (hδ : 0 < δ) (hδr : 2 * δ < r) : IsProductCollar (shiftCollar J δ) (r - 2 * δ) n u f v a b := by
  have h1 : ∀ {t}, t ∈ Ioo (-(r - 2 * δ)) (r - 2 * δ) → t - 2 * δ ∈ Ioo (-r) r := fun ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 : (0 : ℝ) - 2 * δ ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
  refine ⟨h.isStableFrame, fun i s t ht => ?_, fun s t ht => h.field_eq s _ (h1 ht),
    fun s t ht => (h.left_eq s _ (h1 ht)).trans (h.left_eq s _ h2).symm,
      fun s t ht => (h.right_eq s _ (h1 ht)).trans (h.right_eq s _ h2).symm⟩
  have h3 := mfderiv_comp_apply (s, t) (hJ.contMDiff.mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_shift (S := S) (2 * δ)).contMDiff.mdifferentiableAt (by simp))
    ((u i s, n i s) : EuclideanSpace ℝ (Fin 2) × ℝ)
  rw [mfderiv_shift] at h3
  exact h3.trans (h.mfderiv_eq i s _ (h1 ht))

end Shift

end FurtherProofs.PropertyP
