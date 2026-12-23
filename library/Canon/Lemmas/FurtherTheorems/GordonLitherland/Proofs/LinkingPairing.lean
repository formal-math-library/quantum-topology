/-
The linking pairing of a spanning surface with its complement.
-/
import Canon.Lemmas.FurtherTheorems.GordonLitherland.Proofs.LinkingDetection

/-!
# The linking pairing of a surface and its complement

The linking numbers of the closed curves of a spanning surface with those off the surface are the
values of a bilinear pairing of the first homology of the surface with that of its complement.

## Main definitions

* `FurtherTheorems.GordonLitherland.IsLinkingPairing`: the linking pairing.

## Main results

* `FurtherTheorems.GordonLitherland.exists_isLinkingPairing`: it exists.
-/

open scoped Manifold ContDiff
open Set Knot Knot.GordonLitherland AlgebraicTopology SingularHomology
open Knot.IsGordonLitherlandForm (curveClass)

noncomputable section

namespace FurtherTheorems.GordonLitherland

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3}

local instance : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩

/-- The bilinear map `lk` is the **linking pairing** of the first homology of `F` with that of its
complement: on smooth closed curves its value is the linking number. -/
def IsLinkingPairing (F : Set E3) (lk : integralH1 F →ₗ[ℤ] integralH1 ↥Fᶜ →ₗ[ℤ] ℤ) : Prop :=
  ∀ (a : C(Circle, F)) (z : C(Circle, ↥Fᶜ)),
    ContDiff ℝ ∞ (fun t : ℝ => (a (Circle.exp t) : E3)) →
    ContDiff ℝ ∞ (fun t : ℝ => (z (Circle.exp t) : E3)) →
      lk (curveClass a) (curveClass z) =
        curveLinkingNumber (fun t => (a (Circle.exp t) : E3)) fun t => (z (Circle.exp t) : E3)

/-- The linking pairing of a spanning surface with its complement exists. -/
theorem exists_isLinkingPairing (hF : L.IsSpanningSurface F) : ∃ lk, IsLinkingPairing F lk := by
  obtain ⟨r, v, a, ha, -, hv⟩ := exists_loop_basis hF
  obtain ⟨lk, hlk, -⟩ := exists_linkingHom hF
  have hW : ∀ i, ∃ W : integralH1 ↥Fᶜ →ₗ[ℤ] ℤ, ∀ z : C(Circle, ↥Fᶜ),
      ContDiff ℝ ∞ (fun t : ℝ => (z (Circle.exp t) : E3)) → W (curveClass z) =
        curveLinkingNumber (fun t => (a i (Circle.exp t) : E3)) fun t => (z (Circle.exp t) : E3) :=
    fun i => by
      have hi := isLoopIn_circleMap (ha i)
      have hi' : ∀ t, (a i (Circle.exp t) : E3) ∉ Fᶜ := fun t => not_not.2 (hi.mem t)
      obtain ⟨W, hW⟩ := exists_windingHom (⟨fun q : ↥Fᶜ => solidAngleAt
        (fun t => (a i (Circle.exp t) : E3)) q, (continuousOn_solidAngleAt
          (hi.contDiff.of_le (by simp)) hi.periodic).comp_continuous continuous_subtype_val
            fun q ⟨t, ht⟩ => q.2 (ht ▸ hi.mem t)⟩ : C(↥Fᶜ, AddCircle (4 * Real.pi)))
      refine ⟨W, fun z hz => ?_⟩
      have hz' := isLoopIn_circleMap hz
      have h := (mul_curveLinkingNumber_eq_liftIncrease (hi.contDiff.of_le (by simp)) hi.periodic
        hi' (hz'.contDiff.of_le (by simp)) hz'.periodic hz'.mem).trans (hW z)
      rw [mul_comm] at h
      rw [curveLinkingNumber_symm (hi.contDiff.of_le (by simp)) (hz'.contDiff.of_le (by simp))
        fun s t h => hz'.mem t (h ▸ hi.mem s)]
      exact_mod_cast (mul_right_cancel₀ (by positivity) h).symm
  choose W hW using hW
  refine ⟨v.constr ℤ W, fun b z hb hz => ?_⟩
  rw [← hlk _ (isLoopIn_circleMap hz) b hb]
  refine LinearMap.congr_fun (f := (v.constr ℤ W).flip (curveClass z)) (v.ext fun i => ?_) _
  rw [LinearMap.flip_apply, v.constr_basis, hW i z hz, hv, hlk _ (isLoopIn_circleMap hz) _ (ha i)]

end FurtherTheorems.GordonLitherland
