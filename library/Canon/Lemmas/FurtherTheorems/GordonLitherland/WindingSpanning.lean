/-
Families of loops of a surface that span its circle-valued functions.
-/
import Canon.Lemmas.GordonLitherland.CrosscapLift
import Canon.Lemmas.GordonLitherland.HomologyForm
import Canon.Lemmas.Knot.SeifertSymplecticCurves
import Canon.Lemmas.FurtherTheorems.GordonLitherland.PieceHomology
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.Integer

/-!
# Families of loops that span the circle-valued functions

A family of loops of a surface is called winding-spanning if a circle-valued function that does not
wind round the members of the family winds round no loop of the surface.  Such a family also spans
the linking numbers of the loops with closed curves off the surface.

## Main definitions

* `FurtherTheorems.GordonLitherland.IsWindingSpanning`.

## Main results

* `FurtherTheorems.GordonLitherland.isWindingSpanning_of_basis`.
* `FurtherTheorems.GordonLitherland.IsWindingSpanning.isLinkingSpanning`.
* `FurtherTheorems.GordonLitherland.IsWindingSpanning.sumElim_push_coreLoop`: a crosscap adds its core
  to such a family.
-/

open scoped Manifold ContDiff
open Set AddCircle Knot Knot.GordonLitherland SingularHomology
open Knot.IsGordonLitherlandForm (curveClass)

noncomputable section

namespace FurtherTheorems.GordonLitherland

local instance : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩

/-- A circle-valued function on `F` that does not wind round any of the loops `a i` of `F` winds
round no loop of `F`. -/
structure IsWindingSpanning {ι : Type*} (F : Set E3) (a : ι → ℝ → E3) : Prop where
  /-- The members are loops of `F`. -/
  isLoopIn : ∀ i, IsLoopIn F (a i)
  /-- A function that does not wind round them does not wind. -/
  liftIncrease_eq_zero : ∀ Φ : E3 → AddCircle (4 * Real.pi), ContinuousOn Φ F →
    (∀ i, liftIncrease (fun t => Φ (a i t)) 0 (2 * Real.pi) = 0) →
      ∀ x, IsLoopIn F x → liftIncrease (fun t => Φ (x t)) 0 (2 * Real.pi) = 0

/-- A smooth closed curve of a set, read along the line. -/
theorem isLoopIn_circleMap {F : Set E3} {a : C(Circle, F)}
    (ha : ContDiff ℝ ∞ fun t : ℝ => (a (Circle.exp t) : E3)) :
    IsLoopIn F fun t : ℝ => (a (Circle.exp t) : E3) :=
  ⟨ha, fun t => by simp [Circle.exp_add, Circle.exp_two_pi], fun t => (a _).2⟩

/-- Loops that carry a basis of the first homology are winding-spanning. -/
theorem isWindingSpanning_of_basis {ι : Type*} {F : Set E3} {a : ι → C(Circle, F)}
    (ha : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : E3))
    {v : Module.Basis ι ℤ (integralH1 F)} (hv : ∀ i, v i = curveClass (a i)) :
    IsWindingSpanning F fun i (t : ℝ) => (a i (Circle.exp t) : E3) where
  isLoopIn i := isLoopIn_circleMap (ha i)
  liftIncrease_eq_zero Φ hΦ h0 x hx := by
    obtain ⟨W, hW⟩ :=
      exists_windingHom (⟨F.domRestrict Φ, hΦ.domRestrict⟩ : C(F, AddCircle (4 * Real.pi)))
    obtain ⟨c, hc⟩ := exists_circleMap_of_periodic
      (f := fun t => (⟨x t, hx.mem t⟩ : F)) (hx.contDiff.continuous.subtype_mk _)
      fun t => Subtype.ext (hx.periodic t)
    have hW0 : W = 0 := v.ext fun i => by
      have h := (hW (a i)).symm.trans (h0 i)
      rw [hv, LinearMap.zero_apply]
      exact_mod_cast (mul_eq_zero.1 h).resolve_right (by positivity)
    have h := hW c
    rw [hW0, LinearMap.zero_apply, Int.cast_zero, zero_mul] at h
    exact (liftIncrease_congr fun t _ => congrArg (fun q : F => Φ q) (hc t).symm).trans h

namespace IsWindingSpanning

variable {ι : Type*} {F : Set E3} {a : ι → ℝ → E3}

/-- A finite winding-spanning family spans the linking numbers with curves off the surface. -/
theorem isLinkingSpanning [Fintype ι] (h : IsWindingSpanning F a) : IsLinkingSpanning F a := by
  refine ⟨h.isLoopIn, fun x hx => ?_⟩
  let Z := {z : ℝ → E3 // IsLoopIn Fᶜ z}
  let l : (ℝ → E3) → (Z →₀ ℚ) →ₗ[ℚ] ℚ := fun b =>
    Finsupp.linearCombination ℚ fun z : Z => (curveLinkingNumber b z.1 : ℚ)
  have hker : ⨅ i, LinearMap.ker (l (a i)) ≤ LinearMap.ker (l x) := by
    intro c hc
    obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) c.support c
    choose! k hk using hD
    have hΦ : ∀ z : Z, ContinuousOn (solidAngleAt z.1) F := fun z =>
      (continuousOn_solidAngleAt (z.2.contDiff.of_le (by simp)) z.2.periodic).mono
        fun y hy ⟨t, ht⟩ => z.2.mem t (ht ▸ hy)
    have hinc : ∀ b, IsLoopIn F b → liftIncrease
        (fun t => ∑ z ∈ c.support, k z • solidAngleAt z.1 (b t)) 0 (2 * Real.pi) =
          4 * Real.pi * (((D : ℤ) : ℚ) * l b c : ℚ) := fun b hb => by
      have hcb : ∀ z : Z, ContinuousOn (fun t => solidAngleAt z.1 (b t)) (uIcc 0 (2 * Real.pi)) :=
        fun z => (hΦ z).comp hb.contDiff.continuous.continuousOn fun t _ => hb.mem t
      rw [liftIncrease_finsetSum (Φ := fun z t => k z • solidAngleAt z.1 (b t)) _
        fun z _ => (hcb z).const_smul (k z)]
      simp only [l, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hkz : (k z : ℝ) = ((D : ℤ) : ℝ) * (c z : ℝ) := by
        have := hk z hz
        simp only [eq_intCast, zsmul_eq_mul] at this
        exact_mod_cast this
      rw [liftIncrease_zsmul _ (hcb z), ← mul_curveLinkingNumber_eq_liftIncrease
        (z.2.contDiff.of_le (by simp)) z.2.periodic z.2.mem (hb.contDiff.of_le (by simp))
        hb.periodic hb.mem, hkz, smul_eq_mul]
      push_cast
      ring
    have hx0 := h.liftIncrease_eq_zero (fun y => ∑ z ∈ c.support, k z • solidAngleAt z.1 y)
      (continuousOn_finsetSum _ fun z _ => (hΦ z).const_smul (k z)) (fun i => by
        rw [hinc _ (h.isLoopIn i), LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hc i)]
        simp) x hx
    rw [hinc x hx] at hx0
    have hD : ((D : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero D.2
    have h0 : (((D : ℤ) : ℚ) * l x c : ℚ) = 0 := by
      exact_mod_cast (mul_eq_zero.1 hx0).resolve_left (by positivity)
    exact (mul_eq_zero.1 h0).resolve_left hD
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (mem_span_of_iInf_ker_le_ker hker)
  refine ⟨q, fun z hz => ?_⟩
  have := LinearMap.congr_fun hq (Finsupp.single ⟨z, hz⟩ 1)
  simpa [l] using this.symm

/-- **The loops of a crosscap.**  The pushed loops of a winding-spanning family and the core of the
crosscap are such a family of the surface with the crosscap. -/
theorem sumElim_push_coreLoop {n : ℕ} {L : Link (𝓡 3) E3 n} {j : Fin n} (B : EdgeBox L F j)
    (hF : L.IsSpanningSurface F) (h : IsWindingSpanning F a) :
    IsWindingSpanning B.surface
      (Sum.elim (fun i t => B.push 1 (a i t)) fun _ : Unit => B.coreLoop) where
  isLoopIn := by
    rintro (i | -)
    exacts [B.isLoopIn_push (h.isLoopIn i), B.isLoopIn_coreLoop]
  liftIncrease_eq_zero Φ hΦ h0 y hy := by
    refine B.liftIncrease_eq_zero hF hΦ (fun x hx => ?_) (h0 (.inr ())) hy
    rw [← B.liftIncrease_retract hΦ hx]
    exact h.liftIncrease_eq_zero _ (B.continuousOn_comp_retract hΦ)
      (fun i => (B.liftIncrease_retract hΦ (h.isLoopIn i)).trans (h0 (.inl i))) x hx

end IsWindingSpanning

end FurtherTheorems.GordonLitherland
