/-
Conjugation of functions with values in an algebra by invertible functions.
-/
import Canon.Gauge.GaugeEquivalence
import Canon.Lemmas.Links2.Gauge.RingInverse
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Conjugation by a function with invertible values

Let `g` and `u` be differentiable functions from a manifold to a real normed algebra `𝔸`, inverse
to each other.  The derivative of `u` is `-u dg u`.  If two one-forms `A` and `A'` are related by
`g A' = A g + dg`, as the forms of two connections when `g` carries `A` to `A'`, then `f ↦ u f g`
maps the solutions of `df = f A - A f` to those of `df = f A' - A' f`.  Conjugation by an element of
a group `G` of matrices preserves the real span of the Lie algebra of `G`.
-/

open scoped Manifold ContDiff Topology

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The derivative of a product of two functions with values in the algebra. -/
theorem mvfderiv_mul_apply' {f g : M → 𝔸} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, 𝔸) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, 𝔸) g x) (v : TangentSpace I x) :
    mvfderiv I (fun y => f y * g y) x v = f x * mvfderiv I g x v + mvfderiv I f x v * g x := by
  have h : mfderiv I 𝓘(ℝ, 𝔸) (fun y => f y * g y) x = _ :=
    (hf.hasMFDerivAt.mul' hg.hasMFDerivAt).mfderiv
  show NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, 𝔸) (fun y => f y * g y) x v) = _
  rw [h]
  rfl

/-- The derivative of the inverse `u` of a function `g` is `-u dg u`. -/
theorem mvfderiv_inverse_apply {g u : M → 𝔸} {x : M} (hg : MDifferentiableAt I 𝓘(ℝ, 𝔸) g x)
    (hu : MDifferentiableAt I 𝓘(ℝ, 𝔸) u x) (hug : ∀ᶠ y in 𝓝 x, u y * g y = 1)
    (hgu : g x * u x = 1) (v : TangentSpace I x) :
    mvfderiv I u x v = -(u x * mvfderiv I g x v * u x) := by
  have h := mvfderiv_mul_apply' hu hg v
  have h1 : mfderiv I 𝓘(ℝ, 𝔸) (fun y => u y * g y) x = mfderiv I 𝓘(ℝ, 𝔸) (fun _ => (1 : 𝔸)) x :=
    Filter.EventuallyEq.mfderiv_eq hug
  have h2 : mvfderiv I (fun y => u y * g y) x v = 0 := by
    show NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, 𝔸) (fun y => u y * g y) x v) = 0
    rw [h1, mfderiv_const]
    rfl
  rw [h2] at h
  calc mvfderiv I u x v = mvfderiv I u x v * (g x * u x) := by rw [hgu, mul_one]
    _ = mvfderiv I u x v * g x * u x := (mul_assoc _ _ _).symm
    _ = -(u x * mvfderiv I g x v) * u x := by rw [eq_neg_of_add_eq_zero_right h.symm]
    _ = _ := neg_mul _ _

/-- Let `u` and `g` be inverse to each other and `g a' = a g + dg v`.  If `df v = f a - a f`, then
`f' = u f g` satisfies `df' v = f' a' - a' f'`. -/
theorem mvfderiv_conj_apply {f g u : M → 𝔸} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, 𝔸) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, 𝔸) g x) (hu : MDifferentiableAt I 𝓘(ℝ, 𝔸) u x)
    (hug : ∀ᶠ y in 𝓝 x, u y * g y = 1) (hgu : g x * u x = 1) {a a' : 𝔸} {v : TangentSpace I x}
    (ha : g x * a' = a * g x + mvfderiv I g x v) (hfa : mvfderiv I f x v = f x * a - a * f x) :
    mvfderiv I (fun y => u y * f y * g y) x v =
      u x * f x * g x * a' - a' * (u x * f x * g x) := by
  have ha' : a' = u x * (a * g x + mvfderiv I g x v) := by
    rw [← ha, ← mul_assoc, hug.self_of_nhds, one_mul]
  have huf : MDifferentiableAt I 𝓘(ℝ, 𝔸) (fun y => u y * f y) x :=
    (hu.hasMFDerivAt.mul' hf.hasMFDerivAt).mdifferentiableAt
  rw [mvfderiv_mul_apply' huf hg, mvfderiv_mul_apply' hu hf, mvfderiv_inverse_apply hg hu hug hgu,
    hfa, mul_assoc (u x * f x) (g x) a', ha]
  have h1 : a' * (u x * f x * g x) =
      u x * a * (g x * u x) * f x * g x + u x * mvfderiv I g x v * u x * f x * g x := by
    rw [ha']
    noncomm_ring
  rw [h1, hgu]
  noncomm_ring

/-- Conjugation by an element of the group `G` preserves the real span of the Lie algebra. -/
theorem inverse_mul_mul_mem_span [CompleteSpace 𝔸] {G : Submonoid 𝔸} {a b : 𝔸} (ha : a ∈ G)
    (hb : b ∈ G) (hab : a * b = 1) (hba : b * a = 1) {X : 𝔸}
    (hX : X ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) :
    b * X * a ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have h : Submodule.span ℝ (Gauge.lieAlgebra G) ≤
      (Submodule.span ℝ (Gauge.lieAlgebra G)).comap (LinearMap.mulLeftRight ℝ (b, a)) :=
    Submodule.span_le.2 fun Y hY => Submodule.subset_span fun t => by
      have h1 := NormedSpace.exp_units_conj (⟨b, a, hba, hab⟩ : 𝔸ˣ) (t • Y)
      have h2 : t • (b * Y * a) = b * (t • Y) * a := by
        rw [mul_smul_comm, smul_mul_assoc]
      show NormedSpace.exp (t • (b * Y * a)) ∈ G
      rw [h2]
      exact h1 ▸ G.mul_mem (G.mul_mem hb (hY t)) ha
  exact h hX

variable [IsManifold I ∞ M] {G : Submonoid 𝔸}

open Gauge

/-- If the gauge transformation `g` carries `A` to `A'`, then `g A' = A g + dg`. -/
theorem mul_apply_of_carries {g : GaugeTransformation I M G} {A A' : Connection I M G}
    (h : g.Carries A A') (x : M) (v : TangentSpace I x) :
    g x * A' x ![v] = A x ![v] * g x + mvfderiv I g x v := by
  have h1 : A' x ![v] = Ring.inverse (g x) * (A x ![v] * g x + mvfderiv I g x v) := by
    rw [mul_add, ← mul_assoc]
    exact h x v
  rw [h1, ← mul_assoc, Ring.mul_inverse_cancel _ (g.isUnit' x), one_mul]

/-- If the gauge transformation `g` carries `A` to `A'`, then its inverse `u` satisfies
`u A = A' u + du`. -/
theorem inverse_mul_apply_of_carries [CompleteSpace 𝔸] {g : GaugeTransformation I M G}
    {A A' : Connection I M G} (h : g.Carries A A') (x : M) (v : TangentSpace I x) :
    Ring.inverse (g x) * A x ![v] =
      A' x ![v] * Ring.inverse (g x) + mvfderiv I (fun y => Ring.inverse (g y)) x v := by
  have hgu := Ring.mul_inverse_cancel _ (g.isUnit' x)
  have h1 : A' x ![v] =
      Ring.inverse (g x) * A x ![v] * g x + Ring.inverse (g x) * mvfderiv I g x v := h x v
  rw [mvfderiv_inverse_apply ((g.smooth' x).mdifferentiableAt (by simp))
    ((contMDiff_ringInverse g.smooth' g.isUnit' x).mdifferentiableAt (by simp))
    (.of_forall fun y => Ring.inverse_mul_cancel _ (g.isUnit' y)) hgu, h1, add_mul,
    mul_assoc (Ring.inverse (g x) * A x ![v]), hgu, mul_one]
  abel

end Published2
