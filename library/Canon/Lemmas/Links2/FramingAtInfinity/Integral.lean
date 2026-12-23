/-
The integral that does not change under homotopies of framings relative to infinity.
-/
import Canon.Lemmas.Links2.FramingAtInfinity.Change
import Canon.Lemmas.Links2.FramingAtInfinity.Degree

/-!
# An invariant of homotopies relative to infinity

Let `φ` parametrise the complement of `∞` by `ℝ³`.  For two framings that are homotopic relative to
infinity, the change from one to the other is a map `g` to the linear group whose three-form
`tr (g⁻¹ dg) ^ 3` has integral zero.

## Main results

* `Published2.FramingAtInfinity.IsHomotopic.integral_cubeTraceForm_eq_zero`.
-/

open Set Manifold MeasureTheory
open scoped Manifold ContDiff

namespace Published2.FramingAtInfinity

open Manifold3.KKT

/-- The trace of a product does not depend on the order. -/
theorem traceThree_mul_comm (X Y : EndThree) : traceThree (X * Y) = traceThree (Y * X) := by
  rw [clmTrace_apply, clmTrace_apply]
  exact LinearMap.trace_mul_comm ℝ (X : VecThree →ₗ[ℝ] VecThree) (Y : VecThree →ₗ[ℝ] VecThree)

/-- The three-form `tr (a ∧ a ∧ a)` on three-space. -/
theorem cubeTraceForm_eq_cubic (f : VecThree → EndThree) (x : VecThree) (v : Fin 3 → VecThree) :
    cubeTraceForm f x v = 3 * cubic traceThree f (v 0) (v 1) (v 2) x := by
  have hm : ∀ u : VecThree, maurerCartan f x u = logDeriv f u x := fun u => by
    refine (maurerCartan_apply f x u).trans (congrArg (Ring.inverse (f x) * ·) ?_)
    show (mfderiv (𝓡 3) 𝓘(ℝ, EndThree) f x) u = _
    rw [mfderiv_eq_fderiv]
    rfl
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1, Equiv.swap 0 2,
      Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
    decide
  have h3 : ∀ X Y Z, traceThree (X * (Y * Z)) = traceThree (Y * (Z * X)) := fun X Y Z => by
    rw [traceThree_mul_comm, mul_assoc]
  refine (cubeTraceForm_apply f x v).trans ?_
  simp only [hm, hu, mul_assoc]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, cubic]
  simp [Equiv.swap_apply_def]
  generalize logDeriv f (v 0) x = a, logDeriv f (v 1) x = b, logDeriv f (v 2) x = c
  linear_combination h3 b c a + 2 * h3 c a b - h3 c b a - 2 * h3 b a c

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T1Space M] {o : Orientation (𝓡 3) M}
  {e φ : EuclideanSpace ℝ (Fin 3) → M}
  {τ₀ τ₁ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **The cubic form of the change between homotopic framings has integral zero.** -/
theorem IsHomotopic.integral_cubeTraceForm_eq_zero (h : IsHomotopic o e τ₀ τ₁)
    (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) (hne : ∀ x, φ x ≠ e 0)
    (hglue : ∀ w, w ≠ 0 → φ (EuclideanGeometry.inversion 0 1 w) = e w) {f : VecThree → EndThree}
    (hf : ∀ x v, τ₁ (φ x) v = τ₀ (φ x) (f x v)) :
    ∫ x, cubeTraceForm f x (fun i => EuclideanSpace.single i 1) = 0 := by
  obtain ⟨r, hs, g, hg, hdg, h1, hg0, hend⟩ := isHomotopic_iff_exists_change.1 h
  have hb : ∀ t p, Function.Bijective (g t p) := fun t p => bijective_of_det_pos (hdg t p)
  have hg1 : ∀ x, g 1 (φ x) = f x := fun x => by
    refine ContinuousLinearMap.ext fun v => (τ₀ (φ x)).injective ?_
    rw [← frameMul_apply τ₀ _ (hb 1 _), hend _ (hne x), hf]
  have hG : ContDiff ℝ ∞ fun q : ℝ × VecThree => g q.1 (φ q.2) := by
    rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hg.comp (contMDiff_fst.prodMk (hφ.comp contMDiff_snd))
  have hfar : ∀ t x, 1 / r < ‖x‖ → g t (φ x) = 1 := fun t x hx => by
    have hx0 : x ≠ 0 := norm_pos_iff.1 ((one_div_pos.2 hs.2.1).trans hx)
    have hi0 : EuclideanGeometry.inversion (0 : VecThree) 1 x ≠ 0 := fun h =>
      hx0 ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 h)
    rw [← EuclideanGeometry.inversion_inversion (0 : VecThree) one_ne_zero x, hglue _ hi0]
    refine h1 t _ ?_
    rwa [← dist_zero_right, EuclideanGeometry.dist_inversion_center, dist_zero_right, one_pow,
      one_div_lt (norm_pos_iff.2 hx0) hs.2.1]
  have hint := integral_cubic_eq (volume : Measure VecThree) traceThree_mul_comm hG
    (fun t x => isUnit_of_bijective (hb t (φ x))) hfar (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) 0 1
  have hz : ∀ p : VecThree, cubic traceThree (fun x => g 0 (φ x)) (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) p = 0 := fun p => by
    simp [cubic, logDeriv, hg0]
  simp only [hg1, hz, integral_zero] at hint
  simp only [cubeTraceForm_eq_cubic, integral_const_mul, hint, mul_zero]

end Published2.FramingAtInfinity
