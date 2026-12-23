/-
Functions whose derivatives in turned directions are turned by the imaginary unit.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Parametrisation
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# Complex coordinates from functions

Let `f i` be smooth complex functions on an open set of a real vector space such that every
direction `v` has a turned direction `w`, in which the derivatives of all `f i` are `√-1` times
those in the direction `v`.  If the derivatives separate directions at a point, then some of the
functions are complex coordinates near this point, and all of them are holomorphic in these
coordinates.

## Main result

* `FurtherNotions.HitchinOperator.exists_holomorphic_coordinates`
-/

open Set
open scoped ContDiff

namespace FurtherNotions.HitchinOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Linear functions that separate vectors, with turned vectors for all of them, contain a complex
coordinate system. -/
theorem exists_bijective_pi {ι : Type*} (D : ι → E →ₗ[ℝ] ℂ)
    (hturn : ∀ v, ∃ w, ∀ i, D i w = Complex.I * D i v) (hsep : ∀ v, (∀ i, D i v = 0) → v = 0) :
    ∃ (r : ℕ) (k : Fin r → ι), Function.Bijective (LinearMap.pi fun a => D (k a)) := by
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℂ (range D)
  have : Module.Finite ℂ (E →ₗ[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have : Fintype b := hli.setFinite.fintype
  let e := (Fintype.equivFin b).symm
  choose k hk using fun a => hb (e a).2
  refine ⟨Fintype.card b, k, (injective_iff_map_eq_zero _).2 fun v hv => hsep v fun i => ?_, ?_⟩
  · have h1 : Submodule.span ℂ b ≤ LinearMap.ker (LinearMap.applyₗ' ℂ v : (E →ₗ[ℝ] ℂ) →ₗ[ℂ] ℂ) :=
      Submodule.span_le.2 fun x hx => by
        have h2 := (hk (e.symm ⟨x, hx⟩)).trans (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩))
        have h3 := congrFun hv (e.symm ⟨x, hx⟩)
        rwa [LinearMap.pi_apply, h2] at h3
    exact h1 (hspan ▸ Submodule.subset_span (mem_range_self i))
  · let R : Submodule ℂ (Fin (Fintype.card b) → ℂ) :=
      { carrier := range (LinearMap.pi fun a => D (k a))
        zero_mem' := ⟨0, map_zero _⟩
        add_mem' := by
          rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
          exact ⟨v + w, map_add _ _ _⟩
        smul_mem' := by
          rintro c _ ⟨v, rfl⟩
          obtain ⟨w, hw⟩ := hturn v
          refine ⟨c.re • v + c.im • w, funext fun a => ?_⟩
          simp only [LinearMap.pi_apply, map_add, map_smul, hw, Pi.smul_apply, smul_eq_mul,
            Complex.real_smul]
          linear_combination D (k a) v * Complex.re_add_im c }
    by_contra h
    obtain ⟨f, hf, hRf⟩ := Submodule.exists_le_ker_of_lt_top R (lt_top_iff_ne_top.2 fun hR =>
      h fun z => show z ∈ R from hR ▸ Submodule.mem_top)
    have h1 : ∑ a, f (Pi.single a 1) • (e a : E →ₗ[ℝ] ℂ) = 0 := LinearMap.ext fun v => by
      have h2 : f (fun a => D (k a) v) = 0 := hRf ⟨v, rfl⟩
      rw [LinearMap.pi_apply_eq_sum_univ] at h2
      rw [LinearMap.sum_apply, LinearMap.zero_apply, ← h2]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [LinearMap.smul_apply, ← hk, smul_eq_mul, smul_eq_mul, mul_comm]
      exact congrArg (D (k a) v * f ·) (funext fun j => by simp [Pi.single_apply, eq_comm])
    refine hf (LinearMap.pi_ext' fun a => LinearMap.ext_ring ?_)
    exact Fintype.linearIndependent_iff.1 (hli.comp e e.injective) _ h1 a

/-- **Complex coordinates from functions.** -/
theorem exists_holomorphic_coordinates {ι : Type*} {f : ι → E → ℂ} {U : Set E} (hU : IsOpen U)
    {x : E} (hx : x ∈ U) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hturn : ∀ y ∈ U, ∀ v, ∃ w, ∀ i, fderiv ℝ (f i) y w = Complex.I * fderiv ℝ (f i) y v)
    (hsep : ∀ v, (∀ i, fderiv ℝ (f i) x v = 0) → v = 0) :
    ∃ (r : ℕ) (c : OpenPartialHomeomorph E (Fin r → ℂ)), x ∈ c.source ∧ c.source ⊆ U ∧
      ContDiffOn ℝ ∞ c c.source ∧ ContDiffOn ℝ ∞ c.symm c.target ∧
        ∀ i, DifferentiableOn ℂ (fun z => f i (c.symm z)) c.target := by
  obtain ⟨r, k, hk⟩ := exists_bijective_pi (fun i => (fderiv ℝ (f i) x : E →ₗ[ℝ] ℂ)) (hturn x hx)
    hsep
  let A := (LinearEquiv.ofBijective _ hk).toContinuousLinearEquiv
  have hd : ∀ i, ∀ y ∈ U, HasFDerivAt (f i) (fderiv ℝ (f i) y) y := fun i y hy =>
    (((hf i).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hA : HasFDerivAt (fun y a => f (k a) y) (A : E →L[ℝ] Fin r → ℂ) x :=
    hasFDerivAt_pi'.2 fun a => hd (k a) x hx
  obtain ⟨c, hxc, hcU, hcf, hc, hc'⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn hU hx
    (contDiffOn_pi.2 fun a => hf (k a)) hA
  refine ⟨r, c, hxc, hcU, hc, hc', fun i z hz => DifferentiableAt.differentiableWithinAt ?_⟩
  have hy := c.map_target hz
  have hs : HasFDerivAt c.symm (fderiv ℝ c.symm z) z :=
    ((hc'.contDiffAt (c.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hg : HasFDerivAt c (ContinuousLinearMap.pi fun a => fderiv ℝ (f (k a)) (c.symm z))
      (c.symm z) := (hasFDerivAt_pi'.2 fun a => hd (k a) _ (hcU hy)).congr_of_eventuallyEq
        (.of_forall hcf)
  have h1 : HasFDerivAt (fun z => f i (c.symm z))
      ((fderiv ℝ (f i) (c.symm z)).comp (fderiv ℝ c.symm z)) z := (hd i _ (hcU hy)).comp z hs
  refine FurtherTheory.Faithful.differentiableAt_of_fderiv_smul_I h1.differentiableAt fun u => ?_
  obtain ⟨w, hw⟩ := hturn _ (hcU hy) (fderiv ℝ c.symm z u)
  have h2 := ((hasFDerivAt_id z).congr_of_eventuallyEq
    (c.eventually_right_inverse hz)).unique (hg.comp z hs)
  have h3 := ((hasFDerivAt_id (c.symm z)).congr_of_eventuallyEq
    (c.eventually_left_inverse hy)).unique ((by rwa [c.right_inv hz] :
      HasFDerivAt c.symm (fderiv ℝ c.symm z) (c (c.symm z))).comp _ hg)
  have h4 : fderiv ℝ c.symm z (Complex.I • u) = w := by
    refine (congrArg (fderiv ℝ c.symm z) (funext fun a => ?_)).trans
      (congrArg (fun L : E →L[ℝ] E => L w) h3).symm
    refine Eq.trans ?_ (hw (k a)).symm
    exact congrArg (fun L : (Fin r → ℂ) →L[ℝ] Fin r → ℂ => Complex.I * L u a) h2
  rw [h1.fderiv, ContinuousLinearMap.comp_apply, h4, hw]
  rfl

end FurtherNotions.HitchinOperator
