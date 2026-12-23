/-
Smooth retractions onto the zeros of a regular equation, and extension of smooth maps.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Retractions onto regular zero sets

Let `G` be a smooth map whose derivative at a zero `x` has a right inverse.  Then an open set
around `x` has a smooth retraction onto the zeros of `G`.  If this holds at every zero, then a map
that is smooth on the set of zeros is the restriction of a smooth map of the whole space.

## Main results

* `SeidelSmith.exists_localRetraction`: the retraction.
* `SeidelSmith.exists_contDiff_eqOn_zeros`: the extension of smooth maps.
-/

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeidelSmith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {G : V → V'}

/-- **Local retraction.**  Around a zero `x` of a smooth map `G` whose derivative there has a
right inverse `R`, a smooth map `r` takes its values in the zeros of `G` and fixes them; its
derivative at `x` is the projection along the values of `R`. -/
theorem exists_localRetraction [CompleteSpace V] (hG : ContDiff ℝ ∞ G) {x : V} (hx : G x = 0)
    {R : V' →L[ℝ] V} (hR : ∀ w, fderiv ℝ G x (R w) = w) :
    ∃ (U : Set V) (r : V → V), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ r U ∧ (∀ z ∈ U, G (r z) = 0) ∧
      (∀ z ∈ U, G z = 0 → r z = z) ∧ ∀ v, fderiv ℝ r x v = v - R (fderiv ℝ G x v) := by
  have hGd : DifferentiableAt ℝ G x := hG.differentiable (by simp) x
  -- a smooth map that straightens the zeros near `x`
  let Φ : V → V := fun e => e + R (G e - fderiv ℝ G x (e - x))
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_id.add (R.contDiff.comp
      (hG.sub ((fderiv ℝ G x).contDiff.comp (contDiff_id.sub contDiff_const))))
  have hΦx : Φ x = x := by simp [Φ, hx]
  have hLΦ : ∀ e, fderiv ℝ G x (Φ e - x) = G e := fun e => by
    have h1 : Φ e - x = (e - x) + R (G e - fderiv ℝ G x (e - x)) := by
      simp only [Φ]
      abel
    rw [h1, map_add, hR]
    abel
  have hΦ' : HasFDerivAt Φ ((ContinuousLinearEquiv.refl ℝ V : V ≃L[ℝ] V) : V →L[ℝ] V) x := by
    have h1 : HasFDerivAt Φ (ContinuousLinearMap.id ℝ V +
        R.comp (fderiv ℝ G x - (fderiv ℝ G x).comp (ContinuousLinearMap.id ℝ V))) x :=
      (hasFDerivAt_id x).add (R.hasFDerivAt.comp x (hGd.hasFDerivAt.sub
        ((fderiv ℝ G x).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x))))
    refine h1.congr_fderiv ?_
    ext e
    simp
  let P : OpenPartialHomeomorph V V :=
    hΦ.contDiffAt.toOpenPartialHomeomorph Φ hΦ' (by simp)
  have hxs : x ∈ P.source := hΦ.contDiffAt.mem_toOpenPartialHomeomorph_source hΦ' (by simp)
  have hPΦ : ∀ e, P e = Φ e := fun e => rfl
  have hPx : P.symm x = x := by
    have h := P.left_inv hxs
    rwa [hPΦ, hΦx] at h
  have hxt : x ∈ P.target := by
    have h := P.map_source hxs
    rwa [hPΦ, hΦx] at h
  -- the points where the derivative of `Φ` is invertible
  let N : Set V := fderiv ℝ Φ ⁻¹' range ((↑) : (V ≃L[ℝ] V) → V →L[ℝ] V)
  have hN : IsOpen N := ContinuousLinearEquiv.isOpen.preimage (hΦ.continuous_fderiv (by simp))
  let T : Set V := P.target ∩ P.symm ⁻¹' N
  have hT : IsOpen T := P.isOpen_inter_preimage_symm hN
  have hsmooth : ContDiffOn ℝ ∞ P.symm T := by
    rintro a ⟨hat, f₀, hf₀⟩
    refine (P.contDiffAt_symm hat (f₀' := f₀) ?_ hΦ.contDiffAt).contDiffWithinAt
    rw [hf₀]
    exact (hΦ.differentiable (by simp) _).hasFDerivAt
  let q : V → V := fun z => Φ z - R (G z)
  have hq : ContDiff ℝ ∞ q := hΦ.sub (R.contDiff.comp hG)
  have hqx : q x = x := by simp [q, hΦx, hx]
  have hxT : x ∈ T := ⟨hxt, by
    rw [mem_preimage, hPx]
    exact ⟨ContinuousLinearEquiv.refl ℝ V, hΦ'.fderiv.symm⟩⟩
  refine ⟨P.source ∩ q ⁻¹' T, fun z => P.symm (q z),
    P.open_source.inter (hT.preimage hq.continuous), ⟨hxs, by rwa [mem_preimage, hqx]⟩,
    hsmooth.comp hq.contDiffOn fun z hz => hz.2, fun z hz => ?_, fun z hz hz0 => ?_, fun v => ?_⟩
  · have h : Φ (P.symm (q z)) = q z := P.right_inv hz.2.1
    have h1 : q z - x = (Φ z - x) - R (G z) := by
      simp only [q]
      abel
    rw [← hLΦ, h, h1, map_sub, hLΦ, hR, sub_self]
  · have h : q z = P z := by simp [q, hz0, hPΦ]
    exact (congrArg P.symm h).trans (P.left_inv hz.1)
  · have h1 : HasFDerivAt P.symm
        (((ContinuousLinearEquiv.refl ℝ V : V ≃L[ℝ] V).symm : V ≃L[ℝ] V) : V →L[ℝ] V) (q x) := by
      refine P.hasFDerivAt_symm (by rwa [hqx]) ?_
      rw [hqx, hPx]
      exact hΦ'
    have h2 : HasFDerivAt q (((ContinuousLinearEquiv.refl ℝ V : V ≃L[ℝ] V) : V →L[ℝ] V) -
        R.comp (fderiv ℝ G x)) x := hΦ'.sub (R.hasFDerivAt.comp x hGd.hasFDerivAt)
    have h3 := (h1.comp x h2).fderiv
    rw [show (fun z => P.symm (q z)) = P.symm ∘ q from rfl, h3]
    simp

variable [FiniteDimensional ℝ V] {V'' : Type*} [NormedAddCommGroup V''] [NormedSpace ℝ V'']

/-- **Extension of smooth maps.**  A map that is smooth on the set of zeros of a regular equation
is there the restriction of a smooth map of the whole space. -/
theorem exists_contDiff_eqOn_zeros (hG : ContDiff ℝ ∞ G)
    (hR : ∀ x, G x = 0 → ∃ R : V' →L[ℝ] V, ∀ w, fderiv ℝ G x (R w) = w) {f : V → V''}
    (hf : ContDiffOn ℝ ∞ f {x | G x = 0}) :
    ∃ F : V → V'', ContDiff ℝ ∞ F ∧ ∀ x, G x = 0 → F x = f x := by
  have := FiniteDimensional.complete ℝ V
  have hc : ∀ x, Convex ℝ {y : V'' | G x = 0 → y = f x} := fun x => by
    by_cases h : G x = 0
    · simp [h]
    · simp [h, convex_univ]
  obtain ⟨F, hF⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, V) (n := ⊤) hc
    fun x => by
      by_cases hx : G x = 0
      · obtain ⟨R, hR⟩ := hR x hx
        obtain ⟨U, r, hU, hxU, hr, hr0, hr1, -⟩ := exists_localRetraction hG hx hR
        exact ⟨U, hU.mem_nhds hxU, f ∘ r, (hf.comp hr hr0).contMDiffOn, fun y hy hy0 => by
          simp [hr1 y hy hy0]⟩
      · exact ⟨{y | G y ≠ 0}, (isOpen_ne_fun hG.continuous continuous_const).mem_nhds hx, 0,
          contMDiffOn_const, fun y hy hy0 => (hy hy0).elim⟩
  exact ⟨F, F.contMDiff.contDiff, hF⟩

end SeidelSmith
