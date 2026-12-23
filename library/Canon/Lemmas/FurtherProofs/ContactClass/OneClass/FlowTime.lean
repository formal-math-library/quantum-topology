/-
Moving the points of a manifold along a flow for variable times.
-/
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.TurningField
import Canon.Manifold.CompactIsotopy

/-!
# Flows for variable times

If a function changes along the orbits of a flow more slowly than the time, the points of the
manifold can be moved along the flow for the times that the function gives.

## Main results

* `FurtherProofs.ContactClass.exists_isotopy_flow_time`: the isotopy.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {v : (x : M) → TangentSpace (𝓡 3) x} {H : ℝ → M → M}
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2)
  (hH0 : ∀ x, H 0 x = x) (hHc : ∀ x, IsMIntegralCurve (fun t => H t x) v)
  (hHadd : ∀ s t x, H (s + t) x = H s (H t x)) {f : M → ℝ}

include hH hH0 hHc hHadd

/-- The derivative of a flow for a variable time. -/
theorem mfderiv_flow_time {x : M} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x)
    (w : TangentSpace (𝓡 3) x) :
    mfderiv (𝓡 3) (𝓡 3) (fun y => H (f y) y) x w = mfderiv (𝓡 3) (𝓡 3) (H (f x)) x
      (w + (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x w) • v x) := by
  have h3 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun p : ℝ × M => H p.1 p.2) (f x, x) :=
    hH.contMDiffAt.mdifferentiableAt (by simp)
  have h4 := DFunLike.congr_fun (HasMFDerivAt.comp (f := fun y : M => (f y, y))
    (g := fun p : ℝ × M => H p.1 p.2) x h3.hasMFDerivAt
      (hf.hasMFDerivAt.prodMk (hasMFDerivAt_id x))).mfderiv w
  refine h4.trans ((mfderiv_prod_eq_add_apply h3).trans ?_)
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (H (f x)) x
  let a : ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x w
  let u : EuclideanSpace ℝ (Fin 3) := v x
  let z : EuclideanSpace ℝ (Fin 3) := w
  have h5 : D u = v (H (f x) x) := mfderiv_flow_apply hH hH0 hHc hHadd _ x
  have h6 := DFunLike.congr_fun (hHc x (f x)).mfderiv a
  have h7 : D (z + a • u) = a • D u + D z := by
    rw [map_add, map_smul, add_comm]
  refine Eq.trans (congrArg (· + D z) ?_) h7.symm
  rw [h5]
  exact h6

/-- **A flow for a variable time.**  If the function `f` changes more slowly than the time along the
orbits of the flow `H`, then `x ↦ H (f x) x` is the end of an isotopy that moves the points along
their orbits; it keeps the directions of the orbits. -/
theorem exists_isotopy_flow_time [CompactSpace M] (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hfv : ∀ x, |(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (v x))| < 1) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ s x, ψ s x = H (Real.smoothTransition s * f x) x) ∧
      ∀ x, ∃ c : ℝ, 0 < c ∧ mfderiv (𝓡 3) (𝓡 3) (ψ 1) x (v x) = c • v (ψ 1 x) := by
  have hHt : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (H t) := fun t =>
    hH.comp (contMDiff_const.prodMk contMDiff_id)
  have hβ : ∀ s, 0 ≤ Real.smoothTransition s ∧ Real.smoothTransition s ≤ 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hsmall : ∀ s x, 0 < 1 + Real.smoothTransition s *
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (v x)) := fun s x => by
    have h1 := abs_lt.1 (hfv x)
    have h2 := hβ s
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  -- the time of the orbits is moved monotonously
  have hder : ∀ s x t, HasDerivAt (fun t => t + Real.smoothTransition s * f (H t x))
      (1 + Real.smoothTransition s * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (H t x) (v (H t x)))) t :=
    fun s x t => (hasDerivAt_id t).add ((Manifold.hasDerivAt_comp_of_hasMFDerivAt
      ((hf _).mdifferentiableAt (by simp)) (hHc x t)).const_mul _)
  have hmono : ∀ s x, StrictMono fun t => t + Real.smoothTransition s * f (H t x) := fun s x =>
    strictMono_of_deriv_pos fun t => (hder s x t).deriv ▸ hsmall s _
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hbij : ∀ s, Bijective fun x => H (Real.smoothTransition s * f x) x := by
    refine fun s => ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have h1 : H (Real.smoothTransition s * f x - Real.smoothTransition s * f y) x = y := by
        rw [sub_eq_neg_add, hHadd, show H _ x = H _ y from hxy, ← hHadd, neg_add_cancel, hH0]
      have h2 := (hmono s x).injective
        (a₁ := Real.smoothTransition s * f x - Real.smoothTransition s * f y) (a₂ := 0)
        (by simp [h1, hH0])
      rw [← h1, h2, hH0]
    · have hcont : Continuous fun t => t + Real.smoothTransition s * f (H t y) :=
        continuous_iff_continuousAt.2 fun t => (hder s y t).continuousAt
      have hb : ∀ x, |Real.smoothTransition s * f x| ≤ C := fun x => by
        have h1 := hC x (mem_univ x)
        rw [Real.norm_eq_abs] at h1
        rw [abs_mul, abs_of_nonneg (hβ s).1]
        nlinarith [hβ s, abs_nonneg (f x)]
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc (a := -C) (b := C)
        (by linarith [abs_nonneg (Real.smoothTransition s * f y), hb y]) hcont.continuousOn
        (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith [(abs_le.1 (hb (H (-C) y))).2],
          by linarith [(abs_le.1 (hb (H C y))).1]⟩)
      refine ⟨H t y, ?_⟩
      show H (Real.smoothTransition s * f (H t y)) (H t y) = y
      rw [← hHadd, add_comm, show t + Real.smoothTransition s * f (H t y) = 0 from ht, hH0]
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × M => H (Real.smoothTransition p.1 * f p.2) p.2 :=
    hH.comp ((((Real.smoothTransition.contDiff.contMDiff).comp contMDiff_fst).mul
      (hf.comp contMDiff_snd)).prodMk contMDiff_snd)
  have hderiv : ∀ s x (w : TangentSpace (𝓡 3) x),
      mfderiv (𝓡 3) (𝓡 3) (fun y => H (Real.smoothTransition s * f y) y) x w =
        mfderiv (𝓡 3) (𝓡 3) (H (Real.smoothTransition s * f x)) x (w + (Real.smoothTransition s *
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x w)) • v x) := fun s x w => by
    have h1 := ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul
      (Real.smoothTransition s)
    have h2 := mfderiv_flow_time hH hH0 hHc hHadd h1.mdifferentiableAt w
    rw [h1.mfderiv] at h2
    exact h2
  have hd : ∀ s x, Bijective
      (mfderiv (𝓡 3) (𝓡 3) (fun y => H (Real.smoothTransition s * f y) y) x) := by
    intro s x
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) (fun y => H (Real.smoothTransition s * f y) y) x
    have hD : Injective D := by
      refine (injective_iff_map_eq_zero D).2 fun w hw => ?_
      let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓡 3) (𝓡 3) (H (Real.smoothTransition s * f x)) x
      let d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x
      let u : EuclideanSpace ℝ (Fin 3) := v x
      have h1 : A (w + (Real.smoothTransition s * d w) • u) = 0 := (hderiv s x w).symm.trans hw
      have h2 : ∀ z, mfderiv (𝓡 3) (𝓡 3) (H (-(Real.smoothTransition s * f x)))
          (H (Real.smoothTransition s * f x) x) (A z) = z := fun z => by
        have h3 := mfderiv_comp_apply x
          ((hHt (-(Real.smoothTransition s * f x))).mdifferentiableAt (by simp))
          ((hHt (Real.smoothTransition s * f x)).mdifferentiableAt (by simp)) z
        rw [show H (-(Real.smoothTransition s * f x)) ∘ H (Real.smoothTransition s * f x) = id from
          funext fun y => by rw [comp_apply, ← hHadd, neg_add_cancel, hH0, id], mfderiv_id] at h3
        exact h3.symm
      have h4 : w + (Real.smoothTransition s * d w) • u = 0 := by
        rw [← h2 (w + (Real.smoothTransition s * d w) • u), h1]
        exact map_zero _
      have h5 : d w * (1 + Real.smoothTransition s * d u) = 0 := by
        have h6 := congrArg d h4
        rw [map_add, map_smul, map_zero, smul_eq_mul] at h6
        linarith
      rw [(mul_eq_zero.1 h5).resolve_right (hsmall s x).ne', mul_zero, zero_smul, add_zero] at h4
      exact h4
    exact ⟨hD, (LinearMap.injective_iff_surjective
      (f := (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))).1 hD⟩
  choose ψ hψ using fun s => Manifold.exists_diffeomorph_of_bijective_mfderiv (n := ∞) (by simp)
    (hsm.comp (contMDiff_const.prodMk contMDiff_id) :
      ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => H (Real.smoothTransition s * f x) x) (hbij s) (hd s)
  have hψ' : ∀ s x, ψ s x = H (Real.smoothTransition s * f x) x := fun s x => congrFun (hψ s) x
  refine ⟨ψ, ⟨hsm.congr fun p => hψ' _ _, Diffeomorph.ext fun x => ?_, univ, isCompact_univ,
    fun _ x hx => absurd (mem_univ x) hx⟩, hψ', fun x => ⟨1 + Real.smoothTransition 1 *
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (v x)), hsmall 1 x, ?_⟩⟩
  · rw [hψ', Real.smoothTransition.zero, zero_mul, hH0]
    rfl
  · let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) (H (Real.smoothTransition 1 * f x)) x
    let u : EuclideanSpace ℝ (Fin 3) := v x
    let d : ℝ := Real.smoothTransition 1 * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (v x))
    have h1 : A u = v (H (Real.smoothTransition 1 * f x) x) :=
      mfderiv_flow_apply hH hH0 hHc hHadd _ x
    rw [show ⇑(ψ 1) = fun x => H (Real.smoothTransition 1 * f x) x from hψ 1]
    have h2 : A (u + d • u) = (1 + d) • A u := by rw [map_add, map_smul, add_smul, one_smul]
    exact (hderiv 1 x (v x)).trans (h2.trans (congrArg ((1 + d) • ·) h1))

end FurtherProofs.ContactClass
