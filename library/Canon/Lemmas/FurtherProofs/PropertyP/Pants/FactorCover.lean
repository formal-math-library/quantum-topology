/-
The covering of the product of the plane without two points and a surface by the product of the
coverings of the factors.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.UnitPair
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Half
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.LabelCover
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.PlaneCover

/-!
# The covering by the product of the coverings of the factors

The covering of the product of the plane without two points and a surface is covered by the product
of the coverings of the factors.  If these are connected, then a twisted function which is constant
along one of the factors vanishes.

## Main definition

* `FurtherProofs.PropertyP.factorCover α`: the covering.

## Main results

* `FurtherProofs.PropertyP.isLocalDiffeomorph_factorCover`
* `FurtherProofs.PropertyP.eq_zero_of_mfderiv_eq_zero_of_fst`,
  `FurtherProofs.PropertyP.eq_zero_of_mfderiv_eq_zero_of_snd`: twisted functions.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The covering of the plane without two points is connected. -/
instance : PreconnectedSpace planeRoots.Cover where
  isPreconnected_univ := isPreconnected_of_forall_pair fun x _ y _ => by
    obtain ⟨r, hr⟩ := exists_gt (max (-1) (max (pantsTime (planeRoots.proj x))
      (pantsTime (planeRoots.proj y))))
    have := pathConnectedSpace_planeRoots (max_lt_iff.1 hr).1
    have hU : IsOpen {z : pants | pantsTime z < r} :=
      isOpen_lt contMDiff_pantsTime.continuous continuous_const
    have h1 : ∀ x : planeRoots.Cover, pantsTime (planeRoots.proj x) < r → x ∈ range
        (RootData.restrictMap : (planeRoots.restrict {z | pantsTime z < r}).Cover → _) :=
      fun x hx => ⟨⟨(⟨planeRoots.proj x, hx⟩, fun i => planeRoots.root i x),
        fun i => RootData.root_sq i x⟩, rfl⟩
    have h2 := max_lt_iff.1 (max_lt_iff.1 hr).2
    exact ⟨_, subset_univ _, h1 x h2.1, h1 y h2.2,
      isPreconnected_range (RootData.isLocalHomeomorph_restrictMap hU).continuous⟩

variable {R : Type} [TopologicalSpace R] (α : Fin 2 → C(R, Circle))

/-- The covering of the covering of the product by the product of the coverings of the factors. -/
def factorCover : (circleRoots α).Cover × planeRoots.Cover → (pantsRoots α).Cover :=
  RootData.prodMap (W := pants) (V := R) (a := pantsRoots α) fun _ _ => rfl

theorem isProductCover_factorCover :
    IsProductCover (Fin 2 → ℤˣ) (factorCover α) univ :=
  RootData.isProductCover_prodMap (W := pants) (V := R) (a := pantsRoots α) fun _ _ => rfl

variable [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]

theorem isLocalDiffeomorph_factorCover :
    IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ (factorCover α) := fun p =>
  IsLocalDiffeomorphAt.of_comp_left (q := pantsProj)
    (isProductCover_factorCover α).isLocalHomeomorph.continuous.continuousAt
    (isLocalDiffeomorph_pantsProj _) (IsLocalDiffeomorphAt.comp _ _
      (((RootData.isLocalDiffeomorph_proj 𝓘(ℝ, ℂ) ∞).prodMap
        (RootData.isLocalDiffeomorph_proj 𝓘(ℝ, ℂ) ∞)) p)
      ((Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) R pants ∞).isLocalDiffeomorph _))

/-- An imaginary quaternion which commutes with the quaternions of the group vanishes. -/
theorem eq_zero_of_forall_pairTwist {v : ℍ[ℝ]} (hv : v.re = 0)
    (h : ∀ g, pairTwist g * v * (pairTwist g)⁻¹ = v) : v = 0 := by
  have h1 : IsUnitPair ![unitI, unitJ] := ⟨fun k => by
    fin_cases k
    exacts [unitI_mul_self, unitJ_mul_self], by simp [unitJ_mul_unitI]⟩
  have h2 : ∀ g, v * pairTwist g = pairTwist g * v := fun g => by
    have h3 : pairTwist g ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_pairTwist]; exact one_ne_zero)
    exact ((mul_inv_eq_iff_eq_mul₀ h3).1 (h g)).symm
  refine h1.eq_zero_of_commute hv fun k => ?_
  fin_cases k
  · simpa [pairTwist] using h2 ![-1, 1]
  · simpa [pairTwist] using h2 ![1, -1]

variable {α} {f : (pantsRoots α).Cover → ℍ[ℝ]} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ f)
  (hfg : ∀ g x, f (g • x) = pairTwist g * f x * (pairTwist g)⁻¹) (hf0 : ∀ x, (f x).re = 0)

include hf in
/-- Functions are constant along a connected family of points if the derivatives along the
velocities vanish. -/
private theorem apply_comp_eq {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℝ, ℂ) ∞ X] [PreconnectedSpace X] {c : X → (pantsRoots α).Cover}
    (hc : ContMDiff 𝓘(ℝ, ℂ) (𝓡 4) ∞ c) {L : ℂ × ℂ →L[ℝ] ℂ}
    (hL : ∀ s w, L (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun s => pantsProj (c s)) s w) = 0)
    (h : ∀ (x : (pantsRoots α).Cover) v,
      L (mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) pantsProj x v) = 0 →
        mfderiv (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) f x v = 0) (s t : X) : f (c s) = f (c t) := by
  refine eq_of_mfderiv_eq_zero_of_isPreconnected (I := 𝓘(ℝ, ℂ)) isOpen_univ isPreconnected_univ
    (s := fun s => f (c s)) (fun s _ => ((hf.comp hc) s).mdifferentiableAt (by simp))
    (fun s _ => ?_) (mem_univ s) (mem_univ t)
  ext1 w
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 4) c s := (hc s).mdifferentiableAt (by simp)
  refine (mfderiv_comp_apply s ((hf _).mdifferentiableAt (by simp)) h1 w).trans (h _ _ ?_)
  rw [← mfderiv_comp_apply s ((contMDiff_pantsProj _).mdifferentiableAt (by simp)) h1 w]
  exact hL s w

include hf hfg hf0

/-- Twisted functions which are constant along the second factor vanish. -/
theorem eq_zero_of_mfderiv_eq_zero_of_fst [PreconnectedSpace (circleRoots α).Cover]
    (h : ∀ (x : (pantsRoots α).Cover) v, (mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) pantsProj x v :
      ℂ × ℂ).1 = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) f x v = 0) : f = 0 := by
  funext x
  obtain ⟨⟨s, y⟩, rfl⟩ := (isProductCover_factorCover α).range_eq.symm ▸ mem_univ x
  refine eq_zero_of_forall_pairTwist (hf0 _) fun g => ?_
  have h1 := (isProductCover_factorCover α).map_smul g 1 (s, y)
  rw [one_smul, mul_one] at h1
  rw [← hfg, ← h1]
  refine apply_comp_eq hf (c := fun s => factorCover α (s, y)) ((isLocalDiffeomorph_factorCover
    α).contMDiff.comp (contMDiff_id.prodMk contMDiff_const)) (L := .fst ℝ ℂ ℂ) (fun s w => ?_) h _ _
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun s : (circleRoots α).Cover => (planeRoots.proj y, (circleRoots α).proj s)) s _ :=
    (hasMFDerivAt_const _ _).prodMk
      ((RootData.contMDiff_proj (n := ∞) s).mdifferentiableAt (by simp)).hasMFDerivAt
  exact congrArg (fun L : ℂ →L[ℝ] ℂ × ℂ => (L w).1) h2.mfderiv

/-- Twisted functions which are constant along the first factor vanish. -/
theorem eq_zero_of_mfderiv_eq_zero_of_snd
    (h : ∀ (x : (pantsRoots α).Cover) v, (mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) pantsProj x v :
      ℂ × ℂ).2 = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) f x v = 0) : f = 0 := by
  funext x
  obtain ⟨⟨s, y⟩, rfl⟩ := (isProductCover_factorCover α).range_eq.symm ▸ mem_univ x
  refine eq_zero_of_forall_pairTwist (hf0 _) fun g => ?_
  have h1 := (isProductCover_factorCover α).map_smul 1 g (s, y)
  rw [one_smul, one_mul] at h1
  rw [← hfg, ← h1]
  refine apply_comp_eq hf (c := fun y => factorCover α (s, y)) ((isLocalDiffeomorph_factorCover
    α).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) (L := .snd ℝ ℂ ℂ) (fun y w => ?_) h _ _
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun y : planeRoots.Cover => (planeRoots.proj y, (circleRoots α).proj s)) y _ :=
    ((RootData.contMDiff_proj (n := ∞) y).mdifferentiableAt (by simp)).hasMFDerivAt.prodMk
      (hasMFDerivAt_const _ _)
  exact congrArg (fun L : ℂ →L[ℝ] ℂ × ℂ => (L w).2) h2.mfderiv

end FurtherProofs.PropertyP
