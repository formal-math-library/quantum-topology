/-
Holomorphic spheres in the torus of two angles, and the two circles of its standard diagram.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.HeegaardFloer.TorusModel
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic

/-!
# Holomorphic spheres in the torus of two angles

By Liouville every holomorphic sphere in the first symmetric product of the torus of two angles is
constant.  The meridian and the longitude through the angle `π` are also given as circles.
-/

namespace HeegaardFloer

namespace TorusSphereMaps

open scoped Manifold ContDiff Topology Real
open Metric Set AngleTorus

/-- An entire map to the first symmetric product of the torus of two angles lifts to an entire
function. -/
theorem exists_entire_lift {u : ℂ → SymmetricProductSpace AngleTorus 1}
    (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) u) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ z, (SymmetricProductSpace.mk fun _ : Fin 1 => proj (F z)) = u z := by
  let f : ℂ → AngleTorus := fun z => TorusModel.symmDiffeomorph.symm (u z) 0
  have hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun z =>
    ((TorusModel.contMDiff_eval _).mdifferentiableAt (by simp)).comp z
      (((TorusModel.symmDiffeomorph.symm.contMDiff (u z)).mdifferentiableAt (by simp)).comp z
        (hu z))
  obtain ⟨θ₁, ⟨-, h₁⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun z => (f z).1, AngleTorus.continuous_fst.comp hf.continuous⟩ 0
    (((f 0).1 : ℂ).arg) (Circle.exp_arg _)
  obtain ⟨θ₂, ⟨-, h₂⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun z => (f z).2, AngleTorus.continuous_snd.comp hf.continuous⟩ 0
    (((f 0).2 : ℂ).arg) (Circle.exp_arg _)
  let F : ℂ → ℂ := fun z => (θ₁ z : ℂ) + (θ₂ z : ℂ) * Complex.I
  have hFc : Continuous F := by fun_prop
  have hF : ∀ z, proj (F z) = f z := fun z => by
    have e₁ : (F z).re = θ₁ z := by simp [F]
    have e₂ : (F z).im = θ₂ z := by simp [F]
    change AngleTorus.mk (Circle.exp (F z).re) (Circle.exp (F z).im) = f z
    rw [e₁, e₂]
    exact Prod.ext (congrFun h₁ z) (congrFun h₂ z)
  refine ⟨F, fun z₀ => ?_, fun z => ?_⟩
  · obtain ⟨c, hc⟩ := eventually_chartAt_proj (f z₀) (F z₀)
      (by rw [hF]; exact mem_chart_source ℂ _)
    have hd : DifferentiableAt ℂ (fun z => chartAt ℂ (f z₀) (f z)) z₀ := by
      have := (hf z₀).2
      simp only [DifferentiableWithinAtProp,
        modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
        OpenPartialHomeomorph.refl_symm, Function.comp_id, Function.id_comp, range_id,
        preimage_univ, inter_univ, differentiableWithinAt_univ, id] at this
      exact this
    refine (hd.sub_const c).congr_of_eventuallyEq ?_
    filter_upwards [hFc.continuousAt.eventually hc] with z hz
    rw [← hF z, hz]
    ring
  · rw [hF]
    have e : (fun _ : Fin 1 => f z) = TorusModel.symmDiffeomorph.symm (u z) :=
      funext fun i => by rw [Subsingleton.elim i 0]
    rw [e, ← TorusModel.symmDiffeomorph_apply]
    exact TorusModel.symmDiffeomorph.apply_symm_apply (u z)

/-- The first symmetric product of the torus of two angles has no non-constant holomorphic
sphere. -/
theorem sphere_eq_const {u v : ℂ → SymmetricProductSpace AngleTorus 1}
    (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) u) (hv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) v)
    (huv : ∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) (z : ℂ) : u z = u 0 := by
  obtain ⟨F, hF, hFu⟩ := exists_entire_lift hu
  obtain ⟨G, hG, hGv⟩ := exists_entire_lift hv
  have hpre : PreconnectedSpace ({0}ᶜ : Set ℂ) := isPreconnected_iff_preconnectedSpace.1
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected
  have hcont : Continuous fun w : ({0}ᶜ : Set ℂ) => F w - G (w : ℂ)⁻¹ :=
    (hF.continuous.comp continuous_subtype_val).sub
      (hG.continuous.comp (continuous_subtype_val.inv₀ fun w => w.2))
  have hexp : ∀ w : ({0}ᶜ : Set ℂ),
      Circle.exp (F w - G (w : ℂ)⁻¹).re = 1 ∧ Circle.exp (F w - G (w : ℂ)⁻¹).im = 1 := by
    intro w
    have h := congrFun (TorusModel.mk_injective
      ((hFu w).trans ((huv w w.2).trans (hGv _).symm))) 0
    rw [Complex.sub_re, Complex.sub_im, Circle.exp_sub, Circle.exp_sub,
      show Circle.exp (F w).re = Circle.exp (G (w : ℂ)⁻¹).re from congrArg Prod.fst h,
      show Circle.exp (F w).im = Circle.exp (G (w : ℂ)⁻¹).im from congrArg Prod.snd h]
    exact ⟨div_self' _, div_self' _⟩
  let one : ({0}ᶜ : Set ℂ) := ⟨1, one_ne_zero⟩
  set c := F one - G (one : ℂ)⁻¹ with hc
  have key : ∀ w : ℂ, w ≠ 0 → F w = G w⁻¹ + c := by
    intro w hw
    have hre := Circle.isCoveringMap_exp.const_of_comp
      (g := fun w : ({0}ᶜ : Set ℂ) => (F w - G (w : ℂ)⁻¹).re)
      (Complex.continuous_re.comp hcont) (fun a b => (hexp a).1.trans (hexp b).1.symm) ⟨w, hw⟩ one
    have him := Circle.isCoveringMap_exp.const_of_comp
      (g := fun w : ({0}ᶜ : Set ℂ) => (F w - G (w : ℂ)⁻¹).im)
      (Complex.continuous_im.comp hcont) (fun a b => (hexp a).2.trans (hexp b).2.symm) ⟨w, hw⟩ one
    have h : F w - G w⁻¹ = c := Complex.ext hre him
    linear_combination h
  have hbdd : Bornology.IsBounded (range F) := by
    refine ((((isCompact_closedBall (0 : ℂ) 1).image hF.continuous).union
      ((isCompact_closedBall (0 : ℂ) 1).image
        (hG.continuous.add continuous_const (f := G) (g := fun _ => c)))).isBounded).subset ?_
    rintro _ ⟨w, rfl⟩
    by_cases hw : ‖w‖ ≤ 1
    · exact Or.inl ⟨w, mem_closedBall_zero_iff.2 hw, rfl⟩
    · have hw0 : w ≠ 0 := fun h => hw (by simp [h])
      refine Or.inr ⟨w⁻¹, mem_closedBall_zero_iff.2 ?_, (key w hw0).symm⟩
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_not_ge hw)
  rw [← hFu, ← hFu, hF.apply_eq_apply_of_bounded hbdd z 0]

/-- The lower circle of the torus of two angles. -/
noncomputable def lowerCircle : Fin (1 + 1 - 1) → Circle → AngleTorus :=
  fun _ u => AngleTorus.mk u (Circle.exp π)

/-- The upper circle of the torus of two angles. -/
noncomputable def upperCircle : Fin (1 + 1 - 1) → Circle → AngleTorus :=
  fun _ u => AngleTorus.mk (Circle.exp π) u

/-- The lower circle is the meridian through angle `π`. -/
theorem range_lowerCircle : Set.range ∘ lowerCircle = TorusModel.meridian (Circle.exp π) :=
  funext fun _ => Set.ext fun q =>
    ⟨by rintro ⟨u, rfl⟩; rfl, fun h => ⟨q.1, Prod.ext rfl (Eq.symm h)⟩⟩

/-- The upper circle is the longitude through angle `π`. -/
theorem range_upperCircle : Set.range ∘ upperCircle = TorusModel.longitude (Circle.exp π) :=
  funext fun _ => Set.ext fun q =>
    ⟨by rintro ⟨u, rfl⟩; rfl, fun h => ⟨q.2, Prod.ext (Eq.symm h) rfl⟩⟩

end TorusSphereMaps

end HeegaardFloer
