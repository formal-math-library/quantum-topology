/-
The velocity of a path of representations is a cocycle.
-/
import Canon.Goldman.RepresentationSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# First variations are cocycles

For a path of representations of a group in a Lie group, smooth at the parameter `0`, the velocity
at `0` is a 1-cocycle in the Lie algebra twisted by the adjoint action.

## Main results

* `FurtherTheory.velocity_mul`: the cocycle identity.
* `FurtherTheory.velocity_mem_cocycles₁`: the same as membership in Mathlib's space of cocycles.
-/

open Goldman groupCohomology
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {π : Type*} [Group π]

/-- The derivative of a product of two paths through the identity is the sum of the derivatives. -/
theorem mfderiv_mul_of_eq_one {a b : 𝕜 → G} (ha : MDifferentiableAt 𝓘(𝕜, 𝕜) I a 0)
    (hb : MDifferentiableAt 𝓘(𝕜, 𝕜) I b 0) (ha0 : a 0 = 1) (hb0 : b 0 = 1) :
    @id E (mfderiv 𝓘(𝕜, 𝕜) I (fun t => a t * b t) 0 (1 : 𝕜)) =
      @id E (mfderiv 𝓘(𝕜, 𝕜) I a 0 (1 : 𝕜)) + @id E (mfderiv 𝓘(𝕜, 𝕜) I b 0 (1 : 𝕜)) := by
  have hm : MDifferentiableAt (I.prod I) I (fun x : G × G => x.1 * x.2) (a 0, b 0) :=
    (contMDiff_mul I ∞).mdifferentiable (by simp) _
  have h := mfderiv_comp_apply (I' := I.prod I) (I'' := I) (0 : 𝕜)
    (g := fun x : G × G => x.1 * x.2) (f := fun t => (a t, b t)) hm (ha.prodMk hb) (1 : 𝕜)
  have h1 (v : E) : @id E (mfderiv I I (fun z : G => z * b 0) (a 0) v) = v :=
    (congrArg (fun f : G → G => @id E (mfderiv I I f (a 0) v))
      (funext fun z => by rw [hb0, mul_one, id] : (fun z : G => z * b 0) = id)).trans
      (DFunLike.congr_fun (mfderiv_id (I := I) (x := a 0)) v)
  have h2 (v : E) : @id E (mfderiv I I (fun z : G => a 0 * z) (b 0) v) = v :=
    (congrArg (fun f : G → G => @id E (mfderiv I I f (b 0) v))
      (funext fun z => by rw [ha0, one_mul, id] : (fun z : G => a 0 * z) = id)).trans
      (DFunLike.congr_fun (mfderiv_id (I := I) (x := b 0)) v)
  rw [mfderiv_prod_eq_add_apply hm, ha.mfderiv_prod hb] at h
  exact (congrArg (@id E) h).trans (congrArg₂ (fun v w : E => v + w) (h1 _) (h2 _))

/-- The velocity of a path of representations satisfies the cocycle identity. -/
theorem velocity_mul {c : 𝕜 → (π →* G)} (hc : ∀ γ, ContMDiffAt 𝓘(𝕜, 𝕜) I ∞ (fun t => c t γ) 0)
    (γ δ : π) : velocity I c (γ * δ) =
      velocity I c γ + LieGroup.adRepresentation I G (c 0 γ) (velocity I c δ) := by
  have hd (δ : π) : MDifferentiableAt 𝓘(𝕜, 𝕜) I (fun t => c t δ * (c 0 δ)⁻¹) 0 :=
    ((hc δ).mul contMDiffAt_const).mdifferentiableAt (n := ∞) (by simp)
  have hk : MDifferentiable I I fun x : G => c 0 γ * x * (c 0 γ)⁻¹ :=
    (contMDiff_mul_right.comp contMDiff_mul_left : ContMDiff I I ∞ _).mdifferentiable (by simp)
  have h := mfderiv_mul_of_eq_one (hd γ) ((hk _).comp (0 : 𝕜) (hd δ)) (mul_inv_cancel _)
    (by simp)
  have h1 : (fun t => c t γ * (c 0 γ)⁻¹ *
      ((fun x : G => c 0 γ * x * (c 0 γ)⁻¹) ∘ fun t => c t δ * (c 0 δ)⁻¹) t) =
      fun t => c t (γ * δ) * (c 0 (γ * δ))⁻¹ := funext fun t => by
    simp only [Function.comp_apply, map_mul]
    group
  have h2 : @id E (mfderiv 𝓘(𝕜, 𝕜) I
      ((fun x : G => c 0 γ * x * (c 0 γ)⁻¹) ∘ fun t => c t δ * (c 0 δ)⁻¹) 0 (1 : 𝕜)) =
      @id E (LieGroup.adRepresentation I G (c 0 γ) (velocity I c δ)) :=
    (congrArg (@id E) (mfderiv_comp_apply (0 : 𝕜) (hk _) (hd δ) (1 : 𝕜))).trans
      (congrArg (fun y : G => @id E (mfderiv I I (fun x : G => c 0 γ * x * (c 0 γ)⁻¹) y
        (velocity I c δ : E))) (mul_inv_cancel (c 0 δ)))
  rw [h1] at h
  exact h.trans (congrArg (fun v : E => _ + v) h2)

/-- The velocity of a path of representations is a cocycle. -/
theorem velocity_mem_cocycles₁ {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type u}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H} [LieGroup I ∞ G]
    {π : Type u} [Group π] {c : 𝕜 → (π →* G)}
    (hc : ∀ γ, ContMDiffAt 𝓘(𝕜, 𝕜) I ∞ (fun t => c t γ) 0) :
    velocity I c ∈ cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp (c 0))) :=
  (mem_cocycles₁_iff (A := Rep.of ((LieGroup.adRepresentation I G).comp (c 0))) _).2
    fun γ δ => (velocity_mul hc γ δ).trans (add_comm _ _)

end FurtherTheory
