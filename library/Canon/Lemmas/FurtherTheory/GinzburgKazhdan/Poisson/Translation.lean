/-
Translations of one factor of balanced functions.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Poisson.Balanced

/-!
# Translations of balanced functions

The group acts on the balanced functions on `G^α × S` by the left translations of each factor,
which come from a coaction.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.legTranslate a h`: the translation of the factor `a` by `h`.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_legCoaction`: the coaction.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra RightComodule TensorProduct WithConv

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {S : Set (Module.Dual ℂ G.LieAlg)} {α : Type} [DecidableEq α]

variable (S) in
/-- The left translation of the factor `a` by a point. -/
def legTranslate (a : α) (h : PointGroup G) :
    ((α → PointGroup G) → S → ℂ) →ₐ[ℂ] ((α → PointGroup G) → S → ℂ) :=
  AlgHom.pi fun g ↦ Pi.evalAlgHom ℂ (fun _ ↦ S → ℂ) (Pi.mulSingle a h⁻¹ * g)

/-- The values of a translate. -/
@[simp]
theorem legTranslate_apply (a : α) (h : PointGroup G) (F : (α → PointGroup G) → S → ℂ)
    (g : α → PointGroup G) (s : S) : legTranslate S a h F g s = F (Pi.mulSingle a h⁻¹ * g) s :=
  rfl

/-- The translate of a function of the same factor. -/
theorem legTranslate_leg_self (a : α) (h : PointGroup G) (f : G.functions) :
    legTranslate S a h (fun g _ ↦ (g a).ofConv f) =
      fun g _ ↦ (g a).ofConv (leftShift (pointInv h.ofConv) f) := by
  funext g s
  rw [legTranslate_apply, Pi.mul_apply, Pi.mulSingle_eq_same, apply_leftShift_pointInv]

/-- The translate of a function of another factor. -/
theorem legTranslate_leg_of_ne {a b : α} (hb : b ≠ a) (h : PointGroup G) (f : G.functions) :
    legTranslate S a h (fun g _ ↦ (g b).ofConv f) = fun g _ ↦ (g b).ofConv f := by
  funext g s
  rw [legTranslate_apply, Pi.mul_apply, Pi.mulSingle_eq_of_ne hb, one_mul]

/-- Translates of regular functions are regular. -/
theorem legTranslate_mem_regularFunctions (a : α) (h : PointGroup G)
    {F : (α → PointGroup G) → S → ℂ} (hF : F ∈ regularFunctions S α) :
    legTranslate S a h F ∈ regularFunctions S α := by
  suffices regularFunctions S α ≤ (regularFunctions S α).comap (legTranslate S a h) from this hF
  refine Algebra.adjoin_le ?_
  rintro _ (⟨⟨b, f⟩, rfl⟩ | ⟨ξ, rfl⟩)
  · change legTranslate S a h (fun g _ ↦ (g b).ofConv f) ∈ regularFunctions S α
    rcases eq_or_ne b a with rfl | hb
    · rw [legTranslate_leg_self]
      exact leg_mem_regularFunctions b _
    · rw [legTranslate_leg_of_ne hb]
      exact leg_mem_regularFunctions b f
  · exact linear_mem_regularFunctions ξ

/-- A left translation of a factor changes this factor. -/
theorem mulSingle_mul_eq_update (a : α) (k : PointGroup G) (g : α → PointGroup G) :
    Pi.mulSingle a k * g = Function.update g a (k * g a) := by
  ext1 b
  rcases eq_or_ne b a with rfl | h
  · simp
  · simp [h]

/-- A left translation of a factor, with the factor changed. -/
theorem mulSingle_mul_update_self (a : α) (k' : PointGroup G) (g : α → PointGroup G)
    (k : PointGroup G) :
    Pi.mulSingle a k' * Function.update g a k =
      Function.update (Pi.mulSingle a k' * g) a (k' * k) := by
  ext1 b
  rcases eq_or_ne b a with rfl | h
  · simp
  · simp [h]

/-- A left translation of a factor, with another factor changed. -/
theorem mulSingle_mul_update_of_ne (a : α) (k' : PointGroup G) {c : α} (hc : c ≠ a)
    (g : α → PointGroup G) (k : PointGroup G) :
    Pi.mulSingle a k' * Function.update g c k = Function.update (Pi.mulSingle a k' * g) c k := by
  ext1 b
  rcases eq_or_ne b c with rfl | h
  · simp [hc]
  · simp [h]

variable [Algebra.Smooth ℂ G.functions]

/-- Translates of balanced functions are balanced. -/
theorem legTranslate_mem_balancedFunctions (a : α) (h : PointGroup G)
    {F : (α → PointGroup G) → S → ℂ} (hF : F ∈ balancedFunctions S α) :
    legTranslate S a h F ∈ balancedFunctions S α := by
  refine ⟨legTranslate_mem_regularFunctions a h hF.1, fun s x hx g b c ↦ ?_⟩
  have key : ∀ b, legDerivative x b (legTranslate S a h F) g s =
      legDerivative x b F (Pi.mulSingle a h⁻¹ * g) s := fun b ↦
    congrArg (unitDerivative x) (funext fun k ↦ by rw [legTranslate_apply, mul_assoc])
  rw [key, key, hF.2 s x hx]

/-- The coaction of the translations of a factor. -/
theorem exists_legCoaction (a : α) :
    ∃ P : RightComodule ℂ G.functions (balancedFunctions S α), P.IsAlgebraCoaction ∧
      ∀ (h : PointGroup G) F, (P.formAction h.ofConv.toLinearMap F).1 = legTranslate S a h F.1 := by
  refine exists_coaction (balancedFunctions S α) (legTranslate S a) ?_ (fun g h ↦ ?_)
    (fun h F hF ↦ legTranslate_mem_balancedFunctions a h hF) fun F hF ↦ ?_
  · refine AlgHom.ext fun F ↦ funext fun g ↦ funext fun s ↦ ?_
    rw [legTranslate_apply, inv_one, Pi.mulSingle_one, one_mul]
    rfl
  · refine AlgHom.ext fun F ↦ funext fun k ↦ funext fun s ↦ ?_
    rw [AlgHom.comp_apply, legTranslate_apply, legTranslate_apply, legTranslate_apply, mul_inv_rev,
      Pi.mulSingle_mul, mul_assoc]
  · -- orbit maps of functions on one factor and of elements of the Lie algebra
    have hfix : ∀ F, (∀ h, legTranslate S a h F = F) →
        ∃ u : ((α → PointGroup G) → S → ℂ) ⊗[ℂ] G.functions,
          ∀ h : PointGroup G, evalPoint _ h.ofConv u = legTranslate S a h F := fun F hF ↦
      ⟨F ⊗ₜ 1, fun h ↦ by rw [hF, evalPoint_tmul, map_one, one_smul]⟩
    obtain ⟨hF, -⟩ := hF
    induction hF using Algebra.adjoin_induction with
    | mem F hF =>
      obtain ⟨⟨b, f⟩, rfl⟩ | ⟨ξ, rfl⟩ := hF
      · rcases eq_or_ne b a with rfl | hb
        · let ι : G.functions →ₐ[ℂ] ((α → PointGroup G) → S → ℂ) :=
            AlgHom.pi fun g ↦ AlgHom.pi fun _ ↦ (g b).ofConv
          refine ⟨Algebra.TensorProduct.map ι (AlgHom.id ℂ _)
            (leftTranslationCoaction G.functions f), fun h ↦ ?_⟩
          rw [evalPoint_map, AlgHom.comp_id, evalPoint_apply, rid_lTensor_leftTranslationCoaction,
            legTranslate_leg_self]
          rfl
        · exact hfix _ fun h ↦ legTranslate_leg_of_ne hb h f
      · exact hfix _ fun h ↦ rfl
    | algebraMap c => exact hfix _ fun h ↦ AlgHom.commutes _ _
    | add F F' _ _ h h' =>
      obtain ⟨u, hu⟩ := h
      obtain ⟨u', hu'⟩ := h'
      exact ⟨u + u', fun h ↦ by rw [map_add, hu, hu', map_add]⟩
    | mul F F' _ _ h h' =>
      obtain ⟨u, hu⟩ := h
      obtain ⟨u', hu'⟩ := h'
      exact ⟨u * u', fun h ↦ by rw [map_mul, hu, hu', map_mul]⟩

end FurtherTheory.GinzburgKazhdan
