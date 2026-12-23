/-
Transport of two-sided tilting bimodules along isomorphisms of rings.
-/
import Canon.Lemmas.FloerLinks.Webster.MinusculeRings
import Canon.Lemmas.FloerLinks.Webster.Moves.ExtOrthogonal
import Canon.Lemmas.FloerLinks.Webster.Moves.TiltingBimodule
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Tilting bimodules along isomorphisms of rings

An additive bijection that is semilinear along isomorphisms of the rings on both sides carries a
two-sided tilting bimodule to one: on either side it is an isomorphism after restricting the
scalars along an equivalence of the categories of modules.

## Main results

* `FloerLinks.Webster.IsTiltingBimodule.of_semilinear`: the transport.
-/

noncomputable section

universe u

open MulOpposite CategoryTheory Function

namespace FloerLinks.Webster

section

variable {R R' : Type u} [Ring R] [Ring R'] (e : R ≃+* R') {X X' : Type u} [AddCommGroup X]
  [Module R X] [AddCommGroup X'] [Module R' X'] (f : X ≃+ X')
  (hf : ∀ (r : R) (x : X), f (r • x) = e r • f x)

/-- A semilinear bijection is an isomorphism after restricting the scalars. -/
def restrictScalarsIsoOfSemilinear :
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).functor.obj (ModuleCat.of R' X') ≅
      ModuleCat.of R X :=
  let : Module R X' := Module.compHom _ e.toRingHom
  LinearEquiv.toModuleIso (X₁ := X') (X₂ := X)
    { f.symm with
      map_smul' := fun r x => f.injective (by
        show f (f.symm (e r • x)) = f (r • f.symm x)
        rw [f.apply_symm_apply, hf, f.apply_symm_apply]) }

include hf

/-- Finite projective dimension passes along a semilinear bijection. -/
theorem exists_hasProjectiveDimensionLT_of_semilinear
    (h : ∃ d, HasProjectiveDimensionLT (ModuleCat.of R X) d) :
    ∃ d, HasProjectiveDimensionLT (ModuleCat.of R' X') d := by
  obtain ⟨d, hd⟩ := h
  let E : ModuleCat.{u} R' ≌ ModuleCat.{u} R :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
  let X₀ := ModuleCat.of R' X'
  have : E.inverse.Additive := Functor.additive_of_preserves_binary_products _
  have : E.inverse.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms E.symm.toAdjunction
  have : HasProjectiveDimensionLT (ModuleCat.of R X) (d + 1) :=
    hasProjectiveDimensionLT_of_ge _ d _ (by omega)
  have : HasProjectiveDimensionLT (E.functor.obj X₀) (d + 1) :=
    (Retract.ofIso (restrictScalarsIsoOfSemilinear e f hf)).hasProjectiveDimensionLT _
  have := hasProjectiveDimensionLT_map E.inverse (fun P hP => E.inverse.projective_obj P) d _ this
  exact ⟨d + 1, @Retract.hasProjectiveDimensionLT _ _ _ X₀ (E.inverse.obj (E.functor.obj X₀))
    (Retract.ofIso (E.unitIso.app X₀)) _ this⟩

/-- The absence of higher self-extensions passes along a semilinear bijection. -/
theorem isExtOrthogonal_of_semilinear (h : IsExtOrthogonal (ModuleCat.of R X) (ModuleCat.of R X)) :
    IsExtOrthogonal (ModuleCat.of R' X') (ModuleCat.of R' X') := by
  let E : ModuleCat.{u} R' ≌ ModuleCat.{u} R :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
  let X₀ := ModuleCat.of R' X'
  have : E.inverse.Additive := Functor.additive_of_preserves_binary_products _
  have : E.symm.functor.Additive := ‹E.inverse.Additive›
  have : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  have : E.inverse.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms E.symm.toAdjunction
  have h₁ : IsExtOrthogonal (E.functor.obj X₀) (E.functor.obj X₀) :=
    h.of_retract (Retract.ofIso (restrictScalarsIsoOfSemilinear e f hf))
      (Retract.ofIso (restrictScalarsIsoOfSemilinear e f hf))
  exact ((isExtOrthogonal_iff_of_adjunction E.symm.toAdjunction
    (isLeftAdapted_of_preservesFiniteLimits _ (E.functor.obj X₀)) X₀).2 h₁).of_retract
    (Retract.ofIso (E.unitIso.app X₀)) (Retract.refl X₀)

end

/-- That a ring is the endomorphisms over another passes along a semilinear bijection. -/
theorem bijective_toLinearMap_of_semilinear {R R' S S' X X' : Type u} [Ring R] [Ring R'] [Ring S]
    [Ring S'] [AddCommGroup X] [Module R X] [Module S X] [SMulCommClass R S X]
    [SMulCommClass S R X] [AddCommGroup X'] [Module R' X'] [Module S' X'] [SMulCommClass R' S' X']
    [SMulCommClass S' R' X'] (eR : R ≃+* R') (eS : S ≃+* S') (f : X ≃+ X')
    (hR : ∀ (r : R) (x : X), f (r • x) = eR r • f x)
    (hS : ∀ (s : S) (x : X), f (s • x) = eS s • f x)
    (h : Bijective fun a : R => DistribSMul.toLinearMap S X a) :
    Bijective fun a : R' => DistribSMul.toLinearMap S' X' a := by
  refine ⟨fun a a' eq => ?_, fun g => ?_⟩
  · refine eR.symm.injective (h.1 (LinearMap.ext fun x => f.injective ?_))
    show f (eR.symm a • x) = f (eR.symm a' • x)
    rw [hR, hR, eR.apply_symm_apply, eR.apply_symm_apply]
    exact LinearMap.congr_fun eq (f x)
  · obtain ⟨a, ha⟩ := h.2
      { toFun := fun x => f.symm (g (f x))
        map_add' := fun x y => by simp
        map_smul' := fun s x => f.injective (by
          rw [RingHom.id_apply, f.apply_symm_apply, hS, hS, f.apply_symm_apply, map_smul]) }
    refine ⟨eR a, LinearMap.ext fun x => ?_⟩
    show eR a • x = g x
    rw [← f.apply_symm_apply x, ← hR, show a • f.symm x = f.symm (g (f (f.symm x))) from
      LinearMap.congr_fun ha (f.symm x), f.apply_symm_apply, f.apply_symm_apply]

/-- **Two-sided tilting passes along isomorphisms of the rings.** -/
theorem IsTiltingBimodule.of_semilinear {A A' B B' X X' : Type u} [Ring A] [Ring A'] [Ring B]
    [Ring B'] [AddCommGroup X] [Module A X] [Module Bᵐᵒᵖ X] [SMulCommClass A Bᵐᵒᵖ X]
    [SMulCommClass Bᵐᵒᵖ A X] [AddCommGroup X'] [Module A' X'] [Module B'ᵐᵒᵖ X']
    [SMulCommClass A' B'ᵐᵒᵖ X'] [SMulCommClass B'ᵐᵒᵖ A' X'] (eA : A ≃+* A') (eB : B ≃+* B')
    (f : X ≃+ X') (hA : ∀ (a : A) (x : X), f (a • x) = eA a • f x)
    (hB : ∀ (b : B) (x : X), f (op b • x) = op (eB b) • f x) (h : IsTiltingBimodule A B X) :
    IsTiltingBimodule A' B' X' :=
  have hB' : ∀ (b : Bᵐᵒᵖ) (x : X), f (b • x) = RingEquiv.op eB b • f x :=
    fun b x => hB b.unop x
  { right_dimension :=
      exists_hasProjectiveDimensionLT_of_semilinear (RingEquiv.op eB) f hB' h.right_dimension
    left_dimension := exists_hasProjectiveDimensionLT_of_semilinear eA f hA h.left_dimension
    right_ext := isExtOrthogonal_of_semilinear (RingEquiv.op eB) f hB' h.right_ext
    left_ext := isExtOrthogonal_of_semilinear eA f hA h.left_ext
    right_end := bijective_toLinearMap_of_semilinear eA (RingEquiv.op eB) f hA hB' h.right_end
    left_end := bijective_toLinearMap_of_semilinear (RingEquiv.op eB) eA f hB' hA h.left_end }

end FloerLinks.Webster

end
