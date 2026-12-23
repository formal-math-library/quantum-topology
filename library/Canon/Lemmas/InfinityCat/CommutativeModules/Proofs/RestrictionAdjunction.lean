import Canon.Lemmas.FurtherTheory.InfinityCat.ScalarRestriction

/-!
# Extension of scalars is left adjoint to restriction

Let `f : A ⟶ B` be an edge of commutative algebras.  Every transport along `f` is, on modules over
`⟨1⟩`, left adjoint to every restriction along `f`: the components of a transport are coCartesian
over the algebras and those of a restriction Cartesian (Lurie, *Higher algebra*,
Theorem 4.5.3.1).

## Main results

* `InfinityCat.IsModuleTransport.exists_underlying`
* `InfinityCat.IsModuleTransport.nonempty_adjunction_restriction`
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}
  {A B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

variable (q A) in
/-- The modules over an algebra and `⟨1⟩` are a quasicategory. -/
theorem commutativeModules.quasicategory_underlying [InnerFibration q] :
    Quasicategory (underlying (commutativeModulesOver.proj q A) : SSet.{u}) :=
  have : InnerFibration (commutativeModulesOver.proj q A) := (innerFibration_iff _).2
    (MorphismProperty.of_isPullback (commutativeModulesOver.isPullback_proj q A)
      ((innerFibration_iff _).1 (commutativeModules.innerFibration_proj q)))
  quasicategory_fibre _ _

namespace IsModuleTransport

variable {f : Edge A B} {T : (commutativeModulesOver q A : SSet.{u}) ⟶ commutativeModulesOver q B}

/-- A transport along an edge keeps the pointed finite sets, so it has a functor on modules. -/
theorem exists_underlying (hT : IsModuleTransport q f T) :
    ∃ F : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) ⟶
        underlying (commutativeModulesOver.proj q B),
      F ≫ (underlying (commutativeModulesOver.proj q B)).ι =
        (underlying (commutativeModulesOver.proj q A)).ι ≫ T := by
  obtain ⟨G, -, h₂, -, hG₁, -⟩ := hT
  have hTp : T ≫ commutativeModulesOver.proj q B = commutativeModulesOver.proj q A := by
    rw [commutativeModulesOver.proj, ← Category.assoc, ← hG₁, Category.assoc, h₂, ι₁_fst_assoc]
  exact ⟨Subcomplex.lift ((underlying (commutativeModulesOver.proj q A)).ι ≫ T)
    (range_le_fibre _ _ _ (by rw [Category.assoc, hTp]; exact fibre_ι_comp _ _)),
    Subcomplex.lift_ι _ _⟩

/-- **Transport is left adjoint to restriction.** -/
theorem nonempty_adjunction_restriction [InnerFibration q] (hT : IsModuleTransport q f T)
    {F : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q B)}
    (hF : F ≫ (underlying (commutativeModulesOver.proj q B)).ι =
      (underlying (commutativeModulesOver.proj q A)).ι ≫ T)
    {R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)}
    (hR : IsModuleRestriction q f R) :
    ∃ (hA : Quasicategory (underlying (commutativeModulesOver.proj q A) : SSet.{u}))
      (hB : Quasicategory (underlying (commutativeModulesOver.proj q B) : SSet.{u})),
      Nonempty (Adjunction (C := ⟨_, hA⟩) (D := ⟨_, hB⟩)
        (ObjectProperty.homMk F) (ObjectProperty.homMk R)) :=
  FurtherTheory.IsScalarRestriction.nonempty_adjunction hR hT hF

end IsModuleTransport

end InfinityCat
