import Canon.ClassicalLanglands.Picard.Maps.AbelJacobi
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.DetTranslate
import Canon.Lemmas.ClassicalLanglands.Picard.MapValues

/-!
# Abel–Jacobi maps exist

For a smooth projective curve `X` the dual of the ideal of the diagonal of `X × X`, as a point of
the Picard stack over `X`, classifies an Abel–Jacobi map `x ↦ O(x)`: the ideal of a graph is the
inverse image of that of the diagonal.

## Main results

* `LanglandsStatement.exists_isAbelJacobiMap`.
* `ClassicalLanglands.IsAbelJacobiMap.hasPointValues`: on a curve the value of an Abel–Jacobi map at
  a point `x` is `O(x)`.
* `ClassicalLanglands.IsAbelJacobiMap.nonempty_bundleAt_iso_unit`: on any scheme with a principal
  diagonal the values are trivial.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands Scheme.LineClass Autoduality DerivedGeometry
open scoped CategoryTheory.Bicategory

noncomputable section

namespace ClassicalLanglands

/-- A morphism isomorphic to one whose value at a point `x` is `O(x)` has these values, too. -/
theorem HasPointValues.of_iso {k : CommRingCat.{u}} {X : Over (Spec k)}
    {a b : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory} (e : a ≅ b)
    (hb : HasPointValues b) : HasPointValues a := by
  intro p
  have key : ∀ (c d : Pseudofunctor.Grothendieck (picardPoints X)) (φ : c ⟶ d)
      (hc : (picardPrestack X).p.obj c = p.1) (hd : (picardPrestack X).p.obj d = p.1),
      (picardPrestack X).p.IsHomLift (𝟙 p.1) φ →
      Nonempty (Scheme.Modules.tensorObj (bundleAt d)
        (Scheme.Modules.idealModule (lift
          (show (algSpec k).obj (op ((picardPrestack X).p.obj d)) ⟶ X from
            ((Scheme.schemePoints k).obj X).map (eqToHom hd.symm) p.2) (𝟙 _)).left) ≅
        SheafOfModules.unit _) →
      Nonempty (Scheme.Modules.tensorObj (bundleAt c)
        (Scheme.Modules.idealModule (lift
          (show (algSpec k).obj (op ((picardPrestack X).p.obj c)) ⟶ X from
            ((Scheme.schemePoints k).obj X).map (eqToHom hc.symm) p.2) (𝟙 _)).left) ≅
        SheafOfModules.unit _) := by
    rintro ⟨R, L⟩ ⟨S, M⟩ ⟨f, u⟩ hc hd hφ ⟨i⟩
    obtain rfl : R = p.1 := hc
    obtain rfl : S = p.1 := hd
    obtain rfl : 𝟙 p.1 = f :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ (picardPrestack X).p _ _ _ _ hφ
    let v : L ⟶ M := ((picardPoints X).mapId ⟨p.1⟩).inv.toNatTrans.app L ≫ u
    exact ⟨Scheme.Modules.tensorMapIso ((ObjectProperty.ι _).mapIso v.iso) (Iso.refl _) ≪≫ i⟩
  exact key _ _ (e.hom.app p) (a.w_obj p) (b.w_obj p) (e.hom.isHomLift rfl) (hb p)

/-- If the ideal sheaf of the diagonal is trivial then so are the values of an Abel–Jacobi map. -/
theorem IsAbelJacobiMap.nonempty_bundleAt_iso_unit {k : CommRingCat.{u}} {X : Over (Spec k)}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ha : ∃ L : (X ⊗ X).left.LineBundle,
      Nonempty (Scheme.Modules.tensorObj L.1
        (Scheme.Modules.idealModule (lift (𝟙 X) (𝟙 X)).left) ≅ SheafOfModules.unit _) ∧
      Nonempty (a ≅ LanglandsStatement.toPicardPrestack (LanglandsStatement.pointOfBundle L)))
    (h : Nonempty (Scheme.Modules.idealModule (lift (𝟙 X) (𝟙 X)).left ≅ SheafOfModules.unit _))
    (p : (schemePrestack X).obj) : Nonempty (bundleAt (a.obj p) ≅ SheafOfModules.unit _) := by
  obtain ⟨L, ⟨i⟩, ⟨e⟩⟩ := ha
  obtain ⟨j⟩ := h
  have j' : L.1 ≅ SheafOfModules.unit _ :=
    (Scheme.Modules.tensorUnitIso _).symm ≪≫ Scheme.Modules.tensorSwap _ _ ≪≫
      Scheme.Modules.tensorMapIso (Iso.refl _) j.symm ≪≫ i
  let ξ : (algSpec k).obj (op ((schemePrestack X).p.obj p)) ⟶ X :=
    (show ((Scheme.schemePoints k).obj X).Elements from p).2
  have key : ∀ (c : Pseudofunctor.Grothendieck (picardPoints X))
      (φ : c ⟶ (LanglandsStatement.toPicardPrestack (LanglandsStatement.pointOfBundle L)).obj p),
      (picardPrestack X).p.obj c = (schemePrestack X).p.obj p →
      (picardPrestack X).p.IsHomLift (𝟙 ((schemePrestack X).p.obj p)) φ →
      Nonempty (bundleAt c ≅ SheafOfModules.unit _) := by
    rintro ⟨R, M⟩ ⟨f, u⟩ hc hφ
    obtain rfl : R = (schemePrestack X).p.obj p := hc
    obtain rfl : 𝟙 _ = f := @IsHomLift.eq_of_isHomLift _ _ _ _ (picardPrestack X).p _ _ _ _ hφ
    let v := ((picardPoints X).mapId ⟨(schemePrestack X).p.obj p⟩).inv.toNatTrans.app M ≫ u
    exact ⟨(ObjectProperty.ι _).mapIso v.iso ≪≫ (Scheme.Modules.pullback (X ◁ ξ).left).mapIso j' ≪≫
      Scheme.Modules.pullbackUnitIso _⟩
  exact key _ (e.hom.app p) (a.w_obj p) (e.hom.isHomLift rfl)

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- The value at a point `x` of the morphism given by a line bundle inverse to the ideal of the
diagonal is `O(x)`. -/
theorem hasPointValues_toPicardPrestack {L : (X ⊗ X).left.LineBundle}
    (e : Scheme.Modules.tensorObj L.1 (Scheme.Modules.idealModule (lift (𝟙 X) (𝟙 X)).left) ≅
      SheafOfModules.unit _) :
    HasPointValues (LanglandsStatement.toPicardPrestack (LanglandsStatement.pointOfBundle L)) := by
  intro p
  let ξ : (algSpec (CommRingCat.of k)).obj (op p.1) ⟶ X := p.2
  have hL : Scheme.LineClass.mk L.1 L.2 * graphIdealClass (𝟙 X) = 1 := mk_eq_one_iff.2 ⟨e⟩
  have hkey : along (X ◁ ξ) (Scheme.LineClass.mk L.1 L.2) * graphIdealClass ξ = 1 := by
    rw [← Category.comp_id ξ, ← along_graphIdealClass, Category.comp_id, ← along_mul, hL, along_one]
  obtain ⟨i⟩ := mk_eq_one_iff.1 hkey
  refine ⟨Scheme.Modules.tensorMapIso (Iso.refl _) (eqToIso ?_) ≪≫ i⟩
  exact congrArg (fun z : (algSpec (CommRingCat.of k)).obj (op p.1) ⟶ X ↦
    Scheme.Modules.idealModule
      (lift z (𝟙 ((algSpec (CommRingCat.of k)).obj (op p.1)))).left)
    (Functor.map_id_apply ((Scheme.schemePoints (CommRingCat.of k)).obj X) p.1 p.2)

/-- **The value of an Abel–Jacobi map at a point `x` is `O(x)`.** -/
theorem IsAbelJacobiMap.hasPointValues
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ha : ∃ L : (X ⊗ X).left.LineBundle,
      Nonempty (Scheme.Modules.tensorObj L.1
        (Scheme.Modules.idealModule (lift (𝟙 X) (𝟙 X)).left) ≅ SheafOfModules.unit _) ∧
      Nonempty (a ≅ LanglandsStatement.toPicardPrestack (LanglandsStatement.pointOfBundle L))) :
    HasPointValues a := by
  obtain ⟨L, ⟨e⟩, ⟨i⟩⟩ := ha
  exact (hasPointValues_toPicardPrestack e).of_iso i

end ClassicalLanglands

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom]

/-- **A smooth projective curve has an Abel–Jacobi map.** -/
theorem exists_isAbelJacobiMap :
    ∃ a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory,
      ∃ L : (X ⊗ X).left.LineBundle,
        Nonempty (Scheme.Modules.tensorObj L.1
          (Scheme.Modules.idealModule (lift (𝟙 X) (𝟙 X)).left) ≅ SheafOfModules.unit _) ∧
        Nonempty (a ≅ toPicardPrestack (pointOfBundle L)) := by
  obtain ⟨L, hL, hLc⟩ := mk_surjective (graphIdealClass (𝟙 X))⁻¹
  obtain ⟨e⟩ := mk_eq_one_iff.1 (show Scheme.LineClass.mk L hL * graphIdealClass (𝟙 X) = 1 by
    rw [hLc, inv_mul_cancel])
  exact ⟨toPicardPrestack (pointOfBundle ⟨L, hL⟩), ⟨L, hL⟩, ⟨e⟩, ⟨Iso.refl _⟩⟩

/-- Some map to the Picard stack has the value `O(x)` at every point `x` of the curve. -/
theorem exists_hasPointValues : ∃ a, HasPointValues (X := X) a :=
  (exists_isAbelJacobiMap X).imp fun _ h => IsAbelJacobiMap.hasPointValues h

end LanglandsStatement

end
