import Canon.InfinityCat.StableRelativeTensor
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Operators.ProjectionMap
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits

/-!
# The factors of an exterior product

For symmetric monoidal functors `F` and `G` into `D`, tensoring the values of `F` with the value of
`G` at a unit object changes nothing up to natural equivalence.  So if the exterior product of `F`
and `G` preserves small colimits in each variable then `F` preserves small colimits.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry*, Chapter 1, 9.3.1.

## Main results

* `InfinityCat.Operators.areNaturallyEquivalent_lift_const_unit`: tensoring with a unit.
* `InfinityCat.Operators.preservesSmallColimits_underlyingMap_of_exterior`: the factors of an
  exterior product that preserves small colimits in each variable preserve them.
* `InfinityCat.Operators.nonempty_iso_unit_map`: symmetric monoidal functors keep units.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open SymmetricMonoidalInfinityCategory

namespace Operators

variable {C D : SymmetricMonoidalInfinityCategory.{u}}

/-- Tensoring the values of a map with a unit changes nothing up to natural equivalence. -/
theorem areNaturallyEquivalent_lift_const_unit {K : SSet.{u}}
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
      (underlying C.proj : SSet.{u})} (hT : C.IsTensorProduct T)
    (p : K ⟶ (underlying C.proj : SSet.{u})) {x : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (e : colourAt C x ≅ 𝟙_ (Colours (isOperatorCategory_homotopyIndex C))) :
    AreNaturallyEquivalent (lift p (SSet.const x) ≫ T) p ∧
      AreNaturallyEquivalent (lift (SSet.const x) p ≫ T) p := by
  let Ψ := colourFunctor (isOperatorCategory_homotopyIndex C)
    (isOperatorCategory_homotopyIndex (pointwise C K)) (pointwiseConst C K)
  have hx : Ψ.obj (colourAt C x) = diagramColour (SSet.const x) :=
    Subtype.ext (congrArg Truncated.HomotopyCategory.mk (diagram_const x))
  let u : diagramColour (SSet.const x) ≅
      𝟙_ (Colours (isOperatorCategory_homotopyIndex (pointwise C K))) :=
    eqToIso hx.symm ≪≫ Ψ.mapIso e ≪≫ (Functor.Monoidal.εIso Ψ).symm
  obtain ⟨j⟩ := nonempty_diagramColour_tensor_iso hT p (SSet.const x)
  obtain ⟨j'⟩ := nonempty_diagramColour_tensor_iso hT (SSet.const x) p
  exact ⟨nonempty_diagramColour_iso_iff.1 ⟨j.symm ≪≫ whiskerLeftIso _ u ≪≫ ρ_ _⟩,
    nonempty_diagramColour_iso_iff.1 ⟨j'.symm ≪≫ whiskerRightIso u _ ≪≫ λ_ _⟩⟩

/-- A symmetric monoidal functor keeps units. -/
theorem nonempty_iso_unit_map {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f)
    {x : (underlying C.proj : SSet.{u}) _⦋0⦌} (hx : C.IsUnitObject x) :
    Nonempty (colourAt D ((underlyingMap f hf.1).app _ x) ≅
      𝟙_ (Colours (isOperatorCategory_homotopyIndex D))) := by
  obtain ⟨i⟩ := nonempty_objColour_iso_unit hx
  let Φ := colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
    (ofSymMon hf)
  exact ⟨((underlyingToColoursIso hf).app (Truncated.HomotopyCategory.mk x)).symm ≪≫ Φ.mapIso i ≪≫
    (Functor.Monoidal.εIso Φ).symm⟩

/-- If the exterior product of two symmetric monoidal functors from `C` preserves small colimits
in each variable, both of them preserve small colimits. -/
theorem preservesSmallColimits_underlyingMap_of_exterior
    [Quasicategory (underlying C.proj : SSet.{u})] [Quasicategory (underlying D.proj : SSet.{u})]
    (hD : SSet.IsCocomplete.{w} (underlying D.proj : SSet.{u}))
    {i : Fin 2 → (C.total ⟶ D.total)} (h : ∀ k, IsSymMonFunctor C.proj D.proj (i k))
    {T : (underlying D.proj : SSet.{u}) ⊗ (underlying D.proj : SSet.{u}) ⟶
      (underlying D.proj : SSet.{u})} (hT : D.IsTensorProduct T)
    (hP : PreservesColimitsInEachVariable.{w}
      ((underlyingMap (i 0) (h 0).1 ⊗ₘ underlyingMap (i 1) (h 1).1) ≫ T))
    (k : Fin 2) : SSet.PreservesSmallColimits.{w} (underlyingMap (i k) (h k).1) := by
  obtain ⟨x, hx⟩ := exists_unitObject C
  suffices H : ∃ g : (underlying C.proj : SSet.{u}) ⟶ underlying D.proj,
      SSet.PreservesSmallColimits.{w} g ∧
        AreNaturallyEquivalent g (underlyingMap (i k) (h k).1) by
    obtain ⟨g, hg, W, W₀, W₁, hW⟩ := H
    rw [preservesSmallColimits_iff] at hg ⊢
    intro K hK c y hc
    obtain ⟨c', z, hp, hh⟩ := hasColimitsOfShape_of_isCocomplete hD hK (ι₀ ≫ c ≫ ι₁ ≫ W)
    rw [← W₁]
    exact IsColimitCocone.of_invertibleTransformation hc.1 W hW
      (by rw [W₀]; exact hg K hK c y hc) hh hp
  fin_cases k
  · obtain ⟨e⟩ := nonempty_iso_unit_map (h 1) hx
    refine ⟨_, hP.1 x, ?_⟩
    rw [lift_map_assoc, Category.id_comp, const_comp]
    exact (areNaturallyEquivalent_lift_const_unit hT _ e).1
  · obtain ⟨e⟩ := nonempty_iso_unit_map (h 0) hx
    refine ⟨_, hP.2 x, ?_⟩
    rw [lift_map_assoc, Category.id_comp, const_comp]
    exact (areNaturallyEquivalent_lift_const_unit hT _ e).2

end Operators

end InfinityCat
