import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Exact
import Canon.Lemmas.LanglandsSatake.Convolution.ClopenRestriction
import Canon.Lemmas.LanglandsSatake.Convolution.LiftLinear
import Canon.Lemmas.LanglandsSatake.Convolution.StepSlice
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Exact
import Canon.Lemmas.LanglandsSatake.Fibre.CohomologyLinear
import Canon.Lemmas.LanglandsSatake.Fibre.RetractionClass
import Canon.Lemmas.LanglandsSatake.Fibre.SliceLifts
import Canon.Lemmas.LanglandsSatake.Fibre.UnitLine
import Canon.Lemmas.LanglandsSatake.Semisimple.PointPushforwardExact

/-!
# The classes at the step lift along the restriction to the unit

On the part of the step the product with delta is the direct image from the jets times the window
and the product with the point that from the section at the unit.  The classes between them in the
dimension of the jets are the endomorphisms of the module, so a class `κ` that is injective on
them lifts every class out of the inverse image of the included module.

## Main results

* `LanglandsSatake.finiteDimensional_hom_of_isSatakeModule`
* `LanglandsSatake.exists_comp_eq_of_slice_part`
* `LanglandsSatake.exists_comp_eq_deltaProductLeft`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison DerivedCategory LanglandsStatement
open AlgebraicGeometry (ArcGroup JetAlgebra)

namespace LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient_prod
  smooth_graphAmbient SheafOfModules.hasExt smooth_rationalPoint

section Restriction

variable {k : Type u} [Field k] [CharZero k] {Z₀ V Z : Over (Spec (CommRingCat.of k))}
  [Smooth Z₀.hom] [Smooth V.hom] [Smooth Z.hom] (g : Z₀ ⟶ V) [IsClosedImmersion g.left]
  (j : V ⟶ Z) [IsOpenImmersion j.left] [IsClosedImmersion j.left]

/-- The direct image through an open-closed part, restricted to it. -/
theorem nonempty_restrict_pushforward_iso :
    Nonempty (pushforwardDModule (g ≫ j) ⋙ restrictDModules j ≅ pushforwardDModule g) := by
  obtain ⟨c⟩ := nonempty_pushforwardDModule_comp_iso g j
  let ε : pushforwardDModule j ⋙ restrictDModules j ≅ 𝟭 _ :=
    Functor.isoWhiskerRight (pushforwardDModuleOpenIso j) _ ≪≫
      asIso (restrictDModulesAdjunction j).counit
  exact ⟨Functor.isoWhiskerRight c.symm _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ε ≪≫ Functor.rightUnitor _⟩

omit [Smooth Z₀.hom] [Smooth V.hom] [IsClosedImmersion j.left] in
/-- The inverse image restricted to an open is the inverse image along the composite. -/
theorem nonempty_restrict_pullback_iso {W : Over (Spec (CommRingCat.of k))} [Smooth W.hom]
    (f : Z ⟶ W) :
    Nonempty (modulePullback f ⋙ restrictDModules j ≅ modulePullback (j ≫ f)) :=
  ⟨Functor.isoWhiskerLeft _ (sheafTensorTransferIso j).symm ≪≫ transferPullbackCompIso j f⟩

omit [CharZero k] [Smooth Z₀.hom] [Smooth V.hom] [Smooth Z.hom] [IsClosedImmersion j.left] in
/-- Restriction to an open is linear over the constants. -/
theorem linear_restrictDModules : (restrictDModules j).Linear k :=
  haveI := linear_transferPullback j
  Functor.linear_of_iso k (sheafTensorTransferIso j)

end Restriction

/-- A direct image along a closed immersion has the endomorphisms of the module. -/
theorem finiteDimensional_hom_pushforward {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {X Y : SmoothVariety k} (g : X ⟶ Y) [IsClosedImmersion (toSchemeHom g)] [Smooth X.obj.hom]
    [Smooth Y.obj.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
    (hM : IsHolonomicDModule M) [FiniteDimensional k (M ⟶ M)] :
    FiniteDimensional k
      ((pushforwardDModule g.hom).obj M ⟶ (pushforwardDModule g.hom).obj M) := by
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun _ => HasDerivedCategory.standard _
  have Q : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs (P := Q)
  have : IsClosedImmersion g.hom.left := ‹IsClosedImmersion (toSchemeHom g)›
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion g.hom
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion g.hom
  refine Module.Finite.of_surjective ((pushforwardDModule g.hom).mapLinearMap k (X := M) (Y := M))
    fun φ => ?_
  obtain ⟨x, hx⟩ := (bijective_mapExactFunctor_pushforward I g hM hM 0).2 (Abelian.Ext.mk₀ φ)
  obtain ⟨f, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 x
  exact ⟨f, (Abelian.Ext.mk₀_bijective _ _).1
    ((Abelian.Ext.mapExactFunctor_mk₀ (pushforwardDModule g.hom) f).symm.trans hx)⟩

/-- Classes that are the images of maps under an exact functor form a space of the same size. -/
private theorem finiteDimensional_ext_of_bijective {k : Type*} [Field k] {C D : Type*} [Category C]
    [Category D] [Abelian C] [Abelian D] [HasExt.{u} C] [HasExt.{u} D] [Linear k C] [Linear k D]
    (F : C ⥤ D) [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {A B : C} {Y : D} [FiniteDimensional k (A ⟶ A)] {δ : ℕ} (i : A ≅ B)
    (τ : Abelian.Ext (F.obj B) Y δ)
    (h : Function.Bijective fun x : Abelian.Ext A B 0 =>
      (x.mapExactFunctor F).comp τ (zero_add δ)) :
    FiniteDimensional k (Abelian.Ext (F.obj A) Y δ) ∧
      Module.finrank k (Abelian.Ext (F.obj A) Y δ) ≤ Module.finrank k (A ⟶ A) := by
  let E : (A ⟶ A) ≃ₗ[k] Abelian.Ext (F.obj A) Y δ :=
    (Linear.homCongr k (Iso.refl A) i).trans
      ((Abelian.Ext.linearEquiv₀ (R := k)).symm.trans (LinearEquiv.ofBijective
        (τ.postcompOfLinear k _ (zero_add δ) ∘ₗ F.mapExtLinearMap k _ _ 0) h))
  exact ⟨E.finiteDimensional, E.finrank_eq.ge⟩

section Section

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {Z V : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] [Smooth V.hom] (s : Z ⟶ V)
  [IsClosedImmersion s.left] (a : V ⟶ Z) (δ : ℕ) [SmoothOfRelativeDimension δ a.left]
  {A : SheafOfModules.{u} (differentialOperatorSheaf Z)} [FiniteDimensional k (A ⟶ A)]

/-- The classes in the relative dimension from an inverse image to the direct image along a
section are the endomorphisms. -/
theorem finiteDimensional_ext_section (hsa : s ≫ a = 𝟙 Z) :
    FiniteDimensional k
        (Abelian.Ext ((modulePullback a).obj A) ((pushforwardDModule s).obj A) δ) ∧
      Module.finrank k (Abelian.Ext ((modulePullback a).obj A) ((pushforwardDModule s).obj A) δ) ≤
        Module.finrank k (A ⟶ A) := by
  have : Smooth a.left := SmoothOfRelativeDimension.smooth δ _
  have : IsClosedImmersion (𝟙 Z : Z ⟶ Z).left :=
    inferInstanceAs (IsClosedImmersion (𝟙 Z.left))
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion s
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion s
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion (𝟙 Z)
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion (𝟙 Z)
  have := preservesFiniteLimits_transferPullback a
  have := preservesFiniteColimits_transferPullback a
  have := linear_transferPullback a
  obtain ⟨τ, -, -, hτ⟩ := exists_retractionClass s a (𝟙 Z) δ hsa
  obtain ⟨i₀⟩ := nonempty_pushforward_pullback_iso (𝟙 Z) A
  exact finiteDimensional_ext_of_bijective (modulePullback a)
    (i₀.symm ≪≫ (pushforwardDModule (𝟙 Z)).mapIso ((sheafTensorTransferIdIso _).app A)) (τ A)
    (hτ A A 0 δ (zero_add δ))

end Section

/-- An exact functor on a map followed by a class. -/
theorem mapExactFunctor_mk₀_comp {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasExt.{u} C] [HasExt.{u} D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {A B E : C} (f : A ⟶ B) {n : ℕ} (x : Abelian.Ext B E n) :
    ((Abelian.Ext.mk₀ f).comp x (zero_add n)).mapExactFunctor F =
      (Abelian.Ext.mk₀ (F.map f)).comp (x.mapExactFunctor F) (zero_add n) := by
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀]

/-- A lift of an image of a class under an exact functor is one of its image. -/
theorem mapExactFunctor_comp_eq_of_lift {C D : Type*} [Category C] [Category D] [Abelian C]
    [Abelian D] [HasExt.{u} C] [HasExt.{u} D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {A B E : C} {A' : D} (e : F.obj A ≅ A') {n m l : ℕ}
    {hl : n + m = l} {κ : Abelian.Ext B E m} {χ : Abelian.Ext A E l}
    {φ : Abelian.Ext A' (F.obj B) n} {ψ : Abelian.Ext A B n}
    (hψ : ψ.mapExactFunctor F = (Abelian.Ext.mk₀ e.hom).comp φ (zero_add n))
    (hφ : φ.comp (κ.mapExactFunctor F) hl =
      (Abelian.Ext.mk₀ e.inv).comp (χ.mapExactFunctor F) (zero_add l)) :
    (ψ.comp κ hl).mapExactFunctor F = χ.mapExactFunctor F := by
  rw [Abelian.Ext.mapExactFunctor_comp, hψ, Abelian.Ext.comp_assoc _ _ _ _ hl (by omega), hφ,
    Abelian.Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Abelian.Ext.mk₀_id_comp]

section Part

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {S T S₀ T₀ : SmoothVariety k}
  (π : S ⟶ T) (γ : S₀ ⟶ S) (ι : T₀ ⟶ T) (h : S₀ ⟶ T₀) (hcomm : γ ≫ π = h ≫ ι)
  [IsClosedImmersion (toSchemeHom γ)] [IsClosedImmersion (toSchemeHom ι)]
  [Smooth S.obj.hom] [Smooth T.obj.hom] [Smooth S₀.obj.hom] [Smooth T₀.obj.hom]
  (U : S.obj.left.Opens) (hU : IsClosed (U : Set S.obj.left))
  (hγU : Set.range γ.hom.left ⊆ (U : Set S.obj.left))
  {D d n m l : ℕ} [SmoothOfRelativeDimension d h.hom.left] (hn : n + d = D)
  (hπ : SmoothOfRelativeDimension D (U.ι ≫ π.hom.left))
  (F₀ : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf S.obj)) [F₀.Additive] [F₀.Linear k]

include hU hγU in
/-- A direct image along a closed immersion into an open-closed part is quasi-coherent and lives
there, so classes into it are those on the part. -/
theorem bijective_restrict_of_iso_pushforward
    {X₀ : SheafOfModules.{u} (differentialOperatorSheaf S₀.obj)} (hX₀ : IsHolonomicDModule X₀)
    {N : SheafOfModules.{u} (differentialOperatorSheaf S.obj)}
    (θ : N ≅ (pushforwardDModule γ.hom).obj X₀)
    (B : SheafOfModules.{u} (differentialOperatorSheaf S.obj)) (p : ℕ) :
    haveI : IsOpenImmersion (openInclusion S U).hom.left := inferInstanceAs (IsOpenImmersion U.ι)
    haveI := (restrictOpen S U).property.1
    Function.Bijective fun x : Abelian.Ext B N p =>
      x.mapExactFunctor (restrictDModules (openInclusion S U).hom) := by
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun _ => HasDerivedCategory.standard _
  have hjr : Set.range (openInclusion S U).hom.left = (U : Set S.obj.left) := U.range_ι
  have : IsOpenImmersion (openInclusion S U).hom.left := inferInstanceAs (IsOpenImmersion U.ι)
  have := (restrictOpen S U).property.1
  have : IsClosedImmersion γ.hom.left := ‹IsClosedImmersion (toSchemeHom γ)›
  exact bijective_mapExactFunctor_restrictDModules_of_isClosed (openInclusion S U).hom
    (hjr ▸ hU) ((isQuasicoherentDModule _).prop_of_iso θ.symm
      (isHolonomicDModule_pushforward γ hX₀).1.1)
    (IsZeroOn.of_iso θ.symm fun V hV => isZeroOn_pushforwardDModule_compl_range γ.hom X₀ V
      (hV.trans fun _ hx hxγ => hx (hjr.ge (hγU hxγ)))) p

include hcomm hn in
/-- Classes lift along the restriction to the slice when those into modules on the slice are the
classes on the open-closed part. -/
private theorem exists_comp_eq_of_slice_restrict {S' : SmoothVariety k} [Smooth S'.obj.hom]
    (j : S' ⟶ S) [IsOpenImmersion j.hom.left] [IsClosedImmersion j.hom.left] (γ' : S₀ ⟶ S')
    [IsClosedImmersion (toSchemeHom γ')] (hγj : γ' ≫ j = γ)
    (hπ : SmoothOfRelativeDimension D (j ≫ π).hom.left)
    {M : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)} (hM : IsHolonomicDModule M)
    [FiniteDimensional k (M ⟶ M)]
    {X₀ X₁ : SheafOfModules.{u} (differentialOperatorSheaf S₀.obj)} (hX₀ : IsHolonomicDModule X₀)
    (hX₁ : IsHolonomicDModule X₁) (a : (modulePullback h.hom).obj M ≅ X₀)
    {Y : SheafOfModules.{u} (differentialOperatorSheaf S.obj)}
    (θ₀ : F₀.obj M ≅ (pushforwardDModule γ.hom).obj X₀)
    (θ₁ : Y ≅ (pushforwardDModule γ.hom).obj X₁)
    (hF : ∀ B p, Function.Bijective fun x : Abelian.Ext B (F₀.obj M) p =>
      x.mapExactFunctor (restrictDModules j.hom))
    (hY : ∀ B p, Function.Bijective fun x : Abelian.Ext B Y p =>
      x.mapExactFunctor (restrictDModules j.hom)) (κ : Abelian.Ext (F₀.obj M) Y m)
    (hinj : Function.Injective fun z : M ⟶ M =>
      (Abelian.Ext.mk₀ (F₀.map z)).comp κ (zero_add m))
    [FiniteDimensional k (Abelian.Ext X₀ X₁ m)]
    (hdim : Module.finrank k (Abelian.Ext X₀ X₁ m) ≤ Module.finrank k (M ⟶ M)) (hl : n + m = l)
    (χ : Abelian.Ext ((modulePullback π.hom).obj ((pushforwardDModule ι.hom).obj M)) Y l) :
    ∃ φ : Abelian.Ext ((modulePullback π.hom).obj ((pushforwardDModule ι.hom).obj M))
      (F₀.obj M) n, φ.comp κ hl = χ := by
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun _ => HasDerivedCategory.standard _
  have Q : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs (P := Q)
  have : IsClosedImmersion γ'.hom.left := ‹IsClosedImmersion (toSchemeHom γ')›
  have : IsClosedImmersion ι.hom.left := ‹IsClosedImmersion (toSchemeHom ι)›
  have : Smooth h.hom.left := SmoothOfRelativeDimension.smooth d _
  have : Smooth (j ≫ π).hom.left := SmoothOfRelativeDimension.smooth D _
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion γ'.hom
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion γ'.hom
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion ι.hom
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion ι.hom
  have := preservesFiniteLimits_transferPullback (j ≫ π).hom
  have := preservesFiniteColimits_transferPullback (j ≫ π).hom
  have := preservesFiniteLimits_transferPullback h.hom
  have := preservesFiniteColimits_transferPullback h.hom
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf S'.obj)
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf S₀.obj)
  have := linear_restrictDModules j.hom
  subst hγj
  obtain ⟨r⟩ := nonempty_restrict_pushforward_iso γ'.hom j.hom
  obtain ⟨eP⟩ := nonempty_restrict_pullback_iso j.hom π.hom
  have hinj' : Function.Injective fun z : M ⟶ M =>
      (Abelian.Ext.mk₀ ((F₀ ⋙ restrictDModules j.hom).map z)).comp
        (κ.mapExactFunctor (restrictDModules j.hom)) (zero_add m) := fun z z' hzz =>
    hinj ((hY _ m).1 ((mapExactFunctor_mk₀_comp (restrictDModules j.hom) (F₀.map z) κ).trans
      (hzz.trans (mapExactFunctor_mk₀_comp (restrictDModules j.hom) (F₀.map z') κ).symm)))
  obtain ⟨φ, hφ⟩ := exists_comp_eq_of_slice I (j ≫ π) γ' ι h
    ((Category.assoc _ _ _).symm.trans hcomm) hn (F₀ ⋙ restrictDModules j.hom) hM hX₀ hX₁ a
    ((restrictDModules j.hom).mapIso θ₀ ≪≫ r.app X₀)
    ((restrictDModules j.hom).mapIso θ₁ ≪≫ r.app X₁)
    (κ.mapExactFunctor (restrictDModules j.hom)) hinj' hdim hl
    ((Abelian.Ext.mk₀ (eP.app ((pushforwardDModule ι.hom).obj M)).inv).comp
      (χ.mapExactFunctor (restrictDModules j.hom)) (zero_add l))
  obtain ⟨ψ, hψ⟩ := (hF _ n).2
    ((Abelian.Ext.mk₀ (eP.app ((pushforwardDModule ι.hom).obj M)).hom).comp φ (zero_add n))
  exact ⟨ψ, (hY _ l).1 (mapExactFunctor_comp_eq_of_lift (restrictDModules j.hom)
    (eP.app ((pushforwardDModule ι.hom).obj M)) hψ hφ)⟩

include hcomm hU hγU hn hπ in
/-- **Classes lift along the restriction to the slice**, when the map has one relative dimension
on an open-closed part containing it. -/
theorem exists_comp_eq_of_slice_part
    {M : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)} (hM : IsHolonomicDModule M)
    [FiniteDimensional k (M ⟶ M)]
    {X₀ X₁ : SheafOfModules.{u} (differentialOperatorSheaf S₀.obj)} (hX₀ : IsHolonomicDModule X₀)
    (hX₁ : IsHolonomicDModule X₁) (a : (modulePullback h.hom).obj M ≅ X₀)
    {Y : SheafOfModules.{u} (differentialOperatorSheaf S.obj)}
    (θ₀ : F₀.obj M ≅ (pushforwardDModule γ.hom).obj X₀)
    (θ₁ : Y ≅ (pushforwardDModule γ.hom).obj X₁) (κ : Abelian.Ext (F₀.obj M) Y m)
    (hinj : Function.Injective fun z : M ⟶ M =>
      (Abelian.Ext.mk₀ (F₀.map z)).comp κ (zero_add m))
    [FiniteDimensional k (Abelian.Ext X₀ X₁ m)]
    (hdim : Module.finrank k (Abelian.Ext X₀ X₁ m) ≤ Module.finrank k (M ⟶ M)) (hl : n + m = l)
    (χ : Abelian.Ext ((modulePullback π.hom).obj ((pushforwardDModule ι.hom).obj M)) Y l) :
    ∃ φ : Abelian.Ext ((modulePullback π.hom).obj ((pushforwardDModule ι.hom).obj M))
      (F₀.obj M) n, φ.comp κ hl = χ := by
  have : IsOpenImmersion (openInclusion S U).hom.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : IsClosedImmersion (openInclusion S U).hom.left :=
    IsClosedImmersion.of_isPreimmersion U.ι (by rw [Scheme.Opens.range_ι]; exact hU)
  have := (restrictOpen S U).property.1
  let l₀ := IsOpenImmersion.lift U.ι γ.hom.left (hγU.trans U.range_ι.ge)
  have hl₀ : l₀ ≫ U.ι = γ.hom.left := IsOpenImmersion.lift_fac _ _ _
  let γ' : S₀ ⟶ restrictOpen S U := ObjectProperty.homMk (Over.homMk l₀ (by
    show l₀ ≫ U.ι ≫ S.obj.hom = S₀.obj.hom
    rw [← Category.assoc, hl₀]
    exact Over.w γ.hom))
  have : IsClosedImmersion (toSchemeHom γ') := by
    have h : IsClosedImmersion (l₀ ≫ U.ι) := hl₀.symm ▸ ‹IsClosedImmersion (toSchemeHom γ)›
    exact IsClosedImmersion.of_comp l₀ U.ι
  exact exists_comp_eq_of_slice_restrict π γ ι h hcomm hn F₀ (openInclusion S U) γ'
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext hl₀)) hπ hM hX₀ hX₁ a θ₀ θ₁
    (bijective_restrict_of_iso_pushforward γ U hU hγU hX₀ θ₀)
    (bijective_restrict_of_iso_pushforward γ U hU hγU hX₁ θ₁) κ hinj hdim hl χ

end Part

/-- **Classes lift along the restriction to a section**, for maps of spaces given over the field. -/
theorem exists_comp_eq_of_section_part {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {Sv Tv S₀v T₀v : Over (Spec (CommRingCat.of k))} (pS : smoothSeparated k Sv)
    (pT : smoothSeparated k Tv) (pS₀ : smoothSeparated k S₀v) (pT₀ : smoothSeparated k T₀v)
    [Smooth Sv.hom] [Smooth Tv.hom] [Smooth S₀v.hom] [Smooth T₀v.hom]
    (π : Sv ⟶ Tv) (γ : S₀v ⟶ Sv) (ι : T₀v ⟶ Tv) (h : S₀v ⟶ T₀v) (s : T₀v ⟶ S₀v)
    (hcomm : γ ≫ π = h ≫ ι) (hsh : s ≫ h = 𝟙 T₀v) [IsClosedImmersion γ.left]
    [IsClosedImmersion ι.left] [IsClosedImmersion s.left] (U : Sv.left.Opens)
    (hU : IsClosed (U : Set Sv.left)) (hγU : Set.range γ.left ⊆ (U : Set Sv.left))
    {D d n l : ℕ} [SmoothOfRelativeDimension d h.left] (hn : n + d = D)
    (hπ : SmoothOfRelativeDimension D (U.ι ≫ π.left))
    (F₀ : SheafOfModules.{u} (differentialOperatorSheaf T₀v) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Sv)) [F₀.Additive] [F₀.Linear k]
    {M : SheafOfModules.{u} (differentialOperatorSheaf T₀v)} (hM : IsHolonomicDModule M)
    [FiniteDimensional k (M ⟶ M)] {Y : SheafOfModules.{u} (differentialOperatorSheaf Sv)}
    (θ₀ : F₀.obj M ≅ (pushforwardDModule γ).obj ((modulePullback h).obj M))
    (θ₁ : Y ≅ (pushforwardDModule (s ≫ γ)).obj M) (κ : Abelian.Ext (F₀.obj M) Y d)
    (hinj : Function.Injective fun z : M ⟶ M =>
      (Abelian.Ext.mk₀ (F₀.map z)).comp κ (zero_add d)) (hl : n + d = l)
    (χ : Abelian.Ext ((modulePullback π).obj ((pushforwardDModule ι).obj M)) Y l) :
    ∃ φ : Abelian.Ext ((modulePullback π).obj ((pushforwardDModule ι).obj M))
      (F₀.obj M) n, φ.comp κ hl = χ := by
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨S, rfl⟩ : ∃ S : SmoothVariety k, S.obj = Sv := ⟨⟨Sv, pS⟩, rfl⟩
  obtain ⟨T, rfl⟩ : ∃ T : SmoothVariety k, T.obj = Tv := ⟨⟨Tv, pT⟩, rfl⟩
  obtain ⟨S₀, rfl⟩ : ∃ S₀ : SmoothVariety k, S₀.obj = S₀v := ⟨⟨S₀v, pS₀⟩, rfl⟩
  obtain ⟨T₀, rfl⟩ : ∃ T₀ : SmoothVariety k, T₀.obj = T₀v := ⟨⟨T₀v, pT₀⟩, rfl⟩
  obtain ⟨π', rfl⟩ : ∃ π' : S ⟶ T, π'.hom = π := ⟨ObjectProperty.homMk π, rfl⟩
  obtain ⟨γ', rfl⟩ : ∃ γ' : S₀ ⟶ S, γ'.hom = γ := ⟨ObjectProperty.homMk γ, rfl⟩
  obtain ⟨ι', rfl⟩ : ∃ ι' : T₀ ⟶ T, ι'.hom = ι := ⟨ObjectProperty.homMk ι, rfl⟩
  obtain ⟨h', rfl⟩ : ∃ h' : S₀ ⟶ T₀, h'.hom = h := ⟨ObjectProperty.homMk h, rfl⟩
  obtain ⟨s', rfl⟩ : ∃ s' : T₀ ⟶ S₀, s'.hom = s := ⟨ObjectProperty.homMk s, rfl⟩
  have : IsClosedImmersion (toSchemeHom γ') := ‹IsClosedImmersion γ'.hom.left›
  have : IsClosedImmersion (toSchemeHom ι') := ‹IsClosedImmersion ι'.hom.left›
  have : IsClosedImmersion (toSchemeHom s') := ‹IsClosedImmersion s'.hom.left›
  have : Smooth h'.hom.left := SmoothOfRelativeDimension.smooth d _
  obtain ⟨hfd, hdim⟩ := finiteDimensional_ext_section s'.hom h'.hom d (A := M) hsh
  obtain ⟨cs⟩ := nonempty_pushforwardDModule_comp_iso s'.hom γ'.hom
  exact exists_comp_eq_of_slice_part π' γ' ι' h' (ObjectProperty.hom_ext _ hcomm) U hU hγU hn hπ
    F₀ hM (X₀ := (modulePullback h'.hom).obj M) (X₁ := (pushforwardDModule s'.hom).obj M)
    (isHolonomicDModule_transferPullback h'.hom hM) (isHolonomicDModule_pushforward s' hM)
    (Iso.refl _) θ₀ (θ₁ ≪≫ (cs.app M).symm) κ hinj hdim hl χ

/-- The same for a composite of two functors. -/
private theorem exists_comp_eq_of_section_part_comp {k : Type u} [Field k] [CharZero k]
    [IsAlgClosed k]
    {Sv Tv S₀v T₀v : Over (Spec (CommRingCat.of k))} (pS : smoothSeparated k Sv)
    (pT : smoothSeparated k Tv) (pS₀ : smoothSeparated k S₀v) (pT₀ : smoothSeparated k T₀v)
    [Smooth Sv.hom] [Smooth Tv.hom] [Smooth S₀v.hom] [Smooth T₀v.hom]
    (π : Sv ⟶ Tv) (γ : S₀v ⟶ Sv) (ι : T₀v ⟶ Tv) (h : S₀v ⟶ T₀v) (s : T₀v ⟶ S₀v)
    (hcomm : γ ≫ π = h ≫ ι) (hsh : s ≫ h = 𝟙 T₀v) [IsClosedImmersion γ.left]
    [IsClosedImmersion ι.left] [IsClosedImmersion s.left] (U : Sv.left.Opens)
    (hU : IsClosed (U : Set Sv.left)) (hγU : Set.range γ.left ⊆ (U : Set Sv.left))
    {D d n l : ℕ} [SmoothOfRelativeDimension d h.left] (hn : n + d = D)
    (hπ : SmoothOfRelativeDimension D (U.ι ≫ π.left))
    {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    (F : SheafOfModules.{u} (differentialOperatorSheaf T₀v) ⥤ C) [F.Additive] [F.Linear k]
    (G : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf Sv)) [G.Additive] [G.Linear k]
    {M : SheafOfModules.{u} (differentialOperatorSheaf T₀v)} (hM : IsHolonomicDModule M)
    [FiniteDimensional k (M ⟶ M)] {Y : SheafOfModules.{u} (differentialOperatorSheaf Sv)}
    (θ₀ : G.obj (F.obj M) ≅ (pushforwardDModule γ).obj ((modulePullback h).obj M))
    (θ₁ : Y ≅ (pushforwardDModule (s ≫ γ)).obj M) (κ : Abelian.Ext (G.obj (F.obj M)) Y d)
    (hinj : Function.Injective fun z : M ⟶ M =>
      (Abelian.Ext.mk₀ (G.map (F.map z))).comp κ (zero_add d)) (hl : n + d = l)
    (χ : Abelian.Ext ((modulePullback π).obj ((pushforwardDModule ι).obj M)) Y l) :
    ∃ φ : Abelian.Ext ((modulePullback π).obj ((pushforwardDModule ι).obj M))
      (G.obj (F.obj M)) n, φ.comp κ hl = χ :=
  exists_comp_eq_of_section_part pS pT pS₀ pT₀ π γ ι h s hcomm hsh U hU hγU hn hπ (F ⋙ G) hM θ₀ θ₁
    κ hinj hl χ

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) (c : ℕ)

include hG in
/-- **The maps of Satake modules of one level form a finite dimensional space.** -/
theorem finiteDimensional_hom_of_isSatakeModule
    {M N : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    (hM : ρ.IsSatakeModule P c M) (hN : ρ.IsSatakeModule P c N) :
    FiniteDimensional k (M ⟶ N) := by
  let T := totalPointPushforward (ρ.latticeAmbient c k)
  have := additive_totalPointPushforward (ρ.latticeAmbient c k)
  have := linear_totalPointPushforward (ρ.latticeAmbient c k)
  have : Module.Finite k (T.obj M) := finite_totalPointPushforward hG P ρ c hM
  have : Module.Finite k (T.obj N) := finite_totalPointPushforward hG P ρ c hN
  let L : (M ⟶ N) →ₗ[k] (T.obj M →ₗ[k] T.obj N) :=
    { toFun := fun f => (T.map f).hom
      map_add' := fun f g => by rw [T.map_add, ModuleCat.hom_add]
      map_smul' := fun a f => by rw [T.map_smul, ModuleCat.hom_smul, RingHom.id_apply] }
  exact FiniteDimensional.of_injective L ((injective_iff_map_eq_zero L).2 fun f hf =>
    eq_zero_of_totalPointPushforward_map hG P ρ c hM hN f (ModuleCat.hom_ext hf))

/-- The product with the point at the unit. -/
abbrev pointProduct (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))) :
    SheafOfModules.{u}
      (differentialOperatorSheaf (graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c)) :=
  ((externalProduct _ _).obj ((pushforwardDModule (stepBasePoint ρ c)).obj
    (structureModule (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))))).obj
      ((graphLift ρ 0 c).obj A)

variable {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}

include hG in
/-- **Every class out of the inverse image of the included module into the product with the point
lifts along a class injective on endomorphisms.** -/
theorem exists_comp_eq_deltaProductLeft (hA : windowModules ρ P 0 c A) {n : ℕ}
    (hn : n + jetsDimension k H (2 * c) = stepDimension ρ c)
    (κ : Abelian.Ext (deltaProductLeft ρ c A) (pointProduct ρ c A) (jetsDimension k H (2 * c)))
    (hκ : Function.Injective fun f : A ⟶ A =>
      (Abelian.Ext.mk₀ (((externalProduct _ _).obj ((graphLift ρ c (c + 1)).obj
        ((pushforwardDModule (ρ.loopPoint (K := k) (c + 1) 1)).obj
          (DModule.structureSheaf
            (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj))).map
              ((graphLift ρ 0 c).map f))).comp κ (zero_add (jetsDimension k H (2 * c))))
    (χ : haveI := isIso_graphLattice_zero ρ (c + 1)
      Abelian.Ext ((modulePullback (graphComp ρ 0 c (c + 1))).obj
        ((pushforwardDModule (ρ.ambientInclusion c k ≫ inv (graphLattice ρ 0 (c + 1)))).obj A))
        (pointProduct ρ c A) (stepDimension ρ c)) :
    haveI := isIso_graphLattice_zero ρ (c + 1)
    ∃ φ : Abelian.Ext ((modulePullback (graphComp ρ 0 c (c + 1))).obj
        ((pushforwardDModule (ρ.ambientInclusion c k ≫ inv (graphLattice ρ 0 (c + 1)))).obj A))
        (deltaProductLeft ρ c A) n, φ.comp κ hn = χ := by
  have : Algebra.Smooth k H := hG.1
  have := smoothOfRelativeDimension_jets hG (2 * c)
  have : Algebra.Smooth k (JetAlgebra k H (2 * c)) := JetAlgebra.smooth k H (2 * c)
  have := isIso_graphLattice_zero ρ c
  have := isIso_graphLattice_zero ρ (c + 1)
  have : Smooth (graphLattice ρ 0 c).left := smooth_graphLattice ρ 0 c
  have hS₀ := smoothSeparated_familySource ρ (JetAlgebra k H (2 * c)) c
  have := hS₀.1
  have : IsClosedImmersion (jetsWindowMap ρ c ≫ jetsGraphPair ρ c).left :=
    isClosedImmersion_jetsWindowMap_pair ρ c
  have : IsClosedImmersion
      (ρ.jetSlice c (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * c))).left :=
    ρ.isClosedImmersion_jetSlice c (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * c))
  have : IsIso (inv (graphLattice ρ 0 (c + 1))).left := isIso_over_left _
  have : IsClosedImmersion (ρ.ambientInclusion c k ≫ inv (graphLattice ρ 0 (c + 1))).left :=
    @IsClosedImmersion.comp _ _ _ (ρ.ambientInclusion c k).left
      (inv (graphLattice ρ 0 (c + 1))).left (ρ.isClosedImmersion_ambientInclusion c k)
      inferInstance
  have hcomm : (jetsWindowMap ρ c ≫ jetsGraphPair ρ c) ≫ graphComp ρ 0 c (c + 1) =
      ρ.ambientAction c ≫ ρ.ambientInclusion c k ≫ inv (graphLattice ρ 0 (c + 1)) := by
    rw [← Category.assoc (ρ.ambientAction c), IsIso.eq_comp_inv, Category.assoc, Category.assoc]
    exact jetsWindowMap_graphComp ρ c
  have hh : SmoothOfRelativeDimension (jetsDimension k H (2 * c)) (ρ.ambientAction c).left :=
    haveI := smoothOfRelativeDimension_isStableUnderBaseChange (jetsDimension k H (2 * c))
    MorphismProperty.of_isPullback
      (isPullback_familyMap ρ c (Algebra.ofId k (JetAlgebra k H (2 * c)))
        (fun j => ρ.jetMatrix j c) fun j => ρ.jetMatrix_rightInverse j c).flip ‹_›
  have hlin := linear_graphLift ρ 0 c
  have := finiteDimensional_hom_of_isSatakeModule hG P ρ c hA.1 hA.1
  obtain ⟨eL⟩ := nonempty_deltaProductLeft_iso hG P ρ c hA
  obtain ⟨eR⟩ := nonempty_pointProduct_iso ρ c P hA
  exact exists_comp_eq_of_section_part_comp (Sv := graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c)
    (Tv := graphAmbient ρ 0 (c + 1)) (T₀v := ρ.latticeAmbient c k) (stepPairVariety ρ c).property
    (smoothSeparated_graphAmbient ρ 0 (c + 1)) hS₀ (ambientVariety ρ c).property
    (graphComp ρ 0 c (c + 1)) (jetsWindowMap ρ c ≫ jetsGraphPair ρ c)
    (ρ.ambientInclusion c k ≫ inv (graphLattice ρ 0 (c + 1))) (ρ.ambientAction c)
    (ρ.jetSlice c (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * c))) hcomm
    (jetSlice_unitArc_action ρ c) (stepPart ρ c) (isClosed_stepPart ρ c)
    (by
      rintro _ ⟨y, rfl⟩
      exact range_jetsGraphPair_subset_stepPart ρ c ⟨_, rfl⟩) hn
    (smoothOfRelativeDimension_stepPart_graphComp ρ c)
    (graphLift ρ 0 c) ((externalProduct _ _).obj ((graphLift ρ c (c + 1)).obj
      ((pushforwardDModule (ρ.loopPoint (K := k) (c + 1) 1)).obj
        (DModule.structureSheaf (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj)))
    hA.1.1 eL eR κ hκ hn χ

end LanglandsSatake

end
