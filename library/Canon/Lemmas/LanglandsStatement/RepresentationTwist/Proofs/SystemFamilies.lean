/-
The local systems of torsors with connection.
-/
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.InducedFamilies
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassifyingTorsors

/-!
# The local systems of torsors with connection

A torsor with connection on a smooth curve `X` is a local system on `X`, whose values at the
classical points of the de Rham space of `X` are the fibres of the torsor.  For a family of torsors
with connection over algebras there is exactly one such family of local systems.

## Main definitions

* `LanglandsStatement.IsSystemFamily η Φ f`: the map `f` takes the torsors with connection `Φ` to
  their local systems.

## Main results

* `LanglandsStatement.exists_isSystemFamily`: existence.
* `LanglandsStatement.IsSystemFamily.areNaturallyEquivalentOver`: uniqueness.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite AlgebraicGeometry ClassicalLanglands
  DerivedGeometry InfinityCat InfinityCat.mappingFibration LanglandsSpectral SSet
  SSet.ArrowRetraction SatakeTheory.DerivedFoundations

namespace InfinityCat.mappingFibration

/-- Pre-composition with an identity. -/
theorem precomp_id {S : SSet.{u}} (N W : Over S) : precomp (𝟙 N) W = 𝟙 (mappingFibration N W) := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _
    fun (x : MappingSimplex N W n) => congrArg (MappingSimplex.mk x.base) ?_))
  refine Eq.trans (congrArg (· ≫ x.map) (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)))
    (Category.id_comp _)
  · exact (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm
  · exact (pullback.lift_snd _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)

end InfinityCat.mappingFibration

namespace DerivedGeometry.IsClassifyingFamily

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C J : Type (u + 1)}
  [Category.{u} C] [Category.{u} J] {r : C ⥤ CommAlgCat.{u} k} {q : J ⥤ CommAlgCat.{u} k}
  {BG : Prestack k} {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {N : Over (animatedAlgebras k : SSet.{u + 1})} {ρ ρ' : arrowTriples N.hom (𝟙 _) ⟶ N.left}
  {hρ : ρ ≫ N.hom = arrowTriples.hom N.hom (𝟙 _)}
  {hρ' : ρ' ≫ N.hom = arrowTriples.hom N.hom (𝟙 _)}
  {u' : Over.mk (nerveMap q ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ N}
  {Φ Φ' : C × J ⥤ LocallyTrivialTorsor k H}
  {f : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ mappingFibration N BG.obj}
  (hf : IsClassifyingFamily r q ψ ρ hρ u' Φ f)
  (hΦ : Φ ⋙ LocallyTrivialTorsor.forget k H =
    r.prod q ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k))

include hf hΦ

/-- The transport in the notion of a classifying map does not matter. -/
theorem changeTransport (hN : leftFibrations N.hom)
    (hρc : constTriple N.hom (𝟙 _) ≫ ρ = pullback.fst N.hom (𝟙 _))
    (hρc' : constTriple N.hom (𝟙 _) ≫ ρ' = pullback.fst N.hom (𝟙 _)) :
    IsClassifyingFamily r q ψ ρ' hρ' u' Φ f := by
  have e := isClassifyingFamily_precomp (ρ' := ρ') (hρ' := hρ') (u₀ := u') hΦ hN hρc hρc' (𝟭 J) rfl
    (𝟙 N) ((Category.comp_id _).trans (Category.id_comp _).symm) hf
  rwa [mappingFibration.precomp_id, Category.comp_id] at e

/-- A map that classifies torsors classifies isomorphic ones. -/
theorem of_natTrans (hΦ' : Φ' ⋙ LocallyTrivialTorsor.forget k H =
      r.prod q ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k)) (α : Φ ⟶ Φ')
    (hα : ∀ a, (LocallyTrivialTorsor.forget k H).map (α.app a) =
      eqToHom ((Functor.congr_obj hΦ a).trans (Functor.congr_obj hΦ' a).symm)) :
    IsClassifyingFamily r q ψ ρ hρ u' Φ' f :=
  (isClassifyingFamily_iff_π₀ hΦ').2 (((isClassifyingFamily_iff_π₀ hΦ).1 hf).trans
    (π₀_mk_torsorPoints_eq_of_natTrans hΦ hΦ' α hα))

end DerivedGeometry.IsClassifyingFamily

/-- A functor of two variables on pairs of identities. -/
theorem map_prod_eqToHom {A B D : Type*} [Category* A] [Category* B] [Category* D] (F : A × B ⥤ D)
    {a a' : A} {h : a = a'} {m : a ⟶ a'} (hm : m = eqToHom h) (b : B) :
    F.map (X := (a, b)) (Y := (a', b)) (m, 𝟙 b) = eqToHom (by rw [h]) := by
  subst h hm
  exact F.map_id (a, b)

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}

/-- Maps out of the torsors with the same values on trivial torsors are equivalent. -/
theorem areNaturallyEquivalentOver_torsorsMap (hη : IsClassifyingStack k H η)
    {ψ ψ' : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    (hψ : AreNaturallyEquivalentOver BG.proj
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (hψ' : AreNaturallyEquivalentOver BG.proj
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ').left η.left) :
    AreNaturallyEquivalentOver BG.proj ψ.left ψ'.left :=
  have := animatedAlgebras.quasicategory k
  have := hη.1.innerFibration
  have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.proj
  (isLocalAlong_classifyingToTorsors exists_isAugmentedCechConerve_conerveDiagram
    hη.2.1).areNaturallyEquivalentOver (f := ψ) (f' := ψ') hη.1
      (areNaturallyEquivalentOver_trans hψ (areNaturallyEquivalentOver_symm hψ'))

variable [IsAlgClosed k] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] {C : Type (u + 1)} [Category.{u} C]
  {r : C ⥤ CommAlgCat.{u} k}

/-- The fibres of a family of torsors with connection at the classical points. -/
abbrev systemTorsors (Φ : C ⥤ LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) :
    C × ReductionPoint X ⥤ LocallyTrivialTorsor k H :=
  Φ.prod (𝟭 (ReductionPoint X)) ⋙ connectionTorsors k H X

/-- They lie over the tensor products. -/
theorem systemTorsors_forget {Φ : C ⥤ LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (hΦ : Φ ⋙ LocalSystemPoint.toAlgebra X _ = r) :
    systemTorsors Φ ⋙ LocallyTrivialTorsor.forget k H =
      r.prod (ReductionPoint.forget X) ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k) :=
  congrArg (fun F => F.prod (ReductionPoint.forget X) ⋙ MonoidalCategory.tensor _) hΦ

/-- The map of algebras under a map of fibres. -/
theorem forget_map_connectionTorsors
    {a b : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) × ReductionPoint X}
    (m : a ⟶ b) :
    (LocallyTrivialTorsor.forget k H).map ((connectionTorsors k H X).map m) =
      ((𝟭 (CommAlgCat.{u} k)).prod (ReductionPoint.forget X) ⋙
        MonoidalCategory.tensor (CommAlgCat.{u} k)).map
          (X := (a.1.toBunPoint.algebra, a.2)) (Y := (b.1.toBunPoint.algebra, b.2))
          ((LocalSystemPoint.toAlgebra X _).map m.1, m.2) :=
  rfl

/-- The map `f` takes the torsors with connection of the family `Φ`, over the algebras `r`, to their
local systems: at the classical points of the de Rham space of `X` the values are the fibres of the
torsors, in terms of the classifying map `η` of the group. -/
def IsSystemFamily (η : classifyingPoints k H ⟶ BG.obj)
    (Φ : C ⥤ LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
    (f : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj) :
    Prop :=
  Φ ⋙ LocalSystemPoint.toAlgebra X _ = r ∧
    ∃ (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
      (ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left)
      (hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)),
      AreNaturallyEquivalentOver BG.proj
          (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left ∧
        constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
            pullback.fst (schemeDeRham X).obj.hom (𝟙 _) ∧
        IsClassifyingFamily r (ReductionPoint.forget X) ψ ρ hρ (classicalPointsMap X)
          (systemTorsors Φ) f

/-- **Torsors with connection have local systems.** -/
theorem exists_isSystemFamily (hη : IsClassifyingStack k H η)
    {Φ : C ⥤ LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (hΦ : Φ ⋙ LocalSystemPoint.toAlgebra X _ = r) :
    ∃ f : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj,
      IsSystemFamily η Φ f := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨ψ, hψ⟩ := exists_torsorsMap_isClassifyingStack hη
  obtain ⟨ρ, hρ, hρc⟩ := exists_transport (schemeDeRham X).property
  obtain ⟨f, hf⟩ := exists_isClassifyingFamily r (ReductionPoint.forget X) (systemTorsors_forget hΦ)
    ψ ρ hρ (classicalPointsMap X) (isEquivalence_toAnimated k) (fun _ => inferInstance)
    (schemeDeRham X).property hρc fun _ =>
      isLocalAlong_classicalPointsMap X (leftFibrations_hom BG.property)
  exact ⟨f, hΦ, ψ, ρ, hρ, hψ, hρc, hf⟩

variable {Φ Φ' : C ⥤ LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
  {f f' : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj}

namespace IsSystemFamily

/-- The choices in `IsSystemFamily` do not matter. -/
theorem isClassifyingFamily (hf : IsSystemFamily η Φ f) (hη : IsClassifyingStack k H η)
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    (hψ : AreNaturallyEquivalentOver BG.proj
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
    {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
    (hρc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _)) :
    IsClassifyingFamily r (ReductionPoint.forget X) ψ ρ hρ (classicalPointsMap X)
      (systemTorsors Φ) f := by
  obtain ⟨hΦ, ψ₀, ρ₀, hρ₀, hψ₀, hρc₀, h⟩ := hf
  have hΦ' := systemTorsors_forget hΦ
  have e := h.changeTransport (ρ' := ρ) (hρ' := hρ) hΦ' (schemeDeRham X).property hρc₀ hρc
  exact (isClassifyingFamily_iff_π₀ hΦ').2 (((isClassifyingFamily_iff_π₀ hΦ').1 e).trans
    (π₀_mk_torsorPoints_eq_of_over hΦ' (areNaturallyEquivalentOver_torsorsMap hη hψ₀ hψ)))

/-- **A torsor with connection has one local system**, up to equivalence over the algebras. -/
theorem areNaturallyEquivalentOver (hf : IsSystemFamily η Φ f) (hf' : IsSystemFamily η Φ f')
    (hη : IsClassifyingStack k H η) :
    AreNaturallyEquivalentOver (localSystems X BG).proj f.left f'.left := by
  have := animatedAlgebras.quasicategory k
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨hΦ, ψ, ρ, hρ, hψ, hρc, h⟩ := hf'
  obtain ⟨K, h₀, h₁, hK⟩ := exists_homotopy_of_isClassifyingFamily (fun _ => inferInstance)
    (schemeDeRham X).property hρc (fun _ => isLocalAlong_classicalPointsMap X
      (leftFibrations_hom BG.property)) (systemTorsors_forget hΦ) (systemTorsors_forget hΦ) rfl
    (hf.isClassifyingFamily hη hψ hρc) h
  exact areNaturallyEquivalentOver_of_overHomotopy
    (T := Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k))
    (localSystems X BG).property K h₀ h₁ hK

/-- Isomorphic torsors with connection have the same local systems. -/
theorem of_natTrans (hf : IsSystemFamily η Φ f)
    (hΦ' : Φ' ⋙ LocalSystemPoint.toAlgebra X _ = r) (α : Φ ⟶ Φ')
    (hα : ∀ c, (LocalSystemPoint.toAlgebra X _).map (α.app c) =
      eqToHom ((Functor.congr_obj hf.1 c).trans (Functor.congr_obj hΦ' c).symm)) :
    IsSystemFamily η Φ' f := by
  obtain ⟨hΦ, ψ, ρ, hρ, hψ, hρc, h⟩ := hf
  refine ⟨hΦ', ψ, ρ, hρ, hψ, hρc, h.of_natTrans (systemTorsors_forget hΦ) (systemTorsors_forget hΦ')
    (Functor.whiskerRight (NatTrans.prod α (𝟙 (𝟭 (ReductionPoint X)))) (connectionTorsors k H X))
    fun a => ?_⟩
  exact (forget_map_connectionTorsors _).trans (map_prod_eqToHom _ (hα a.1) a.2)

end IsSystemFamily

end LanglandsStatement

end
