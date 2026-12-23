import Canon.Lemmas.Algebra.Homology.DerivedCategory.ContravariantLocus
import Canon.Lemmas.ClassicalLanglands.DModule.SheafHomUnit
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Iso
import Canon.Lemmas.LanglandsSatake.ClosedDual.TensorHomGenerator

/-!
# Tensoring the dual of a coherent complex

Let `T` be flat from the right and `b : T ⊗ I ⟶ J` a quasi-isomorphism of complexes with two
actions, K-injective for the first. The complexes `L` where `T ⊗ Hom(L, I) ⟶ Hom(L, J)` is a
quasi-isomorphism over an open `U` form a triangulated class with the free module on `U` and the
modules vanishing there. On the chart of a smooth variety these give the coherent modules, so for
`I = I_X` the map is a quasi-isomorphism at bounded complexes with coherent cohomology.

The statement is that of `SixOperations.TensorHomCoherent`. The class is built over an arbitrary
space, where the kernel has no spellings of the space of a scheme to compare.

## Main results

* `LanglandsSatake.exists_tensorHom_locus`
* `LanglandsSatake.quasiIso_tensorHomPostcomp_of_boundedCoherent`
-/

noncomputable section

universe w w' v₁ v₂ u₁ u₂ u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  LanglandsStatement SheafOfModules

namespace LanglandsSatake

open ClassicalLanglands ClassicalLanglands.RelativeBimodule

/-- A property of the value of a functor passes to the value of the same functor under other
names. Proved by `rfl`, the hypotheses compare the functors, not their values. -/
theorem prop_obj_congr {C C' : Type u₁} {D D' : Type u₂} {iC : Category.{v₁} C}
    {iC' : Category.{v₁} C'} {iD : Category.{v₂} D} {iD' : Category.{v₂} D'} {F : C ⥤ D}
    {F' : C' ⥤ D'} {x : C} {x' : C'} {P : D → Prop} {P' : D' → Prop} (h : P (F.obj x))
    (hC : C = C') (hi : HEq iC iC') (hD : D = D') (hj : HEq iD iD') (hP : HEq P P')
    (hF : HEq F F') (hx : HEq x x') : P' (F'.obj x') := by
  subst hC hD; cases hi; cases hj; cases hP; cases hF; cases hx; exact h

/-- The complexes at which a natural map of contravariant functors into complexes, followed by a
functor `G`, is a quasi-isomorphism form a class of the derived category, triangulated and closed
under retracts. -/
theorem exists_quasiIso_locus {Z : TopCat.{u}}
    {A S S' : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
    [HasDerivedCategory.{w} (SheafOfModules.{u} A)]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} S')]
    {F₁ F₂ : (CochainComplex (SheafOfModules.{u} A) ℤ)ᵒᵖ ⥤
      HomologicalComplex (SheafOfModules.{u} S) (ComplexShape.up ℤ)}
    (τ : F₁ ⟶ F₂)
    (G : HomologicalComplex (SheafOfModules.{u} S) (ComplexShape.up ℤ) ⥤
      HomologicalComplex (SheafOfModules.{u} S') (ComplexShape.up ℤ))
    [F₁.PreservesZeroMorphisms] [F₂.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (hF : (HomologicalComplex.quasiIso (SheafOfModules.{u} A) (ComplexShape.up ℤ)).op.IsInvertedBy
      ((F₁ ⋙ G) ⋙ DerivedCategory.Q))
    (hG : (HomologicalComplex.quasiIso (SheafOfModules.{u} A) (ComplexShape.up ℤ)).op.IsInvertedBy
      ((F₂ ⋙ G) ⋙ DerivedCategory.Q))
    (hF' : ∀ S₁ : ShortComplex (CochainComplex (SheafOfModules.{u} A) ℤ),
      (∀ p, (S₁.map (HomologicalComplex.eval _ _ p)).Splitting) →
        (S₁.op.map (F₁ ⋙ G)).ShortExact)
    (hG' : ∀ S₁ : ShortComplex (CochainComplex (SheafOfModules.{u} A) ℤ),
      (∀ p, (S₁.map (HomologicalComplex.eval _ _ p)).Splitting) →
        (S₁.op.map (F₂ ⋙ G)).ShortExact) :
    ∃ P : ObjectProperty (DerivedCategory (SheafOfModules.{u} A)),
      P.IsClosedUnderIsomorphisms ∧ P.IsStableUnderRetracts ∧ P.IsTriangulated ∧
      (∀ K N, K = (CochainComplex.singleFunctor _ 0).obj N →
        QuasiIso (G.map (τ.app (op K))) → P ((DerivedCategory.singleFunctor _ 0).obj N)) ∧
      ∀ L, P (DerivedCategory.Q.obj L) ↔ QuasiIso (G.map (τ.app (op L))) := by
  let P := DerivedCategory.quasiIsoLocus hF hG (Functor.whiskerRight τ G)
  have hQ : ∀ L, P (DerivedCategory.Q.obj L) ↔ QuasiIso (G.map (τ.app (op L))) := fun L =>
    DerivedCategory.quasiIsoLocus_Q_iff hF hG _ L
  exact ⟨P, inferInstance, inferInstance,
    DerivedCategory.isTriangulated_quasiIsoLocus _ _ _ hF' hG', fun _ N e hN =>
      P.prop_of_iso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app N).symm
        ((hQ _).2 (by rwa [e] at hN)), hQ⟩

section Locus

variable {X : TopCat.{u}} {A E S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {φ : A ⟶ E}
  {ψ : S ⟶ E}
  (hcomm : ∀ V r s, φ.hom.app V r * ψ.hom.app V s = ψ.hom.app V s * φ.hom.app V r)
  (I : CochainComplex (SheafOfModules.{u} E) ℤ) (U : Opens X)

/-- The homomorphisms into a complex K-injective for the first action, over an open, send
quasi-isomorphisms to isomorphisms. -/
theorem isInvertedBy_supported_hom [HasDerivedCategory.{w'} (SheafOfModules.{u} S)]
    [CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)] :
    (HomologicalComplex.quasiIso (SheafOfModules.{u} A) (ComplexShape.up ℤ)).op.IsInvertedBy
      ((SheafHomComplex.functor hcomm I ⋙
        (sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
          DerivedCategory.Q) := fun K L g hg => by
  have : QuasiIso g.unop := hg
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
    (SheafHomComplex.quasiIso_supported_map _ (SheafHomComplex.quasiIso_complexMap I hcomm g.unop))

/-- Over an open they take degreewise split sequences to short exact ones. -/
theorem shortExact_supported_hom (S₁ : ShortComplex (CochainComplex (SheafOfModules.{u} A) ℤ))
    (σ : ∀ p, (S₁.map (HomologicalComplex.eval _ _ p)).Splitting) :
    (S₁.op.map (SheafHomComplex.functor hcomm I ⋙
      (sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ))).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p =>
    ((SheafHomComplex.splitting_map_op hcomm I S₁ σ p).map
      (sectionsSupportedInFunctor U)).shortExact

variable {Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  (T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj S.obj)
  [PreservesFiniteLimits T.sheafTensorOnSheaves] [PreservesFiniteColimits T.sheafTensorOnSheaves]

/-- Their tensor products with an exact `T` send quasi-isomorphisms to isomorphisms too. -/
theorem isInvertedBy_supported_tensor_hom
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (inverseImageRing f R.obj))]
    [CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)] :
    (HomologicalComplex.quasiIso (SheafOfModules.{u} A) (ComplexShape.up ℤ)).op.IsInvertedBy
      (((SheafHomComplex.functor hcomm I ⋙
        T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
          (sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
            DerivedCategory.Q) := fun K L g hg => by
  have : QuasiIso g.unop := hg
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
    (quasiIso_supported_map_sheafTensor T _ (SheafHomComplex.quasiIso_supported_map _
      (SheafHomComplex.quasiIso_complexMap I hcomm g.unop)))

omit [PreservesFiniteLimits T.sheafTensorOnSheaves]
  [PreservesFiniteColimits T.sheafTensorOnSheaves] in
/-- The tensor products too take degreewise split sequences to short exact ones. -/
theorem shortExact_supported_tensor_hom
    (S₁ : ShortComplex (CochainComplex (SheafOfModules.{u} A) ℤ))
    (σ : ∀ p, (S₁.map (HomologicalComplex.eval _ _ p)).Splitting) :
    (S₁.op.map ((SheafHomComplex.functor hcomm I ⋙
      T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
        (sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ))).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p =>
    (((SheafHomComplex.splitting_map_op hcomm I S₁ σ p).map T.sheafTensorOnSheaves).map
      (sectionsSupportedInFunctor U)).shortExact

/-- A module vanishing on the open is a complex acyclic there. -/
theorem acyclic_supported_single {Z : TopCat.{u}}
    {A' : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}} {V : Opens Z}
    (N : SheafOfModules.{u} A') (hN : ∀ x ∈ V, IsZero ((stalkAb A' x).obj N)) :
    (((sectionsSupportedInFunctor V).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((CochainComplex.singleFunctor _ 0).obj N)).Acyclic := by
  have hΓ : IsZero (sectionsSupportedIn N V) := isZero_of_stalkAb _ fun x => by
    by_cases hx : x ∈ V
    · have := isIso_stalkAb_sectionsSupportedInι N hx
      exact (hN x hx).of_iso (asIso ((stalkAb _ x).map (sectionsSupportedInι N V)))
    · exact isZero_stalkAb_sectionsSupportedIn N hx
  exact HomologicalComplex.acyclic_of_isZero _ ((Functor.map_isZero
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0) hΓ).of_iso
      ((HomologicalComplex.singleMapHomologicalComplex (sectionsSupportedInFunctor V)
        (ComplexShape.up ℤ) 0).app N))

end Locus

section Comparison

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj A.obj}
  {K : Type u} [CommRing K] {α : CentralConstants K R} {γ : CentralConstants K A}
  (hT : T.HasConstants (α.pullback f) γ)
  {Q : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {φ₀ π₀ : A.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ π : A ⟶ E}
  (h : IsTensorPair γ.toRingHom γ.toRingHom φ₀ π₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)
  {I : CochainComplex (SheafOfModules.{u} E) ℤ}
  {J : CochainComplex (SheafOfModules.{u} (pairSheaf γ (α.pullback f))) ℤ}
  (b : ((secondTensor hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I ⟶ J)
  [HasDerivedCategory.{w} (SheafOfModules.{u} A)]
  [CochainComplex.IsKInjective
    (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)]
  [CochainComplex.IsKInjective (((SheafOfModules.restrictScalars
    (pairFirst γ (α.pullback f))).mapHomologicalComplex (ComplexShape.up ℤ)).obj J)]
  [PreservesFiniteLimits T.sheafTensorOnSheaves] [PreservesFiniteColimits T.sheafTensorOnSheaves]

/-- **The class of complexes at which the comparison is invertible over `U`** is triangulated,
closed under retracts, and has the free module on `U` and the modules vanishing there. -/
theorem exists_tensorHom_locus
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (inverseImageRing f R.obj))]
    [QuasiIso b] (U : Opens X) :
    ∃ P : ObjectProperty (DerivedCategory (SheafOfModules.{u} A)),
      P.IsClosedUnderIsomorphisms ∧ P.IsStableUnderRetracts ∧ P.IsTriangulated ∧
      (∀ N, (∀ x ∈ U, IsZero ((stalkAb A x).obj N)) →
        P ((DerivedCategory.singleFunctor _ 0).obj N)) ∧
      P ((DerivedCategory.singleFunctor _ 0).obj (freeOn A U)) ∧
      ∀ L, P (DerivedCategory.Q.obj L) ↔
        QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((tensorHomComparison @hT h hφ hπ I ≫
            SheafHomComplex.postcomp (pairFirst_mul_pairSecond γ (α.pullback f)) b).app
              (op L))) := by
  obtain ⟨P, h₁, h₂, h₃, hsingle, hQ⟩ := exists_quasiIso_locus.{w, w'}
    (tensorHomComparison @hT h hφ hπ I ≫
      SheafHomComplex.postcomp (pairFirst_mul_pairSecond γ (α.pullback f)) b)
    ((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ))
    (isInvertedBy_supported_tensor_hom _ I U T)
    (isInvertedBy_supported_hom (pairFirst_mul_pairSecond γ (α.pullback f)) J U)
    (shortExact_supported_tensor_hom _ I U T)
    (shortExact_supported_hom (pairFirst_mul_pairSecond γ (α.pullback f)) J U)
  refine ⟨P, h₁, h₂, h₃, fun N hN => hsingle _ N rfl ?_,
    hsingle (SheafHomComplex.generatorComplex A U 0) (freeOn A U) rfl
    (quasiIso_supported_tensorHomComparison_postcomp_generator @hT h hφ hπ b U
      (SheafHomComplex.quasiIso_restrictScalars (ψ := pairSecond γ (α.pullback f)) _ b)), hQ⟩
  exact HomologicalComplex.quasiIso_of_acyclic _
    (acyclic_supported_map_sheafTensor T _ (SheafHomComplex.acyclic_supported_complex
      (fun V => h.map_mul_comm hφ hπ V.unop) I _ (acyclic_supported_single N hN)))
    (SheafHomComplex.acyclic_supported_complex (pairFirst_mul_pairSecond γ (α.pullback f)) J _
      (acyclic_supported_single N hN))

end Comparison

section Coherent

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {Y : TopCat.{u}} {f : X.left.toTopCat ⟶ Y}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {α : CentralConstants k R}
  {T : RelativeBimodule (𝟙 X.left.toTopCat) (inverseImageRing f R.obj).obj
    (differentialOperatorSheaf X).obj}
  (hT : T.HasConstants (α.pullback f) (operatorConstants X))

omit [CharZero k] [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The tensor product on the second action over `D_X ⊗ D_X` is additive. -/
theorem additive_secondTensor_biOperators :
    (secondTensor hT (isTensorPair_biOperators X)
      (rfl : (firstFactor X).hom = firstFactorPresheaf X ≫ toBiOperatorSheaf X)
      (rfl : (secondFactor X).hom = secondFactorPresheaf X ≫ toBiOperatorSheaf X)).Additive :=
  IsTensorPair.liftFunctor_additive ..

attribute [local instance] additive_secondTensor_biOperators

variable
  {J : CochainComplex (SheafOfModules.{u} (pairSheaf (operatorConstants X) (α.pullback f))) ℤ}
  (b : ((secondTensor hT (isTensorPair_biOperators X)
      (rfl : (firstFactor X).hom = firstFactorPresheaf X ≫ toBiOperatorSheaf X)
      (rfl : (secondFactor X).hom =
        secondFactorPresheaf X ≫ toBiOperatorSheaf X)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (dualityResolution X) ⟶ J)
  [PreservesFiniteLimits T.sheafTensorOnSheaves] [PreservesFiniteColimits T.sheafTensorOnSheaves]
  [QuasiIso b]

/-- **`T ⊗ Hom(L, I_X) ⟶ Hom(L, J)` is a quasi-isomorphism for bounded coherent `L`.** -/
theorem quasiIso_tensorHomPostcomp_of_boundedCoherent [hJ : CochainComplex.IsKInjective
    (((SheafOfModules.restrictScalars (pairFirst (operatorConstants X)
      (α.pullback f))).mapHomologicalComplex (ComplexShape.up ℤ)).obj J)]
    (L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
    (hL : DerivedCategory.boundedHomologyIn IsCoherentDModule (DerivedCategory.Q.obj L)) :
    QuasiIso ((tensorHomComparison @hT (isTensorPair_biOperators X)
      (rfl : (firstFactor X).hom = firstFactorPresheaf X ≫ toBiOperatorSheaf X)
      (rfl : (secondFactor X).hom = secondFactorPresheaf X ≫ toBiOperatorSheaf X)
      (dualityResolution X) ≫ SheafHomComplex.postcomp
        (pairFirst_mul_pairSecond (operatorConstants X) (α.pullback f)) b).app (op L)) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (inverseImageRing f R.obj))
  have hI := isKInjective_firstFactor X (dualityResolution X)
  have : (IsCoherentDModule (X := X)).IsClosedUnderIsomorphisms := inferInstance
  obtain ⟨⟨⟨a, ha⟩, c, hc⟩, hH⟩ := hL
  refine quasiIso_of_forall_supported _ fun x => ?_
  obtain ⟨m, U, -, hxU, hU, ⟨co⟩⟩ := exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
  obtain ⟨P, _, _, _, hnull, hgen, hQ⟩ := @exists_tensorHom_locus.{w, u + 1, u} _ _ _ _ _ _ _ _ _
    _ @hT _ _ _ _ _ _ _ (isTensorPair_biOperators X)
    (rfl : (firstFactor X).hom = firstFactorPresheaf X ≫ toBiOperatorSheaf X)
    (rfl : (secondFactor X).hom = secondFactorPresheaf X ≫ toBiOperatorSheaf X)
    _ _ b _ (by exact hI) (by
      refine prop_obj_congr (P := fun K => CochainComplex.IsKInjective K)
        (P' := fun K => CochainComplex.IsKInjective K) hJ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl) _ _ _ _ U
  refine ⟨U, hxU, (hQ L).1 (DerivedCategory.prop_of_homology_mem P (IsCoherentDModule (X := X))
    (fun n M hM => ?_) _ a c fun i _ _ => hH i)⟩
  exact P.prop_of_iso (((DerivedCategory.singleFunctors _).shiftIso (-n) n 0 (by omega)).app M)
    (P.le_shift (-n) _ (prop_single_of_isCoherentDModule P hnull hgen hU co hM))

end Coherent

end LanglandsSatake

end
