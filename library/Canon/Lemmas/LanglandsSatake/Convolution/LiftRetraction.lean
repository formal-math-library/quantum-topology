import Mathlib.Tactic.Clean
import Mathlib.Util.TermReduce
import Canon.Lemmas.LanglandsSatake.Convolution.ExchangeRetraction
import Canon.Lemmas.LanglandsSatake.Convolution.GraphChartCover
import Canon.Lemmas.LanglandsSatake.Convolution.LiftFullFaithful
import Canon.Lemmas.LanglandsSatake.Convolution.ProductImageInvariance
import Canon.Lemmas.LanglandsSatake.Convolution.SupportedExchange
import Canon.Lemmas.LanglandsSatake.Exact.LiftRightInvariance
import Canon.Lemmas.LanglandsSatake.FibreDescentDirectImage
import Canon.Lemmas.LanglandsSatake.Graph.JetTorsorCover
import Canon.Lemmas.LanglandsStatement.Satake.AmbientProjection

/-!
# The direct image to the lattices undoes the lift to graphs

The graphs of the loops of level `N` are a torsor of the jets over their lattices.  So the sections
with support of the inverse image of the direct image of a lift are its direct image from the
product with the jets, and the cohomology in degree `-d` of the direct image to the lattices of a
lift is the module lifted, naturally.

## Main results

* `LanglandsSatake.nonempty_retraction_graphLift`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace LanglandsSatake

attribute [local instance] zariskiTopologyPoints

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) (a N : ℕ)

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- The lattices of the loop graphs are in the closure of the points of the bounded loops. -/
theorem graphLattice_mem_closure_of_mem_loopGraphLocus {x : (graphAmbient ρ a (a + N)).left}
    (hx : x ∈ loopGraphLocus ρ a N) :
    (graphLattice ρ a (a + N)).left x ∈
      closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}) := by
  refine closure_mono ?_ (image_closure_subset_closure_image
    (graphLattice ρ a (a + N)).left.continuous ⟨x, hx, rfl⟩)
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  exact ⟨g.1, g.2, (graphLattice_graphPoint_closedPoint ρ g.2).symm⟩

/-- The holonomic modules of level `N` on the window of level `a + N`. -/
abbrev levelModules : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf
    (ρ.latticeAmbient (a + N) k))) := fun A =>
  haveI := ρ.smooth_latticeAmbient (a + N) k
  IsHolonomicDModule A ∧ IsZeroOn A
    ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩

/-- A retraction on a class of objects restricts to a smaller class. -/
def restrictRetractionIso {C D : Type*} [Category* C] [Category* D] {P Q : ObjectProperty C}
    (h : Q ≤ P) (F : C ⥤ D) (G : D ⥤ C) (e : P.ι ⋙ F ⋙ G ≅ P.ι) : Q.ι ⋙ F ⋙ G ≅ Q.ι :=
  Functor.isoWhiskerLeft (ObjectProperty.ιOfLE h) e

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- They are closed under isomorphisms. -/
theorem isClosedUnderIsomorphisms_levelModules :
    (levelModules ρ a N).IsClosedUnderIsomorphisms :=
  ⟨fun e h => haveI := ρ.smooth_latticeAmbient (a + N) k
    ⟨IsHolonomicDModule.prop_of_iso e h.1, h.2.of_iso e⟩⟩

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The lift to graphs is the lift by sections with support. -/
theorem graphLift_eq_sectionsLift (hZ : smoothSeparated k (graphAmbient ρ a (a + N)))
    (hB : smoothSeparated k (ρ.latticeAmbient (a + N) k)) :
    letI : ∀ T : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
      fun _ => HasDerivedCategory.standard _
    graphLift ρ a (a + N) = sectionsLift (Z := ⟨_, hZ⟩) (B := ⟨_, hB⟩) (graphLocus ρ a (a + N))
      (jetsDimension k H (2 * a)) (latticeHom ρ hZ hB) := rfl

include hG P in
/-- The lift by sections with support is fully faithful on the modules of level `N`. -/
theorem bijective_sectionsLift_map (hZ : smoothSeparated k (graphAmbient ρ a (a + N)))
    (hB : smoothSeparated k (ρ.latticeAmbient (a + N) k)) :
    letI : ∀ T : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
      fun _ => HasDerivedCategory.standard _
    ∀ {A A'}, levelModules ρ a N A → levelModules ρ a N A' →
      Function.Bijective fun g : A ⟶ A' => (sectionsLift (Z := ⟨_, hZ⟩) (B := ⟨_, hB⟩)
        (graphLocus ρ a (a + N)) (jetsDimension k H (2 * a)) (latticeHom ρ hZ hB)).map g := by
  intro A A' hA hA'
  rw [← graphLift_eq_sectionsLift ρ a N hZ hB]
  exact bijective_graphLift_map hG P ρ hA hA'

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A vanishing of sections with support, read on varieties. -/
theorem isZero_homology_sections_of_eq
    [∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T))]
    {Z B : SmoothVariety k} (q : Z ⟶ B) {U V : Over (Spec (CommRingCat.of k))} (f : U ⟶ V)
    [Smooth U.hom] [Smooth V.hom] [QuasiCompact U.hom] [Smooth Z.obj.hom] [Smooth B.obj.hom]
    [QuasiCompact Z.obj.hom] (hU : Z.obj = U) (hV : B.obj = V) (hf : HEq q.hom f)
    {E : Closeds Z.obj.left.toTopCat} {E' : Closeds U.left.toTopCat} (hE : HEq E E') (n : ℤ)
    {A : SheafOfModules.{u} (differentialOperatorSheaf B.obj)}
    {A' : SheafOfModules.{u} (differentialOperatorSheaf V)} (hA : HEq A A')
    (h : IsZero ((homologyFunctor _ n).obj ((derivedSupportedSections E' _).obj
        ((shriekPullback f).obj ((singleFunctor _ 0).obj A'))))) :
    IsZero ((homologyFunctor _ n).obj
      ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj
        ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj A)))) := by
  subst hU hV
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hE
  obtain rfl := eq_of_heq hA
  exact h

include hG P in
/-- **The direct image to the lattices undoes the lift on all modules of level `N`.** -/
theorem nonempty_retraction_graphLift_levelModules :
    letI : ∀ T : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
      fun _ => HasDerivedCategory.standard _
    Nonempty ((levelModules ρ a N).ι ⋙ graphLift ρ a (a + N) ⋙ singleFunctor _ 0 ⋙
        directImage (graphLattice ρ a (a + N)) ⋙
          homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf
            (ρ.latticeAmbient (a + N) k))) (-(jetsDimension k H (2 * a) : ℤ)) ≅
      (levelModules ρ a N).ι) := zeta% clean% by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  have hP : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs hP
  have : Algebra.Smooth k H := hG.1
  have := JetAlgebra.smooth k H (2 * a)
  have hJ : smoothSeparated k (affineJetScheme k H (2 * a)) :=
    smoothSeparated_baseOver (k := k) (JetAlgebra k H (2 * a))
  have hZ := smoothSeparated_graphAmbient ρ a (a + N)
  have hB := smoothSeparated_latticeAmbient ρ (a + N)
  have hW := smoothSeparated_prod hZ hJ
  let Z : SmoothVariety k := ⟨_, hZ⟩
  let B : SmoothVariety k := ⟨_, hB⟩
  let W : SmoothVariety k := ⟨_, hW⟩
  let f : W ⟶ Z := ObjectProperty.homMk prod.fst
  let g : W ⟶ Z := ObjectProperty.homMk (rightJetAction ρ a (a + N))
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (affineJetScheme k H (2 * a)).hom :=
    smoothOfRelativeDimension_jets hG (2 * a)
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (toSchemeHom f) :=
    smoothOfRelativeDimension_prod_fst a (jetsDimension k H (2 * a)) _
  have := isClosedUnderIsomorphisms_levelModules ρ a N
  have := Z.property.1
  have := B.property.1
  -- the torsor
  obtain ⟨γ, hγf, hγg, hγ, hcover⟩ := exists_jetTorsor hG P ρ hZ hB hW f g rfl rfl
  have hsq : g ≫ latticeHom ρ hZ hB = f ≫ latticeHom ρ hZ hB := ObjectProperty.hom_ext _
    (rightJetAction_graphLattice (ρ := ρ) (a := a) (a + N))
  have hD : toSchemeHom g ⁻¹ᵁ (graphLocus ρ a (a + N)).compl =
      toSchemeHom f ⁻¹ᵁ (graphLocus ρ a (a + N)).compl := Opens.ext <| Set.ext fun p =>
    not_congr (rightJetAction_mem_graphLocus_iff ρ (Nat.le_add_right a N) hJ p)
  have hmem : ∀ z, z ∉ (graphLocus ρ a (a + N)).compl → z ∈ loopGraphLocus ρ a N := fun z hz =>
    (coe_graphLocus ρ a N).subset (not_not.1 hz)
  obtain ⟨ex⟩ := nonempty_supportedExchange_hol I (U := (graphLocus ρ a (a + N)).compl)
    (isPullback_pullbackVariety (latticeHom ρ hZ hB) (latticeHom ρ hZ hB))
    hγf hγg hsq hD fun p => by
      by_cases hp : p ∈ toSchemeHom (pullbackSnd (latticeHom ρ hZ hB) (latticeHom ρ hZ hB)) ⁻¹ᵁ
            (graphLocus ρ a (a + N)).compl ⊔
          toSchemeHom (pullbackFst (latticeHom ρ hZ hB) (latticeHom ρ hZ hB)) ⁻¹ᵁ
            (graphLocus ρ a (a + N)).compl
      · exact Or.inl hp
      · exact Or.inr (hcover p (hmem _ fun h => hp (Or.inl h)) (hmem _ fun h => hp (Or.inr h)))
  -- descent along the jets
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := JetAlgebra.isDomain_of_smooth k H (2 * a)
  have := W.property.1
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * a))
      (prod.fst : graphAmbient ρ a (a + N) ⨯ affineJetScheme k H (2 * a) ⟶ _).left :=
    ‹SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (toSchemeHom f)›
  have hdesc := nonempty_lowest_directImage_transferPullback_iso
    (prod.fst : graphAmbient ρ a (a + N) ⨯ affineJetScheme k H (2 * a) ⟶ _)
    (jetsDimension k H (2 * a))
    (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * a))
    (prod.snd : _ ⟶ affineJetScheme k H (2 * a)).left (isPullback_prod_left _ _)
  rw [graphLift_eq_sectionsLift ρ a N hZ hB]
  -- the varieties are spelled out: through the local definitions the kernel check is ten times
  -- slower
  refine nonempty_retraction_of_exchange (Z := ⟨_, hZ⟩) (B := ⟨_, hB⟩) (W := W) I
    (graphLocus ρ a (a + N)) (graphLocus ρ a (a + N)).compl rfl (jetsDimension k H (2 * a))
    (latticeHom ρ hZ hB) f
    (levelModules ρ a N)
    (fun A hA => ⟨isHolonomicDModule_of_isZero (X := B) hA, fun V _ => ?_⟩) (fun A hA => hA.1)
    (fun A hA i hi => isZero_homology_sections_of_eq (Z := ⟨_, hZ⟩) (B := ⟨_, hB⟩)
      (latticeHom ρ hZ hB) (graphLattice ρ a (a + N)) rfl rfl HEq.rfl HEq.rfl i HEq.rfl
      (isZero_homology_graphSections hG P ρ hA.1 hA.2 hi))
    (bijective_sectionsLift_map hG P ρ a N hZ hB) (fun K hK i => ?_) ⟨ex⟩ hdesc
  · exact subsingleton_of_forall_eq 0 fun s =>
      congrArg (fun φ : A ⟶ A => (φ.val.app (Opposite.op V)).hom s) (hA.eq_of_src (𝟙 A) 0)
  · let V : B.obj.left.Opens := ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩
    have hle : toSchemeHom (latticeHom ρ hZ hB) ⁻¹ᵁ V ≤ (graphLocus ρ a (a + N)).compl :=
      fun p hp hp' => hp
        (graphLattice_mem_closure_of_mem_loopGraphLocus ρ a N ((coe_graphLocus ρ a N).subset hp'))
    exact ⟨((hP.holPush (latticeHom ρ hZ hB)).obj K).property.2 i,
      isZeroOn_homology_directImage I (latticeHom ρ hZ hB) K
        (I.operations.vanishesOn_mono hle hK) i⟩

include hG P in
/-- **The direct image to the lattices undoes the lift**, naturally, on any class of holonomic
modules of level `N`. -/
theorem nonempty_retraction_graphLift
    {Q : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf
      (ρ.latticeAmbient (a + N) k)))}
    (hQ : ∀ A, Q A → IsHolonomicDModule A ∧ IsZeroOn A
      ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
        isClosed_closure.isOpen_compl⟩) :
    letI : ∀ T : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
      fun _ => HasDerivedCategory.standard _
    Nonempty (Q.ι ⋙ graphLift ρ a (a + N) ⋙ singleFunctor _ 0 ⋙
        directImage (graphLattice ρ a (a + N)) ⋙
          homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf
            (ρ.latticeAmbient (a + N) k))) (-(jetsDimension k H (2 * a) : ℤ)) ≅
      Q.ι) := by
  have h : Q ≤ levelModules ρ a N := hQ
  exact (nonempty_retraction_graphLift_levelModules hG P ρ a N).map fun e =>
    restrictRetractionIso h _ _ e

end LanglandsSatake

end
