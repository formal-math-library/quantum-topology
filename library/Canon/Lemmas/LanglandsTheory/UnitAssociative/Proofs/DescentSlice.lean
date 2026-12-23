import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.Proofs.SliceParams
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.Transport
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.InjectClassified
import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.PlusDescent
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceUniversal

/-!
# Universal arrows on a slice of chains with roots come from the chains

A universal arrow to pullback along a transport of chains with roots restricts to the slice under
a chain with roots.  When the slice of chains with roots has the D-modules of a gerbe of square
roots over the slice of chains and the sign of that gerbe fixes the source, the restriction is
pulled back from an arrow on the slice of chains universal to pullback from the points of the
algebra.

See more: Mirković and Vilonen (2007), Section 4; Gaitsgory and Rozenblyum, *A study in derived
algebraic geometry*, I.3, 2.2.

## Main results

* `LanglandsTheory.exists_descended_of_gerbeEquivalence`: descent along such a gerbe;
* `LanglandsTheory.exists_descended_slice`: an arrow restricted to a slice, descended;
* `LanglandsTheory.exists_descended_sliceArrow`: **the arrow of chains with roots, descended**.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry ClassicalLanglands
open DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat LanglandsStatement
open LanglandsSpectral
open DerivedGeometry.Prestack (sheafPullback sheafPullback_comp qcohHo schemeDeRham)
open scoped TensorProduct

namespace LanglandsTheory

/-- **Descent along a prestack with the D-modules of a gerbe**: an arrow universal to pullback
along a map through the gerbe, out of a D-module that the sign fixes, is pulled back from a
universal arrow on the prestack under the gerbe. -/
theorem exists_descended_of_gerbeEquivalence {k : Type u} [Field k] [CharZero k]
    {W W' : ClassicalPrestack k} {L : StackLine W}
    (Ψ : W'.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory)
    [(sheafPullback (deRhamMap Ψ)).IsEquivalence]
    [Quasicategory (Prestack.QCoh W'.deRham : SSet.{u + 1})]
    (hW : ∀ x : W.obj, IsReduced (W.p.obj x) → ∃ w : W.obj, Nonempty (w ⟶ x) ∧
      Algebra.FiniteType k (W.p.obj w) ∧ IsReduced (W.p.obj w))
    (z : W'.baseCenter) (hz : ∀ P, Ψ.map (z.1.app P) = (gerbeCentre L).1.app (Ψ.obj P))
    {φ : W'.deRham ⟶ W.deRham} (hφ : deRhamMap Ψ ≫ deRhamMap (squareRootGerbeProj L) = φ)
    {B : Prestack k} {π₀ : W.deRham ⟶ B} {π : W'.deRham ⟶ B} (hπ : π = φ ≫ π₀)
    {M : qcohHo.obj (op W'.deRham)} (hM : (W'.hoCentre z).app M = 𝟙 M)
    {N : qcohHo.obj (op B)} {θ : M ⟶ (sheafPullback π).obj N}
    (hθ : (sheafPullback π).IsUniversalArrowTo θ) :
    ∃ (M₀ : qcohHo.obj (op W.deRham)) (j : M ≅ (sheafPullback φ).obj M₀)
      (η₀ : M₀ ⟶ (sheafPullback π₀).obj N), (sheafPullback π₀).IsUniversalArrowTo η₀ ∧
        θ = j.hom ≫ (sheafPullback φ).map η₀ ≫ eqToHom (CategoryTheory.Functor.congr_obj
          ((congrArg sheafPullback hπ).trans (sheafPullback_comp φ π₀)) N).symm := by
  subst hφ hπ
  have := Prestack.quasicategory_qcoh (squareRootGerbe L).deRham
  let E := sheafPullback (deRhamMap Ψ)
  let p := deRhamMap (squareRootGerbeProj L)
  have eK : sheafPullback (p ≫ π₀) ⋙ E = 𝟭 _ ⋙ sheafPullback ((deRhamMap Ψ ≫ p) ≫ π₀) :=
    (sheafPullback_comp _ _).symm.trans (congrArg sheafPullback (Category.assoc _ _ _).symm)
  let e : E.obj (E.objPreimage M) ≅ M := E.objObjPreimageIso M
  obtain ⟨η₁, hη₁⟩ := E.map_surjective
    (e.hom ≫ θ ≫ eqToHom (CategoryTheory.Functor.congr_obj eK N).symm)
  have hu : (sheafPullback (p ≫ π₀)).IsUniversalArrowTo η₁ := by
    refine (Functor.IsUniversalArrowTo.map_equivalence_congr_iff eK η₁).1 ?_
    rw [hη₁]
    simpa using (Functor.IsUniversalArrowTo.precomp_iff e.hom θ).2 hθ
  have hc : ((squareRootGerbe L).hoCentre (gerbeCentre L)).app (E.objPreimage M) = 𝟙 _ := by
    refine E.map_injective ?_
    refine (sheafPullback_map_hoCentre_app Ψ z (gerbeCentre L) hz _).trans
      (Eq.trans ?_ (E.map_id _).symm)
    have h : e.hom ≫ (W'.hoCentre z).app M = (W'.hoCentre z).app (E.obj (E.objPreimage M)) ≫
        e.hom :=
      (W'.hoCentre z).naturality e.hom
    rw [hM, Category.comp_id] at h
    exact (cancel_mono e.hom).1 (h.symm.trans (Category.id_comp _).symm)
  obtain ⟨M₀, i, η₀, hη₀, he⟩ := exists_descended_universalArrow hW π₀ hu hc
  have hc' := (sheafPullback_comp (deRhamMap Ψ) p).symm
  refine ⟨M₀, e.symm ≪≫ E.mapIso i ≪≫ eqToIso (CategoryTheory.Functor.congr_obj hc' M₀), η₀, hη₀,
    ?_⟩
  have hθ' : θ = e.inv ≫ E.map η₁ ≫ eqToHom (CategoryTheory.Functor.congr_obj eK N) := by
    simp [hη₁]
  rw [hθ', he]
  simp [CategoryTheory.Functor.congr_hom hc'.symm η₀, E, p, eqToHom_map]

/-- **A universal arrow restricted to a slice, descended**: when the slice has the D-modules of a
gerbe of square roots whose sign fixes the source and its base has those of the target of `π`, the
restriction is pulled back from a universal arrow under the gerbe. -/
theorem exists_descended_slice {k : Type u} [Field k] [CharZero k] {W V Y : ClassicalPrestack k}
    {F : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
    (hF : Prestack.IsUniversallyLeftAdjointable (deRhamMap F)) (v : V.obj) {L : StackLine Y}
    (Ψ : (sliceTotal F v).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory)
    [(sheafPullback (deRhamMap Ψ)).IsEquivalence]
    [Quasicategory (Prestack.QCoh (sliceTotal F v).deRham : SSet.{u + 1})]
    (hY : ∀ x : Y.obj, _root_.IsReduced (Y.p.obj x) → ∃ y : Y.obj, Nonempty (y ⟶ x) ∧
      Algebra.FiniteType k (Y.p.obj y) ∧ _root_.IsReduced (Y.p.obj y))
    {B : Prestack k} {π : (sliceBase v).deRham ⟶ B} [(sheafPullback π).IsEquivalence]
    {φ : (sliceTotal F v).deRham ⟶ Y.deRham}
    (hφ : deRhamMap Ψ ≫ deRhamMap (squareRootGerbeProj L) = φ) {π₀ : Y.deRham ⟶ B}
    (hπ : deRhamMap (sliceMap F v) ≫ π = φ ≫ π₀)
    {M : qcohHo.obj (op W.deRham)} {N : qcohHo.obj (op V.deRham)}
    {η : M ⟶ (sheafPullback (deRhamMap F)).obj N}
    (hη : (sheafPullback (deRhamMap F)).IsUniversalArrowTo η)
    (z : (sliceTotal F v).baseCenter)
    (hz : ∀ P, Ψ.map (z.1.app P) = (gerbeCentre L).1.app (Ψ.obj P))
    (hM : ((sliceTotal F v).hoCentre z).app ((sheafPullback (deRhamMap (elementsProj W
      (F.toFunctor ⋙ coyoneda.obj (op v))))).obj M) = 𝟙 _) :
    ∃ (N' : qcohHo.obj (op B))
      (i : (sheafPullback (deRhamMap (elementsProj V (coyoneda.obj (op v))))).obj N ≅
        (sheafPullback π).obj N')
      (M₀ : qcohHo.obj (op Y.deRham))
      (j : (sheafPullback (deRhamMap (elementsProj W
          (F.toFunctor ⋙ coyoneda.obj (op v))))).obj M ≅ (sheafPullback φ).obj M₀)
      (η₀ : M₀ ⟶ (sheafPullback π₀).obj N'), (sheafPullback π₀).IsUniversalArrowTo η₀ ∧
        (sheafPullback (deRhamMap (elementsProj W
            (F.toFunctor ⋙ coyoneda.obj (op v))))).map η ≫
          eqToHom (CategoryTheory.Functor.congr_obj (Prestack.sheafPullback_square
            (deRhamMap_sliceMap_comp F v).symm) N) ≫
          (sheafPullback (deRhamMap (sliceMap F v))).map i.hom ≫
          eqToHom (CategoryTheory.Functor.congr_obj ((sheafPullback_comp _ _).symm.trans
            ((congrArg sheafPullback hπ).trans (sheafPullback_comp _ _))) N') =
          j.hom ≫ (sheafPullback φ).map η₀ := by
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let s := elementsProj V (coyoneda.obj (op v))
  let N₁ := (sheafPullback (deRhamMap s)).obj N
  let i : N₁ ≅ (sheafPullback π).obj ((sheafPullback π).objPreimage N₁) :=
    ((sheafPullback π).objObjPreimageIso N₁).symm
  have hk : (sheafPullback (deRhamMap (sliceMap F v))).IsUniversalArrowTo _ :=
    isKeptUniversal_of_isPullback_right hF
      (leftFibrations_points_deRhamMap s (leftFibrations_pointsMap_elementsProj _ _))
      (isPullback_points_deRhamMap (isPullback_pointsMap_sliceMap F v).flip
        (deRhamMap_sliceMap_comp F v).symm)
      (deRhamMap_sliceMap_comp F v).symm hη
  have hi : (sheafPullback π).IsUniversalArrowTo (M := N₁) i.hom := fun Z => by
    simpa [Iso.homCongr, Function.comp_def] using
      (i.symm.homCongr (Iso.refl ((sheafPullback π).obj Z))).bijective.comp
        ⟨(sheafPullback π).map_injective, (sheafPullback π).map_surjective⟩
  have hθ := Functor.IsUniversalArrowTo.of_comp (sheafPullback_comp _ π) hk hi
  obtain ⟨M₀, j, η₀, hη₀, he⟩ := exists_descended_of_gerbeEquivalence Ψ hY z hz hφ hπ hM hθ
  refine ⟨_, i, M₀, j, η₀, hη₀, ?_⟩
  simp only [Category.assoc] at he
  rw [← cancel_mono (eqToHom (CategoryTheory.Functor.congr_obj
    ((congrArg sheafPullback hπ).trans (sheafPullback_comp _ _))
    ((sheafPullback π).objPreimage N₁)).symm)]
  simpa [s, N₁] using he

open Hecke

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hinv : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ)
  (hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g)
  {ρ σ : FactorisationOperation.{u + 1}} (f : ρ ⟶ σ)

omit [CharZero k] in
/-- The projection of the slice of chains with roots factors through forgetting the roots. -/
theorem deRhamMap_sliceMap_comp_pointsDeRham (v : RootedFibre k H X σ) :
    deRhamMap (sliceMap (operationTransport (RootedChainPoint.toBase k H X) hR hR' f) v) ≫
        deRhamMap (sliceToPoints
          (V := operationFibre (RootedChainPoint.toBase k H X) hR hR' σ) v) ≫
        (functorDeRham k).map (coyonedaIsoSchemePoints v.1.chain.algebra).hom =
      deRhamMap (sliceForget hR hR' hC hC' f v) ≫
        classifiedProjection (sliceParams (chainBase k H X) hC hC' f (forgetObj v)) := by
  have key : ∀ {A B C D E : Prestack k} {a : A ⟶ B} {b : B ⟶ D} {a' : A ⟶ C} {b' : C ⟶ D}
      {g : D ⟶ E}, a ≫ b = a' ≫ b' → a ≫ b ≫ g = a' ≫ b' ≫ g := fun h => by
    rw [← Category.assoc, h, Category.assoc]
  refine key ((deRhamMap_comp' _ _).symm.trans
    ((congrArg deRhamMap (Hecke.sliceMap_comp_sliceToPoints hR @hR' hC @hC' f v)).trans ?_))
  have assoc : ∀ {A B C D : ClassicalPrestack k} (a : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
      (b : B.toBasedCategory ⥤ᵇ C.toBasedCategory) (c : C.toBasedCategory ⥤ᵇ D.toBasedCategory),
      deRhamMap ((a.comp b).comp c) = deRhamMap a ≫ deRhamMap (b.comp c) := fun a b c =>
    deRhamMap_comp' a (b.comp c)
  exact (assoc (sliceForget hR hR' hC hC' f v) _ _).trans (congrArg
    (fun F => deRhamMap (sliceForget hR hR' hC hC' f v) ≫ deRhamMap F)
    (sliceMap_comp_sliceToPoints_eq (chainBase k H X) hC @hC' f (forgetObj v)))

/-- The points of the algebra have the D-modules of the base of the slice. -/
theorem isEquivalence_pointsDeRham (v : RootedFibre k H X σ) :
    (sheafPullback (deRhamMap (sliceToPoints
        (V := operationFibre (RootedChainPoint.toBase k H X) hR hR' σ) v) ≫
      (functorDeRham k).map
        (coyonedaIsoSchemePoints v.1.chain.algebra).hom)).IsEquivalence := by
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have key : ∀ {A B C : Prestack k} (a : A ⟶ B) (b : B ⟶ C), (sheafPullback a).IsEquivalence →
      (sheafPullback b).IsEquivalence → (sheafPullback (a ≫ b)).IsEquivalence :=
    fun a b _ _ => by
      rw [sheafPullback_comp]
      infer_instance
  exact key _ _ (isPointwiseEquivalence_deRhamMap_sliceToPoints
    (V := operationFibre (RootedChainPoint.toBase k H X) hR hR' σ) v).isEquivalence_qcohHo_map
    (@Prestack.isEquivalence_sheafPullback_of_isIso _ _ _ _ _ _
      ((functorDeRham k).mapIso (coyonedaIsoSchemePoints v.1.chain.algebra)).isIso_hom)

include hinv hpush in
/-- **A universal arrow of chains with roots, restricted to a slice and descended to the chains**
over the points of the algebra of the chain.  The sign is an element of the centre of the slice
over `-1` of the gerbe of the run. -/
theorem exists_descended_sliceArrow (v : RootedFibre k H X σ) (D : RootSet ρ)
    [(sheafPullback (deRhamMap
      ((sliceRoots hinv hpush hR hR' hC hC' f v).toGerbe D))).IsEquivalence]
    [Quasicategory (Prestack.QCoh (sliceTotal (operationTransport (RootedChainPoint.toBase k H X)
      hR hR' f) v).deRham : SSet.{u + 1})]
    (hW : ∀ x : (sliceTotal (operationTransport (chainBase k H X) hC hC' f) (forgetObj v)).obj,
      _root_.IsReduced x.1.1.algebra →
        ∃ y : (sliceTotal (operationTransport (chainBase k H X) hC hC' f) (forgetObj v)).obj,
          Nonempty (y ⟶ x) ∧ Algebra.FiniteType k y.1.1.algebra ∧ _root_.IsReduced y.1.1.algebra)
    (hF : Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (operationTransport (RootedChainPoint.toBase k H X) hR hR' f)))
    {M : qcohHo.obj (op (deRham (operationFibre (RootedChainPoint.toBase k H X) hR hR' ρ)))}
    {N : qcohHo.obj (op (deRham (operationFibre (RootedChainPoint.toBase k H X) hR hR' σ)))}
    {η : M ⟶ (sheafPullback (deRhamMap (operationTransport (RootedChainPoint.toBase k H X)
      hR hR' f))).obj N}
    (hη : (sheafPullback (deRhamMap (operationTransport (RootedChainPoint.toBase k H X)
      hR hR' f))).IsUniversalArrowTo η)
    (z : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR' f) v).baseCenter)
    (hz : ∀ P, ((sliceRoots hinv hpush hR hR' hC hC' f v).toGerbe D).map (z.1.app P) =
      (gerbeCentre (runLineOn hinv hpush hC hC' f (forgetObj v) D)).1.app
        (((sliceRoots hinv hpush hR hR' hC hC' f v).toGerbe D).obj P))
    (hM : ((sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR' f) v).hoCentre
        z).app ((sheafPullback (deRhamMap (elementsProj
          (operationFibre (RootedChainPoint.toBase k H X) hR hR' ρ)
          ((operationTransport (RootedChainPoint.toBase k H X) hR hR' f).toFunctor ⋙
            coyoneda.obj (op v))))).obj M) = 𝟙 _) :
    let T := operationTransport (RootedChainPoint.toBase k H X) hR hR' f
    let t := deRhamMap (elementsProj (operationFibre (RootedChainPoint.toBase k H X) hR hR' ρ)
      (T.toFunctor ⋙ coyoneda.obj (op v)))
    let s := deRhamMap (elementsProj (operationFibre (RootedChainPoint.toBase k H X) hR hR' σ)
      (coyoneda.obj (op v)))
    let π := deRhamMap (sliceToPoints
      (V := operationFibre (RootedChainPoint.toBase k H X) hR hR' σ) v) ≫
        (functorDeRham k).map (coyonedaIsoSchemePoints v.1.chain.algebra).hom
    let φ := deRhamMap (sliceForget hR hR' hC hC' f v)
    let π₀ := classifiedProjection (sliceParams (chainBase k H X) hC hC' f (forgetObj v))
    ∃ (N' : qcohHo.obj (op ((schemeDeRham k).obj
        ((algSpec (CommRingCat.of k)).obj (op v.1.chain.algebra)))))
      (i : (sheafPullback s).obj N ≅ (sheafPullback π).obj N')
      (M₀ : qcohHo.obj
        (op (sliceTotal (operationTransport (chainBase k H X) hC hC' f) (forgetObj v)).deRham))
      (j : (sheafPullback t).obj M ≅ (sheafPullback φ).obj M₀)
      (η₀ : M₀ ⟶ (sheafPullback π₀).obj N'), (sheafPullback π₀).IsUniversalArrowTo η₀ ∧
        (sheafPullback t).map η ≫
          eqToHom (CategoryTheory.Functor.congr_obj (Prestack.sheafPullback_square
            (deRhamMap_sliceMap_comp T v).symm) N) ≫
          (sheafPullback (deRhamMap (sliceMap T v))).map i.hom ≫
          eqToHom (CategoryTheory.Functor.congr_obj
            ((sheafPullback_comp (deRhamMap (sliceMap T v)) π).symm.trans
              ((congrArg sheafPullback
                (deRhamMap_sliceMap_comp_pointsDeRham hR @hR' hC @hC' f v)).trans
                  (sheafPullback_comp φ π₀))) N') =
          j.hom ≫ (sheafPullback φ).map η₀ := by
  have := isEquivalence_pointsDeRham hR @hR' v
  exact exists_descended_slice hF v ((sliceRoots hinv hpush hR hR' hC hC' f v).toGerbe D) hW
    (deRhamMap_comp' _ _).symm (deRhamMap_sliceMap_comp_pointsDeRham hR @hR' hC @hC' f v) hη z hz hM

end LanglandsTheory

end
