import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.PairSimplices
import Canon.Lemmas.LanglandsStatement.Whittaker.ClassesFamily
import Canon.Lemmas.LanglandsStatement.Whittaker.PairInverse

/-!
# Comparison of a sheaf on the line with a family of modules

A homotopy between a sheaf on the de Rham prestack of the line, at a family of semifree algebras
with classes, and a family of modules over these algebras compares their classes of degree zero.

## Main definitions and results

* `LanglandsStatement.elementsFunctor`: a family of semifree algebras with classes;
* `LanglandsStatement.exists_classes_comparison`: the comparison.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open DerivedGeometry CommDGAlgCat

namespace LanglandsStatement

variable {C : Type (u + 1)} [Category.{u} C]

section

variable {D : Type (u + 1)} [Category.{u} D] {G : D ⥤ Type u} {B : C ⥤ D}

/-- A functor to a category of elements, with its values in the base. -/
@[simps] def elementsFunctor (x : ∀ z, G.obj (B.obj z))
    (hx : ∀ {z w : C} (f : z ⟶ w), G.map (B.map f) (x z) = x w) : C ⥤ G.Elements where
  obj z := ⟨B.obj z, x z⟩
  map f := CategoryOfElements.homMk _ _ (B.map f) (hx f)
  map_id _ := CategoryOfElements.ext _ _ _ (B.map_id _)
  map_comp _ _ := CategoryOfElements.ext _ _ _ (B.map_comp _ _)

/-- Every functor to a category of elements is one of these. -/
theorem exists_eq_elementsFunctor (F : C ⥤ G.Elements) (hF : F ⋙ CategoryOfElements.π G = B) :
    ∃ (x : ∀ z, G.obj (B.obj z))
      (hx : ∀ {z w : C} (f : z ⟶ w), G.map (B.map f) (x z) = x w), F = elementsFunctor x hx := by
  subst hF
  exact ⟨fun z => (F.obj z).2, fun f => (F.map f).2, rfl⟩

end

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
  {D : Type (u + 1)} [Category.{u} D] {i : C ⥤ D} {P : D ⥤ SemifreePair k}
  {x : ∀ z, (semifreeClasses k).obj (P.obj (i.obj z)).alg}
  {hx : ∀ {z w : C} (f : z ⟶ w),
    (semifreeClasses k).map ((i ⋙ P ⋙ SemifreePair.toAlgebraForms k).map f) (x z) = x w}
  {H : nerve C ⊗ Δ[1] ⟶ moduleFamily k}

/-- **A sheaf on the line compared with a family of modules**: a homotopy between them gives natural
isomorphisms of the classes of degree zero. -/
theorem exists_classes_comparison
    (hH₀ : ι₀ ≫ H = nerveMap (elementsFunctor (B := i ⋙ P ⋙ SemifreePair.toAlgebraForms k) x hx) ≫
      classesFamily e)
    (hH₁ : ι₁ ≫ H = nerveMap i ≫ nerveMap P ≫ SemifreePair.toFamily k)
    (hN : H ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1))
    (hA : H ≫ moduleFamilyToAlgebra k = fst _ _ ≫
      nerveMap (i ⋙ P ⋙ SemifreePair.toAlgebraForms k) ≫ CoherentNerve.ofNerve _)
    (hI : IsInvertibleTransformation H) :
    ∃ T : ∀ z, (classesPair e ⟨(P.obj (i.obj z)).alg, x z⟩).module.toDGModule.homology 0 →ₗ[
        (P.obj (i.obj z)).alg.1.zeroHomology] (P.obj (i.obj z)).module.toDGModule.homology 0,
      (∀ z, Function.Bijective (T z)) ∧ ∀ {z w : C} (f : z ⟶ w) (c),
        T w (classesPush e
          ((elementsFunctor (B := i ⋙ P ⋙ SemifreePair.toAlgebraForms k) x hx).map f) c) =
            SemifreePair.pushClass (P.map (i.map f)) (T z c) := by
  have key (z : C) : ∃ t : classesPair e ⟨(P.obj (i.obj z)).alg, x z⟩ ⟶ P.obj (i.obj z),
      SemifreePair.edge t = SSet.yonedaEquiv (lift (const (nerveEquiv.symm z)) (𝟙 Δ[1]) ≫ H) ∧
        (∀ a, zeroHomologyMap (SemifreePair.algMap t) a = a) ∧
        Function.Bijective (SemifreePair.pushClass t) := by
    let v : (nerve C) _⦋0⦌ := nerveEquiv.symm z
    let L : (Δ[1] : SSet.{u + 1}) ⟶ moduleFamily k := lift (const v) (𝟙 Δ[1]) ≫ H
    have hL : L ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
      rw [Category.assoc, hN, SSet.comp_const]
    let ε : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
    have hc : SSet.yonedaEquiv L = L.app _ ε :=
      (congrArg SSet.yonedaEquiv (Category.id_comp L).symm).trans (SSet.yonedaEquiv_comp _ _)
    obtain ⟨t, ht⟩ := SemifreePair.exists_edgeMap L hL ε
      (X := classesPair e ⟨(P.obj (i.obj z)).alg, x z⟩) (Y := P.obj (i.obj z))
      (by
        refine Eq.trans (congrArg tupleOf ?_) (tupleOf_classesFamily e _)
        refine (SSet.δ_naturality_apply L 1 ε).trans ((congrArg _ hc.symm).trans
          ((δ_one_component H v).trans ((ConcreteCategory.congr_hom
            (NatTrans.congr_app hH₀ (op ⦋0⦌)) v).trans ?_)))
        exact congrArg ((classesFamily e).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
      (by
        refine Eq.trans (congrArg tupleOf ((SSet.δ_naturality_apply L 0 ε).trans
          ((congrArg _ hc.symm).trans ((δ_zero_component H v).trans (ConcreteCategory.congr_hom
            (NatTrans.congr_app hH₁ (op ⦋0⦌)) v))))) rfl)
    have ht' : SemifreePair.edge t = SSet.yonedaEquiv L := ht.trans hc.symm
    have := quasicategory_moduleFamily (k := k)
    obtain ⟨s, -, hst, hts⟩ := SemifreePair.exists_inverse t
      (ht' ▸ (isInvertibleEdge_iff_edge _).1 (hI v))
    refine ⟨t, ht', fun a => ?_, Function.bijective_iff_has_inverse.2
      ⟨SemifreePair.pushClass s, hst, hts⟩⟩
    let X : (semifreeAlgebras k).Obj := (P.obj (i.obj z)).alg
    have hid : underlyingAlgMap (𝟙 X) = 𝟙 X.1 :=
      (congrArg underlyingAlgMap homOfMap_id.symm).trans (underlyingAlgMap_homOfMap _)
    have halg : SemifreePair.algMap t = underlyingAlgMap (𝟙 X) := by
      refine SemifreePair.algMap_eq_of_edge t ?_
      refine Eq.trans ?_ (algebraEdge_underlyingAlgMap (𝟙 X)).symm
      refine (congrArg _ ht').trans ((SSet.yonedaEquiv_comp L _).symm.trans ?_)
      have hLA : L ≫ moduleFamilyToAlgebra k =
          SSet.const ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌)
            (nerveEquiv.symm X)) := by
        refine (Category.assoc _ _ _).trans ((congrArg (lift _ _ ≫ ·) hA).trans ?_)
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (lift_fst _ _)).trans ?_)
        refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
        exact congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
          (ComposableArrows.ext₀ rfl)
      refine (congrArg SSet.yonedaEquiv hLA).trans ((SSet.yonedaEquiv_const_one _).trans ?_)
      refine (SSet.σ_naturality_apply _ 0 _).symm.trans ?_
      exact congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
        (Edge.ext_iff.1 (nerve.edgeMk_id X)).symm
    refine (congrArg (fun φ => zeroHomologyMap φ a) (halg.trans hid)).trans ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    rfl
  choose t ht ha hb using key
  refine ⟨fun z =>
    { toFun := SemifreePair.pushClass (t z)
      map_add' := map_add _
      map_smul' := fun c v => ((SemifreePair.pushClass (t z)).map_smulₛₗ c v).trans
        (congrArg (· • SemifreePair.pushClass (t z) v) (ha z c)) }, hb, fun {z w} f c => ?_⟩
  refine SemifreePair.pushClass_naturality hN f ?_ ?_ (ht z) (ht w) c
  · refine (edge_classesEdge e _).trans (Eq.trans ?_
      (ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ (op ⦋1⦌)) _).symm)
    exact congrArg ((classesFamily e).app (op ⦋1⦌)) (nerveMap_app_mk₁ _ f).symm
  · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ (op ⦋1⦌)) _).symm
    exact congrArg ((SemifreePair.toFamily k).app (op ⦋1⦌)) (nerveMap_app_mk₁ (i ⋙ P) f).symm

end LanglandsStatement

end
