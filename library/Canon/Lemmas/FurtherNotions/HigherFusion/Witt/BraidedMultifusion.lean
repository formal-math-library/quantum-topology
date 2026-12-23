import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.ForgetIdentification
import Canon.Lemmas.ShortProofs.WittVertices.Comparison

/-!
# The objects of the Morita 4-category

The simplices on one object of the 4-groupoid of objects of the Morita 4-category are the braided
multifusion categories: taking endomorphisms of the unit has a left adjoint, the delooping, so it is
a weak equivalence to the space of braided multifusion categories and braided equivalences.

## Main definitions

* `FurtherNotions.MugerFibre.BraidedMultifusion k`: braided multifusion categories and their braided
  equivalences.
* `FurtherNotions.MugerFibre.endUnit k`: the endomorphisms of the unit.

## Main results

* `FurtherNotions.MugerFibre.isMoritaSimplex_positiveGray`: deloopings are simplices.
* `FurtherNotions.MugerFibre.isWeakEquivalence_endUnit`: simplices on one object are braided multifusion
  categories.
-/

universe w u

open CategoryTheory Bicategory MonoidalCategory HigherFusion TensorCat
open ShortProofs.HigherFusion.WittVertices

namespace FurtherNotions.MugerFibre

section Delooping

variable (k : Type w) [Field k] (C : Type u) [Category.{u} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [IsMultifusion k C] [BraidedCategory C]

/-- The delooping of a braided multifusion category is a simplex of the Morita 4-category. -/
theorem isMoritaSimplex_positiveGray : IsMoritaSimplex (positiveGray C k) := by
  have := isMultifusion_positiveWord C k
  have hB (i : Fin 1) : IsMultifusion k ((positiveGray C k).EndUnit i) := by
    have : (positiveToEndUnit k C i).IsEquivalence :=
      inferInstanceAs (𝟭 (PositiveWord C)).IsEquivalence
    have : (positiveToEndUnit k C i).asEquivalence.functor.Monoidal :=
      (inferInstance : (positiveToEndUnit k C i).Monoidal)
    have : (positiveToEndUnit k C i).asEquivalence.functor.Additive :=
      inferInstanceAs (𝟭 (PositiveWord C)).Additive
    have : (positiveToEndUnit k C i).asEquivalence.functor.Linear k :=
      inferInstanceAs ((𝟭 (PositiveWord C)).Linear k)
    exact IsMultifusion.of_equivalence k (positiveToEndUnit k C i).asEquivalence
  have h1 {i : Fin 1} (a b : (positiveGray C k).hom i i) : ∃ (p : a ⟶ b) (q : b ⟶ a)
      (η : 𝟙 a ⟶ p ≫ q) (θ : p ≫ q ⟶ 𝟙 a), η ≫ θ = 𝟙 _ :=
    ⟨𝟙 a, 𝟙 a, (Bicategory.leftUnitor (𝟙 a)).inv, (Bicategory.leftUnitor (𝟙 a)).hom,
      Iso.inv_hom_id _⟩
  refine ⟨fun i a => ⟨1, fun _ => PUnit.unit, fun _ => 𝟙 a, fun _ => 𝟙 a,
    fun _ => (Bicategory.leftUnitor (𝟙 a)).inv, fun _ => (Bicategory.leftUnitor (𝟙 a)).hom, ?_⟩,
    fun _ _ => ⟨⟨⟩⟩, fun _ _ => isFiniteSemisimple_positiveWord C k,
    fun f => hasAdjoints_positive C k f, hasDuals_positive C k, fun {i j} x => ?_,
    fun {i j} x => ?_⟩
  · exact (Fin.sum_univ_one _).trans (Iso.inv_hom_id _)
  · obtain rfl : i = j := Subsingleton.elim _ _
    exact FurtherNotions.WittBimodule.centralLeft_of_condensates (y := x) (hB i)
      (h1 (i := i) _ _) (h1 (i := i) _ _)
  · obtain rfl : i = j := Subsingleton.elim _ _
    exact FurtherNotions.WittBimodule.centralLeft_of_condensates
      (D := FurtherProofs.GrayCategories.reverse (positiveGray C k)) (i := i) (j := i) (x := x)
      (y := x) (hB i) (h1 (i := i) _ _) (h1 (i := i) _ _)

end Delooping

/-! ### Braided multifusion categories -/

/-- Braided multifusion categories. -/
structure BraidedMultifusion (k : Type 1) [Field k] where
  /-- The objects of the category. -/
  carrier : Type 1
  /-- The category. -/
  [category : Category.{1} carrier]
  /-- Addition of morphisms. -/
  [preadditive : Preadditive carrier]
  /-- Scalar multiplication of morphisms. -/
  [linear : Linear k carrier]
  /-- The tensor product. -/
  [monoidal : MonoidalCategory carrier]
  /-- The braiding. -/
  [braidedCategory : BraidedCategory carrier]
  /-- It is a multifusion category. -/
  isMultifusion : IsMultifusion k carrier

namespace BraidedMultifusion

variable {k : Type 1} [Field k]

instance (A : BraidedMultifusion k) : Category.{1} A.carrier := A.category

instance (A : BraidedMultifusion k) : Preadditive A.carrier := A.preadditive

instance (A : BraidedMultifusion k) : Linear k A.carrier := A.linear

instance (A : BraidedMultifusion k) : MonoidalCategory A.carrier := A.monoidal

instance (A : BraidedMultifusion k) : BraidedCategory A.carrier := A.braidedCategory

instance (A : BraidedMultifusion k) : IsMultifusion k A.carrier := A.isMultifusion

noncomputable instance (A : BraidedMultifusion k) : RightRigidCategory A.carrier :=
  (IsMultitensor.rigid (k := k) (C := A.carrier)).some.toRightRigidCategory

/-- Braided linear equivalences. -/
structure Hom (A B : BraidedMultifusion k) where
  /-- The functor. -/
  functor : A.carrier ⥤ B.carrier
  /-- It is braided. -/
  [braided : functor.Braided]
  /-- It is linear. -/
  [additive : functor.Additive]
  /-- It is linear. -/
  [linear : functor.Linear k]
  /-- It is an equivalence. -/
  [isEquivalence : functor.IsEquivalence]

instance {A B : BraidedMultifusion k} (f : Hom A B) : f.functor.Braided := f.braided

instance {A B : BraidedMultifusion k} (f : Hom A B) : f.functor.Additive := f.additive

instance {A B : BraidedMultifusion k} (f : Hom A B) : f.functor.Linear k := f.linear

instance {A B : BraidedMultifusion k} (f : Hom A B) : f.functor.IsEquivalence := f.isEquivalence

/-- Braided equivalences with the same functor and tensor cells are equal. -/
theorem Hom.ext' {A B : BraidedMultifusion k} {f g : Hom A B} (h : f.functor = g.functor)
    (hε : HEq (Functor.LaxMonoidal.ε f.functor) (Functor.LaxMonoidal.ε g.functor))
    (hμ : ∀ X Y, HEq (Functor.LaxMonoidal.μ f.functor X Y)
      (Functor.LaxMonoidal.μ g.functor X Y)) : f = g := by
  rcases f with @⟨F, bF, _, _, _⟩
  rcases g with @⟨G, bG, _, _, _⟩
  dsimp only at h hε hμ
  subst h
  obtain rfl : bF = bG := Functor.Braided.toMonoidal_injective F
    (Functor.Monoidal.toLaxMonoidal_injective F (Functor.LaxMonoidal.ext (eq_of_heq hε)
      (funext fun X => funext fun Y => eq_of_heq (hμ X Y))))
  rfl

instance : Category (BraidedMultifusion k) where
  Hom := Hom
  id A := { functor := 𝟭 A.carrier }
  comp f g := { functor := f.functor ⋙ g.functor }
  id_comp f := Hom.ext' rfl
    (heq_of_eq ((congrArg (_ ≫ ·) (f.functor.map_id _)).trans (Category.comp_id _)))
    fun _ _ => heq_of_eq ((congrArg (_ ≫ ·) (f.functor.map_id _)).trans (Category.comp_id _))
  comp_id _ := Hom.ext' rfl (heq_of_eq (Category.id_comp _)) fun _ _ =>
    heq_of_eq (Category.id_comp _)
  assoc _ _ h := Hom.ext' rfl
    (heq_of_eq ((congrArg (_ ≫ ·) (h.functor.map_comp _ _)).trans (Category.assoc _ _ _).symm))
    fun _ _ => heq_of_eq
      ((congrArg (_ ≫ ·) (h.functor.map_comp _ _)).trans (Category.assoc _ _ _).symm)

end BraidedMultifusion

section

variable {k : Type 1} [Field k] {ι : Type} {D D' D'' : LinearGrayCat.{1, 1} k ι} {i : ι}

/-- The endomorphisms of the unit of an object of a linear Gray category. -/
def BraidedMultifusion.ofEndUnit (D : LinearGrayCat.{1, 1} k ι) (i : ι)
    (h : IsMultifusion k (D.EndUnit i)) : BraidedMultifusion k where
  carrier := D.EndUnit i
  isMultifusion := h

/-- The braided equivalence that a weak equivalence induces on the endomorphisms of a unit. -/
def onEndUnit {Φ : D ⟶ D'} (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ)
    (h : IsMultifusion k (D.EndUnit i)) (h' : IsMultifusion k (D'.EndUnit i)) :
    BraidedMultifusion.ofEndUnit D i h ⟶ BraidedMultifusion.ofEndUnit D' i h' where
  functor := Φ.endMap i
  braided := Φ.endMapBraided i
  additive := Φ.endMap_additive i
  linear := Φ.endMap_linear i
  isEquivalence := FurtherProofs.MultifusionClassification.isEquivalence_endMap hΦ i

/-- The identity induces the identity. -/
theorem onEndUnit_id (h : IsMultifusion k (D.EndUnit i)) :
    onEndUnit (LinearGrayCat.Functor.isWeakEquivalence_id D) h h = 𝟙 _ :=
  BraidedMultifusion.Hom.ext' rfl HEq.rfl fun _ _ => HEq.rfl

/-- Composites induce composites. -/
theorem onEndUnit_comp {Φ : D ⟶ D'} (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ) {Ψ : D' ⟶ D''}
    (hΨ : LinearGrayCat.Functor.IsWeakEquivalence Ψ) (h : IsMultifusion k (D.EndUnit i))
    (h' : IsMultifusion k (D'.EndUnit i)) (h'' : IsMultifusion k (D''.EndUnit i)) :
    onEndUnit (hΦ.comp hΨ) h h'' = onEndUnit hΦ h h' ≫ onEndUnit hΨ h' h'' := by
  refine BraidedMultifusion.Hom.ext' (LinearGrayCat.Functor.endMap_comp_eq Φ Ψ i) ?_ fun a b => ?_
  · change HEq (eqToHom (LinearGrayCat.Functor.endMap_id (Φ ≫ Ψ) i).symm)
      (eqToHom (LinearGrayCat.Functor.endMap_id Ψ i).symm ≫
        (Ψ.endMap i).map (eqToHom (LinearGrayCat.Functor.endMap_id Φ i).symm))
    rw [eqToHom_map, eqToHom_trans]
    exact (eqToHom_heq_id_dom _ _ _).trans (eqToHom_heq_id_dom _ _ _).symm
  · change HEq (eqToHom (LinearGrayCat.Functor.endMap_comp (Φ ≫ Ψ) i a b).symm)
      (eqToHom (LinearGrayCat.Functor.endMap_comp Ψ i _ _).symm ≫
        (Ψ.endMap i).map (eqToHom (LinearGrayCat.Functor.endMap_comp Φ i a b).symm))
    rw [eqToHom_map, eqToHom_trans]
    refine (eqToHom_heq_id_cod _ _ _).trans ((eqToHom_heq_id_cod _ _ _).trans ?_).symm
    exact congr_arg_heq (fun W => 𝟙 W) (Functor.congr_obj
      (LinearGrayCat.Functor.endMap_comp_eq Φ Ψ i) _).symm

end

variable (k : Type 1) [Field k]

/-- The endomorphisms of the unit of a simplex with one object. -/
def endUnit : MoritaDiagram.{1, 1} k (fun _ _ : Fin 1 => True) ⥤ BraidedMultifusion k where
  obj X := .ofEndUnit X.toGrayCat 0 ((isMoritaDiagram_iff.1 X.isMoritaDiagram).isMultifusion 0)
  map Φ := onEndUnit Φ.2 _ _
  map_id _ := onEndUnit_id _
  map_comp Φ Ψ := onEndUnit_comp Φ.2 Ψ.2 _ _ _

variable {k}

/-- The delooping of a braided multifusion category. -/
noncomputable def delooping (A : BraidedMultifusion k) :
    MoritaDiagram.{1, 1} k fun _ _ : Fin 1 => True :=
  ⟨positiveGray A.carrier k, isMoritaDiagram_iff.2 (isMoritaSimplex_positiveGray k A.carrier)⟩

/-- A braided multifusion category maps to the endomorphisms of the unit of its delooping by words
of one letter. -/
noncomputable def toDelooping (A : BraidedMultifusion k) : A ⟶ (endUnit k).obj (delooping A) where
  functor := single A.carrier ⋙ positiveToEndUnit k A.carrier 0
  braided := (inferInstance : (single A.carrier ⋙ positiveToEndUnit k A.carrier 0).Braided)
  additive := inferInstanceAs (single A.carrier ⋙ 𝟭 _).Additive
  linear := inferInstanceAs ((single A.carrier ⋙ 𝟭 _).Linear k)
  isEquivalence := inferInstanceAs (single A.carrier ⋙ 𝟭 _).IsEquivalence

variable {A : BraidedMultifusion k} {X : MoritaDiagram.{1, 1} k fun _ _ : Fin 1 => True}

/-- A braided equivalence to the endomorphisms of the unit extends to the delooping. -/
noncomputable def extend (f : A ⟶ (endUnit k).obj X) : delooping A ⟶ X :=
  let F : A.carrier ⥤ X.toGrayCat.EndUnit 0 := f.functor
  have : F.Braided := f.braided
  have : F.Additive := f.additive
  have : F.Linear k := f.linear
  have : F.IsEquivalence := f.isEquivalence
  ⟨extendPositive F, fun i j _ _ => match i, j with
      | 0, 0 => inferInstanceAs ((positive A.carrier).ι ⋙ eval F).IsEquivalence,
    fun i j => match i, j with
      | 0, 0 => fun y =>
        let ⟨n, _, h⟩ := X.isMoritaDiagram.generates (X.toGrayCat.unit 0) y
        ⟨n, fun _ => ⟨⟩, h⟩⟩

/-- Morphisms joined by a monoidal isomorphism with identifications as components are equal. -/
theorem hom_eq_of_iso {A B : BraidedMultifusion k} {f g : A ⟶ B} (θ : f.functor ≅ g.functor)
    [NatTrans.IsMonoidal θ.hom] (hθ : ∀ a, ∃ p, θ.hom.app a = eqToHom p) : f = g :=
  have h := eq_of_monoidalIso θ hθ
  BraidedMultifusion.Hom.ext' h.1 h.2.1 h.2.2

/-- Equal morphisms are joined by a monoidal isomorphism with identifications as components. -/
theorem exists_iso_of_eq {A B : BraidedMultifusion k} {f g : A ⟶ B} (h : f = g) :
    ∃ (θ : f.functor ≅ g.functor) (_ : NatTrans.IsMonoidal θ.hom),
      ∀ a, ∃ p, θ.hom.app a = eqToHom p := by
  subst h
  exact ⟨Iso.refl _, NatTrans.IsMonoidal.id, fun _ => ⟨rfl, rfl⟩⟩

/-- The restriction of the extension of a morphism is that morphism. -/
theorem toDelooping_comp_extend (f : A ⟶ (endUnit k).obj X) :
    toDelooping A ≫ (endUnit k).map (extend f) = f :=
  let F : A.carrier ⥤ X.toGrayCat.EndUnit 0 := f.functor
  let _ : F.Braided := f.braided
  have : F.Additive := f.additive
  have : F.Linear k := f.linear
  @hom_eq_of_iso _ _ _ _ (toDelooping A ≫ (endUnit k).map (extend f)) f (singleExtendIso F)
    (singleExtendIso_isMonoidal F) fun a => ⟨_, singleExtendIso_app F a⟩

/-- A weak equivalence out of a delooping is determined by its restriction. -/
theorem toDelooping_comp_injective {Φ Ψ : delooping A ⟶ X}
    (h : toDelooping A ≫ (endUnit k).map Φ = toDelooping A ≫ (endUnit k).map Ψ) : Φ = Ψ := by
  obtain ⟨θ, hm, happ⟩ := exists_iso_of_eq h
  refine Subtype.ext (functor_eq_of_endMap_eq ?_)
  let Φ' : positiveGray A.carrier k ⟶ X.toGrayCat := Φ.1
  let Ψ' : positiveGray A.carrier k ⟶ X.toGrayCat := Ψ.1
  let θ' : (single A.carrier ⋙ positiveToEndUnit k A.carrier 0) ⋙
        LinearGrayCat.Functor.endMap Φ' 0 ≅
      (single A.carrier ⋙ positiveToEndUnit k A.carrier 0) ⋙
        LinearGrayCat.Functor.endMap Ψ' 0 := θ
  have : NatTrans.IsMonoidal θ'.hom := hm
  let θ₀ : single A.carrier ⋙ onWords Φ' ≅ single A.carrier ⋙ onWords Ψ' :=
    (Functor.associator _ _ _).symm ≪≫ θ' ≪≫ Functor.associator _ _ _
  have : NatTrans.IsMonoidal θ₀.hom := by
    simp only [θ₀, Iso.trans_hom, Iso.symm_hom]
    infer_instance
  refine endMap_eq_of_single θ₀ fun a => ?_
  obtain ⟨p, hp⟩ := happ a
  exact ⟨p, (Category.id_comp _).trans ((Category.comp_id _).trans hp)⟩

variable (k) in
/-- Taking endomorphisms of the unit has a left adjoint, the delooping. -/
theorem isRightAdjoint_endUnit : (endUnit k).IsRightAdjoint :=
  (Adjunction.adjunctionOfEquivLeft (G := endUnit k) (F_obj := delooping)
    (fun A X => Equiv.ofBijective (fun Φ => toDelooping A ≫ (endUnit k).map Φ)
      ⟨fun _ _ => toDelooping_comp_injective, fun f => ⟨extend f, toDelooping_comp_extend f⟩⟩)
    fun A X Y g h => by
      change toDelooping A ≫ (endUnit k).map (h ≫ g) =
        (toDelooping A ≫ (endUnit k).map h) ≫ (endUnit k).map g
      rw [Functor.map_comp, Category.assoc]).isRightAdjoint

variable (k) in
/-- **The objects of the Morita 4-category** are the braided multifusion categories, with their
braided equivalences. -/
theorem isWeakEquivalence_endUnit : HigherCat.IsWeakEquivalence (nerveMap (endUnit k)) :=
  have := isRightAdjoint_endUnit k
  HigherCat.isWeakEquivalence_nerveMap_of_rightAdjoint (Adjunction.ofIsRightAdjoint (endUnit k))

end FurtherNotions.MugerFibre
