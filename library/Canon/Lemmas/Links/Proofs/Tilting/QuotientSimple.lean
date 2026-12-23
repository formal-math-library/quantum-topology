/-
The simple objects of the category of a quantum group in its two constructions.
-/
import Canon.Lemmas.Links.Proofs.Tilting.SurvivingWeights
import Canon.Lemmas.TensorCat.QuotientLift
import Canon.Lemmas.Tilting.General.Existence
import Canon.Lemmas.Tilting.QuantumGroupFusion
import Canon.Tilting.QuantumGroupHighestWeight

/-!
# The simple objects of the category of a quantum group

Let `C` be a Cartan datum of finite type and `ζ` a unit of a field of characteristic zero. The
category of the quantum group, `Tilting.quantumGroupCategory C ζ`, is the quotient of the tensor
products of tilting modules by the largest tensor ideal of homomorphisms negligible for the quantum
trace, and `Tilting.quantumGroupCategory.HasHighestWeight C ζ x S` says that its object `S` is
isomorphic to the class of an indecomposable tilting module of highest weight `x`. The object
`Tilting.quotientSimple C ζ x` is the class of such a module in the quotient of the tilting modules
by the negligible morphisms of their pivotal structure, for a weight `x` whose class does not
vanish. The two quotients are equivalent as linear monoidal categories, and the two notions
correspond.

* `Published.Links.Tilting.toQuotient`: the equivalence, the identity on modules and on
  representatives of homomorphisms.
* `Published.Links.Tilting.hasHighestWeight_iff`: for a surviving weight `x` the objects of highest
  weight `x` are those that the equivalence sends to objects isomorphic to `quotientSimple C ζ x`.
* `Published.Links.Tilting.hasHighestWeight_iff_isZero`: the other weights, for which
  `quotientSimple` is not defined, are the highest weights of zero objects only.
-/

universe v u

namespace Published.Links.Tilting

open QuantumGroup CategoryTheory MonoidalCategory _root_.Tilting

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- For a class `P` of representations equal to the class of tilting modules, the homomorphisms
negligible for the quantum trace form a tensor ideal. -/
theorem exists_tensorIdeal (hC : C.IsFiniteType)
    (P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)))
    [P.IsMonoidal] (hP : P = isTilting C ζ) :
    ∃ J : TensorIdeal k P.FullSubcategory, ∀ (X Y : P.FullSubcategory) (f : X ⟶ Y),
      f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X, Hopf.quantumTraceB X.obj.ρ
        (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) (f ≫ g).hom.1 = 0 := by
  subst hP
  have : Fact C.IsFiniteType := ⟨hC⟩
  have : Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ) :=
    ⟨fun _ h => isTilting_rightDual C ζ hC h⟩
  exact ⟨_, fun _ _ f => mem_negligible_iff C ζ f⟩

/-- For a Cartan datum of finite type, at every unit of a field of characteristic zero, the ideal
divided out in the category of the quantum group consists of all homomorphisms `f : X ⟶ Y` such
that the quantum trace of `f ≫ g` vanishes for every `g : Y ⟶ X`. -/
theorem mem_quantumGroupCategory_negligible_iff (hC : C.IsFiniteType)
    {X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory} (f : X ⟶ Y) :
    f ∈ (quantumGroupCategory.negligible C ζ).hom X Y ↔
      ∀ g : Y ⟶ X, quantumGroupCategory.trace C ζ X (f ≫ g) = 0 := by
  refine ⟨fun hf g => quantumGroupCategory.trace_comp_eq_zero_of_mem_negligible C ζ hf g,
    fun h => ?_⟩
  obtain ⟨J, hJ⟩ := exists_tensorIdeal C ζ hC (quantumGroupCategory.tilting C ζ)
    (quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType C ζ hC)
  exact quantumGroupCategory.le_negligible C ζ J (fun X Y f hf => (hJ X Y f).1 hf) X Y
    ((hJ X Y f).2 h)

instance ιOfLE_additive {D : Type*} [Category D] [Preadditive D] {P P' : ObjectProperty D}
    (h : P ≤ P') : (ObjectProperty.ιOfLE h).Additive where

instance ιOfLE_linear {D : Type*} [Category D] [Preadditive D] [Linear k D]
    {P P' : ObjectProperty D} (h : P ≤ P') : (ObjectProperty.ιOfLE h).Linear k where

variable [Fact C.IsFiniteType] [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)]
  [(isTilting C ζ).IsMonoidal]

/-- The functor that sends a tensor product of tilting modules, which is a tilting module, to its
class modulo the negligible morphisms of the pivotal category of tilting modules. -/
noncomputable abbrev classFunctor : (quantumGroupCategory.tilting C ζ).FullSubcategory ⥤
    (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).Quotient :=
  ObjectProperty.ιOfLE
      (quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType C ζ Fact.out).le ⋙
    (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).quotientFunctor

/-- The class of a homomorphism is zero exactly when it is divided out in the category of the
quantum group. -/
theorem classFunctor_map_eq_zero_iff
    {X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory} (f : X ⟶ Y) :
    (classFunctor C ζ).map f = 0 ↔ f ∈ (quantumGroupCategory.negligible C ζ).hom X Y := by
  rw [mem_quantumGroupCategory_negligible_iff C ζ Fact.out]
  refine (TensorIdeal.quotientFunctor_map_eq_zero_iff _ _).trans
    ((mem_negligible_iff C ζ _).trans ?_)
  exact ⟨fun h g => h (ObjectProperty.homMk g.hom), fun h g => h (ObjectProperty.homMk g.hom)⟩

/-- The functor from the category of the quantum group to the quotient of the tilting modules by
the negligible morphisms: it sends the class of a module to its class and the class of a
homomorphism to its class. -/
noncomputable def toQuotient : quantumGroupCategory C ζ ⥤
    (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).Quotient :=
  (quantumGroupCategory.negligible C ζ).lift (classFunctor C ζ)
    fun f hf => (classFunctor_map_eq_zero_iff C ζ f).2 hf

/-- The functor `toQuotient` takes the class of a module, or of a homomorphism, in one quotient to
its class in the other. -/
theorem functor_comp_toQuotient :
    quantumGroupCategory.functor C ζ ⋙ toQuotient C ζ = classFunctor C ζ :=
  rfl

instance toQuotient_linear : (toQuotient C ζ).Linear k :=
  TensorIdeal.lift_linear _ (classFunctor C ζ)
    fun f hf => (classFunctor_map_eq_zero_iff C ζ f).2 hf

noncomputable instance toQuotient_monoidal : (toQuotient C ζ).Monoidal :=
  TensorIdeal.liftMonoidal _ (classFunctor C ζ)
    fun f hf => (classFunctor_map_eq_zero_iff C ζ f).2 hf

instance toQuotient_isEquivalence : (toQuotient C ζ).IsEquivalence :=
  TensorIdeal.lift_isEquivalence _ (classFunctor C ζ)
    (fun f hf => (classFunctor_map_eq_zero_iff C ζ f).2 hf)
    (fun f hf => (classFunctor_map_eq_zero_iff C ζ f).1 hf)
    (fun {X Y} g => by
      obtain ⟨f, hf⟩ := TensorIdeal.quotientFunctor_map_surjective _ _ _ g
      exact ⟨ObjectProperty.homMk f.hom, hf⟩)
    fun Y => ⟨⟨Y.as.obj, fun _ _ hle => hle _ Y.as.property⟩, ⟨Iso.refl _⟩⟩

/-- **The simple objects of the category of a quantum group.** For a surviving weight `x`, an object
of the category of the quantum group has highest weight `x` exactly when its image in the quotient
of the tilting modules by the negligible morphisms is isomorphic to `quotientSimple C ζ x`. -/
theorem hasHighestWeight_iff (x : _root_.Tilting.survivingWeights C ζ)
    (S : quantumGroupCategory C ζ) :
    quantumGroupCategory.HasHighestWeight C ζ x S ↔
      Nonempty ((toQuotient C ζ).obj S ≅ quotientSimple C ζ x) := by
  constructor
  · rintro ⟨Z, hZ, ⟨e⟩⟩
    obtain ⟨e'⟩ := nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C ζ Fact.out hZ
      (Exists.choose_spec x.2).1
    exact ⟨(toQuotient C ζ).mapIso e ≪≫
      (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).quotientFunctor.mapIso
        ((isTilting C ζ).isoMk e')⟩
  · rintro ⟨e⟩
    let T : (quantumGroupCategory.tilting C ζ).FullSubcategory :=
      ⟨x.2.choose.obj, fun _ _ hle => hle _ x.2.choose.property⟩
    exact ⟨(quantumGroupCategory.functor C ζ).obj T, x.2.choose_spec.1,
      ⟨(toQuotient C ζ).preimageIso e⟩⟩

/-- A weight that does not survive is the highest weight of the zero objects only, if it is
dominant, and of no object otherwise. -/
theorem hasHighestWeight_iff_isZero {x : I → ℤ} (hx : x ∉ _root_.Tilting.survivingWeights C ζ)
    (S : quantumGroupCategory C ζ) :
    quantumGroupCategory.HasHighestWeight C ζ x S ↔ C.IsDominant x ∧ Limits.IsZero S := by
  have key : ∀ T : (quantumGroupCategory.tilting C ζ).FullSubcategory,
      IsIndecomposableTilting C ζ x T.obj →
        Limits.IsZero ((quantumGroupCategory.functor C ζ).obj T) := by
    intro T hT
    rw [Limits.IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id]
    refine (TensorIdeal.quotientFunctor_map_eq_zero_iff _ _).2
      ((classFunctor_map_eq_zero_iff C ζ _).1
        ((TensorIdeal.quotientFunctor_map_eq_zero_iff _ _).2 ?_))
    by_contra h
    exact hx ⟨⟨T.obj, hT.1⟩, hT, h⟩
  constructor
  · rintro ⟨Z, hZ, ⟨e⟩⟩
    exact ⟨isDominant_of_isIndecomposableTilting_of_isFiniteType C ζ Fact.out hZ,
      (key Z.as hZ).of_iso e⟩
  · rintro ⟨hd, hS⟩
    obtain ⟨M, hM⟩ :=
      exists_isIndecomposableTilting_of_isDominant_of_isFiniteType C ζ Fact.out hd
    let T : (quantumGroupCategory.tilting C ζ).FullSubcategory := ⟨M, fun _ _ hle => hle _ hM.1⟩
    exact ⟨(quantumGroupCategory.functor C ζ).obj T, hM, ⟨hS.iso (key T hM)⟩⟩

end Published.Links.Tilting
