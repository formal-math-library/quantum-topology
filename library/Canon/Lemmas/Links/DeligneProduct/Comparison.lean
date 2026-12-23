/-
The constructed Deligne product is equivalent to any other Deligne product of the same categories.
-/
import Canon.Lemmas.DeligneProduct.LinearLift
import Canon.Lemmas.TensorCat.DeligneProductBox

/-!
# The constructed Deligne product and the other ones

Let `T : K × L ⥤ E` exhibit `E` as the Deligne product of two linear categories `K` and `L`
(`TensorCat.IsDeligneProduct`). The constructed product `TensorCat.DeligneProduct k K L`, with its
functor `TensorCat.DeligneProduct.box`, is equivalent to `E`, by a functor that carries `box` to
`T`. When `T` is monoidal, and braided for the product braiding, this equivalence is a braided
monoidal functor.

## Main definitions

* `Published.Links.DeligneComparison.comparison`: the equivalence `DeligneProduct k K L ⥤ E`. It is
  linear.
* `Published.Links.DeligneComparison.boxCompComparisonIso`: the isomorphism of its composite with
  `box` and `T`.
* `Published.Links.DeligneComparison.monoidalComparison`,
  `Published.Links.DeligneComparison.braidedComparison`: its monoidal structure, which is braided.

## Main results

* `Published.Links.DeligneComparison.isMonoidal_boxCompComparisonIso`: the isomorphism is monoidal.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u₁ u₂ u₃

namespace Published.Links.DeligneComparison

section Linear

variable {k : Type w} [Field k]
  {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear k K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : K × L ⥤ E}

/-- A Deligne product has finite direct sums, so its embedding into its additive envelope is an
equivalence. -/
def envelope (h : IsDeligneProduct k T) : E ≌ Mat_ E :=
  have := h.hasFiniteBiproducts
  have := isEquivalence_embedding E
  (Mat_.embedding E).asEquivalence

/-- The functor from the constructed Deligne product to a category `E` that `T : K × L ⥤ E` exhibits
as a Deligne product. It sends the formal direct sum of pairs `(X i, Y i)` to the direct sum of the
objects `T (X i, Y i)`. -/
def comparison (h : IsDeligneProduct k T) : DeligneProduct k K L ⥤ E :=
  h.linearLift.mapMat_ ⋙ (envelope h).inverse

instance isEquivalence_comparison (h : IsDeligneProduct k T) : (comparison h).IsEquivalence :=
  have := h.hasFiniteBiproducts
  have := isEquivalence_mapMat h.linearLift h.exists_bicone_linearLift
  inferInstanceAs (h.linearLift.mapMat_ ⋙ (envelope h).inverse).IsEquivalence

instance additive_comparison (h : IsDeligneProduct k T) : (comparison h).Additive :=
  have : (envelope h).functor.Additive := inferInstanceAs (Mat_.embedding E).Additive
  inferInstanceAs (h.linearLift.mapMat_ ⋙ (envelope h).inverse).Additive

attribute [local instance] matCompletionLinear in
instance linear_comparison (h : IsDeligneProduct k T) : (comparison h).Linear k :=
  have := Mat_.embedding_linear (C := E) k
  have : (envelope h).functor.Additive := inferInstanceAs (Mat_.embedding E).Additive
  have : (envelope h).functor.Linear k := inferInstanceAs ((Mat_.embedding E).Linear k)
  inferInstanceAs ((h.linearLift.mapMat_ ⋙ (envelope h).inverse).Linear k)

/-- The extension of `T` to the envelopes sends `f ⊠ g` to the one-by-one matrix of `T (f, g)`. -/
theorem mapMat_map_box_map (h : IsDeligneProduct k T) {Z Z' : K × L} (f : Z ⟶ Z') :
    h.linearLift.mapMat_.map ((DeligneProduct.box k K L).map f) =
      (envelope h).functor.map (T.map f) :=
  funext fun _ => funext fun _ => bilinearLift_map_homMk h.exists_linearMap_tmul
    (p := (Z.1, Z.2)) (q := (Z'.1, Z'.2)) f.1 f.2

/-- The extension of `T` to the envelopes carries `box` to `T`, with identity components. -/
def envelopeIso (h : IsDeligneProduct k T) :
    DeligneProduct.box k K L ⋙ h.linearLift.mapMat_ ≅ T ⋙ (envelope h).functor :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
    (Category.comp_id _).trans ((mapMat_map_box_map h f).trans (Category.id_comp _).symm)

/-- The comparison functor carries the functor `box` of the constructed Deligne product to `T`. -/
def boxCompComparisonIso (h : IsDeligneProduct k T) :
    DeligneProduct.box k K L ⋙ comparison h ≅ T :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (envelopeIso h) (envelope h).inverse ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft T (envelope h).unitIso.symm ≪≫
      Functor.rightUnitor _

end Linear

section Monoidal

attribute [local instance] Mat_.instMonoidalCategoryStruct_canon Mat_.instMonoidalCategory_canon
  Mat_.embeddingFunctorMonoidal Mat_.mapMatMonoidal bilinearLiftMonoidal
  DeligneProduct.boxMonoidal Equivalence.inverseMonoidal

open Functor.LaxMonoidal

variable {k : Type w} [Field k]
  {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear k K] [MonoidalCategory K]
  [MonoidalPreadditive K] [MonoidalLinear k K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalCategory L]
  [MonoidalPreadditive L] [MonoidalLinear k L]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E]
  {T : K × L ⥤ E} [T.Monoidal]

/-- The embedding of a monoidal Deligne product into its additive envelope is monoidal. -/
@[instance_reducible]
def monoidalEnvelope (h : IsDeligneProduct k T) : (envelope h).functor.Monoidal :=
  inferInstanceAs (Mat_.embedding E).Monoidal

attribute [local instance] monoidalEnvelope

/-- The unit comparison of the extension of `T` to the envelopes is that of `T`. -/
theorem ε_mapMat (h : IsDeligneProduct k T) :
    ε h.linearLift.mapMat_ = (Mat_.embedding E).map (ε T) :=
  funext fun _ => funext fun _ => Mat_.mono_apply_self
    (M := (Mat_.unitSingle : Mat_ E)) (N := h.linearLift.mapMat_.obj (Mat_.unitSingle : Mat_ _))
    id (fun _ => ε h.linearLift) PUnit.unit

/-- The tensorator of the extension of `T` to the envelopes is that of `T`. -/
theorem μ_box_comp_mapMat (h : IsDeligneProduct k T) (Z Z' : K × L) :
    μ (DeligneProduct.box k K L ⋙ h.linearLift.mapMat_) Z Z' =
      μ (T ⋙ (envelope h).functor) Z Z' := by
  refine funext fun (p : PUnit × PUnit) => funext fun (q : PUnit) => ?_
  refine (Mat_.comp_apply_of_forall_index_eq _ _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl)
    _).trans (Eq.trans ?_ (Mat_.comp_apply_of_forall_index_eq _ _ _ PUnit.unit (fun _ => rfl)
    _).symm)
  have h1 := Mat_.mono_apply_self (M := Mat_.tensorObj
    (h.linearLift.mapMat_.obj ((DeligneProduct.box k K L).obj Z))
    (h.linearLift.mapMat_.obj ((DeligneProduct.box k K L).obj Z')))
    (N := h.linearLift.mapMat_.obj (Mat_.tensorObj ((DeligneProduct.box k K L).obj Z)
      ((DeligneProduct.box k K L).obj Z')))
    id (fun _ => μ h.linearLift Z Z') p
  have h2 := Mat_.mono_apply_self (M := (DeligneProduct.box k K L).obj Z ⊗
    (DeligneProduct.box k K L).obj Z') (N := (DeligneProduct.box k K L).obj (Z ⊗ Z'))
    (fun _ => PUnit.unit) (fun _ => 𝟙 (LinearProduct.tensorObj (k := k) Z Z')) p
  refine (congrArg₂ (· ≫ ·) h1 ((congrArg h.linearLift.map h2).trans
    (h.linearLift.map_id _))).trans ((Category.comp_id _).trans ?_)
  exact ((congrArg (· ≫ μ T Z Z') (Mat_.embeddingTensorIso_hom_apply (T.obj Z) (T.obj Z') p
    PUnit.unit)).trans (Category.id_comp _)).symm

/-- The isomorphism of the extension of `T` to the envelopes with `T` is monoidal. -/
theorem isMonoidal_envelopeIso (h : IsDeligneProduct k T) :
    NatTrans.IsMonoidal (envelopeIso h).hom := by
  refine ⟨(Category.comp_id _).trans ?_, fun Z Z' => (Category.comp_id _).trans ?_⟩
  · exact ((congrArg (ε h.linearLift.mapMat_ ≫ ·) (h.linearLift.mapMat_.map_id _)).trans
      ((Category.comp_id _).trans (ε_mapMat h))).trans
        (Category.id_comp ((Mat_.embedding E).map (ε T))).symm
  · exact (μ_box_comp_mapMat h Z Z').trans ((congrArg
      (· ≫ μ (T ⋙ (envelope h).functor) Z Z') (id_tensorHom_id _ _)).trans
        (Category.id_comp _)).symm

/-- The comparison functor to a monoidal Deligne product is monoidal. -/
@[instance_reducible]
def monoidalComparison (h : IsDeligneProduct k T) : (comparison h).Monoidal :=
  inferInstanceAs (h.linearLift.mapMat_ ⋙ (envelope h).inverse).Monoidal

attribute [local instance] monoidalComparison

/-- The comparison functor carries `box` to `T` as a monoidal functor. -/
theorem isMonoidal_boxCompComparisonIso (h : IsDeligneProduct k T) :
    NatTrans.IsMonoidal (boxCompComparisonIso h).hom := by
  have := isMonoidal_envelopeIso h
  have := isMonoidal_inverseMonoidal (envelope h)
  have h1 : NatTrans.IsMonoidal ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (envelopeIso h).hom (envelope h).inverse ≫
        (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft T (envelope h).unitInv ≫
          (Functor.rightUnitor T).hom) := inferInstance
  exact h1

end Monoidal

section Braided

attribute [local instance] Mat_.instMonoidalCategoryStruct_canon Mat_.instMonoidalCategory_canon
  Mat_.embeddingBraided Mat_.mapMatBraided

variable {k : Type w} [Field k]
  {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear k K] [MonoidalCategory K]
  [MonoidalPreadditive K] [MonoidalLinear k K] [BraidedCategory K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalCategory L]
  [MonoidalPreadditive L] [MonoidalLinear k L] [BraidedCategory L]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [BraidedCategory E]
  {T : K × L ⥤ E} [T.Monoidal]

/-- When `T` is braided for the product braiding, the comparison functor is braided, for its
monoidal structure `monoidalComparison`. -/
@[instance_reducible]
def braidedComparison (h : IsDeligneProduct k T) (hb : IsProdBraided T) : (comparison h).Braided :=
  letI := h.linearLiftBraided hb
  letI : (envelope h).functor.Braided := inferInstanceAs (Mat_.embedding E).Braided
  letI := inverseBraided (envelope h)
  inferInstanceAs (h.linearLift.mapMat_ ⋙ (envelope h).inverse).Braided

end Braided

end Published.Links.DeligneComparison
