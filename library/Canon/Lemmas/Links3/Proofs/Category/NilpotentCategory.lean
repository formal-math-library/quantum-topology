import Canon.Lemmas.Supplements.NilpotentTensor.Semisimple
import Canon.Lemmas.FurtherNotions.UpperCentral.Functor
import Canon.Other.Proofs.Lemmas.Category.Grading.AdjointSubcategory

/-!
# Nilpotent tensor categories

Some proofs use the upper central series `Canon.tensorUpperCentralSeries` of a semisimple tensor
category and call the category nilpotent, `Canon.IsNilpotentTensorCategory`, when a term of the
series is the trivial category.  The official notions are the series
`CategoryTheory.MonoidalCategory.adjointSeries` of any abelian tensor category and
`CategoryTheory.MonoidalCategory.IsUpperCentralNilpotent`.  For a semisimple tensor category the
series are equal, and so the two notions of nilpotency agree when the unit object is simple, as it
is in a tensor category.

## Main results

* `Published3.Links.NilpotentCategory.tensorUpperCentralSeries_eq_adjointSeries`: the two series
  are equal.
* `Published3.Links.NilpotentCategory.isNilpotentTensorCategory_iff`: the two notions of nilpotency
  agree.
-/

universe v u

open CategoryTheory MonoidalCategory Limits
open scoped ZeroObject

namespace Published3.Links.NilpotentCategory

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A class of objects of an abelian category that contains a zero object and is closed under
isomorphisms and under direct sums of two objects is closed under finite direct sums. -/
theorem isClosedUnderFiniteProducts_of_biprod (P : ObjectProperty C) [P.ContainsZero]
    [P.IsClosedUnderIsomorphisms] (h : ∀ X Y : C, P X → P Y → P (X ⊞ Y)) :
    P.IsClosedUnderFiniteProducts := by
  have : P.IsClosedUnderBinaryProducts :=
    { limitsOfShape_le := by
        rintro X ⟨p⟩
        exact P.prop_of_iso (IsLimit.conePointUniqueUpToIso (BinaryBiproduct.isLimit _ _)
          ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit))
          (h _ _ (p.prop_diag_obj (.mk .left)) (p.prop_diag_obj (.mk .right))) }
  exact .mk'

end Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C]

/-- The tensor subcategories of a semisimple category are its tensor Serre subcategories. -/
theorem isSerreTensorSubcategory_iff_exists_tensorSubcategory [Canon.IsSemisimpleCategory C]
    (P : ObjectProperty C) :
    P.IsSerreTensorSubcategory ↔ ∃ S : Canon.TensorSubcategory C, S.prop = P := by
  constructor
  · rintro ⟨hS, hm, hd⟩
    exact ⟨⟨P, P.prop_unit, fun _ _ => P.prop_tensor, fun X h => (hd X h).1, fun X h => (hd X h).2,
      inferInstance, inferInstance,
      isClosedUnderFiniteProducts_of_biprod P fun _ _ h h' => P.prop_biprod h h'⟩, rfl⟩
  · rintro ⟨S, rfl⟩
    refine ⟨{ toIsClosedUnderExtensions := ⟨fun {T} hT h₁ h₃ => ?_⟩ }, inferInstance,
      fun X h => ⟨S.prop_rightDual X h, S.prop_leftDual X h⟩⟩
    have := hT.epi_g
    have := Canon.projective_of_isSemisimpleCategory T.X₃
    let s : T.Splitting := ShortComplex.Splitting.ofExactOfSection _ hT.exact
      (Projective.factorThru (𝟙 _) T.g) (Projective.factorThru_comp _ _) hT.mono_f
    exact S.prop.prop_of_iso s.isoBinaryBiproduct.symm
      (S.prop.prop_of_isLimit_binaryFan (BinaryBiproduct.isLimit _ _) h₁ h₃)

/-- The objects that are direct summands of a finite sum of copies of the unit object: the identity
is a finite sum of endomorphisms that factor through the unit object. -/
def unitSummands (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C] :
    ObjectProperty C :=
  fun X => ∃ (J : Type) (_ : Fintype J) (p : J → (X ⟶ 𝟙_ C)) (s : J → (𝟙_ C ⟶ X)),
    ∑ j, p j ≫ s j = 𝟙 X

instance : (unitSummands C).IsStableUnderRetracts where
  of_retract r := fun ⟨J, _, p, s, h⟩ => ⟨J, _, fun j => r.i ≫ p j, fun j => s j ≫ r.r, by
    have := congrArg (fun f => r.i ≫ f ≫ r.r) h
    simpa [Preadditive.comp_sum, Preadditive.sum_comp] using this⟩

instance : (unitSummands C).IsMonoidal where
  prop_unit := ⟨Unit, inferInstance, fun _ => 𝟙 _, fun _ => 𝟙 _, by simp⟩
  prop_tensor X Y := by
    rintro ⟨J, _, p, s, h⟩ ⟨K, _, q, t, h'⟩
    refine ⟨J × K, inferInstance, fun i => (p i.1 ⊗ₘ q i.2) ≫ (λ_ _).hom,
      fun i => (λ_ _).inv ≫ (s i.1 ⊗ₘ t i.2), ?_⟩
    rw [← id_tensorHom_id, ← h, ← h', sum_tensor, Fintype.sum_prod_type]
    simp [tensor_sum, tensorHom_comp_tensorHom]

instance : (unitSummands C).IsClosedUnderFiniteProducts := by
  have : (unitSummands C).ContainsZero :=
    ⟨0, isZero_zero C, Empty, inferInstance, Empty.elim, Empty.elim, (isZero_zero C).eq_of_src _ _⟩
  refine isClosedUnderFiniteProducts_of_biprod _ fun X Y => ?_
  rintro ⟨J, _, p, s, h⟩ ⟨K, _, q, t, h'⟩
  refine ⟨J ⊕ K, inferInstance, Sum.elim (fun j => biprod.fst ≫ p j) (fun k => biprod.snd ≫ q k),
    Sum.elim (fun j => s j ≫ biprod.inl) (fun k => t k ≫ biprod.inr), ?_⟩
  have h₁ := congrArg (fun f : X ⟶ X => (biprod.fst ≫ f ≫ biprod.inl : X ⊞ Y ⟶ X ⊞ Y)) h
  have h₂ := congrArg (fun f : Y ⟶ Y => (biprod.snd ≫ f ≫ biprod.inr : X ⊞ Y ⟶ X ⊞ Y)) h'
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.id_comp, Category.assoc]
    at h₁ h₂
  simp [Fintype.sum_sum_type, h₁, h₂]

/-- The dual `Xᘁ` of a direct summand of a sum of copies of the unit object is one too. -/
theorem unitSummands_rightDual {X : C} (h : unitSummands C X) : unitSummands C Xᘁ := by
  obtain ⟨J, _, p, s, h⟩ := h
  let e : (𝟙_ C)ᘁ ≅ 𝟙_ C := rightDualIso HasRightDual.exact exactPairingUnit
  refine ⟨J, inferInstance, fun j => rightAdjointMate (s j) ≫ e.hom,
    fun j => e.inv ≫ rightAdjointMate (p j), ?_⟩
  calc
    _ = ∑ j, rightAdjointMate (p j ≫ s j) := by simp [comp_rightAdjointMate]
    _ = rightAdjointMate (∑ j, p j ≫ s j) := by
      simp only [rightAdjointMate, whiskerLeft_sum, sum_whiskerRight, Preadditive.sum_comp,
        Preadditive.comp_sum]
    _ = 𝟙 _ := by rw [h, rightAdjointMate_id]

/-- The dual `ᘁX` of a direct summand of a sum of copies of the unit object is one too. -/
theorem unitSummands_leftDual {X : C} (h : unitSummands C X) : unitSummands C (ᘁX) := by
  obtain ⟨J, _, p, s, h⟩ := h
  let e : (ᘁ(𝟙_ C)) ≅ 𝟙_ C := leftDualIso HasLeftDual.exact exactPairingUnit
  refine ⟨J, inferInstance, fun j => leftAdjointMate (s j) ≫ e.hom,
    fun j => e.inv ≫ leftAdjointMate (p j), ?_⟩
  calc
    _ = ∑ j, leftAdjointMate (p j ≫ s j) := by simp [comp_leftAdjointMate]
    _ = leftAdjointMate (∑ j, p j ≫ s j) := by
      simp only [leftAdjointMate, whiskerLeft_sum, sum_whiskerRight, Preadditive.sum_comp,
        Preadditive.comp_sum]
    _ = 𝟙 _ := by rw [h, leftAdjointMate_id]

variable [Canon.IsSemisimpleCategory C]

/-- The terms of the upper central series of the proofs are those of the official one. -/
theorem tensorUpperCentralSeries_eq_adjointSeries (n : ℕ) :
    (Canon.tensorUpperCentralSeries C n).prop = adjointSeries C n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext A
    constructor
    · intro h Q hQ hX
      obtain ⟨T, rfl⟩ := (isSerreTensorSubcategory_iff_exists_tensorSubcategory Q).1 hQ
      exact h T fun X hS hP => hX X hS (by rwa [← ih])
    · intro h T hX
      exact h T.prop ((isSerreTensorSubcategory_iff_exists_tensorSubcategory _).2 ⟨T, rfl⟩)
        fun X hS hP => hX X (by rwa [ih])

/-- A tensor subcategory is trivial exactly when the unit object is simple and it is the least
tensor Serre subcategory. -/
theorem isTrivialTensorCategory_iff (S : Canon.TensorSubcategory C) :
    Canon.IsTrivialTensorCategory S.prop.FullSubcategory ↔ Simple (𝟙_ C) ∧
      ∀ X : C, S.prop X ↔ ∀ Q : ObjectProperty C, Q.IsSerreTensorSubcategory → Q X := by
  refine (and_congr_left' S.simple_iff).trans (and_congr_right fun h₁ => ?_)
  refine ⟨fun h X => ⟨fun hX Q hQ => ?_, fun hX => hX _ ?_⟩, fun h X hX => ?_⟩
  · obtain ⟨T, rfl⟩ := (isSerreTensorSubcategory_iff_exists_tensorSubcategory Q).1 hQ
    refine T.prop_of_forall_simple fun Z _ ⟨r⟩ => ?_
    obtain ⟨e⟩ := h ⟨Z, S.prop.prop_of_retract r hX⟩ (S.simple_iff.2 ‹_›)
    exact T.prop.prop_of_iso (S.prop.ι.mapIso e).symm T.prop_unit
  · exact (isSerreTensorSubcategory_iff_exists_tensorSubcategory _).2 ⟨S, rfl⟩
  · have hX' : Simple X.obj := S.simple_iff.1 hX
    obtain ⟨J, _, p, s, hps⟩ : unitSummands C X.obj := (h X.obj).1 X.property _
      ((isSerreTensorSubcategory_iff_exists_tensorSubcategory _).2
        ⟨Canon.TensorSubcategory.ofRetracts (unitSummands C) (fun _ => unitSummands_rightDual)
          fun _ => unitSummands_leftDual, rfl⟩)
    obtain ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      exact id_nonzero X.obj (by rw [← hps]; simp [hall])
    have := isIso_of_hom_simple hj
    exact ⟨S.prop.ι.preimageIso (asIso (p j))⟩

attribute [local instance] Abelian.hasFiniteBiproducts in
omit [MonoidalPreadditive C] in
/-- When the unit object is simple, an object lies in every tensor Serre subcategory exactly when it
is a direct sum of copies of the unit object. -/
theorem forall_isSerreTensorSubcategory_iff [Simple (𝟙_ C)] (X : C) :
    (∀ Q : ObjectProperty C, Q.IsSerreTensorSubcategory → Q X) ↔
      ∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ C) := by
  refine ⟨fun hX => ?_,
    fun ⟨_, ⟨e⟩⟩ _ hQ => FurtherNotions.UpperCentral.prop_of_iso_biproduct_unit hQ e⟩
  obtain ⟨n, S, hS, b, ⟨hb⟩, ⟨e⟩⟩ := Canon.IsSemisimpleCategory.isSemisimpleObject X
  have h i : Nonempty (S i ≅ 𝟙_ C) :=
    have := hS i
    FurtherNotions.nonempty_iso_unit_of_forall_isSerreTensorSubcategory fun Q hQ => by
      have := hQ.1
      have : IsSplitMono (b.ι i ≫ e.inv) := IsSplitMono.mk' ⟨e.hom ≫ b.π i, by simp⟩
      exact Q.prop_of_mono (b.ι i ≫ e.inv) (hX Q hQ)
  exact ⟨n, ⟨e ≪≫ biproduct.uniqueUpToIso S hb ≪≫ biproduct.mapIso fun i => (h i).some⟩⟩

/-- **Nilpotent tensor categories.**  A semisimple tensor category is nilpotent in the sense of the
proofs exactly when its unit object is simple and it is nilpotent in the official sense. -/
theorem isNilpotentTensorCategory_iff :
    Canon.IsNilpotentTensorCategory C ↔ Simple (𝟙_ C) ∧ IsUpperCentralNilpotent C := by
  have : TensorCat.IsSemisimple C := ⟨fun X =>
    have ⟨n, S, hS, b, hb, e⟩ := Canon.IsSemisimpleCategory.isSemisimpleObject X
    ⟨n, S, b, hS, hb, e⟩⟩
  simp only [Canon.IsNilpotentTensorCategory, isTrivialTensorCategory_iff, exists_and_left,
    tensorUpperCentralSeries_eq_adjointSeries,
    Supplements.NilpotentSeries.isUpperCentralNilpotent_iff_exists_adjointSeries]
  exact and_congr_right fun _ => exists_congr fun _ => forall_congr' fun X =>
    iff_congr Iff.rfl (forall_isSerreTensorSubcategory_iff X)

end Published3.Links.NilpotentCategory
