import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The class of a tensor product

In the setting of `LanglandsSpectral.RankOne.UnitTriangle` the connecting map is a derivation for
the multiplication of `S 𝟙` up to a product of two connecting maps.  When it is one, the class of
a tensor product is the sum of the classes, and objects with inverses and one class are
isomorphic.

## Main results

* `UnitTriangle.exists_derivation_defect`: the connecting map is a derivation up to a product.
* `UnitTriangle.IsDerivation.classOf_tensor`: classes add.
* `UnitTriangle.IsDerivation.nonempty_iso_of_classOf_eq`: the class determines an invertible
  object.
-/

noncomputable section

open CategoryTheory Category Limits Pretriangulated MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LanglandsSpectral.RankOne

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [HasShift D ℤ]
  [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {I : D ⥤ C} [I.Monoidal] {S : C ⥤ D}

namespace UnitTriangle

/-- The trivialisation of a tensor product. -/
def tensorTrivialisation {M N : D} (tM : I.obj M ≅ 𝟙_ C) (tN : I.obj N ≅ 𝟙_ C) :
    I.obj (M ⊗ N) ≅ 𝟙_ C :=
  (Functor.Monoidal.μIso I M N).symm ≪≫ tensorIso tM tN ≪≫ λ_ _

variable [S.LaxMonoidal] {adj : I ⊣ S} [adj.IsMonoidal]

omit [Preadditive D] [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] in
/-- Products of transposes are transposes of products. -/
theorem homEquiv_tensorHom {M N : D} {A B : C} (f : I.obj M ⟶ A) (g : I.obj N ⟶ B) :
    (adj.homEquiv M A f ⊗ₘ adj.homEquiv N B g) ≫ μ S A B =
      adj.homEquiv _ _ (δ I M N ≫ (f ⊗ₘ g)) := by
  simp only [adj.homEquiv_unit, Functor.map_comp]
  rw [adj.unit_app_tensor_comp_map_δ_assoc, ← tensorHom_comp_tensorHom, assoc,
    μ_natural]

variable (T : UnitTriangle adj)

omit [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] in
/-- The unit of the lax structure is the transpose of the unit comparison. -/
theorem homEquiv_η (adj : I ⊣ S) [adj.IsMonoidal] : adj.homEquiv _ _ (η I) = ε S := by
  rw [adj.homEquiv_unit, adj.unit_app_unit_comp_map_η]

/-- The unit followed by the connecting map vanishes, for the lax unit. -/
@[reassoc]
theorem ε_boundary : ε S ≫ T.boundary = 0 := by
  rw [← homEquiv_η adj, T.unit_boundary]

variable [MonoidalPreadditive D] [∀ X : D, (tensorLeft X).CommShift ℤ]
  [∀ X : D, (tensorLeft X).IsTriangulated] [∀ X : D, (tensorRight X).CommShift ℤ]
  [∀ X : D, (tensorRight X).IsTriangulated]

omit [S.LaxMonoidal] [adj.IsMonoidal] [MonoidalPreadditive D]
  [∀ X : D, (tensorRight X).CommShift ℤ] [∀ X : D, (tensorRight X).IsTriangulated] in
/-- A map out of `A ⊗ S 𝟙` killed by the unit factors through the connecting map. -/
theorem exists_whiskerLeft_boundary_comp (A : D) {X : D} (f : A ⊗ S.obj (𝟙_ C) ⟶ X)
    (hf : A ◁ adj.homEquiv (𝟙_ D) (𝟙_ C) (η I) ≫ f = 0) :
    ∃ g : A ⊗ S.obj T.degree ⟶ X, f = A ◁ T.boundary ≫ g := by
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ ((tensorLeft A).map_distinguished _ T.mem) f hf
  refine ⟨A ◁ T.cofibreIso.inv ≫ ((tensorLeft A).commShiftIso (1 : ℤ)).hom.app T.fibre ≫ g,
    hg.trans ?_⟩
  change ((tensorLeft A).map T.connecting ≫ ((tensorLeft A).commShiftIso (1 : ℤ)).hom.app T.fibre) ≫
    g = _
  simp [boundary]
  exact assoc _ _ _

omit [S.LaxMonoidal] [adj.IsMonoidal] [MonoidalPreadditive D]
  [∀ X : D, (tensorLeft X).CommShift ℤ] [∀ X : D, (tensorLeft X).IsTriangulated] in
/-- A map out of `S 𝟙 ⊗ A` killed by the unit factors through the connecting map. -/
theorem exists_boundary_whiskerRight_comp (A : D) {X : D} (f : S.obj (𝟙_ C) ⊗ A ⟶ X)
    (hf : adj.homEquiv (𝟙_ D) (𝟙_ C) (η I) ▷ A ≫ f = 0) :
    ∃ g : S.obj T.degree ⊗ A ⟶ X, f = T.boundary ▷ A ≫ g := by
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ ((tensorRight A).map_distinguished _ T.mem) f hf
  refine ⟨T.cofibreIso.inv ▷ A ≫ ((tensorRight A).commShiftIso (1 : ℤ)).hom.app T.fibre ≫ g,
    hg.trans ?_⟩
  change ((tensorRight A).map T.connecting ≫
    ((tensorRight A).commShiftIso (1 : ℤ)).hom.app T.fibre) ≫ g = _
  simp [boundary]
  exact assoc _ _ _

/-- **The connecting map is a derivation up to a product of two connecting maps.** -/
theorem exists_derivation_defect :
    ∃ E : S.obj T.degree ⊗ S.obj T.degree ⟶ S.obj T.degree,
      μ S (𝟙_ C) (𝟙_ C) ≫ S.map (λ_ (𝟙_ C)).hom ≫ T.boundary =
        T.boundary ▷ _ ≫ μ S T.degree (𝟙_ C) ≫ S.map (ρ_ T.degree).hom +
          _ ◁ T.boundary ≫ μ S (𝟙_ C) T.degree ≫ S.map (λ_ T.degree).hom +
            (T.boundary ⊗ₘ T.boundary) ≫ E := by
  let m₁ : S.obj T.degree ⊗ S.obj (𝟙_ C) ⟶ S.obj T.degree :=
    μ S T.degree (𝟙_ C) ≫ S.map (ρ_ T.degree).hom
  let m₂ : S.obj (𝟙_ C) ⊗ S.obj T.degree ⟶ S.obj T.degree :=
    μ S (𝟙_ C) T.degree ≫ S.map (λ_ T.degree).hom
  let d : S.obj (𝟙_ C) ⊗ S.obj (𝟙_ C) ⟶ S.obj T.degree :=
    μ S (𝟙_ C) (𝟙_ C) ≫ S.map (λ_ (𝟙_ C)).hom ≫ T.boundary -
      T.boundary ▷ _ ≫ m₁ - _ ◁ T.boundary ≫ m₂
  have hu₁ : ε S ▷ S.obj (𝟙_ C) ≫ d = 0 := by
    simp only [d, m₂, Preadditive.comp_sub]
    rw [← comp_whiskerRight_assoc, ε_boundary, MonoidalPreadditive.zero_whiskerRight, zero_comp,
      sub_zero, ← whisker_exchange_assoc]
    rw [← Functor.LaxMonoidal.left_unitality_assoc, ← Functor.LaxMonoidal.left_unitality,
      ← leftUnitor_naturality, sub_self]
  have hu₂ : S.obj (𝟙_ C) ◁ ε S ≫ d = 0 := by
    simp only [d, m₁, Preadditive.comp_sub]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ε_boundary,
      MonoidalPreadditive.whiskerLeft_zero, zero_comp, sub_zero, whisker_exchange_assoc]
    rw [show (λ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom from unitors_equal,
      ← Functor.LaxMonoidal.right_unitality_assoc, ← Functor.LaxMonoidal.right_unitality,
      ← rightUnitor_naturality, sub_self]
  obtain ⟨d₁, hd₁⟩ := T.exists_boundary_whiskerRight_comp _ d
    (by rw [homEquiv_η]; exact hu₁)
  let h : S.obj T.degree ⟶ S.obj T.degree := (ρ_ _).inv ≫ _ ◁ ε S ≫ d₁
  have hh : T.boundary ≫ h = 0 := by
    simp only [h]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← hd₁, hu₂, comp_zero]
  obtain ⟨x', hx'⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ T.mem) (T.cofibreIso.hom ≫ h)
    ((assoc _ _ _).symm.trans hh)
  let x : (𝟙_ D)⟦(1 : ℤ)⟧ ⟶ S.obj T.degree := x'
  have hx : T.cofibreIso.hom ≫ h = -(T.incl⟦(1 : ℤ)⟧' ≫ x) :=
    hx'.trans (Preadditive.neg_comp _ _)
  let a : S.obj T.degree ⟶ (𝟙_ D)⟦(1 : ℤ)⟧ := T.cofibreIso.inv ≫ (-T.incl⟦(1 : ℤ)⟧' )
  have ha : a ≫ x = h := by simp only [a, assoc, Preadditive.neg_comp, ← hx, Iso.inv_hom_id_assoc]
  have hba : T.boundary ≫ a = 0 := by
    have : T.connecting ≫ T.incl⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ T.mem
    simp [a, boundary, this]
  let d₁' := d₁ - a ▷ _ ≫ x ▷ _ ≫ m₁
  have hd₁' : d = T.boundary ▷ _ ≫ d₁' := by
    simp only [d₁', Preadditive.comp_sub]
    rw [← comp_whiskerRight_assoc, hba, MonoidalPreadditive.zero_whiskerRight, zero_comp,
      sub_zero, hd₁]
  have hd₁'' : S.obj T.degree ◁ ε S ≫ d₁' = 0 := by
    simp only [d₁', Preadditive.comp_sub]
    rw [← comp_whiskerRight_assoc, ha, whisker_exchange_assoc]
    simp only [m₁]
    rw [← Functor.LaxMonoidal.right_unitality, rightUnitor_naturality]
    simp only [h, Iso.hom_inv_id_assoc, sub_self]
  obtain ⟨E, hE⟩ := T.exists_whiskerLeft_boundary_comp _ d₁' (by rw [homEquiv_η]; exact hd₁'')
  refine ⟨E, ?_⟩
  rw [tensorHom_def, assoc, ← hE, ← hd₁']
  simp only [d, m₁, m₂]
  abel

omit [MonoidalPreadditive D] [∀ X : D, (tensorLeft X).CommShift ℤ]
  [∀ X : D, (tensorLeft X).IsTriangulated] [∀ X : D, (tensorRight X).CommShift ℤ]
  [∀ X : D, (tensorRight X).IsTriangulated] [adj.IsMonoidal] in
/-- The connecting map is a derivation for the multiplication of `S 𝟙`. -/
def IsDerivation : Prop :=
  μ S (𝟙_ C) (𝟙_ C) ≫ S.map (λ_ (𝟙_ C)).hom ≫ T.boundary =
    T.boundary ▷ _ ≫ μ S T.degree (𝟙_ C) ≫ S.map (ρ_ T.degree).hom +
      _ ◁ T.boundary ≫ μ S (𝟙_ C) T.degree ≫ S.map (λ_ T.degree).hom

/-- The connecting map is a derivation when maps out of the square of `S L` to it vanish. -/
theorem isDerivation_of_forall_eq_zero
    (h : ∀ E : S.obj T.degree ⊗ S.obj T.degree ⟶ S.obj T.degree, E = 0) : T.IsDerivation := by
  obtain ⟨E, hE⟩ := T.exists_derivation_defect
  rw [h E, comp_zero, add_zero] at hE
  exact hE

variable [Preadditive C] [I.Additive] {T}

omit [MonoidalPreadditive D] [∀ X : D, (tensorLeft X).CommShift ℤ]
  [∀ X : D, (tensorLeft X).IsTriangulated] [∀ X : D, (tensorRight X).CommShift ℤ]
  [∀ X : D, (tensorRight X).IsTriangulated] in
/-- **Classes add** when the connecting map is a derivation. -/
theorem IsDerivation.classOf_tensor (h : T.IsDerivation) {M N : D} (tM : I.obj M ≅ 𝟙_ C)
    (tN : I.obj N ≅ 𝟙_ C) :
    T.classOf (tensorTrivialisation tM tN) = T.classOf tM + T.classOf tN := by
  have := adj.right_adjoint_additive
  refine T.classOf_eq _ ?_
  have hl : adj.homEquiv _ _ (tensorTrivialisation tM tN).hom =
      (adj.homEquiv _ _ tM.hom ⊗ₘ adj.homEquiv _ _ tN.hom) ≫ μ S (𝟙_ C) (𝟙_ C) ≫
        S.map (λ_ (𝟙_ C)).hom := by
    rw [← assoc, homEquiv_tensorHom, ← adj.homEquiv_naturality_right]
    simp [tensorTrivialisation]
  rw [IsDerivation] at h
  rw [hl, assoc, assoc, h, Preadditive.comp_add, ← tensorHom_id,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, comp_id,
    comp_id, T.lift_boundary, T.lift_boundary, ← assoc (_ ⊗ₘ _), homEquiv_tensorHom,
    ← adj.homEquiv_naturality_right,
    ← assoc (_ ⊗ₘ _), homEquiv_tensorHom, ← adj.homEquiv_naturality_right]
  simp only [adj.homEquiv_unit, ← Preadditive.comp_add, ← S.map_add]
  congr 2
  simp only [tensorTrivialisation, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    tensorIso_hom, assoc, Preadditive.comp_add]
  congr 1
  · rw [show (tM.hom ≫ T.classOf tM ⊗ₘ tN.hom) = (tM.hom ⊗ₘ tN.hom) ≫ T.classOf tM ▷ _ by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, comp_id],
      assoc, rightUnitor_naturality, unitors_equal]
  · rw [show (tM.hom ⊗ₘ tN.hom ≫ T.classOf tN) = (tM.hom ⊗ₘ tN.hom) ≫ _ ◁ T.classOf tN by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, comp_id], assoc, leftUnitor_naturality]

/-- The trivialisation of an inverse induced by a trivialisation. -/
def inverseTrivialisation {N N' : D} (e : N' ⊗ N ≅ 𝟙_ D) (tN : I.obj N ≅ 𝟙_ C) :
    I.obj N' ≅ 𝟙_ C :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ tN.symm ≪≫ Functor.Monoidal.μIso I N' N ≪≫ I.mapIso e ≪≫
    (Functor.Monoidal.εIso I).symm

omit [Preadditive D] [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [S.LaxMonoidal] [MonoidalPreadditive D]
  [∀ X : D, (tensorLeft X).CommShift ℤ] [∀ X : D, (tensorLeft X).IsTriangulated]
  [∀ X : D, (tensorRight X).CommShift ℤ] [∀ X : D, (tensorRight X).IsTriangulated]
  [Preadditive C] [I.Additive] in
/-- The two trivialisations of `N' ⊗ N` agree. -/
theorem map_comp_η_eq_tensorTrivialisation {N N' : D} (e : N' ⊗ N ≅ 𝟙_ D)
    (tN : I.obj N ≅ 𝟙_ C) :
    I.map e.hom ≫ η I = (tensorTrivialisation (inverseTrivialisation e tN) tN).hom := by
  simp only [tensorTrivialisation, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    tensorIso_hom, tensorHom_def', assoc]
  rw [unitors_equal, rightUnitor_naturality]
  simp [inverseTrivialisation]

/-- **The class determines an invertible object.** -/
theorem IsDerivation.nonempty_iso_of_classOf_eq (hd : T.IsDerivation)
    (hproj : ∀ M B, IsIso (adj.projectionMap M B))
    {M N N' : D} (e : N' ⊗ N ≅ 𝟙_ D) (tM : I.obj M ≅ 𝟙_ C) (tN : I.obj N ≅ 𝟙_ C)
    (h : T.classOf tM = T.classOf tN) : Nonempty (M ≅ N) := by
  have h₀ : T.classOf (inverseTrivialisation e tN) + T.classOf tN = 0 := by
    rw [← hd.classOf_tensor, ← T.classOf_unit]
    exact T.classOf_congr e.hom _ _ (map_comp_η_eq_tensorTrivialisation e tN)
  obtain ⟨i⟩ := T.nonempty_iso_unit_of_classOf_eq_zero hproj
    (tensorTrivialisation tM (inverseTrivialisation e tN))
    (by rw [hd.classOf_tensor, h, add_comm, h₀])
  exact ⟨(ρ_ M).symm ≪≫ whiskerLeftIso M e.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso i N ≪≫
    λ_ N⟩

omit [MonoidalPreadditive D] [∀ X : D, (tensorLeft X).CommShift ℤ]
  [∀ X : D, (tensorLeft X).IsTriangulated] [∀ X : D, (tensorRight X).CommShift ℤ]
  [∀ X : D, (tensorRight X).IsTriangulated] [S.LaxMonoidal] [adj.IsMonoidal]
  [Preadditive C] [I.Additive] in
variable (T) in
/-- When endomorphisms of the unit lift along `I`, all trivialisations have one class. -/
theorem classOf_eq_classOf
    (hend : ∀ a : 𝟙_ C ⟶ 𝟙_ C, ∃ b : 𝟙_ D ⟶ 𝟙_ D, I.map b ≫ η I = η I ≫ a)
    {M : D} (t t' : I.obj M ≅ 𝟙_ C) : T.classOf t = T.classOf t' := by
  obtain ⟨b, hb⟩ := hend (t.inv ≫ t'.hom)
  refine (T.classOf_congr ((ρ_ M).inv ≫ M ◁ b ≫ (ρ_ M).hom) t' t ?_).symm
  have h : I.map ((ρ_ M).inv ≫ M ◁ b ≫ (ρ_ M).hom) =
      (ρ_ (I.obj M)).inv ≫ I.obj M ◁ (ε I ≫ I.map b ≫ η I) ≫ (ρ_ (I.obj M)).hom := by
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, assoc,
      MonoidalCategory.whiskerLeft_comp]
    simp
  rw [h, hb, Functor.Monoidal.ε_η_assoc, assoc, assoc, ← rightUnitor_naturality,
    whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, ← unitors_equal,
    leftUnitor_naturality, unitors_equal, Iso.inv_hom_id_assoc, t.hom_inv_id_assoc]

end UnitTriangle

end LanglandsSpectral.RankOne

end
