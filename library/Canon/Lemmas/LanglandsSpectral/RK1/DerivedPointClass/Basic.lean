import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionFormula
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# The class of an object trivialised along a closed point

Let `I : D ⥤ C` be monoidal with a right adjoint `S` and let the unit `𝟙 ⟶ S 𝟙` sit in a
distinguished triangle whose cofibre is `S L`, as for the inclusion of `Y` in `Y × O` where `O`
is the self-intersection of the origin of the affine line and `L` is the twofold shift of the
unit.  An object `M` with `I M ≅ 𝟙` has a class in `𝟙 ⟶ L`, the obstruction to lifting the
trivialisation to a map `M ⟶ 𝟙`.

## Main definitions and results

* `LanglandsSpectral.RankOne.UnitTriangle adj`: the triangle.
* `UnitTriangle.classOf`: the class, with `UnitTriangle.classOf_unit`.
* `UnitTriangle.nonempty_iso_unit_of_classOf_eq_zero`: an object of class zero is trivial.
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

/-- A distinguished triangle on the unit `𝟙 ⟶ S 𝟙` of a monoidal left adjoint, with the cofibre
identified with the image of an object. -/
structure UnitTriangle (adj : I ⊣ S) where
  /-- The fibre of the unit. -/
  fibre : D
  /-- The object of which the cofibre is the image. -/
  degree : C
  /-- The map of the fibre. -/
  incl : fibre ⟶ 𝟙_ D
  /-- The connecting map. -/
  connecting : S.obj (𝟙_ C) ⟶ fibre⟦(1 : ℤ)⟧
  /-- The triangle is distinguished. -/
  mem : Triangle.mk incl (adj.homEquiv _ _ (η I)) connecting ∈ distTriang D
  /-- The cofibre of the unit. -/
  cofibreIso : fibre⟦(1 : ℤ)⟧ ≅ S.obj degree

namespace UnitTriangle

variable {adj : I ⊣ S} (T : UnitTriangle adj)

/-- The connecting map, to the image of the degree. -/
def boundary : S.obj (𝟙_ C) ⟶ S.obj T.degree :=
  T.connecting ≫ T.cofibreIso.hom

/-- The connecting map kills the unit. -/
@[reassoc]
theorem unit_boundary : adj.homEquiv (𝟙_ D) (𝟙_ C) (η I) ≫ T.boundary = 0 := by
  have h : adj.homEquiv (𝟙_ D) (𝟙_ C) (η I) ≫ T.connecting = 0 :=
    comp_distTriang_mor_zero₂₃ _ T.mem
  rw [boundary, ← assoc]
  exact (congrArg (· ≫ T.cofibreIso.hom) h).trans zero_comp

/-- The class of a trivialisation `t` of `M` along `I`. -/
def classOf {M : D} (t : I.obj M ≅ 𝟙_ C) : 𝟙_ C ⟶ T.degree :=
  t.inv ≫ (adj.homEquiv M T.degree).symm (adj.homEquiv _ _ t.hom ≫ T.boundary)

/-- The defining property of the class. -/
theorem lift_boundary {M : D} (t : I.obj M ≅ 𝟙_ C) :
    adj.homEquiv _ _ t.hom ≫ T.boundary = adj.homEquiv _ _ (t.hom ≫ T.classOf t) := by
  rw [classOf, t.hom_inv_id_assoc, Equiv.apply_symm_apply]

/-- The class is fixed by the defining property. -/
theorem classOf_eq {M : D} (t : I.obj M ≅ 𝟙_ C) {c : 𝟙_ C ⟶ T.degree}
    (h : adj.homEquiv _ _ t.hom ≫ T.boundary = adj.homEquiv _ _ (t.hom ≫ c)) :
    T.classOf t = c :=
  (cancel_epi t.hom).1 ((adj.homEquiv _ _).injective ((T.lift_boundary t).symm.trans h))

/-- Trivialisations carried to each other by a map of objects have one class. -/
theorem classOf_congr {M N : D} (f : M ⟶ N) (tM : I.obj M ≅ 𝟙_ C) (tN : I.obj N ≅ 𝟙_ C)
    (h : I.map f ≫ tN.hom = tM.hom) : T.classOf tM = T.classOf tN := by
  refine T.classOf_eq tM ?_
  rw [← h, adj.homEquiv_naturality_left, assoc, T.lift_boundary, ← adj.homEquiv_naturality_left,
    assoc]

variable [Preadditive C] [I.Additive]

/-- The unit has class zero. -/
theorem classOf_unit : T.classOf (Functor.Monoidal.εIso I).symm = 0 := by
  have := adj.right_adjoint_additive
  refine T.classOf_eq _ ?_
  rw [show (Functor.Monoidal.εIso I).symm.hom = η I from rfl, unit_boundary, comp_zero,
    adj.homEquiv_unit, S.map_zero, comp_zero]

/-- An object of class zero maps to the unit by a map that is the trivialisation along `I`. -/
theorem exists_map_of_classOf_eq_zero {M : D} (t : I.obj M ≅ 𝟙_ C) (h : T.classOf t = 0) :
    ∃ f : M ⟶ 𝟙_ D, I.map f ≫ η I = t.hom := by
  have := adj.right_adjoint_additive
  have h₀ : adj.homEquiv _ _ t.hom ≫ T.connecting = 0 := by
    rw [← cancel_mono T.cofibreIso.hom, zero_comp, assoc]
    change _ ≫ T.boundary = 0
    rw [T.lift_boundary, h, comp_zero, adj.homEquiv_unit, S.map_zero, comp_zero]
  obtain ⟨f, hf⟩ : ∃ f : M ⟶ 𝟙_ D, adj.homEquiv _ _ t.hom = f ≫ adj.homEquiv _ _ (η I) :=
    Triangle.coyoneda_exact₃ _ T.mem _ h₀
  refine ⟨f, (adj.homEquiv _ _).injective ?_⟩
  rw [adj.homEquiv_naturality_left, hf]

variable [∀ X : D, (tensorLeft X).CommShift ℤ]
  [∀ X : D, (tensorLeft X).IsTriangulated] [∀ X : D, (tensorRight X).CommShift ℤ]
  [∀ X : D, (tensorRight X).IsTriangulated]

omit [Preadditive C] [I.Additive] in
/-- A map that `I` makes invertible is invertible, by the projection formula for `S` and the
triangle on the unit. -/
theorem isIso_of_isIso_map (T : UnitTriangle adj)
    (hproj : ∀ M B, IsIso (adj.projectionMap M B)) {M N : D} (f : M ⟶ N) [IsIso (I.map f)] :
    IsIso f := by
  obtain ⟨K, g, h, hK⟩ := distinguished_cocone_triangle f
  have hB : ∀ B, IsIso (f ▷ S.obj B) := fun B => by
    have := hproj M B
    have := hproj N B
    have : IsIso (f ▷ S.obj B ≫ adj.projectionMap N B) := by
      rw [adj.projectionMap_naturality_left]; infer_instance
    exact IsIso.of_isIso_comp_right _ (adj.projectionMap N B)
  have hKB : ∀ B, IsZero (K ⊗ S.obj B) := fun B =>
    Triangle.isZero₃_of_isIso₁ _ ((tensorRight (S.obj B)).map_distinguished _ hK) (hB B)
  have h₁ : IsZero (K ⊗ T.fibre⟦(1 : ℤ)⟧) :=
    (hKB T.degree).of_iso ((tensorLeft K).mapIso T.cofibreIso)
  have h₂ : IsZero (K ⊗ T.fibre) :=
    (((shiftFunctor D (-1 : ℤ)).map_isZero (h₁.of_iso
      (((tensorLeft K).commShiftIso (1 : ℤ)).app T.fibre).symm))).of_iso
        ((shiftFunctorCompIsoId D (1 : ℤ) (-1) (add_neg_cancel 1)).app _).symm
  have h₃ : IsZero (K ⊗ 𝟙_ D) :=
    Triangle.isZero₂_of_isZero₁₃ _ ((tensorLeft K).map_distinguished _ T.mem) h₂ (hKB _)
  exact (Triangle.isZero₃_iff_isIso₁ _ hK).1 (h₃.of_iso (ρ_ K).symm)

/-- **An object of class zero is trivial.** -/
theorem nonempty_iso_unit_of_classOf_eq_zero (hproj : ∀ M B, IsIso (adj.projectionMap M B))
    {M : D} (t : I.obj M ≅ 𝟙_ C) (h : T.classOf t = 0) : Nonempty (M ≅ 𝟙_ D) := by
  obtain ⟨f, hf⟩ := T.exists_map_of_classOf_eq_zero t h
  have : IsIso (I.map f ≫ η I) := by rw [hf]; infer_instance
  have : IsIso (I.map f) := IsIso.of_isIso_comp_right _ (η I)
  have := T.isIso_of_isIso_map hproj f
  exact ⟨asIso f⟩

end UnitTriangle

end LanglandsSpectral.RankOne

end
