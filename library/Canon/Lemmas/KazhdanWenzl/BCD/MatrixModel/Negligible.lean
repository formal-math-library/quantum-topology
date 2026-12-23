/-
The quotient of the generated system of a braiding datum by the negligible arrays.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.Charge
import Canon.Lemmas.TensorCat.EndRing
import Canon.TensorCat.QuotientBraided
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Jacobson.Semiprimary

/-!
# The negligible quotient of a braiding datum

* `KazhdanWenzl.BraidDatum.negligible`: the arrays whose charged sum against every array in the
  opposite direction vanishes form a tensor ideal.
* `KazhdanWenzl.BraidDatum.Model`: the quotient, a linear braided category with finite-dimensional
  spaces of morphisms (`finite_hom_model`), regular endomorphisms (`exists_regular_model`),
  nondegenerate composition (`exists_comp_ne_zero`) and scalar endomorphisms of the unit object
  (`bijective_algebraMap_unit`).
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory WordArray

universe u w

namespace BraidDatum

variable {k : Type u} [Field k] {P : TubaWenzl.Param k} {ι : Type w} [Fintype ι]
  [DecidableEq ι] (B : BraidDatum P ι)

/-- The morphisms whose charged sum against every opposite morphism vanishes. -/
def negligibleHom (X Y : B.system.Cat) : Submodule k (X ⟶ Y) where
  carrier := {f | ∀ g : Y ⟶ X, B.charged X.as (f ≫ g).1 = 0}
  zero_mem' g := by simp
  add_mem' {f f'} hf hf' g := by
    rw [Preadditive.add_comp, WordSystem.add_val, map_add, hf g, hf' g, add_zero]
  smul_mem' c f hf g := by
    rw [Linear.smul_comp, WordSystem.smul_val, map_smul, hf g, smul_zero]

/-- The charged sums of `f ≫ g` and of `g ≫ f` agree. -/
theorem charged_comp_swap {X Y : B.system.Cat} (f : X ⟶ Y) (g : Y ⟶ X) :
    B.charged X.as (f ≫ g).1 = B.charged Y.as (g ≫ f).1 :=
  B.charged_comp_comm f.2 g.1

/-- A negligible morphism composed with any morphism before it is negligible. -/
theorem negligible_comp_left {X Y Z : B.system.Cat} {f : X ⟶ Y} (hf : f ∈ B.negligibleHom X Y)
    (h : Z ⟶ X) : h ≫ f ∈ B.negligibleHom Z Y := fun g => by
  rw [Category.assoc, B.charged_comp_swap, Category.assoc]
  exact hf (g ≫ h)

/-- A negligible morphism composed with any morphism after it is negligible. -/
theorem negligible_comp_right {X Y Z : B.system.Cat} {f : X ⟶ Y} (hf : f ∈ B.negligibleHom X Y)
    (h : Y ⟶ Z) : f ≫ h ∈ B.negligibleHom X Z := fun g => by
  rw [Category.assoc]
  exact hf (h ≫ g)

/-- A negligible array with strands added on the right is negligible. -/
theorem charged_padR_comp_eq_zero {m n : ℕ} {f : Arr k ι} (hfs : f ∈ B.system.hom m n)
    (hf : ∀ g ∈ B.system.hom n m, B.charged m (comp n f g) = 0) :
    ∀ r g, g ∈ B.system.hom (n + r) (m + r) →
      B.charged (m + r) (comp (n + r) (padR m n f r) g) = 0
  | 0, g, hg => by
    rw [padR_zero (B.system.hom_le _ _ hfs)]
    exact hf g hg
  | r + 1, g, hg => by
    have hs : padR m n f r ∈ space k ι (m + r) (n + r) := padR_mem (B.system.hom_le _ _ hfs) r
    rw [← padR_padR m n f r 1, ← Nat.add_assoc m r 1, ← Nat.add_assoc n r 1, ← B.charged_close,
      B.close_comp_left hs]
    exact charged_padR_comp_eq_zero hfs hf r _ (B.close_mem_hom hg)

/-- A negligible morphism tensored with an identity on the right is negligible. -/
theorem negligible_whiskerRight {X Y : B.system.Cat} {f : X ⟶ Y} (hf : f ∈ B.negligibleHom X Y)
    (Z : B.system.Cat) : f ▷ Z ∈ B.negligibleHom (X ⊗ Z) (Y ⊗ Z) := fun g =>
  B.charged_padR_comp_eq_zero f.2 (fun g hg => hf ⟨g, hg⟩) Z.as g.1 g.2

/-- A negligible morphism tensored with an identity on the left is negligible. -/
theorem negligible_whiskerLeft (Z : B.system.Cat) {X Y : B.system.Cat} {f : X ⟶ Y}
    (hf : f ∈ B.negligibleHom X Y) : Z ◁ f ∈ B.negligibleHom (Z ⊗ X) (Z ⊗ Y) := by
  have h : Z ◁ f = (β_ Z X).hom ≫ f ▷ Z ≫ (β_ Z Y).inv := by
    rw [← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h]
  exact B.negligible_comp_left (B.negligible_comp_right (B.negligible_whiskerRight hf Z) _) _

/-- The negligible tensor ideal of the generated system. -/
def negligible : TensorIdeal k B.system.Cat where
  hom := B.negligibleHom
  comp_mem hα β γ := ⟨B.negligible_comp_left hα γ, B.negligible_comp_right hα β⟩
  tensor_mem {X Y Z T α} hα β := by
    refine ⟨?_, ?_⟩
    · rw [tensorHom_def]
      exact B.negligible_comp_right (B.negligible_whiskerRight hα Z) _
    · rw [tensorHom_def]
      exact B.negligible_comp_left (B.negligible_whiskerLeft T hα) _

/-- The quotient of the generated system by the negligible morphisms. -/
abbrev Model := B.negligible.Quotient

/-- The functor onto the model. -/
abbrev toModel : B.system.Cat ⥤ B.Model := B.negligible.quotientFunctor

/-- The spaces of morphisms of the model are finite dimensional. -/
theorem finite_hom_model (X Y : B.Model) : Module.Finite k (X ⟶ Y) := by
  have := WordSystem.finiteDimensional_hom (S := B.system) X.as Y.as
  exact Module.Finite.of_surjective (B.toModel.mapLinearMap k (X := X.as) (Y := Y.as))
    (B.negligible.quotientFunctor_map_surjective X.as Y.as)

/-- Composition in the model pairs opposite morphism spaces without kernel. -/
theorem exists_comp_ne_zero {X Y : B.Model} (f : X ⟶ Y) (hf : f ≠ 0) :
    ∃ g : Y ⟶ X, f ≫ g ≠ 0 := by
  obtain ⟨X, rfl⟩ := B.negligible.quotientFunctor_obj_surjective X
  obtain ⟨Y, rfl⟩ := B.negligible.quotientFunctor_obj_surjective Y
  obtain ⟨f, rfl⟩ := B.negligible.quotientFunctor_map_surjective X Y f
  by_contra h
  push Not at h
  refine hf ((B.negligible.quotientFunctor_map_eq_zero_iff f).2 fun g => ?_)
  have h' := h (B.toModel.map g)
  rw [← Functor.map_comp, B.negligible.quotientFunctor_map_eq_zero_iff] at h'
  have h'' := h' (𝟙 X)
  rwa [Category.comp_id] at h''

/-- The radical of the endomorphisms of a degree is negligible. -/
theorem jacobson_subset_negligible (X : B.system.Cat) {f : End X}
    (hf : f ∈ Ring.jacobson (End X)) : f ∈ B.negligible.hom X X := by
  intro g
  have : Module.Finite k (End X) := WordSystem.finiteDimensional_hom X X
  have : IsScalarTower k (End X) (End X) := IsScalarTower.right
  have : IsArtinianRing (End X) := IsArtinianRing.of_finite k _
  obtain ⟨N, hN⟩ := IsSemiprimaryRing.isNilpotent (R := End X)
  have hmem : (End.of g * f : End X) ∈ Ring.jacobson (End X) := Ideal.mul_mem_left _ _ hf
  exact B.charged_eq_zero_of_isNilpotent (n := X.as) (f := End.of g * f)
    ⟨N, by simpa [hN] using Ideal.pow_mem_pow hmem N⟩

/-- The endomorphisms in the model are regular. -/
theorem exists_regular_model (X : B.Model) (f : X ⟶ X) : ∃ g : X ⟶ X, f ≫ g ≫ f = f := by
  obtain ⟨X, rfl⟩ := B.negligible.quotientFunctor_obj_surjective X
  obtain ⟨f, rfl⟩ := B.negligible.quotientFunctor_map_surjective X X f
  have : Module.Finite k (End X) := WordSystem.finiteDimensional_hom X X
  have : IsScalarTower k (End X) (End X) := IsScalarTower.right
  have : IsArtinianRing (End X) := IsArtinianRing.of_finite k _
  obtain ⟨b, hb⟩ := TensorCat.exists_mul_mul_eq_of_isSemisimpleRing
    (Ideal.Quotient.mk (Ring.jacobson (End X)) (End.of f))
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨B.toModel.map g, ?_⟩
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at hb
  rw [← Functor.map_comp, ← Functor.map_comp, B.negligible.quotientFunctor_map_eq_iff]
  exact B.jacobson_subset_negligible X hb

/-- The endomorphisms of the unit object of the model are the scalars. -/
theorem bijective_algebraMap_unit :
    Function.Bijective (algebraMap k (End (𝟙_ B.Model))) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    rw [Algebra.algebraMap_eq_smul_one] at hc
    have h : B.toModel.map (c • 𝟙 (𝟙_ B.system.Cat)) = 0 := by
      rw [Functor.map_smul, CategoryTheory.Functor.map_id]
      exact hc
    have h' := (B.negligible.quotientFunctor_map_eq_zero_iff _).1 h (𝟙 _)
    rw [Category.comp_id, WordSystem.smul_val, map_smul] at h'
    change c • B.charged 0 (one k ι 0) = 0 at h'
    rwa [B.charged_one, pow_zero, smul_eq_mul, mul_one] at h'
  · intro f
    obtain ⟨φ, rfl⟩ := B.negligible.quotientFunctor_map_surjective _ _ f
    obtain ⟨x, hx⟩ := B.strandHom_surjective 0 φ
    obtain ⟨c, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one P.r P.d (-P.eta) zero_le_one x
    refine ⟨c, ?_⟩
    rw [← hx, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    refine Eq.symm ?_
    change B.toModel.map (c • 𝟙 (𝟙_ B.system.Cat)) = c • 𝟙 (𝟙_ B.Model)
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
    rfl

end BraidDatum

end KazhdanWenzl
