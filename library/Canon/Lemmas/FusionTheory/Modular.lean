/-
Nondegenerate braidings of fusion theories are those of modular categories.
-/
import Canon.FusionTheory.Nondegenerate
import Canon.Lemmas.DefectTQFT.Walls.LocalModular
import Canon.Lemmas.FusionTheory.UnitaryCoordinates
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.PointedBraided.MugerCentre
import Canon.Lemmas.TensorCat.Unitary.PositiveTwist

/-!
# Nondegenerate braided fusion theories

A braided fusion theory that gives the coordinates of a braided fusion category is nondegenerate
exactly when the only transparent simple object of the category is the unit object.

## Main results

* `FusionTheory.Braiding.IsCoordinatesOf.isNondegenerate_iff`
* `FusionTheory.Braiding.IsCoordinatesOf.isNondegenerate_iff_isModular`
* `FusionTheory.exists_isCoordinatesOf_isNondegenerate`: unitary modular categories.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace FusionTheory.Braiding.IsCoordinatesOf

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M} {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] {B : T.Braiding}
  {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}

/-- Morphisms out of an object are detected on the objects of the labels. -/
theorem hom_ext (h : B.IsCoordinatesOf θ S) {X Y : C} {f g : X ⟶ Y}
    (hfg : ∀ c (v : S c ⟶ X), v ≫ f = v ≫ g) : f = g := by
  obtain ⟨n, P, b, hP, ⟨hb⟩, ⟨i⟩⟩ := h.2.2.1.isSemisimpleObject X
  have h1 : 𝟙 X = ∑ j, (i.hom ≫ b.π j) ≫ b.ι j ≫ i.inv := by
    have h2 := congrArg (fun t => i.hom ≫ t ≫ i.inv) (Limits.IsBilimit.total hb)
    simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h2.symm
  rw [← Category.id_comp f, ← Category.id_comp g, h1, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨c, ⟨φ⟩⟩ := h.2.2.2.2.2.2.1 (P j) (hP j)
  have h3 := congrArg (fun t => i.hom ≫ b.π j ≫ φ.hom ≫ t) (hfg c (φ.inv ≫ b.ι j ≫ i.inv))
  simpa using h3

/-- The objects of two labels centralise each other exactly when the double exchanges of the labels
are the identity. -/
theorem centralize_iff (h : B.IsCoordinatesOf θ S) (x a : M) :
    Centralize (S x) (S a) ↔ ∀ c, B.R x a c * B.R a x c = 1 := by
  obtain ⟨unit, e, -, -, -, hB⟩ := h.2.2.2.2.2.2.2.2.2.2
  have hββ (c : M) (ψ : T.V x a c) : e x a c ψ ≫ (β_ (S x) (S a)).hom ≫ (β_ (S a) (S x)).hom =
      ∑ ψ', (B.R x a c * B.R a x c) ψ ψ' • e x a c ψ' := by
    rw [← Category.assoc, hB, Preadditive.sum_comp]
    simp only [Linear.smul_comp, hB, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply]
  constructor
  · intro hc c
    ext ψ ψ'
    have h1 := hββ c ψ
    rw [hc, Category.comp_id] at h1
    have h2 := congrArg (fun v => (e x a c).repr v ψ') h1
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
    rw [← h2, Matrix.one_apply]
  · intro hc
    refine h.hom_ext fun c v => ?_
    rw [← (e x a c).sum_repr v, Category.comp_id, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [Linear.smul_comp, hββ, hc]
    simp [Matrix.one_apply]

/-- **A braided fusion theory is nondegenerate exactly when its category is**: when the transparent
objects are the sums of copies of the unit object. -/
theorem isNondegenerate_iff [IsFusion ℂ C] (h : B.IsCoordinatesOf θ S) :
    B.IsNondegenerate ↔ HasTrivialMugerCenter C := by
  have : IsLocallyFinite ℂ C := IsMultitensor.toIsLocallyFinite
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsFusion.simple_unit (k := ℂ) C
  have hex := h.2.2.2.2.2.2.1
  have hne := h.2.2.2.2.2.1
  have hunit : Nonempty (S T.one ≅ 𝟙_ C) := ⟨h.2.2.2.2.2.2.2.2.2.2.choose⟩
  have ht (x : M) : mugerCenter C (S x) ↔ ∀ a c, B.R x a c * B.R a x c = 1 := by
    refine ⟨fun hx a => (h.centralize_iff x a).1 (hx _ trivial), fun hx =>
      mugerCenter_of_forall_simple ℂ fun X hX => ?_⟩
    obtain ⟨a, ⟨φ⟩⟩ := hex X hX
    exact ((h.centralize_iff x a).2 (hx a)).of_iso_right φ.symm
  rw [hasTrivialMugerCenter_iff_forall_simple ℂ]
  constructor
  · intro hB X hX hXt
    obtain ⟨x, ⟨φ⟩⟩ := hex X hX
    have hx : x = T.one := by
      by_contra hx
      obtain ⟨a, c, hac⟩ := hB x hx
      exact hac ((ht x).1 (fun Y hY => (hXt Y hY).of_iso_left φ) a c)
    subst hx
    exact hunit.map fun u => φ ≪≫ u
  · intro hC x hx
    by_contra! h0
    exact hx (hne _ _ ((hC _ (h.2.2.2.2.1 x) ((ht x).2 h0)).map2 (fun p q => p ≪≫ q.symm) hunit))

/-- A braided fusion theory is nondegenerate exactly when its category is modular: when the S-matrix
is nondegenerate. -/
theorem isNondegenerate_iff_isModular [RightRigidCategory C] (h : B.IsCoordinatesOf θ S)
    (hθ : IsPremodular ℂ θ) : B.IsNondegenerate ↔ IsModular ℂ θ := by
  have := hθ.1
  rw [h.isNondegenerate_iff]
  exact ⟨DefectTQFT.Walls.isModular_of_hasTrivialMugerCenter hθ.2,
    DefectTQFT.Walls.hasTrivialMugerCenter_of_isModular⟩

end FusionTheory.Braiding.IsCoordinatesOf

/-- **Every unitary modular category has a nondegenerate braided fusion theory as its coordinates.**
Let `S a` be the simple objects, one in each class. -/
theorem FusionTheory.exists_isCoordinatesOf_isNondegenerate {M : Type w} [Fintype M] [DecidableEq M]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] [DaggerCategory C]
    [IsUnitaryModular C] {S : M → C} [∀ a, Simple (S a)] (hne : ∀ a b, Nonempty (S a ≅ S b) → a = b)
    (hex : ∀ X : C, Simple X → ∃ a, Nonempty (X ≅ S a)) :
    ∃ (T : FusionTheory M) (B : T.Braiding) (θ : 𝟭 C ≅ 𝟭 C),
      IsModular ℂ θ ∧ B.IsNondegenerate ∧ B.IsCoordinatesOf θ S := by
  have := FurtherNotions.isCStarFusion C
  obtain ⟨θ, hθ⟩ := exists_isPositiveTwist_of_isCStarFusion (C := C)
  obtain ⟨T, B, h⟩ := exists_isCoordinatesOf hne hex hθ
  have hB := h.isNondegenerate_iff.2 IsUnitaryModular.hasTrivialMugerCenter
  exact ⟨T, B, θ, (h.isNondegenerate_iff_isModular hθ.1).1 hB, hB, h⟩
