/-
Inner products on the morphisms out of a simple object and on their adjoints.
-/
import Canon.Lemmas.Analysis.InnerProductSpace.TensorCore
import Canon.Lemmas.TensorCat.CStar.Inner
import Canon.Lemmas.TensorCat.TracePairing
import Canon.TensorCat.ModuleCategory

/-!
# Inner products on morphism spaces

* `FurtherNotions.GappedBoundary.homInner`: the inner product of the morphisms out of a simple object of
  a C*-category, up to a factor.
* `FurtherNotions.GappedBoundary.adjointInner`: the inner product of the adjoints.
* `FurtherNotions.GappedBoundary.norm_scalarDim_pos`, `FurtherNotions.GappedBoundary.sum_dim_end_pos`: the
  dimensions of simple objects and of their objects of endomorphisms are not zero.
-/

universe v u v₂ u₂

noncomputable section

namespace FurtherNotions.GappedBoundary

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat DaggerCategory
open PivotalCategoryB (scalarDim)
open scoped ComplexOrder

section Hom

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [DaggerCategory D]

/-- In a C*-category the adjoint is positive on the morphisms out of a simple object. -/
theorem endScalar_comp_dagger_pos [IsLocallyFinite ℂ D]
    (hdef : ∀ {X Y : D} (f : X ⟶ Y), dagger f ≫ f = 0 → f = 0) (hpos : IsCStarPositive D)
    {s T : D} [Simple s] (ξ : s ⟶ T) (hξ : ξ ≠ 0) : 0 < endScalar ℂ (ξ ≫ dagger ξ) :=
  have : IsCStarCat D := ⟨hdef, hpos⟩
  (daggerInner_self_nonneg ξ).lt_of_ne' (mt (daggerInner_self_eq_zero_iff ξ).1 hξ)

/-- The inner product of the morphisms from a simple object `s` to `T` for which `⟨ξ, η⟩` is `r`
times the scalar of the endomorphism `ξ† ∘ η` of `s`. -/
@[reducible]
def homInner [IsLocallyFinite ℂ D] {r : ℝ} (hr : 0 < r) {s T : D} [Simple s]
    (hs : ∀ ξ : s ⟶ T, ξ ≠ 0 → 0 < endScalar ℂ (ξ ≫ dagger ξ)) :
    InnerProductSpace.Core ℂ (s ⟶ T) :=
  .scale r hr
    { inner := fun ξ η => endScalar ℂ (η ≫ dagger ξ)
      conj_inner_symm := fun ξ η => conj_daggerInner ξ η
      re_inner_nonneg := fun ξ => by
        rcases eq_or_ne ξ 0 with rfl | h
        · simp [endScalar_zero]
        · exact (Complex.pos_iff.1 (hs ξ h)).1.le
      add_left := fun ξ ξ' η => daggerInner_add_right η ξ ξ'
      smul_left := fun ξ η c => daggerInner_smul_right c η ξ
      definite := fun ξ h => by_contra fun h' => (hs ξ h').ne' h }

/-- The inner product of the adjoints of the vectors of `c`: taking adjoints is antiunitary. -/
@[reducible]
def adjointInner {X Y : D} (c : InnerProductSpace.Core ℂ (X ⟶ Y)) :
    InnerProductSpace.Core ℂ (Y ⟶ X) where
  inner ξ η := c.inner (dagger η) (dagger ξ)
  conj_inner_symm _ _ := c.conj_inner_symm _ _
  re_inner_nonneg _ := c.re_inner_nonneg _
  add_left _ _ _ := by rw [map_add, c.inner_add_right']
  smul_left _ _ _ := by rw [dagger_smul, c.inner_smul_right']
  definite ξ h := (dagger_eq_zero_iff ξ).1 (c.definite _ h)

end Hom

section Dimension

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategoryB C] [hC : IsFusion ℂ C]

/-- The dimension of a simple object is not zero. -/
theorem norm_scalarDim_pos (a : C) [Simple a] : 0 < ‖scalarDim ℂ a‖ :=
  norm_pos_iff.2 (scalarDim_ne_zero_of_simple ℂ hC a)

/-- The object of endomorphisms of a simple object of a module category contains the unit object, so
its dimension is positive. -/
theorem sum_dim_end_pos {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
    [MonoidalLeftAction C M] [hM : IsModuleCategory ℂ C M] (m : M) [Simple m] :
    0 < ∑ᶠ i : SimpleClass C, ‖scalarDim ℂ i.out‖ * Module.finrank ℂ (i.out ⊙ₗ m ⟶ m) := by
  have := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := IsFusion.simple_unit ℂ C
  have := hM.toIsLocallyFinite.finite_hom ((SimpleClass.unit ℂ C).out ⊙ₗ m) m
  obtain ⟨e⟩ : Nonempty ((SimpleClass.unit ℂ C).out ≅ 𝟙_ C) := SimpleClass.nonempty_out_mk_iso _
  have : Nontrivial ((SimpleClass.unit ℂ C).out ⊙ₗ m ⟶ m) :=
    ⟨e.hom ⊵ₗ m ≫ (λₗ m).hom, 0, fun h => id_nonzero m (by
      simpa using congrArg (fun f => (λₗ[C] m).inv ≫ e.inv ⊵ₗ m ≫ f) h)⟩
  let f (i : SimpleClass C) : ℝ := ‖scalarDim ℂ i.out‖ * Module.finrank ℂ (i.out ⊙ₗ m ⟶ m)
  have hf : 0 < f (SimpleClass.unit ℂ C) :=
    mul_pos (norm_scalarDim_pos _) (Nat.cast_pos.2 Module.finrank_pos)
  exact hf.trans_le (single_le_finsum _ (Set.toFinite _) fun i => by positivity)

end Dimension

end FurtherNotions.GappedBoundary
