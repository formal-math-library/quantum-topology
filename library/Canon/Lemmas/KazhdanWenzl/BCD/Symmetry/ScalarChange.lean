/-
A braided categorification after an automorphism of the field of scalars.
-/
import Canon.KazhdanWenzl.BraidedCategorification
import Canon.TensorCat.RSymbol

/-!
# A change of scalars in a braided categorification

An automorphism `σ` of the field `k` turns a `k`-linear category into another one, with the same
morphisms and the scalar action `a • f` replaced by `σ a • f`. A braided categorification of a
ring with distinguished set stays one: the category, the tensor product, the braiding and the
identification of the Grothendieck ring are kept, and only the scalars attached to morphisms
move, by `σ.symm`.

* `TubaWenzl.BraidedCategorification.scalarTwist`: the new categorification.
* `TubaWenzl.BraidedCategorification.rSymbol_scalarTwist_iff`: R-symbols that are scalars.
-/

open CategoryTheory MonoidalCategory

namespace TubaWenzl

universe w' w v u

variable {k : Type w'} [Field k] (σ : k ≃+* k)

section Linear

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

variable (C) in
/-- The `k`-linear structure with the same morphisms in which `a` acts as `σ a`. -/
@[instance_reducible]
def scalarLinear : Linear k C where
  homModule X Y := Module.compHom (X ⟶ Y) (σ : k →+* k)
  smul_comp X Y Z a f g := Linear.smul_comp X Y Z (σ a) f g
  comp_smul X Y Z f a g := Linear.comp_smul X Y Z f (σ a) g

variable [MonoidalCategory C]

/-- A tensor category stays one after a change of scalars. -/
theorem isTensor_scalarLinear [h : TensorCat.IsTensor k C] :
    @TensorCat.IsTensor k _ C _ _ (scalarLinear σ C) _ := by
  have hfin : ∀ X Y : C,
      @Module.Finite k (X ⟶ Y) _ _ ((scalarLinear σ C).homModule X Y) := fun X Y => by
    obtain ⟨s, hs⟩ := (h.finite_hom X Y).fg_top
    have hall : ∀ f : X ⟶ Y, f ∈ Submodule.span k (s : Set (X ⟶ Y)) := fun f => by
      rw [hs]; exact Submodule.mem_top
    have key : ∀ (a : k) (g : X ⟶ Y), a • g = σ (σ.symm a) • g := fun a g => by
      rw [σ.apply_symm_apply]
    let _ : Module k (X ⟶ Y) := (scalarLinear σ C).homModule X Y
    refine ⟨⟨s, ?_⟩⟩
    rw [eq_top_iff]
    rintro f -
    have hf := hall f
    induction hf using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span hg
    | zero => exact Submodule.zero_mem _
    | add g g' _ _ hg hg' => exact Submodule.add_mem _ hg hg'
    | smul a g _ hg =>
      rw [key a g]
      exact Submodule.smul_mem _ (σ.symm a) hg
  have := h.monoidalPreadditiveB
  have := h.monoidalLinear
  exact @TensorCat.IsTensor.mk k _ C _ _ (scalarLinear σ C) _
    (@TensorCat.IsMultitensor.mk k _ C _ _ (scalarLinear σ C) _
      (@TensorCat.IsLocallyFinite.mk k _ C _ _ (scalarLinear σ C) h.abelian hfin h.hasFiniteLength)
      h.rigid h.monoidalPreadditiveB
      (@MonoidalLinear.mk k _ C _ _ (scalarLinear σ C) _ _
        (fun X _ _ a f => MonoidalLinear.whiskerLeft_smul X (σ a) f)
        (fun a _ _ f X => MonoidalLinear.smul_whiskerRight (σ a) f X)))
    (h.unit_end.comp σ.bijective)

end Linear

namespace BraidedCategorification

variable [IsAlgClosed k] {A : Type w} [Ring A] {B : Set A}
  (𝒞 : BraidedCategorification.{w', w, v, u} k B)

/-- The braided categorification in which the scalar `a` acts as `σ a` does in `𝒞`. -/
def scalarTwist : BraidedCategorification.{w', w, v, u} k B where
  C := 𝒞.C
  category := 𝒞.category
  abelian := 𝒞.abelian
  isSemisimple := 𝒞.isSemisimple
  linear := scalarLinear σ 𝒞.C
  monoidal := 𝒞.monoidal
  braided := 𝒞.braided
  isTensor := isTensor_scalarLinear σ (h := 𝒞.isTensor)
  iso := 𝒞.iso

/-- An R-symbol is the scalar `a` after the change of scalars exactly when it was the scalar
`σ a`. -/
theorem rSymbol_scalarTwist_iff (X Y : (𝒞.scalarTwist σ).C) (a : k) :
    TensorCat.rSymbol k X X Y = a • LinearMap.id ↔
      TensorCat.rSymbol k (@id 𝒞.C X) (@id 𝒞.C X) (@id 𝒞.C Y) = σ a • LinearMap.id :=
  ⟨fun h => LinearMap.ext fun f => LinearMap.congr_fun h f,
    fun h => LinearMap.ext fun f => LinearMap.congr_fun h f⟩

end BraidedCategorification

end TubaWenzl
