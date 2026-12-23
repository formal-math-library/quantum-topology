/-
Relative spherical categories with an ambidextrous trace.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.AmbidextrousTrace
import Canon.RelativeModular.Spherical

/-!
# Relative spherical categories with an ambidextrous trace

The modified dimension of a relative spherical category is only asked to respect the cuts of
trivalent graphs. When it is the value at the identities of an ambidextrous trace on the generic
simple objects, it respects the partial traces of all endomorphisms of `V ⊗ W`, and graphs of any
valence can be cut.

## Main definitions

* `RelativeModular.IsAmbidextrousSpherical k 𝒞 X d`: a relative spherical category whose modified
  dimension has this law.

## Main results

* `RelativeModular.IsRelativeSpherical.isAmbidextrousSpherical`: the law of an ambidextrous trace.
-/

open CategoryTheory MonoidalCategory

universe w₁ w v u

namespace RelativeModular

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]

/-- A relative spherical category whose modified dimension respects the partial traces of all
endomorphisms of the tensor product of two generic simple objects. -/
structure IsAmbidextrousSpherical (𝒞 : G → ObjectProperty C) (X : Set G) (d : C → k) : Prop extends
    IsRelativeSpherical k 𝒞 X d where
  /-- If an endomorphism of `V ⊗ W` has the partial trace `a` on `V` and `b` on `W`, then
  `d V * a = d W * b`. -/
  ambidextrous : ∀ V W : C, IsGenericSimple k 𝒞 X V → IsGenericSimple k 𝒞 X W →
    ∀ (f : V ⊗ W ⟶ V ⊗ W) (a b : k),
      TensorCat.partialTracePlus PivotalCategoryB.pivotalNatIso f = a • 𝟙 V →
        TensorCat.partialTraceMinus PivotalCategoryB.pivotalNatIso f = b • 𝟙 W →
          d V * a = d W * b

variable {k} {𝒞 : G → ObjectProperty C} {X : Set G} {d : C → k}

/-- The modified dimension has the law for all endomorphisms when it consists of the values at the
identities of an ambidextrous trace on the generic simple objects. -/
theorem IsRelativeSpherical.isAmbidextrousSpherical (h : IsRelativeSpherical k 𝒞 X d)
    (hd : ∃ t : ∀ V : C, (V ⟶ V) →ₗ[k] k,
      FurtherTheory.IsAmbidextrousTrace k (IsGenericSimple k 𝒞 X) t ∧
        ∀ V, IsGenericSimple k 𝒞 X V → t V (𝟙 V) = d V) : IsAmbidextrousSpherical k 𝒞 X d where
  toIsRelativeSpherical := h
  ambidextrous _ _ hV hW f _ _ ha hb := by
    obtain ⟨t, ht, hd⟩ := hd
    exact (ht.isPairwiseAmbidextrous (fun _ hV => hV.1) h.isTrivalentAmbidextrous.rightDual_mem
      fun V hV => ⟨(hd V hV).symm, h.dim_rightDual V hV⟩).mul_eq_mul hV hW f ha hb

end RelativeModular
