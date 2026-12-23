import Canon.Lemmas.TensorCat.RadfordFourth.QuadrupleDual
import Canon.TensorCat.DistinguishedInvertible

/-!
# The value of the Serre functor at the unit and the distinguished invertible object

In a finite tensor category with simple unit, a projective presentation of the unit gives an object
`TensorCat.Presentation.obj`, the value at the unit of the Serre functor.  It is invertible, and its
inverse is the socle of the projective cover of the unit, which is the distinguished invertible
object in the sense of `TensorCat.IsDistinguishedInvertible`.

## Main results

* `Published.Links.DistinguishedInvertible.isDistinguishedInvertible_iff`: the distinguished
  invertible objects are the left duals of the value of the Serre functor at the unit.
-/

universe w v u

open CategoryTheory MonoidalCategory ExactPairing TensorCat

namespace Published.Links.DistinguishedInvertible

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteTensorCategory k C]
  [RigidCategory C] [Simple (𝟙_ C)]

/-- The left dual of the value of the Serre functor at the unit, computed from any presentation of
the unit, is the socle of the projective cover of the unit. -/
theorem isDistinguishedInvertible_leftDual (A : Presentation k C) :
    IsDistinguishedInvertible (ᘁA.obj : C) := by
  obtain ⟨P, p, hp⟩ := exists_isUniversalProjectiveCover_of_simple k (𝟙_ C)
  obtain ⟨I, -, ι, t, ht, -, -, hι, hess⟩ := exists_isSerreTrace_cover k hp
  have : EnoughProjectives C := CategoryTheory.IsFiniteAbelian.enoughProjectives k
  have hS := fun (Q : C) (_ : Projective Q) => exists_isSerreTrace_of_projective k Q
  have hfin := IsFiniteAbelian.finiteDimensional_hom (k := k) (C := C)
  have := A.isIso_coevaluation hS hfin
  have := A.isIso_evaluation hS hfin
  have := hp.projective
  have := A.isIso_right P Pᘁ ((Pᘁ : C)ᘁ : C) ht
  obtain ⟨d⟩ := nonempty_doubleDual_iso_cover k hp
  let η := asIso (η_ (ᘁA.obj : C) A.obj)
  obtain ⟨i, hD, hi, hsoc⟩ := exists_socle_of_invertible η.symm (asIso (ε_ (ᘁA.obj : C) A.obj))
    (whiskerLeftIso _ (asIso (A.right P Pᘁ ((Pᘁ : C)ᘁ : C) ht)).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso η.symm _ ≪≫ λ_ _ ≪≫ d) hess
  exact ⟨P, p, hp, i, hi, hsoc, fun _ _ _ h => h _ i hD hi⟩

/-- **The value of the Serre functor at the unit and the distinguished invertible object determine
each other**: in a finite tensor category with simple unit, an object satisfies
`TensorCat.IsDistinguishedInvertible` if and only if it is isomorphic to the left dual of
`TensorCat.Presentation.obj`, for every presentation of the unit. -/
theorem isDistinguishedInvertible_iff (A : Presentation k C) (D : C) :
    IsDistinguishedInvertible D ↔ Nonempty (D ≅ (ᘁA.obj : C)) := by
  obtain ⟨P, p, hp, i, hi, hsoc, hmin⟩ := isDistinguishedInvertible_leftDual A
  constructor
  · rintro ⟨P', p', hp', i', hi', hsoc', hmin'⟩
    have := IsFiniteAbelian.finiteDimensional_hom (k := k) P P
    obtain ⟨e, -⟩ := hp.nonempty_iso k hp'
    obtain ⟨f, hf⟩ := hmin' _ (i ≫ e.hom) inferInstance fun S s hS hs => by
      obtain ⟨f, hf⟩ := hsoc S (s ≫ e.inv) hS inferInstance
      exact ⟨f, by rw [← Category.assoc, hf, Category.assoc, e.inv_hom_id, Category.comp_id]⟩
    obtain ⟨g, hg⟩ := hmin _ (i' ≫ e.inv) inferInstance fun S s hS hs => by
      obtain ⟨f, hf⟩ := hsoc' S (s ≫ e.hom) hS inferInstance
      exact ⟨f, by rw [← Category.assoc, hf, Category.assoc, e.hom_inv_id, Category.comp_id]⟩
    have hg' : g ≫ i' = i ≫ e.hom := by
      rw [← hg, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]
    exact ⟨f, g, (cancel_mono i').1 (by rw [Category.assoc, hg', hf, Category.id_comp]),
      (cancel_mono (i ≫ e.hom)).1 (by rw [Category.assoc, hf, hg', Category.id_comp])⟩
  · rintro ⟨e⟩
    refine ⟨P, p, hp, e.hom ≫ i, inferInstance, fun S s hS hs => ?_, fun D' i' hi' h => ?_⟩
    · obtain ⟨f, hf⟩ := hsoc S s hS hs
      exact ⟨f ≫ e.inv, by simp [hf]⟩
    · obtain ⟨f, hf⟩ := hmin D' i' hi' h
      exact ⟨e.hom ≫ f, by rw [Category.assoc, hf]⟩

end Published.Links.DistinguishedInvertible
