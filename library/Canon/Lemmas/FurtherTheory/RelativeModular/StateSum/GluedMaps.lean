/-
The pairing at glued vertices under isomorphisms of the ends.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.GluedVertex
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.VertexNaturality

/-!
# Glued vertices under isomorphisms of the ends

Isomorphisms of the ends of two glued tetrahedra that respect the evaluations and agree on the
glued ends keep the pairing of the vectors at the glued vertices.

## Main results

* `SpineCalculus.edgeEnd_glued`: a glued end.
* `SpineCalculus.vertexPairing_vertexMap`: the pairing is natural.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w₁ w v u

namespace SpineCalculus

open PivotalCategoryB RelativeModular TetrahedralLabelling

variable {C : Type u} {L M : TetrahedralLabelling C} {ρ : Equiv.Perm (Fin 4)} {a : Fin 4}

/-- An end seen from the other vertex. -/
theorem edgeEnd_eq_flipEnd (L : TetrahedralLabelling C) (a b : Fin 4) (h : a ≠ b) :
    L.edgeEnd b a h.symm = flipEnd (L.edgeEnd a b h) :=
  L.edgeEnd_symm a b h

/-- A glued end is the end seen from the other vertex. -/
theorem edgeEnd_glued
    (hflip : ∀ b (h : a ≠ b), M.edgeEnd (ρ a) (ρ b) (ρ.injective.ne h) = flipEnd (L.edgeEnd a b h))
    (b : Fin 4) (h : a ≠ b) : M.edgeEnd (ρ a) (ρ b) (ρ.injective.ne h) = L.edgeEnd b a h.symm :=
  (hflip b h).trans (edgeEnd_eq_flipEnd L a b h).symm

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

/-- Respecting an evaluation does not depend on the name of the second end. -/
theorem respects_flipEnd_left {e f e' f' : C × Bool} (hf : f = flipEnd e) (hf' : f' = flipEnd e')
    (w : signedEnd id e ⟶ signedEnd id e') (v : signedEnd id f ⟶ signedEnd id f')
    (h : (v ⊗ₘ w) ≫ @ExactPairing.evaluation _ _ _ (signedEnd id e') (signedEnd id f')
        (endPairing hf') =
      @ExactPairing.evaluation _ _ _ (signedEnd id e) (signedEnd id f) (endPairing hf)) :
    ((eqToHom (congrArg (signedEnd id) hf.symm) ≫ v ≫ eqToHom (congrArg (signedEnd id) hf')) ⊗ₘ w) ≫
        @ExactPairing.evaluation _ _ _ (signedEnd id e') (signedEnd id (flipEnd e'))
          (endPairing rfl) =
      @ExactPairing.evaluation _ _ _ (signedEnd id e) (signedEnd id (flipEnd e))
        (endPairing rfl) := by
  subst hf hf'
  simpa using h

/-- Respecting an evaluation does not depend on the name of the first end. -/
theorem respects_flipEnd_right {e f e' f' : C × Bool} (hf : f = flipEnd e) (hf' : f' = flipEnd e')
    (w : signedEnd id e ⟶ signedEnd id e') (v : signedEnd id f ⟶ signedEnd id f')
    (h : (w ⊗ₘ v) ≫ @ExactPairing.evaluation _ _ _ (signedEnd id f') (signedEnd id e')
        (endPairing (by simp [hf', flipEnd])) =
      @ExactPairing.evaluation _ _ _ (signedEnd id f) (signedEnd id e)
        (endPairing (by simp [hf, flipEnd]))) :
    (w ⊗ₘ (eqToHom (congrArg (signedEnd id) hf.symm) ≫ v ≫ eqToHom (congrArg (signedEnd id) hf'))) ≫
        @ExactPairing.evaluation _ _ _ (signedEnd id (flipEnd e')) (signedEnd id e')
          (endPairing (by simp [flipEnd])) =
      @ExactPairing.evaluation _ _ _ (signedEnd id (flipEnd e)) (signedEnd id e)
        (endPairing (by simp [flipEnd])) := by
  subst hf hf'
  simpa using h

omit [PivotalCategoryB C] in
/-- Morphisms of three legs after renaming them. -/
theorem tensorHom_eqToHom_three {a b c a' b' c' p q r p' q' r' : C × Bool} (ha : a = a')
    (hb : b = b') (hc : c = c') (hp : p = p') (hq : q = q') (hr : r = r')
    (φ : 𝟙_ C ⟶ rowObj (endRow id [a, b, c])) (f : signedEnd id a ⟶ signedEnd id p)
    (g : signedEnd id b ⟶ signedEnd id q) (h : signedEnd id c ⟶ signedEnd id r) :
    (φ ≫ (f ⊗ₘ (g ⊗ₘ h))) ≫ eqToHom (congrArg (fun l => rowObj (endRow id l))
        (show [p, q, r] = [p', q', r'] by rw [hp, hq, hr])) =
      (φ ≫ eqToHom (congrArg (fun l => rowObj (endRow id l))
          (show [a, b, c] = [a', b', c'] by rw [ha, hb, hc]))) ≫
        ((eqToHom (congrArg (signedEnd id) ha.symm) ≫ f ≫ eqToHom (congrArg (signedEnd id) hp)) ⊗ₘ
          ((eqToHom (congrArg (signedEnd id) hb.symm) ≫ g ≫
              eqToHom (congrArg (signedEnd id) hq)) ⊗ₘ
            (eqToHom (congrArg (signedEnd id) hc.symm) ≫ h ≫
              eqToHom (congrArg (signedEnd id) hr)))) := by
  subst ha hb hc hp hq hr
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d : C → k} {L' M' : TetrahedralLabelling C}

attribute [local instance] edgePairing

/-- Isomorphisms of the ends that respect the evaluations and agree on glued ends keep the
pairing at glued vertices. -/
theorem vertexPairing_vertexMap (hC : IsAmbidextrousSpherical k 𝒞 X d) (hρ : Equiv.Perm.sign ρ = -1)
    (hflip : ∀ b (h : a ≠ b), M.edgeEnd (ρ a) (ρ b) (ρ.injective.ne h) = flipEnd (L.edgeEnd a b h))
    (hflip' : ∀ b (h : a ≠ b),
      M'.edgeEnd (ρ a) (ρ b) (ρ.injective.ne h) = flipEnd (L'.edgeEnd a b h))
    (hI : ∀ b (h : a ≠ b), IsGenericSimple k 𝒞 X (L.edgeEnd a b h).1)
    (hI' : ∀ b (h : a ≠ b), IsGenericSimple k 𝒞 X (L'.edgeEnd a b h).1)
    (u : ∀ p q h, L.edgeObj p q h ≅ L'.edgeObj p q h)
    (u' : ∀ p q h, M.edgeObj p q h ≅ M'.edgeObj p q h)
    (hu : ∀ p q (h : p ≠ q), ((u p q h).hom ⊗ₘ (u q p h.symm).hom) ≫
      ε_ (L'.edgeObj q p h.symm) (L'.edgeObj p q h) = ε_ (L.edgeObj q p h.symm) (L.edgeObj p q h))
    (hglue : ∀ b (h : a ≠ b), (u' (ρ a) (ρ b) (ρ.injective.ne h)).hom =
      eqToHom (congrArg (signedEnd id) (edgeEnd_glued hflip b h)) ≫ (u b a h.symm).hom ≫
        eqToHom (congrArg (signedEnd id) (edgeEnd_glued hflip' b h).symm))
    (x : ∀ τ, L.multiplicitySpace τ) (y : ∀ τ, M.multiplicitySpace τ)
    (τ : alternatingGroup (Fin 4)) (hτ : τ.1 0 = a) :
    vertexPairing (IsGenericSimple k 𝒞 X) d hρ hflip' (fun σ => vertexMap u σ (x σ))
        (fun σ => vertexMap u' σ (y σ)) τ hτ =
      vertexPairing (IsGenericSimple k 𝒞 X) d hρ hflip x y τ hτ := by
  subst hτ
  have hne : ∀ i : Fin 4, 0 ≠ i → τ.1 0 ≠ τ.1 i := fun i hi => τ.1.injective.ne hi
  have n1 := hne 1 (by decide)
  have n2 := hne 2 (by decide)
  have n3 := hne 3 (by decide)
  have f := fun i (hi : τ.1 0 ≠ τ.1 i) => edgeEnd_eq_flipEnd L (τ.1 0) (τ.1 i) hi
  have f' := fun i (hi : τ.1 0 ≠ τ.1 i) => edgeEnd_eq_flipEnd L' (τ.1 0) (τ.1 i) hi
  unfold vertexPairing
  refine Eq.trans ?_ (thetaPairing_map hC (hI _ n1) (hI' _ n1) (u _ _ n1) (u _ _ n3).hom
    (u _ _ n2).hom
    (eqToHom (congrArg (signedEnd id) (f 1 n1).symm) ≫ (u _ _ n1.symm).hom ≫
      eqToHom (congrArg (signedEnd id) (f' 1 n1)))
    (eqToHom (congrArg (signedEnd id) (f 3 n3).symm) ≫ (u _ _ n3.symm).hom ≫
      eqToHom (congrArg (signedEnd id) (f' 3 n3)))
    (eqToHom (congrArg (signedEnd id) (f 2 n2).symm) ≫ (u _ _ n2.symm).hom ≫
      eqToHom (congrArg (signedEnd id) (f' 2 n2)))
    (respects_flipEnd_left (f 1 n1) (f' 1 n1) _ _ (hu _ _ n1.symm))
    (respects_flipEnd_right (f 3 n3) (f' 3 n3) _ _ (hu _ _ n3))
    (respects_flipEnd_right (f 2 n2) (f' 2 n2) _ _ (hu _ _ n2)) (x τ) _)
  refine congrArg (thetaPairing k _ d (x τ ≫ _)) ?_
  refine (tensorHom_eqToHom_three (hflip _ n2) (hflip _ n3) (hflip _ n1) (hflip' _ n2)
    (hflip' _ n3) (hflip' _ n1) (y (partnerFirstEdge ρ hρ τ)) _ _ _).trans ?_
  erw [hglue _ n2, hglue _ n3, hglue _ n1]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  exact Category.assoc _ _ _

end SpineCalculus
