/-
Comparisons of tensor products composed with automorphisms of the tensor product.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite.Cells
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite.Chi
import Canon.Lemmas.Bicategory.PointProjection

/-!
# Comparisons of associative tensor products compose

Let `H` and `K` be homomorphisms of bicategories with associative tensor products, each with a
comparison of the tensor products and a natural family of associativity cells. The associativity
cells of the composite comparison are natural. If `H` is the identity of a bicategory with one
tensor product and two associators, this makes a comparison along `K` for the one associator into
one for the other.

## Main results

* `FurtherProofs.EmergentFermions.assocCellNatural_compOmega`
* `FurtherProofs.EmergentFermions.exists_assocCell_twist`
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory TensorComparison SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

section Composite

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M''] {S : TensorAssociator M} {S' : TensorAssociator M'}
  {S'' : TensorAssociator M''} {H : M ⥤ᵖ M'} {K : M' ⥤ᵖ M''}
  (χH : Bicategory.Equivalence ((H.prod H).comp S'.tensor) (S.tensor.comp H))
  (χK : Bicategory.Equivalence ((K.prod K).comp S''.tensor) (S'.tensor.comp K))

/-- The cells of a comparison are natural between the two pastings of a tensored square with
them. -/
theorem isoNat_comparison {a a' c c' b b' d d' : M'} {p₁ : a ⟶ a'} {x₁' : a' ⟶ c'} {x₁ : a ⟶ c}
    {q₁ : c ⟶ c'} {p₂ : b ⟶ b'} {x₂' : b' ⟶ d'} {x₂ : b ⟶ d} {q₂ : d ⟶ d'}
    (n₁ : p₁ ≫ x₁' ≅ x₁ ≫ q₁) (n₂ : p₂ ≫ x₂' ≅ x₂ ≫ q₂) :
    aux2_IsoNat (pasteNat (S''.tensorNat (K.mapSquare n₁) (K.mapSquare n₂))
        (tensorComparisonNat χK.hom q₁ q₂))
      (pasteNat (tensorComparisonNat χK.hom p₁ p₂) (K.mapSquare (S'.tensorNat n₁ n₂)))
      (tensorComparisonNat χK.hom x₁ x₂).hom (tensorComparisonNat χK.hom x₁' x₂').hom := by
  have h := aux2_strongNat χK.hom (p := p₁ ×ₘ p₂) (x' := x₁' ×ₘ x₂') (x := x₁ ×ₘ x₂)
    (q := q₁ ×ₘ q₂) (Iso.prod n₁ n₂)
  rw [comp_mapSquare, comp_mapSquare] at h
  exact h

/-- **Comparisons of associative tensor products compose.** -/
theorem assocCellNatural_compOmega {ωH : ∀ A B C, AssocCell χH.hom A B C}
    {ωK : ∀ A B C, AssocCell χK.hom A B C} (hH : AssocCellNatural χH.hom ωH)
    (hK : AssocCellNatural χK.hom ωK) :
    AssocCellNatural (compChi χH χK).hom (compOmega χH χK ωH ωK) := by
  intro A B C A' B' C' f g h
  have key : aux2_IsoNat
      (pasteNat (S''.tensorNat (tensorComparisonNat (compChi χH χK).hom f g)
          (idNat ((H.comp K).map h)))
        (pasteNat (tensorComparisonNat (compChi χH χK).hom (S.tensorHom f g) h)
          ((H.comp K).mapSquare (S.assocNat f g h))))
      (pasteNat (S''.assocNat ((H.comp K).map f) ((H.comp K).map g) ((H.comp K).map h))
        (pasteNat (S''.tensorNat (idNat ((H.comp K).map f))
            (tensorComparisonNat (compChi χH χK).hom g h))
          (tensorComparisonNat (compChi χH χK).hom f (S.tensorHom g h))))
      (compOmega χH χK ωH ωK A B C).hom (compOmega χH χK ωH ωK A' B' C').hom := by
    unfold compOmega
    refine aux2_comp (aux2_whiskerRight _ (aux2_comp (aux2_tensorHom S'' (aux2_id _)
      (aux2_unitor _)) (aux2_tensorator S'' _ _ _ _))) ?_
    refine aux2_comp (aux2_assoc _ _ _) ?_
    refine aux2_comp (aux2_whiskerLeft _ (aux2_comp (aux2_whiskerLeft _ (aux2_assoc _ _ _))
      (aux2_inv (aux2_assoc _ _ _)))) ?_
    refine aux2_comp (aux2_whiskerLeft _ (aux2_whiskerRight _ (aux2_comp
      (aux2_whiskerRight _ (aux2_tensorHom S'' (aux2_id _) (aux2_mapId K _)))
      (isoNat_comparison χK _ _)))) ?_
    refine aux2_comp (aux2_whiskerLeft _ (aux2_assoc _ _ _)) ?_
    refine aux2_comp (aux2_inv (aux2_assoc _ _ _)) ?_
    have mc3 := fun {a b c d a' b' c' d' : M'} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
        {z : d ⟶ d'} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {x₁' : a' ⟶ b'} {x₂' : b' ⟶ c'}
        {x₃' : c' ⟶ d'} (n₁ : u ≫ x₁' ≅ x₁ ≫ v) (n₂ : v ≫ x₂' ≅ x₂ ≫ w)
        (n₃ : w ≫ x₃' ≅ x₃ ≫ z) =>
      (aux2_comp (aux2_mapComp K n₁ (pasteNat n₂ n₃))
        (aux2_whiskerLeft _ (aux2_mapComp K n₂ n₃)) :
        aux2_IsoNat _ _ (K.mapComp₃ x₁ x₂ x₃).hom (K.mapComp₃ x₁' x₂' x₃').hom)
    refine aux2_comp (aux2_whiskerLeft _ (aux2_comp
      (aux2_congr (by rw [comp_mapSquare]; rfl) rfl (aux2_inv (mc3 _ _ _)))
      (aux2_comp (aux2_map₂ K (hH f g h : aux2_IsoNat _ _ _ _))
        (mc3 _ _ _)))) ?_
    refine aux2_comp (aux2_assoc _ _ _) ?_
    refine aux2_comp (aux2_whiskerLeft _ (aux2_inv (aux2_assoc _ _ _))) ?_
    refine aux2_comp (aux2_inv (aux2_assoc _ _ _)) ?_
    refine aux2_comp (aux2_whiskerRight _
      (hK (H.map f) (H.map g) (H.map h) : aux2_IsoNat _ _ _ _)) ?_
    refine aux2_comp (aux2_assoc _ _ _) ?_
    refine aux2_comp (aux2_whiskerLeft _ (aux2_assoc _ _ _)) ?_
    refine aux2_comp (aux2_whiskerLeft _ (aux2_whiskerLeft _ (aux2_comp
      (aux2_inv (aux2_assoc _ _ _)) (aux2_whiskerRight _
        (aux2_inv (e := tensorComparisonNat χK.hom _ _)
          (e' := tensorComparisonNat χK.hom _ _) (isoNat_comparison χK _ _)))))) ?_
    refine aux2_comp (aux2_whiskerLeft _ (aux2_comp (aux2_whiskerLeft _ (aux2_assoc _ _ _))
      (aux2_inv (aux2_assoc _ _ _)))) ?_
    exact aux2_whiskerLeft _ (aux2_whiskerRight _ (aux2_comp (aux2_whiskerLeft _
      (aux2_tensorHom S'' (aux2_inv (e := (K.mapId _).symm) (e' := (K.mapId _).symm)
        (aux2_mapId K _)) (aux2_id _)))
      (aux2_comp (aux2_inv (e := S''.tensor.mapComp _ _) (e' := S''.tensor.mapComp _ _)
        (aux2_tensorator S'' _ _ _ _))
        (aux2_tensorHom S'' (aux2_inv (e := (λ_ _).symm) (e' := (λ_ _).symm) (aux2_unitor _))
          (aux2_id _)))))
  exact key

end Composite

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- **Comparisons of tensor products compose with automorphisms of the tensor product** that carry
one associator to another. -/
theorem exists_assocCell_twist {T : A × A ⥤ᵖ A}
    {a a' : Bicategory.Equivalence (tensorLeftAssoc T) (tensorRightAssoc T)}
    {SD : TensorAssociator D} {P : A ⥤ᵖ D}
    (χ : Bicategory.Equivalence ((P.prod P).comp SD.tensor) (T.comp P))
    (ω : ∀ x y z, AssocCell (S := ⟨T, a⟩) (S' := SD) χ.hom x y z)
    (hω : AssocCellNatural (S := ⟨T, a⟩) (S' := SD) χ.hom ω)
    (Λ : Bicategory.Equivalence (((Pseudofunctor.id A).prod (Pseudofunctor.id A)).comp T)
      (T.comp (Pseudofunctor.id A)))
    (ω' : ∀ x y z, AssocCell (S := ⟨T, a'⟩) (S' := ⟨T, a⟩) Λ.hom x y z)
    (hω' : AssocCellNatural (S := ⟨T, a'⟩) (S' := ⟨T, a⟩) Λ.hom ω') :
    ∃ (χ' : Bicategory.Equivalence ((P.prod P).comp SD.tensor) (T.comp P))
      (ω'' : ∀ x y z, AssocCell (S := ⟨T, a'⟩) (S' := SD) χ'.hom x y z),
      AssocCellNatural (S := ⟨T, a'⟩) (S' := SD) χ'.hom ω'' := by
  rw [← Pseudofunctor.id_comp P]
  exact ⟨compChi (S := ⟨T, a'⟩) (S' := ⟨T, a⟩) Λ χ,
    compOmega (S := ⟨T, a'⟩) (S' := ⟨T, a⟩) Λ χ ω' ω,
    assocCellNatural_compOmega (S := ⟨T, a'⟩) (S' := ⟨T, a⟩) Λ χ hω' hω⟩

end FurtherProofs.EmergentFermions
