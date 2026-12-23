import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.HomomorphismUnit.UnitFactor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.NaturalTriangles

/-!
# Triangles beside an identity of the unit

Let `I` be a unit object with unitors for an associative tensor product. A triangle of 1-morphisms
tensored with the identity of `I`, on the left or on the right, is the tensor product of exactly one
triangle with the unit triangle of `I`, and the latter is natural if the former is.

## Main results

* `FurtherProofs.EmergentFermions.exists_tensorTri_left`,
  `FurtherProofs.EmergentFermions.exists_tensorTri_right`: the triangle exists.
* `FurtherProofs.EmergentFermions.TriNatural.of_tensor_left`,
  `FurtherProofs.EmergentFermions.TriNatural.of_tensor_right`: it is natural.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} (U : TensorUnit S)
  {a b c a' b' c' : M} {f : a ⟶ b} {p : a ⟶ c} {q : b ⟶ c} {f' : a' ⟶ b'} {p' : a' ⟶ c'}
  {q' : b' ⟶ c'} {θ : f ≫ q ≅ p} {θ' : f' ≫ q' ≅ p'} {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'}
  {nf : x ≫ f' ≅ f ≫ y} {nq : y ≫ q' ≅ q ≫ z} {np : x ≫ p' ≅ p ≫ z}

/-- A triangle beside an identity of the unit on the left comes from a triangle. -/
theorem exists_tensorTri_left (χ : S.tensorHom (𝟙 U.unit) f ≫ S.tensorHom (𝟙 U.unit) q ≅
    S.tensorHom (𝟙 U.unit) p) : ∃ θ : f ≫ q ≅ p, tensorTri S (λ_ (𝟙 U.unit)) θ = χ := by
  have := U.isEquivalence_tensorLeft (.id U.unit) a c
  let G := ((Bicategory.Prod.sectR U.unit M).toPseudofunctor.comp S.tensor).mapFunctor a c
  let Φ : S.tensorHom (𝟙 U.unit) (f ≫ q) ≅ S.tensorHom (𝟙 U.unit) p :=
    (tensorator S.tensor (𝟙 U.unit) (𝟙 U.unit) f q ≪≫
      S.tensorHomIso (λ_ (𝟙 U.unit)) (Iso.refl (f ≫ q))).symm ≪≫ χ
  have h : S.tensorHomIso (Iso.refl (𝟙 U.unit)) (G.preimageIso Φ) = Φ :=
    Iso.ext (G.map_preimage Φ.hom)
  refine ⟨G.preimageIso Φ, ?_⟩
  rw [tensorTri, ← Iso.trans_refl (λ_ (𝟙 U.unit)), ← Iso.refl_trans (G.preimageIso Φ),
    tensorHomIso_trans, h, ← Iso.trans_assoc, Iso.self_symm_id_assoc]

/-- A triangle beside an identity of the unit on the right comes from a triangle. -/
theorem exists_tensorTri_right (χ : S.tensorHom f (𝟙 U.unit) ≫ S.tensorHom q (𝟙 U.unit) ≅
    S.tensorHom p (𝟙 U.unit)) : ∃ θ : f ≫ q ≅ p, tensorTri S θ (λ_ (𝟙 U.unit)) = χ := by
  obtain ⟨θ, h⟩ := U.exists_tensorRight_iso (.id U.unit)
    ((tensorator S.tensor f q (𝟙 U.unit) (𝟙 U.unit) ≪≫
      S.tensorHomIso (Iso.refl (f ≫ q)) (λ_ (𝟙 U.unit))).symm ≪≫ χ)
  refine ⟨θ, ?_⟩
  rw [tensorTri, ← Iso.trans_refl (λ_ (𝟙 U.unit)), ← Iso.refl_trans θ, tensorHomIso_trans,
    show S.tensorHomIso θ (Iso.refl (𝟙 U.unit)) = _ from Iso.ext h, ← Iso.trans_assoc,
    Iso.self_symm_id_assoc]

variable {U}

/-- A triangle is natural if it is so beside an identity of the unit on the left. -/
theorem TriNatural.of_tensor_left
    (h : TriNatural (S.tensorNat (idNat (𝟙 U.unit)) nf) (S.tensorNat (idNat (𝟙 U.unit)) nq)
      (S.tensorNat (idNat (𝟙 U.unit)) np) (tensorTri S (λ_ (𝟙 U.unit)) θ)
      (tensorTri S (λ_ (𝟙 U.unit)) θ')) : TriNatural nf nq np θ θ' := by
  have e {u v w : M} {k : u ⟶ v} {l : v ⟶ w} {m : u ⟶ w} (ζ : k ≫ l ≅ m) :
      tensorTri S (λ_ (𝟙 U.unit)) ζ =
        (tensorator S.tensor (𝟙 U.unit) (𝟙 U.unit) k l ≪≫
          S.tensorHomIso (λ_ (𝟙 U.unit)) (Iso.refl (k ≫ l))) ≪≫
            S.tensorHomIso (Iso.refl (𝟙 U.unit)) ζ := by
    rw [Iso.trans_assoc, ← tensorHomIso_trans, Iso.trans_refl, Iso.refl_trans, tensorTri]
  rw [e, e] at h
  exact U.squareComm_of_tensorLeft (.id U.unit) (Iso.refl (𝟙 U.unit)) (SquareComm.of_comp_left
    ((S.tensorator_squareComm _ _ _ _).comp (S.tensorHomIso_squareComm
      (SquareComm.leftUnitor_hom (idNat (𝟙 U.unit))) (SquareComm.refl _))) h)

/-- A triangle is natural if it is so beside an identity of the unit on the right. -/
theorem TriNatural.of_tensor_right
    (h : TriNatural (S.tensorNat nf (idNat (𝟙 U.unit))) (S.tensorNat nq (idNat (𝟙 U.unit)))
      (S.tensorNat np (idNat (𝟙 U.unit))) (tensorTri S θ (λ_ (𝟙 U.unit)))
      (tensorTri S θ' (λ_ (𝟙 U.unit)))) : TriNatural nf nq np θ θ' := by
  have e {u v w : M} {k : u ⟶ v} {l : v ⟶ w} {m : u ⟶ w} (ζ : k ≫ l ≅ m) :
      tensorTri S ζ (λ_ (𝟙 U.unit)) =
        (tensorator S.tensor k l (𝟙 U.unit) (𝟙 U.unit) ≪≫
          S.tensorHomIso (Iso.refl (k ≫ l)) (λ_ (𝟙 U.unit))) ≪≫
            S.tensorHomIso ζ (Iso.refl (𝟙 U.unit)) := by
    rw [Iso.trans_assoc, ← tensorHomIso_trans, Iso.trans_refl, Iso.refl_trans, tensorTri]
  rw [e, e] at h
  exact U.squareComm_of_tensorRight (.id U.unit) (Iso.refl (𝟙 U.unit)) (SquareComm.of_comp_left
    ((S.tensorator_squareComm _ _ _ _).comp (S.tensorHomIso_squareComm
      (SquareComm.refl _) (SquareComm.leftUnitor_hom (idNat (𝟙 U.unit))))) h)

end FurtherProofs.EmergentFermions
