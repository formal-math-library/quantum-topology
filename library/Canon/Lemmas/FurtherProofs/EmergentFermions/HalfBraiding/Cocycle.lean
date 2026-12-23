import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CocycleNatural
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CocyclePasting
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Hexagon
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Monoidality

/-!
# The cocycle law from the unit

Natural monoidality cells that respect the unit constraints satisfy the cocycle law, when every
object is a retract of the unit: both sides of the law are natural, and at the unit both respect the
same triangles over an equivalence.

## Main results

* `FurtherProofs.EmergentFermions.cocycle_of_respects`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open Checks.MonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S} {a : M}

/-- The 2-unitor `λ` is natural in its second variable. -/
theorem left_second (ν : TwoUnitors U) (X : M) {Y Y' : M} (f : Y ⟶ Y') :
    SquareComm (pasteNat (lastNat S U.unit X f) (U.lNat (S.tensorHom (𝟙 X) f)))
      (S.tensorNat (idNat (U.lApp X)).symm (idNat f)) (ν.leftApp X Y).hom (ν.leftApp X Y').hom := by
  have s₁ := legsComm_lastNat S f (Iso.refl (𝟙 U.unit)) (Iso.refl (𝟙 X))
  have s₂ := legsComm_refl (U.lNat (S.tensorHom (𝟙 X) f))
  have t := legsComm_tensorNat S (legsComm_lNat_id X (U := U)) (legsComm_refl (idNat f))
  simp only [tensorHomIso_refl, Iso.refl_trans] at s₁ t
  exact SquareComm.of_legsComm_iso _ (Iso.refl _) (s₁.pasteNat s₂) t (ν.left_naturality (𝟙 X) f)

section Triangles

variable (h : tensorLeftBy S a ⟶ tensorRightBy S a) (ν : TwoUnitors U)
  (e : h.app U.unit ≫ U.lApp a ≅ U.rApp a) (y z : M)

/-- The triangle of the common source of the two sides of the cocycle law at the unit. -/
def cocycleSourceTri :
    (S.tensorHom (S.assocApp a U.unit y) (𝟙 z) ≫ S.assocApp a (S.tensorObj U.unit y) z ≫
      h.app (S.tensorObj (S.tensorObj U.unit y) z) ≫ S.assocApp (S.tensorObj U.unit y) z a ≫
        S.assocApp U.unit y (S.tensorObj z a)) ≫ U.lApp (S.tensorObj y (S.tensorObj z a)) ≅
    ((S.tensorHom (S.tensorHom (U.rApp a) (𝟙 y)) (𝟙 z) ≫ S.assocApp a y z) ≫
      h.app (S.tensorObj y z)) ≫ S.assocApp y z a :=
  triComp (triPost (triPost (triPost (tensorTri S (ν.middleApp a y) (λ_ (𝟙 z))) _) _) _)
    (triComp (triPost (triPost (S.assocNat (𝟙 a) (U.lApp y) (𝟙 z)).symm _) _)
      (triComp (triPost (h.naturality (S.tensorHom (U.lApp y) (𝟙 z))).symm _)
        (triComp (firstNat S (U.lApp y) z a).symm (ν.leftApp y (S.tensorObj z a)))))

/-- The triangle of the common target of the two sides of the cocycle law at the unit. -/
def cocycleTargetTri :
    (S.tensorHom (S.tensorHom (h.app U.unit) (𝟙 y)) (𝟙 z) ≫
      S.tensorHom (S.assocApp U.unit a y) (𝟙 z) ≫ S.assocApp U.unit (S.tensorObj a y) z ≫
        S.tensorHom (𝟙 U.unit) (S.assocApp a y z) ≫
          S.tensorHom (𝟙 U.unit) (h.app (S.tensorObj y z)) ≫
            S.tensorHom (𝟙 U.unit) (S.assocApp y z a)) ≫ U.lApp (S.tensorObj y (S.tensorObj z a)) ≅
    ((S.tensorHom (S.tensorHom (U.rApp a) (𝟙 y)) (𝟙 z) ≫ S.assocApp a y z) ≫
      h.app (S.tensorObj y z)) ≫ S.assocApp y z a :=
  triComp (triPost (triPost (triPost (tensorTri S (tensorTri S e (λ_ (𝟙 y))) (λ_ (𝟙 z))) _) _) _)
    (triComp (triPost (triPost (triPost (tensorTri S (ν.leftApp a y) (λ_ (𝟙 z))) _) _) _)
      (triComp (triPost (triPost (triPost (ν.leftApp (S.tensorObj a y) z) _) _) _)
        (triComp (triPost (triPost (U.lNat (S.assocApp a y z)) _) _)
          (triComp (triPost (U.lNat (h.app (S.tensorObj y z))) _) (U.lNat (S.assocApp y z a))))))

end Triangles

variable {h : tensorLeftBy S a ⟶ tensorRightBy S a} {R : ∀ x y, MonoidalityCell S h.app x y}

/-- Monoidality cells are natural at a 1-morphism of the first variable. -/
theorem monoidality_first (hn : ∀ {x y x' y' : M} (g : x ⟶ x') (g' : y ⟶ y'),
      SquareComm ((braidOnce h).naturality (g ×ₘ g')) ((braidTwice h).naturality (g ×ₘ g'))
        (R x y).hom (R x' y').hom) {x x' : M} (f : x ⟶ x') (z : M) :
    SquareComm
      (pasteNat (S.assocNat (𝟙 a) f (𝟙 z))
        (pasteNat (h.naturality (S.tensorHom f (𝟙 z))) (firstNat S f z a)))
      (pasteNat (S.tensorNat (h.naturality f) (idNat (𝟙 z)))
        (pasteNat (firstNat S f a z) (S.tensorNat (idNat f).symm (idNat (h.app z))).symm))
      (R x z).hom (R x' z).hom := by
  have s₁ := legsComm_refl (S.assocNat (𝟙 a) f (𝟙 z))
  have s₂ := legsComm_refl (h.naturality (S.tensorHom f (𝟙 z)))
  have s₃ := legsComm_firstNat S f (Iso.refl (𝟙 z)) (Iso.refl (𝟙 a))
  have t₁ := legsComm_refl (S.tensorNat (h.naturality f) (idNat (𝟙 z)))
  have t₂ := legsComm_firstNat S f (Iso.refl (𝟙 a)) (Iso.refl (𝟙 z))
  have t₃ : LegsComm (S.tensorNat (idNat f) (h.naturality (𝟙 z)))
      (S.tensorNat (idNat f).symm (idNat (h.app z))).symm
      (S.tensorHomIso (Iso.refl f) (S.tensorIdIso a z)).hom
      (S.tensorHomIso (Iso.refl f) (S.tensorIdIso z a)).hom := by
    rw [tensorNat_symm]
    exact legsComm_tensorNat S (legsComm_refl (idNat f)) (legsComm_braid_id h z)
  simp only [tensorHomIso_refl, Iso.refl_trans] at s₃ t₂
  exact SquareComm.of_legsComm_iso (Iso.refl _) _ (s₁.pasteNat (s₂.pasteNat s₃))
    (t₁.pasteNat (t₂.pasteNat t₃)) (hn f (𝟙 z))

variable {ν : TwoUnitors U} {e : h.app U.unit ≫ U.lApp a ≅ U.rApp a}

/-- The unit law of a monoidality cell, tensored with `z`. -/
theorem respects_tensorRightIso3 {y : M}
    (hR : Respects (onceLeft h ν y) (twiceLeft h ν e y) (R U.unit y).hom) (z : M) :
    Respects
      (triComp (triPost (tensorTri S (ν.middleApp a y) (λ_ (𝟙 z))) (S.tensorHom (h.app y) (𝟙 z)))
        (triComp (S.tensorNat (h.naturality (U.lApp y)) (idNat (𝟙 z))).symm
          (tensorTri S (ν.leftApp y a) (λ_ (𝟙 z)))))
      (triComp (triPost (tensorTri S (tensorTri S e (λ_ (𝟙 y))) (λ_ (𝟙 z)))
          (S.tensorHom (h.app y) (𝟙 z)))
        (triComp (triPost (tensorTri S (ν.leftApp a y) (λ_ (𝟙 z))) (S.tensorHom (h.app y) (𝟙 z)))
          (S.tensorNat (U.lNat (h.app y)) (idNat (𝟙 z)))))
      (S.tensorRightIso3 (R U.unit y) z).hom := by
  have h₁ : Respects
      (triComp (triPost (λ_ (𝟙 z)) (𝟙 z)) (triComp (idNat (𝟙 z)).symm (λ_ (𝟙 z))))
      (triComp (triPost (λ_ (𝟙 z)) (𝟙 z)) (triComp (triPost (λ_ (𝟙 z)) (𝟙 z)) (idNat (𝟙 z))))
      (𝟙 (𝟙 z ≫ 𝟙 z ≫ 𝟙 z)) := by
    simp only [Respects, triComp, triPost, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv]
    bicategory
  exact (respects_tensorIso33 S (θ' := Iso.refl _) hR h₁).of_carries
    ((carries_tensorTri_triPost S _ _ _ _).comp
      ((carries_tensorTri_symm S _ _).comp (Carries.refl _)))
    ((carries_tensorTri_triPost S _ _ _ _).comp
      ((carries_tensorTri_triPost S _ _ _ _).comp (carries_tensorTri_square S _ _)))

variable {π : Pentagonator S}

/-- The first side of the cocycle law respects the triangles. -/
theorem cocycleA_respects (h₁ : ν.UnitPrism₁ π) (h₂ : ν.UnitPrism₂ π)
    (hR : ∀ z, Respects (onceLeft h ν z) (twiceLeft h ν e z) (R U.unit z).hom) (y z : M) :
    Respects (cocycleSourceTri h ν y z) (cocycleTargetTri h ν e y z)
      (cocycleA π (fun g => h.naturality g) R U.unit y z) := by
  have N := respects_naturality h (ν.leftApp y z)
  rw [mapTri_tensorLeftBy, mapTri_tensorRightBy] at N
  exact respects_cocycleA (unitPrism₁_respects h₁ y z a) (respects_post_square N _)
    (respects_post_pentagon (respects_post_pentagon (unitPrism₂_respects h₂ a y z) _) _)
    (respects_post_hexagon (hR (S.tensorObj y z)) _)
    (respects_post_square (respects_post_square (respects_firstNat S e y z) _) _)
    (respects_post_pentagon (respects_post_pentagon (unitPrism₁_respects h₁ a y z) _) _)

/-- The second side of the cocycle law respects the triangles. -/
theorem cocycleB_respects (h₁ : ν.UnitPrism₁ π)
    (hn : ∀ {x y x' y' : M} (g : x ⟶ x') (g' : y ⟶ y'),
      SquareComm ((braidOnce h).naturality (g ×ₘ g')) ((braidTwice h).naturality (g ×ₘ g'))
        (R x y).hom (R x' y').hom)
    (hR : ∀ z, Respects (onceLeft h ν z) (twiceLeft h ν e z) (R U.unit z).hom) (y z : M) :
    Respects (cocycleSourceTri h ν y z) (cocycleTargetTri h ν e y z) (cocycleB π R U.unit y z) := by
  have B₁ := respects_of_squareComm_hexagon (monoidality_first hn (U.lApp y) z)
  have B₄ := (respects_post_hexagon (respects_post_hexagon (respects_tensorRightIso3 (hR y) z)
    (S.assocApp y a z)) (S.tensorHom (𝟙 y) (h.app z))).of_carries
      ((carries_hexTurn _ (R y z).symm).comp ((Carries.trans _ _).comp (Carries.refl _)))
      ((carries_hexTurn _ (R y z).symm).comp
        ((carries_hexTurn _ (R y z).symm).comp (Carries.trans _ _)))
  have B₅ := (respects_post_square (respects_post_square (respects_of_squareComm_triangle
    (ν.left_naturality (h.app y) (𝟙 z))) (S.assocApp y a z))
      (S.tensorHom (𝟙 y) (h.app z))).of_carries
        ((Carries.trans _ _).comp (Carries.refl _))
        ((carries_hexTurn _ (R y z).symm).comp (Carries.trans _ _))
  exact respects_cocycleB B₁ (respects_of_squareComm_triangle (left_second ν y (h.app z)))
    (respects_post_pentagon (unitPrism₁_respects h₁ y a z) _) B₄ B₅
    (respects_lNat_hexagon (R y z).symm)

/-- **The cocycle law** for natural monoidality cells that respect the unit constraints, over a
2-category generated by the unit. -/
theorem cocycle_of_respects (r : ∀ x : M, PointRetraction U.unit x) (h₁ : ν.UnitPrism₁ π)
    (h₂ : ν.UnitPrism₂ π)
    (hn : ∀ {x y x' y' : M} (g : x ⟶ x') (g' : y ⟶ y'),
      SquareComm ((braidOnce h).naturality (g ×ₘ g')) ((braidTwice h).naturality (g ×ₘ g'))
        (R x y).hom (R x' y').hom)
    (hR : ∀ z, Respects (onceLeft h ν z) (twiceLeft h ν e z) (R U.unit z).hom) (x y z : M) :
    cocycleA π (fun g => h.naturality g) R x y z = cocycleB π R x y z := by
  have hI : cocycleA π (fun g => h.naturality g) R U.unit y z = cocycleB π R U.unit y z := by
    have hA := cocycleA_respects h₁ h₂ hR y z
    have hB := cocycleB_respects h₁ hn hR y z
    exact whiskerRight_injective_of_isEquivalence (isEquivalence_app U.leftUnitor _)
      ((Iso.cancel_iso_hom_right _ _ (cocycleTargetTri h ν e y z)).1 (hA.trans hB.symm))
  have hA := cocycleA_squareComm (fun g => h.naturality g) (r x).point (𝟙 y) (𝟙 z)
    (fun σ => naturality_inv_squareComm h σ) hn π
  have hB := cocycleB_squareComm (fun g => h.naturality g) (r x).point (𝟙 y) (𝟙 z) hn π
  rw [hI] at hA
  exact PointTrans.hom_ext_point
    (F := (tensorLeftBy S a).comp ((tensorRightBy S y).comp (tensorRightBy S z))) (r x)
    ((Iso.cancel_iso_hom_right _ _ (cocycleTargetNat (fun g => h.naturality g) (r x).point (𝟙 y)
      (𝟙 z))).1 (hA.trans hB.symm))

end FurtherProofs.EmergentFermions

end
