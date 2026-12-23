import Canon.Lemmas.Bicategory.HomomorphismAssociativityCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.UnitConjugation
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.PointExtension
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Squares
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Triangles

/-!
# Monoidality cells from the unit

Let every object be a retract of the unit `I`, and let `h` be a transformation from `a ⊗ -` to
`- ⊗ a` which at `I` lies over the unit constraints of `a`. The unit constraints give the two ways
to move `a` past `I ⊗ z` triangles over one equivalence. So there is one cell that respects them,
and these cells extend to natural monoidality cells.

## Main results

* `FurtherProofs.EmergentFermions.exists_monoidality`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open Checks.MonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {a : M}

/-- The square of a family `a ⊗ x ⟶ x ⊗ a` at an identity. -/
theorem legsComm_braid_id (h : tensorLeftBy S a ⟶ tensorRightBy S a) (x : M) :
    LegsComm (h.naturality (𝟙 x)) (idNat (h.app x)).symm (S.tensorIdIso a x).hom
      (S.tensorIdIso x a).hom := by
  have h₀ := legsComm_naturality_id h x
  have e₁ : ((tensorLeftBy S a).mapId x).hom = (S.tensorIdIso a x).hom := by
    refine Eq.trans (b := S.tensor.map₂ (𝟙 ((Bicategory.Prod.sectR a M).map (𝟙 x))) ≫
      (S.tensorIdIso a x).hom) rfl ?_
    rw [PrelaxFunctor.map₂_id]
    exact Category.id_comp _
  have e₂ : ((tensorRightBy S a).mapId x).hom = (S.tensorIdIso x a).hom := by
    refine Eq.trans (b := S.tensor.map₂ (𝟙 ((Bicategory.Prod.sectL M a).map (𝟙 x))) ≫
      (S.tensorIdIso x a).hom) rfl ?_
    rw [PrelaxFunctor.map₂_id]
    exact Category.id_comp _
  rw [← e₁, ← e₂]
  exact h₀

variable {U : TensorUnit S} (h : tensorLeftBy S a ⟶ tensorRightBy S a)

/-- A cell over the unit constraints is natural at identities. -/
theorem squareComm_unit (e : h.app U.unit ≫ U.lApp a ≅ U.rApp a) :
    SquareComm (pasteNat (h.naturality (𝟙 U.unit)) (U.lNat (𝟙 a))) (U.rNat (𝟙 a)) e.hom e.hom := by
  refine SquareComm.of_legsComm_iso (S.tensorIdIso a U.unit).symm (Iso.refl (𝟙 a))
    (((legsComm_braid_id h U.unit).pasteNat (legsComm_lNat_id a)).inv (S.tensorIdIso a U.unit)
      (Iso.refl (𝟙 a))) ((legsComm_rNat_id a).inv (S.tensorIdIso a U.unit) (Iso.refl (𝟙 a))) ?_
  exact squareComm_id_comp e

variable (ν : TwoUnitors U)

/-- The triangle of the first side at the unit and `z`. -/
def onceLeft (z : M) :
    (S.assocApp a U.unit z ≫ h.app (S.tensorObj U.unit z) ≫ S.assocApp U.unit z a) ≫
      U.lApp (S.tensorObj z a) ≅ S.tensorHom (U.rApp a) (𝟙 z) ≫ h.app z :=
  triComp (triPost (ν.middleApp a z) (h.app z))
    (triComp (h.naturality (U.lApp z)).symm (ν.leftApp z a))

/-- The triangle of the second side at the unit and `z`. -/
def twiceLeft (e : h.app U.unit ≫ U.lApp a ≅ U.rApp a) (z : M) :
    (S.tensorHom (h.app U.unit) (𝟙 z) ≫ S.assocApp U.unit a z ≫ S.tensorHom (𝟙 U.unit) (h.app z)) ≫
      U.lApp (S.tensorObj z a) ≅ S.tensorHom (U.rApp a) (𝟙 z) ≫ h.app z :=
  triComp (triPost (tensorTri S e (λ_ (𝟙 z))) (h.app z))
    (triComp (triPost (ν.leftApp a z) (h.app z)) (U.lNat (h.app z)))

/-- The first triangle is natural. -/
theorem onceLeft_squareComm {z z' : M} (d : z ⟶ z') :
    SquareComm (pasteNat ((braidOnce h).naturality (𝟙 U.unit ×ₘ d)) (U.lNat (S.tensorHom d (𝟙 a))))
      (pasteNat (S.tensorNat (U.rNat (𝟙 a)) (idNat d)) (h.naturality d))
      (onceLeft h ν z).hom (onceLeft h ν z').hom :=
  squareComm_triComp (squareComm_triPost (ν.middle_naturality (𝟙 a) d) _)
    (squareComm_triComp (naturality_inv_squareComm h (U.lNat d)) (ν.left_naturality d (𝟙 a)))

/-- The second triangle is natural. -/
theorem twiceLeft_squareComm (e : h.app U.unit ≫ U.lApp a ≅ U.rApp a) {z z' : M} (d : z ⟶ z') :
    SquareComm (pasteNat ((braidTwice h).naturality (𝟙 U.unit ×ₘ d)) (U.lNat (S.tensorHom d (𝟙 a))))
      (pasteNat (S.tensorNat (U.rNat (𝟙 a)) (idNat d)) (h.naturality d))
      (twiceLeft h ν e z).hom (twiceLeft h ν e z').hom :=
  squareComm_triComp (squareComm_triPost (squareComm_tensorTri S (squareComm_unit h e)
      (SquareComm.leftUnitor_hom (idNat d))) _)
    (squareComm_triComp (squareComm_triPost (ν.left_naturality (𝟙 a) d) _)
      (U.lNat_squareComm (h.naturality d)))

/-- The triangle of the first side at `x` and the unit. -/
def onceRight (x : M) :
    (S.assocApp a x U.unit ≫ h.app (S.tensorObj x U.unit) ≫ S.assocApp x U.unit a) ≫
      S.tensorHom (𝟙 x) (U.lApp a) ≅ U.rApp (S.tensorObj a x) ≫ h.app x :=
  triComp (triPost (ν.rightApp a x) (h.app x))
    (triComp (h.naturality (U.rApp x)).symm (ν.middleApp x a))

/-- The triangle of the second side at `x` and the unit. -/
def twiceRight (e : h.app U.unit ≫ U.lApp a ≅ U.rApp a) (x : M) :
    (S.tensorHom (h.app x) (𝟙 U.unit) ≫ S.assocApp x a U.unit ≫ S.tensorHom (𝟙 x) (h.app U.unit)) ≫
      S.tensorHom (𝟙 x) (U.lApp a) ≅ U.rApp (S.tensorObj a x) ≫ h.app x :=
  triComp (U.rNat (h.app x)) (triComp (ν.rightApp x a) (tensorTri S (λ_ (𝟙 x)) e))

/-- The first triangle is natural. -/
theorem onceRight_squareComm {x x' : M} (c : x ⟶ x') :
    SquareComm (pasteNat ((braidOnce h).naturality (c ×ₘ 𝟙 U.unit))
        (S.tensorNat (idNat c) (U.lNat (𝟙 a))))
      (pasteNat (U.rNat (S.tensorHom (𝟙 a) c)) (h.naturality c))
      (onceRight h ν x).hom (onceRight h ν x').hom :=
  squareComm_triComp (squareComm_triPost (ν.right_naturality (𝟙 a) c) _)
    (squareComm_triComp (naturality_inv_squareComm h (U.rNat c)) (ν.middle_naturality c (𝟙 a)))

/-- The second triangle is natural. -/
theorem twiceRight_squareComm (e : h.app U.unit ≫ U.lApp a ≅ U.rApp a) {x x' : M} (c : x ⟶ x') :
    SquareComm (pasteNat ((braidTwice h).naturality (c ×ₘ 𝟙 U.unit))
        (S.tensorNat (idNat c) (U.lNat (𝟙 a))))
      (pasteNat (U.rNat (S.tensorHom (𝟙 a) c)) (h.naturality c))
      (twiceRight h ν e x).hom (twiceRight h ν e x').hom :=
  squareComm_triComp (U.rNat_squareComm (h.naturality c))
    (squareComm_triComp (ν.right_naturality c (𝟙 a)) (squareComm_tensorTri S
      (SquareComm.leftUnitor_hom (idNat c)) (squareComm_unit h e)))

/-- A triangle on 1-morphisms tensored with the unit is a tensored triangle. -/
theorem exists_tensorTri_eq {b c d : M} {f : b ⟶ c} {q : c ⟶ d} {p : b ⟶ d}
    (T : S.tensorHom (𝟙 U.unit) f ≫ S.tensorHom (𝟙 U.unit) q ≅ S.tensorHom (𝟙 U.unit) p) :
    ∃ e : f ≫ q ≅ p, tensorTri S (λ_ (𝟙 U.unit)) e = T := by
  have : ((Pseudofunctor.id M).mapFunctor b d).IsEquivalence :=
    inferInstanceAs (𝟭 (b ⟶ d)).IsEquivalence
  have : ((tensorLeftBy S U.unit).mapFunctor b d).IsEquivalence :=
    FurtherTheory.isEquivalence_mapFunctor_of_equivalence U.leftUnitor b d
  let E : (tensorLeftBy S U.unit).map (f ≫ q) ≅ (tensorLeftBy S U.unit).map p :=
    (tensorLeftBy S U.unit).mapComp f q ≪≫ T
  refine ⟨((tensorLeftBy S U.unit).mapFunctor b d).preimageIso E, ?_⟩
  rw [← mapTri_tensorLeftBy]
  ext
  have h : (tensorLeftBy S U.unit).map₂
      (((tensorLeftBy S U.unit).mapFunctor b d).preimageIso E).hom = E.hom :=
    ((tensorLeftBy S U.unit).mapFunctor b d).map_preimage E.hom
  change _ ≫ (tensorLeftBy S U.unit).map₂ _ = _
  rw [h]
  exact Iso.inv_hom_id_assoc _ _

/-- A cell at the unit and the unit respects the second pair of triangles. -/
theorem exists_respects_right (hh : Bicategory.IsEquivalence (h.app U.unit))
    (R : MonoidalityCell S h.app U.unit U.unit) :
    ∃ e : h.app U.unit ≫ U.lApp a ≅ U.rApp a,
      Respects (onceRight h ν U.unit) (twiceRight h ν e U.unit) R.hom := by
  obtain ⟨ψ, hψ⟩ := exists_triComp_eq
    (SymBicatGeneral.isEquivalence_tensorHom S hh (Bicategory.isEquivalence_id U.unit))
    (U.rNat (h.app U.unit)) (whiskerRightIso R.symm _ ≪≫ onceRight h ν U.unit)
  obtain ⟨T, hT⟩ := exists_triComp_eq (isEquivalence_app S.associator ((U.unit, a), U.unit))
    (ν.rightApp U.unit a) ψ
  obtain ⟨e, he⟩ := exists_tensorTri_eq T
  refine ⟨e, ?_⟩
  have h₁ : twiceRight h ν e U.unit = _ :=
    (congrArg (fun t => triComp (U.rNat (h.app U.unit)) (triComp (ν.rightApp U.unit a) t)) he).trans
      ((congrArg (triComp _) hT).trans hψ)
  exact h₁ ▸ respects_symm_comp R (onceRight h ν U.unit)

/-- **Natural monoidality cells** that respect the unit constraints. -/
theorem exists_monoidality (r : ∀ x : M, PointRetraction U.unit x)
    (hh : Bicategory.IsEquivalence (h.app U.unit)) (e : h.app U.unit ≫ U.lApp a ≅ U.rApp a) :
    ∃ R : ∀ x y, MonoidalityCell S h.app x y,
      (∀ {x y x' y' : M} (g : x ⟶ x') (g' : y ⟶ y'),
        SquareComm ((braidOnce h).naturality (g ×ₘ g')) ((braidTwice h).naturality (g ×ₘ g'))
          (R x y).hom (R x' y').hom) ∧
      ∀ z, Respects (onceLeft h ν z) (twiceLeft h ν e z) (R U.unit z).hom := by
  have hl (z : M) : Bicategory.IsEquivalence (U.lApp z) := isEquivalence_app U.leftUnitor z
  choose R hR using fun z => exists_respects (hl (S.tensorObj z a)) (onceLeft h ν z)
    (twiceLeft h ν e z)
  have hn {z z' : M} (d : z ⟶ z') := squareComm_of_respects (hl (S.tensorObj z' a)) (hR z) (hR z')
    (onceLeft_squareComm h ν d) (twiceLeft_squareComm h ν e d)
  obtain ⟨e', he'⟩ := exists_respects_right h ν hh (R U.unit)
  have hc (c : U.unit ⟶ U.unit) := squareComm_of_respects
    (SymBicatGeneral.isEquivalence_tensorHom S (Bicategory.isEquivalence_id U.unit) (hl a)) he' he'
    (onceRight_squareComm h ν c) (twiceRight_squareComm h ν e' c)
  obtain ⟨Γ, hΓ, hΓ'⟩ := exists_isoFamily_extending (θ := braidOnce h) (θ' := braidTwice h)
    (fun X : M × M => (r X.1).prod (r X.2)) (R U.unit) (fun f =>
      Pseudofunctor.StrongTrans.commutes_of_iso (Iso.prod (ρ_ f.1) (λ_ f.2) :
        (f.1 ×ₘ 𝟙 U.unit) ≫ (𝟙 U.unit ×ₘ f.2) ≅ f)
        (Pseudofunctor.StrongTrans.commutes_comp (θ := braidOnce h) (θ' := braidTwice h)
          (a := (U.unit, U.unit)) (b := (U.unit, U.unit)) (c := (U.unit, U.unit))
          (f.1 ×ₘ 𝟙 U.unit) (𝟙 U.unit ×ₘ f.2) (A := (R U.unit).hom) (B := (R U.unit).hom)
          (C := (R U.unit).hom) (hc f.1) (hn f.2)))
  refine ⟨fun x y => Γ (x, y), fun g g' => hΓ' (g ×ₘ g'), fun z => ?_⟩
  let i : PointRetraction U.unit U.unit :=
    ⟨𝟙 _, 𝟙 _, (λ_ (𝟙 U.unit)).inv, (λ_ (𝟙 U.unit)).hom, Iso.inv_hom_id _⟩
  have h₁ : Γ (U.unit, z) = R z := by
    refine Iso.ext (PointTrans.hom_ext_point (F := braidStart S a) (i.prod (r z)) ?_)
    have h₂ := hΓ' (𝟙 U.unit ×ₘ (r z).point)
    rw [hΓ] at h₂
    exact (cancel_mono ((braidTwice h).naturality (𝟙 U.unit ×ₘ (r z).point)).hom).1
      (h₂.trans (hn (r z).point).symm)
  change Respects _ _ (Γ (U.unit, z)).hom
  exact h₁ ▸ hR z

end FurtherProofs.EmergentFermions

end
