/-
The cocycle law of a half-braiding is natural in the components.
-/
import Canon.CategoryTheory.Bicategory.LocalIdempotentCompletion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.MarkedBraiding

/-!
# The two sides of the cocycle law are natural in the components

Both sides of the cocycle law of a half-braiding are 2-morphisms assembled from its components and
from its cells. 2-morphisms between components that commute with the cells commute with both sides.

* `FurtherProofs.EmergentFermions.commSq_cocycleLeft`
* `FurtherProofs.EmergentFermions.commSq_cocycleRight`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

section Natural

variable {B : Type*} [Bicategory B] {a b c d : B}

private theorem commSq_whiskerLeft {f f' : a ⟶ b} {g h g' h' : b ⟶ c} (r : f ⟶ f') {σ : g ⟶ h}
    {σ' : g' ⟶ h'} {s : g ⟶ g'} {t : h ⟶ h'} (H : CommSq σ s t σ') :
    CommSq (f ◁ σ) (hcomp₂ r s) (hcomp₂ r t) (f' ◁ σ') :=
  ⟨by simp only [hcomp₂, Category.assoc]; rw [← whiskerLeft_comp, ← H.w, whiskerLeft_comp,
    whisker_exchange_assoc]⟩

private theorem commSq_whiskerRight {f f' : b ⟶ c} {g h g' h' : a ⟶ b} (r : f ⟶ f') {σ : g ⟶ h}
    {σ' : g' ⟶ h'} {s : g ⟶ g'} {t : h ⟶ h'} (H : CommSq σ s t σ') :
    CommSq (σ ▷ f) (hcomp₂ s r) (hcomp₂ t r) (σ' ▷ f') :=
  ⟨by simp only [hcomp₂, Category.assoc]; rw [← comp_whiskerRight_assoc, H.w,
    comp_whiskerRight_assoc, whisker_exchange]⟩

private theorem commSq_associator {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d} (r : f ⟶ f')
    (s : g ⟶ g') (t : h ⟶ h') :
    CommSq (α_ f g h).hom (hcomp₂ (hcomp₂ r s) t) (hcomp₂ r (hcomp₂ s t)) (α_ f' g' h').hom :=
  ⟨by simp [hcomp₂]⟩

private theorem commSq_leftUnitor {f f' : a ⟶ b} (r : f ⟶ f') :
    CommSq (λ_ f).hom (hcomp₂ (𝟙 (𝟙 a)) r) r (λ_ f').hom :=
  ⟨by simp⟩

private theorem commSq_rightUnitor {f f' : a ⟶ b} (r : f ⟶ f') :
    CommSq (ρ_ f).hom (hcomp₂ r (𝟙 (𝟙 b))) r (ρ_ f').hom :=
  ⟨by simp⟩

private theorem commSq_refl {f f' : a ⟶ b} (r : f ⟶ f') : CommSq (𝟙 f) r r (𝟙 f') :=
  ⟨by simp⟩

private theorem map₂_hcomp₂ {C : Type*} [Bicategory C] (F : B ⥤ᵖ C) {f f' : a ⟶ b} {g g' : b ⟶ c}
    (s : f ⟶ f') (t : g ⟶ g') :
    F.map₂ (hcomp₂ s t) ≫ (F.mapComp f' g').hom =
      (F.mapComp f g).hom ≫ hcomp₂ (F.map₂ s) (F.map₂ t) := by
  simp [hcomp₂, F.map₂_whisker_left, F.map₂_whisker_right]

end Natural

section Tensor

variable {D : Type u} [Bicategory.{w, v} D] {S : TensorAssociator D} {a b c a' b' c' x y z : D}

private theorem commSq_tensorHomIso {f g f₁ g₁ : a ⟶ b} {f' g' f₁' g₁' : a' ⟶ b'} {e : f ≅ g}
    {e' : f' ≅ g'} {e₁ : f₁ ≅ g₁} {e₁' : f₁' ≅ g₁'} {s : f ⟶ f₁} {t : g ⟶ g₁} {s' : f' ⟶ f₁'}
    {t' : g' ⟶ g₁'} (h : CommSq e.hom s t e₁.hom) (h' : CommSq e'.hom s' t' e₁'.hom) :
    CommSq (S.tensorHomIso e e').hom (S.tensor.map₂ (s ×ₘ s')) (S.tensor.map₂ (t ×ₘ t'))
      (S.tensorHomIso e₁ e₁').hom :=
  ⟨(S.tensor.map₂_comp _ _).symm.trans ((congrArg S.tensor.map₂ (Prod.ext h.w h'.w)).trans
    (S.tensor.map₂_comp _ _))⟩

private theorem commSq_tensorator {f f₁ : a ⟶ b} {g g₁ : b ⟶ c} {f' f₁' : a' ⟶ b'}
    {g' g₁' : b' ⟶ c'} (s : f ⟶ f₁) (t : g ⟶ g₁) (s' : f' ⟶ f₁') (t' : g' ⟶ g₁') :
    CommSq (tensorator S.tensor f g f' g').hom
      (hcomp₂ (S.tensor.map₂ (s ×ₘ s')) (S.tensor.map₂ (t ×ₘ t')))
      (S.tensor.map₂ (hcomp₂ s t ×ₘ hcomp₂ s' t')) (tensorator S.tensor f₁ g₁ f₁' g₁').hom := by
  refine CommSq.horiz_inv (f := (tensorator S.tensor f g f' g').symm)
    (i := (tensorator S.tensor f₁ g₁ f₁' g₁').symm) ⟨?_⟩
  exact (map₂_hcomp₂ S.tensor (f := f ×ₘ f') (f' := f₁ ×ₘ f₁') (g := g ×ₘ g')
    (g' := g₁ ×ₘ g₁') (s ×ₘ s') (t ×ₘ t')).symm

private theorem commSq_assocNat {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'} {h h₁ : c ⟶ c'} (s : f ⟶ f₁)
    (t : g ⟶ g₁) (r : h ⟶ h₁) :
    CommSq (S.assocNat f g h).hom (hcomp₂ (S.tensor.map₂ (S.tensor.map₂ (s ×ₘ t) ×ₘ r)) (𝟙 _))
      (hcomp₂ (𝟙 _) (S.tensor.map₂ (s ×ₘ S.tensor.map₂ (t ×ₘ r)))) (S.assocNat f₁ g₁ h₁).hom :=
  ⟨by simpa [hcomp₂] using (S.assocNat_legsComm s t r).symm⟩

private theorem commSq_const {f g : a ⟶ b} {σ : f ⟶ g} {s : f ⟶ f} {t : g ⟶ g} (hs : s = 𝟙 f)
    (ht : t = 𝟙 g) : CommSq σ s t σ :=
  ⟨by simp [hs, ht]⟩

private theorem commSq_tensorIdIso :
    CommSq (S.tensorIdIso x y).hom (S.tensor.map₂ (𝟙 (𝟙 x) ×ₘ 𝟙 (𝟙 y))) (𝟙 _)
      (S.tensorIdIso x y).hom :=
  commSq_const (SymBicatGeneral.tensor_map₂_prod_id _ _) rfl

private theorem commSq_pentagonator (π : Pentagonator S) :
    CommSq (π.app a x y z).hom (hcomp₂ (S.tensor.map₂ (𝟙 _ ×ₘ 𝟙 _))
      (hcomp₂ (𝟙 _) (S.tensor.map₂ (𝟙 _ ×ₘ 𝟙 _)))) (hcomp₂ (𝟙 _) (𝟙 _)) (π.app a x y z).hom :=
  commSq_const (by
    rw [SymBicatGeneral.tensor_map₂_prod_id, SymBicatGeneral.tensor_map₂_prod_id, hcomp₂_id,
      hcomp₂_id]) (hcomp₂_id _ _)

variable {hx hx' : S.tensorObj a x ⟶ S.tensorObj x a}
  {hy hy' : S.tensorObj a y ⟶ S.tensorObj y a}
  {hz hz' : S.tensorObj a z ⟶ S.tensorObj z a}
  {hxy hxy' : S.tensorObj a (S.tensorObj x y) ⟶ S.tensorObj (S.tensorObj x y) a}
  {hyz hyz' : S.tensorObj a (S.tensorObj y z) ⟶ S.tensorObj (S.tensorObj y z) a}
  {hl hl' : S.tensorObj a (S.tensorObj (S.tensorObj x y) z) ⟶
    S.tensorObj (S.tensorObj (S.tensorObj x y) z) a}
  {hr hr' : S.tensorObj a (S.tensorObj x (S.tensorObj y z)) ⟶
    S.tensorObj (S.tensorObj x (S.tensorObj y z)) a}
  {rxy : S.assocApp a x y ≫ hxy ≫ S.assocApp x y a ≅
    S.tensorHom hx (𝟙 y) ≫ S.assocApp x a y ≫ S.tensorHom (𝟙 x) hy}
  {rxy' : S.assocApp a x y ≫ hxy' ≫ S.assocApp x y a ≅
    S.tensorHom hx' (𝟙 y) ≫ S.assocApp x a y ≫ S.tensorHom (𝟙 x) hy'}
  {ryz : S.assocApp a y z ≫ hyz ≫ S.assocApp y z a ≅
    S.tensorHom hy (𝟙 z) ≫ S.assocApp y a z ≫ S.tensorHom (𝟙 y) hz}
  {ryz' : S.assocApp a y z ≫ hyz' ≫ S.assocApp y z a ≅
    S.tensorHom hy' (𝟙 z) ≫ S.assocApp y a z ≫ S.tensorHom (𝟙 y) hz'}
  {rl : S.assocApp a (S.tensorObj x y) z ≫ hl ≫ S.assocApp (S.tensorObj x y) z a ≅
    S.tensorHom hxy (𝟙 z) ≫ S.assocApp (S.tensorObj x y) a z ≫
      S.tensorHom (𝟙 (S.tensorObj x y)) hz}
  {rl' : S.assocApp a (S.tensorObj x y) z ≫ hl' ≫ S.assocApp (S.tensorObj x y) z a ≅
    S.tensorHom hxy' (𝟙 z) ≫ S.assocApp (S.tensorObj x y) a z ≫
      S.tensorHom (𝟙 (S.tensorObj x y)) hz'}
  {n : S.tensorHom (𝟙 a) (S.assocApp x y z) ≫ hr ≅ hl ≫ S.tensorHom (S.assocApp x y z) (𝟙 a)}
  {n' : S.tensorHom (𝟙 a) (S.assocApp x y z) ≫ hr' ≅ hl' ≫ S.tensorHom (S.assocApp x y z) (𝟙 a)}
  {r : S.assocApp a x (S.tensorObj y z) ≫ hr ≫ S.assocApp x (S.tensorObj y z) a ≅
    S.tensorHom hx (𝟙 (S.tensorObj y z)) ≫ S.assocApp x a (S.tensorObj y z) ≫
      S.tensorHom (𝟙 x) hyz}
  {r' : S.assocApp a x (S.tensorObj y z) ≫ hr' ≫ S.assocApp x (S.tensorObj y z) a ≅
    S.tensorHom hx' (𝟙 (S.tensorObj y z)) ≫ S.assocApp x a (S.tensorObj y z) ≫
      S.tensorHom (𝟙 x) hyz'}
  (π : Pentagonator S) {s : hx ⟶ hx'} {t : hy ⟶ hy'} {q : hz ⟶ hz'} {st : hxy ⟶ hxy'}
  {tq : hyz ⟶ hyz'} {l : hl ⟶ hl'} {k : hr ⟶ hr'}

/-- The first side of the cocycle law is natural in the components. -/
theorem commSq_cocycleLeft
    (H : CommSq n.inv (hcomp₂ l (S.tensor.map₂ (𝟙 _ ×ₘ 𝟙 _)))
      (hcomp₂ (S.tensor.map₂ (𝟙 _ ×ₘ 𝟙 _)) k) n'.inv)
    (H' : CommSq r.hom (hcomp₂ (𝟙 _) (hcomp₂ k (𝟙 _)))
      (hcomp₂ (S.tensor.map₂ (s ×ₘ 𝟙 _)) (hcomp₂ (𝟙 _) (S.tensor.map₂ (𝟙 _ ×ₘ tq)))) r'.hom) :
    CommSq (cocycleLeft π n r) (hcomp₂ (S.tensor.map₂ (𝟙 _ ×ₘ 𝟙 _)) (hcomp₂ (𝟙 _)
        (hcomp₂ l (hcomp₂ (𝟙 _) (𝟙 _)))))
      (hcomp₂ (S.tensor.map₂ (S.tensor.map₂ (s ×ₘ 𝟙 _) ×ₘ 𝟙 _)) (hcomp₂ (S.tensor.map₂ (𝟙 _ ×ₘ 𝟙 _))
        (hcomp₂ (𝟙 _) (hcomp₂ (S.tensor.map₂ (𝟙 _ ×ₘ 𝟙 _)) (hcomp₂ (S.tensor.map₂ (𝟙 _ ×ₘ tq))
          (S.tensor.map₂ (𝟙 _ ×ₘ 𝟙 _))))))) (cocycleLeft π n' r') := by
  simp only [cocycleLeft, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom]
  repeat' first
    | simp only [Iso.refl_hom]
    | with_reducible exact commSq_refl _
    | with_reducible apply CommSq.horiz_comp
    | with_reducible apply commSq_whiskerLeft
    | with_reducible apply commSq_whiskerRight
    | with_reducible exact commSq_associator _ _ _
    | with_reducible exact (commSq_associator _ _ _).horiz_inv
    | with_reducible exact commSq_leftUnitor _
    | with_reducible exact (commSq_leftUnitor _).horiz_inv
    | with_reducible exact commSq_rightUnitor _
    | with_reducible exact (commSq_rightUnitor _).horiz_inv
    | with_reducible exact commSq_tensorIdIso
    | with_reducible exact commSq_tensorIdIso.horiz_inv
    | with_reducible exact commSq_assocNat _ _ _
    | with_reducible exact (commSq_assocNat _ _ _).horiz_inv
    | with_reducible exact commSq_pentagonator _
    | with_reducible exact (commSq_pentagonator _).horiz_inv
    | with_reducible exact H
    | with_reducible exact H'
    | with_reducible apply commSq_tensorHomIso
    | with_reducible apply (commSq_tensorHomIso _ _).horiz_inv

/-- The second side of the cocycle law is natural in the components. -/
theorem commSq_cocycleRight
    (H₁ : CommSq rxy.hom (hcomp₂ (𝟙 _) (hcomp₂ st (𝟙 _)))
      (hcomp₂ (S.tensor.map₂ (s ×ₘ 𝟙 _)) (hcomp₂ (𝟙 _) (S.tensor.map₂ (𝟙 _ ×ₘ t)))) rxy'.hom)
    (H₂ : CommSq ryz.hom (hcomp₂ (𝟙 _) (hcomp₂ tq (𝟙 _)))
      (hcomp₂ (S.tensor.map₂ (t ×ₘ 𝟙 _)) (hcomp₂ (𝟙 _) (S.tensor.map₂ (𝟙 _ ×ₘ q)))) ryz'.hom)
    (H₃ : CommSq rl.hom (hcomp₂ (𝟙 _) (hcomp₂ l (𝟙 _)))
      (hcomp₂ (S.tensor.map₂ (st ×ₘ 𝟙 _)) (hcomp₂ (𝟙 _) (S.tensor.map₂ (𝟙 _ ×ₘ q)))) rl'.hom) :
    CommSq (cocycleRight π rxy ryz rl) (hcomp₂ (S.tensor.map₂ (𝟙 _ ×ₘ 𝟙 _)) (hcomp₂ (𝟙 _)
        (hcomp₂ l (hcomp₂ (𝟙 _) (𝟙 _)))))
      (hcomp₂ (S.tensor.map₂ (S.tensor.map₂ (s ×ₘ 𝟙 _) ×ₘ 𝟙 _)) (hcomp₂ (S.tensor.map₂ (𝟙 _ ×ₘ 𝟙 _))
        (hcomp₂ (𝟙 _) (hcomp₂ (S.tensor.map₂ (𝟙 _ ×ₘ 𝟙 _)) (hcomp₂ (S.tensor.map₂ (𝟙 _ ×ₘ tq))
          (S.tensor.map₂ (𝟙 _ ×ₘ 𝟙 _))))))) (cocycleRight π rxy' ryz' rl') := by
  have H₂' := H₂.horiz_inv
  simp only [cocycleRight, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    TensorAssociator.tensorRightIso3, TensorAssociator.tensorLeftIso3]
  repeat' first
    | simp only [Iso.refl_hom, Iso.symm_hom]
    | with_reducible exact commSq_refl _
    | with_reducible apply CommSq.horiz_comp
    | with_reducible apply commSq_whiskerLeft
    | with_reducible apply commSq_whiskerRight
    | with_reducible exact commSq_associator _ _ _
    | with_reducible exact (commSq_associator _ _ _).horiz_inv
    | with_reducible exact commSq_leftUnitor _
    | with_reducible exact (commSq_leftUnitor _).horiz_inv
    | with_reducible exact commSq_rightUnitor _
    | with_reducible exact (commSq_rightUnitor _).horiz_inv
    | with_reducible exact commSq_tensorIdIso
    | with_reducible exact commSq_tensorIdIso.horiz_inv
    | with_reducible exact commSq_tensorator _ _ _ _
    | with_reducible exact (commSq_tensorator _ _ _ _).horiz_inv
    | with_reducible exact commSq_assocNat _ _ _
    | with_reducible exact (commSq_assocNat _ _ _).horiz_inv
    | with_reducible exact commSq_pentagonator _
    | with_reducible exact (commSq_pentagonator _).horiz_inv
    | with_reducible exact H₁
    | with_reducible exact H₂'
    | with_reducible exact H₃
    | with_reducible apply commSq_tensorHomIso

end Tensor

end FurtherProofs.EmergentFermions
