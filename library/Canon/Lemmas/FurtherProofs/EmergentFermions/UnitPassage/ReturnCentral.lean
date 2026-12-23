/-
The trivialised return past the unit is a 2-morphism of the centre.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.BraidingSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Trivialised
import Canon.Lemmas.FurtherProofs.EmergentFermions.UnitPassage.Return
import Canon.Lemmas.FurtherProofs.EmergentFermions.UnitPassage.UnitSplit

/-!
# The return past the unit in the centre

The trivialisation of the double half-braiding of a half-braided module endofunctor with the unit is
compatible with the half-braidings at every object.

* `FurtherProofs.EmergentFermions.IsTrivialReturn.isCentralTrivialisation`
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o o' : Q}

/-- A square whose ends are read is a unit square when the read one is. -/
theorem core_isUnitSquare_of_ends {u w F F' : o ⟶ o'} {t : o ⟶ o} {t' : o' ⟶ o'} {R : F ≅ u}
    {R' : F' ≅ w} {S : t ≫ F' ≅ F ≫ t'} {κ : u ≅ w} {e : t ≅ 𝟙 o} {e' : t' ≅ 𝟙 o'}
    (h : IsUnitSquare (whiskerLeftIso t R'.symm ≪≫ S ≪≫ whiskerRightIso R t').inv κ.hom e e') :
    IsUnitSquare S.inv (R ≪≫ κ ≪≫ R'.symm).hom e e' := by
  have hS : S = whiskerLeftIso t R' ≪≫ (whiskerLeftIso t R'.symm ≪≫ S ≪≫ whiskerRightIso R t') ≪≫
      whiskerRightIso R.symm t' := by
    ext
    simp
  rw [hS]
  exact core_isUnitSquare_ends h R R'

/-- The cell of a braiding with a trivialised object. -/
theorem core_isUnitSquare_braiding {x p : o ⟶ o} {y q : o' ⟶ o'} {f xf fy F G : o ⟶ o'}
    {sL : xf ≅ x ≫ f} {sR : fy ≅ f ≫ y} {P : o ⟶ o} {R : o' ⟶ o'} {n : P ≫ fy ≅ xf ≫ R}
    {i : P ≅ p} {j : R ≅ q} {rF : F ≅ f ≫ q} {rG : G ≅ p ≫ f} {S : x ≫ F ≅ G ≫ y}
    {ex : x ≅ 𝟙 o} {ey : y ≅ 𝟙 o'} {ep : p ≅ 𝟙 o} {eq : q ≅ 𝟙 o'}
    (hS : whiskerLeftIso x rF.symm ≪≫ S ≪≫ whiskerRightIso rG y =
      (α_ x f q).symm ≪≫ whiskerRightIso sL.symm q ≪≫ whiskerLeftIso xf j.symm ≪≫ n.symm ≪≫
        readComp i sR ≪≫ (α_ p f y).symm)
    (hn : IsUnitSquare (whiskerRightIso i.symm fy ≪≫ n ≪≫ whiskerLeftIso xf j).inv
      ((sL ≪≫ dropFirst ex f) ≪≫ (sR ≪≫ dropSecond f ey).symm).hom ep eq) :
    IsUnitSquare S.inv ((rG ≪≫ dropFirst ep f) ≪≫ (rF ≪≫ dropSecond f eq).symm).hom ex ey := by
  refine (core_isUnitSquare_of_ends (R := rG) (R' := rF)
    (κ := dropFirst ep f ≪≫ (dropSecond f eq).symm) ?_).of_eq rfl (by simp)
  rw [hS]
  let N := whiskerRightIso i.symm fy ≪≫ n ≪≫ whiskerLeftIso xf j
  have hN : (α_ x f q).symm ≪≫ whiskerRightIso sL.symm q ≪≫ whiskerLeftIso xf j.symm ≪≫ n.symm ≪≫
        readComp i sR ≪≫ (α_ p f y).symm =
      (α_ x f q).symm ≪≫ whiskerRightIso sL.symm q ≪≫ N.symm ≪≫ whiskerLeftIso p sR ≪≫
        (α_ p f y).symm := by
    ext
    simp [N, readComp]
  rw [hN]
  replace hn : IsUnitSquare N.inv _ ep eq := hn
  have h₁ : N.hom ≫ xf ◁ eq.hom ≫ (ρ_ xf).hom ≫ (sL ≪≫ dropFirst ex f).hom =
      ep.hom ▷ fy ≫ (λ_ fy).hom ≫ (sR ≪≫ dropSecond f ey).hom := by
    unfold IsUnitSquare at hn
    rw [← Iso.eq_inv_comp]
    generalize sL ≪≫ dropFirst ex f = σL at hn ⊢
    generalize sR ≪≫ dropSecond f ey = σR at hn ⊢
    simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      using (congrArg (· ≫ σR.hom) hn).symm
  unfold IsUnitSquare
  rw [← cancel_mono (dropSecond f eq).hom]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc] at h₁ ⊢
  calc
    _ = (α_ p f y).hom ≫ p ◁ sR.inv ≫ (N.hom ≫ xf ◁ eq.hom ≫ (ρ_ xf).hom ≫ sL.hom ≫
        ex.hom ▷ f ≫ (λ_ f).hom) := by
      have h : sL.hom ▷ q ≫ (α_ x f q).hom ≫ ex.hom ▷ (f ≫ q) ≫ (λ_ (f ≫ q)).hom =
          (sL.hom ≫ ex.hom ▷ f ≫ (λ_ f).hom) ▷ q := by simp
      rw [reassoc_of% h, ← whisker_exchange_assoc, rightUnitor_naturality]
    _ = (α_ p f y).hom ≫ (p ◁ sR.inv ≫ ep.hom ▷ fy) ≫ (λ_ fy).hom ≫ sR.hom ≫ f ◁ ey.hom ≫
        (ρ_ f).hom := by
      rw [h₁]
      simp only [Category.assoc]
    _ = _ := by
      have h : (α_ p f y).hom ≫ ep.hom ▷ (f ≫ y) ≫ (λ_ (f ≫ y)).hom =
          (ep.hom ▷ f ≫ (λ_ f).hom) ▷ y := by simp
      rw [whisker_exchange, Category.assoc, leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc,
        reassoc_of% h, ← whisker_exchange_assoc, rightUnitor_naturality]
      simp

/-- The cell of the braiding of a trivialised object. -/
theorem core_isUnitSquare_unitBraiding {x p xp : o ⟶ o} {y q qy : o' ⟶ o'} {f F G H K : o ⟶ o'}
    {sL : xp ≅ x ≫ p} {sR : qy ≅ q ≫ y} {n : H ≫ qy ≅ xp ≫ K}
    {i : H ≅ f} {j : K ≅ f} {rF : F ≅ p ≫ f} {rG : G ≅ f ≫ q} {S : x ≫ F ≅ G ≫ y}
    {ex : x ≅ 𝟙 o} {ey : y ≅ 𝟙 o'} {ep : p ≅ 𝟙 o} {eq : q ≅ 𝟙 o'} {t : xp ≅ 𝟙 o} {t' : qy ≅ 𝟙 o'}
    (hS : whiskerLeftIso x rF.symm ≪≫ S ≪≫ whiskerRightIso rG y =
      (α_ x p f).symm ≪≫ whiskerRightIso sL.symm f ≪≫ whiskerLeftIso xp j.symm ≪≫ n.symm ≪≫
        readComp i sR ≪≫ (α_ f q y).symm)
    (hL : IsTriv sL.hom t (trivComp ex ep)) (hR : IsTriv sR.hom t' (trivComp eq ey))
    (hn : IsUnitSquare n.hom (i ≪≫ j.symm).hom t t') :
    IsUnitSquare S.inv ((rG ≪≫ dropSecond f eq) ≪≫ (rF ≪≫ dropFirst ep f).symm).hom ex ey := by
  refine (core_isUnitSquare_of_ends (R := rG) (R' := rF)
    (κ := dropSecond f eq ≪≫ (dropFirst ep f).symm) ?_).of_eq rfl (by simp)
  rw [hS]
  let N := whiskerRightIso i.symm qy ≪≫ n ≪≫ whiskerLeftIso xp j
  have hN : (α_ x p f).symm ≪≫ whiskerRightIso sL.symm f ≪≫ whiskerLeftIso xp j.symm ≪≫ n.symm ≪≫
        readComp i sR ≪≫ (α_ f q y).symm =
      (α_ x p f).symm ≪≫ whiskerRightIso sL.symm f ≪≫ N.symm ≪≫ whiskerLeftIso f sR ≪≫
        (α_ f q y).symm := by
    ext
    simp [N, readComp]
  rw [hN]
  have h₁ : N.hom ≫ t.hom ▷ f ≫ (λ_ f).hom = f ◁ t'.hom ≫ (ρ_ f).hom := by
    unfold IsUnitSquare at hn
    simp only [N, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
      Category.assoc] at hn ⊢
    rw [whisker_exchange_assoc, leftUnitor_naturality, reassoc_of% hn, ← whisker_exchange_assoc]
    simp
  unfold IsUnitSquare IsTriv at *
  rw [← cancel_mono (dropFirst ep f).hom]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc] at h₁ hL hR ⊢
  calc
    _ = (α_ f q y).hom ≫ f ◁ sR.inv ≫ N.hom ≫ (sL.hom ≫ ex.hom ▷ p ≫ (λ_ p).hom ≫ ep.hom) ▷ f ≫
        (λ_ f).hom := by
      simp
    _ = (α_ f q y).hom ≫ f ◁ (sR.inv ≫ t'.hom) ≫ (ρ_ f).hom := by
      rw [hL, h₁, whiskerLeft_comp, Category.assoc]
    _ = _ := by
      have h : eq.hom ▷ y ≫ (λ_ y).hom ≫ ey.hom = q ◁ ey.hom ≫ (ρ_ q).hom ≫ eq.hom := by
        rw [← leftUnitor_naturality, ← whisker_exchange_assoc, unitors_equal,
          rightUnitor_naturality]
      rw [← hR, Iso.inv_hom_id_assoc, h]
      simp

/-- An isomorphism between two 1-morphisms and back. -/
theorem core_cancelPair {f g h : o ⟶ o'} (i : f ≅ h) (j : g ≅ h) :
    (i ≪≫ j.symm).hom ≫ (j ≪≫ i.symm).hom = 𝟙 f := by
  simp

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

/-- **Trivialised returns past the unit are central.** -/
theorem IsTrivialReturn.isCentralTrivialisation {X : HalfBraided (OppEnd.monoidal k A)} {t}
    (ht : IsTrivialReturn X.braiding t) :
    IsCentralTrivialisation (X := X) (Y := unitBraided (centreUnitOppEnd k A)) t := by
  refine cellCompatible_of_overCell k A fun Z m => ?_
  let H := X.braiding
  let u := unitHalfBraiding k A
  obtain ⟨e, he⟩ := ht
  have h₁ := core_isUnitSquare_braiding (Q := M)
    (cellSquare_braidingCell k A H.squares H.monoidality u.app Z m)
    (isUnitSquare_natSquare_unitBraid k A H Z m fun m ↦ (he m).1)
  have h₂ := core_isUnitSquare_unitBraiding (Q := M)
    (cellSquare_braidingCell k A u.squares u.monoidality H.app Z m)
    (isTriv_splitIso_unit k A X.obj Z m) (isTriv_splitIso_unit k A Z X.obj m)
    (isUnitSquare_unitBraid k A (H.app Z) m)
  have h₃ := core_isUnitSquare_compOver (Q := M) (P := M) Z.1.toPseudofunctor h₁ h₂
  exact core_legsComm_of_isUnitSquare (Q := M)
    (h₃.of_eq (congrArg Iso.inv (cellSquare_compCell k A _ _ Z m)) (core_cancelPair (Q := M) _ _))
    (isUnitSquare_idCell k A (tensorFamily H.app u.app) Z m)
    (he (Z.1.obj m)).2 (IsTriv.map₂ (Q := M) Z.1.toPseudofunctor (he m).2)

end FurtherProofs.EmergentFermions

end
