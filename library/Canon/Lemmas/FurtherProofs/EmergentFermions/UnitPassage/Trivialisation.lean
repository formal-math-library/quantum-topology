/-
Half-braidings of module endofunctors at the unit, read at an object.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.NaturalSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.UnitorReading
import Canon.Lemmas.FurtherProofs.EmergentFermions.UnitPassage.Loop

/-!
# Half-braidings of module endofunctors at the unit

In the bicategory of linear module endofunctors the unit is the identity, so a half-braiding of `P`
at the unit is, at an object `m`, an endomorphism of `P m`. The trivialisation of the half-braiding
at the unit trivialises this endomorphism, its square at the unitor and its monoidality cell, and is
determined by that.

* `FurtherProofs.EmergentFermions.TrivialAt`: such trivialisations at an object.
* `FurtherProofs.EmergentFermions.trivialAt_readUnitAt`: their existence.
* `FurtherProofs.EmergentFermions.TrivialAt.unique`: their uniqueness.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- Whiskering with a trivialised 1-morphism is faithful. -/
theorem core_whiskerRight_injective {o p : Q} {f g : p ⟶ o} {l : o ⟶ o} (e : l ≅ 𝟙 o) {η θ : f ⟶ g}
    (h : η ▷ l = θ ▷ l) : η = θ := by
  have h' := congrArg (· ≫ g ◁ e.hom ≫ (ρ_ g).hom) h
  simp only [← whisker_exchange_assoc, rightUnitor_naturality] at h'
  exact (cancel_epi (whiskerLeftIso f e ≪≫ ρ_ f).hom).1 (by simpa using h')

variable {o : Q} {r₁ c h a₁ l₁ h₂ l₂ a₂ l₃ f a₃ g l₄ l₅ : o ⟶ o}
  {eM : r₁ ≅ a₁ ≫ l₁} {N : l₁ ≫ h ≅ h₂ ≫ l₂} {eL : l₂ ≅ a₂ ≫ l₃} {L : g ≫ l₃ ≅ l₄ ≫ h}
  {eL' : l₅ ≅ a₃ ≫ l₄} {s : c ≅ f ≫ l₅} {i : c ≅ r₁}
  {tr₁ : r₁ ≅ 𝟙 o} {tc : c ≅ 𝟙 o} {th : h ≅ 𝟙 o} {ta₁ : a₁ ≅ 𝟙 o} {tl₁ : l₁ ≅ 𝟙 o} {th₂ : h₂ ≅ 𝟙 o}
  {tl₂ : l₂ ≅ 𝟙 o} {ta₂ : a₂ ≅ 𝟙 o} {tl₃ : l₃ ≅ 𝟙 o} {tf : f ≅ 𝟙 o} {ta₃ : a₃ ≅ 𝟙 o}
  {tg : g ≅ 𝟙 o} {tl₄ : l₄ ≅ 𝟙 o} {tl₅ : l₅ ≅ 𝟙 o}

/-- A loop of trivialised cells is trivialised. -/
theorem core_isTriv_loopPaste {R : a₁ ≫ h₂ ≫ a₂ ≅ f ≫ a₃ ≫ g}
    (hM : IsTriv eM.hom tr₁ (trivComp ta₁ tl₁))
    (hN : IsTriv N.hom (trivComp tl₁ th) (trivComp th₂ tl₂))
    (hL : IsTriv eL.hom tl₂ (trivComp ta₂ tl₃))
    (hR : IsTriv R.hom (trivComp ta₁ (trivComp th₂ ta₂)) (trivComp tf (trivComp ta₃ tg)))
    (hL₀ : IsTriv L.hom (trivComp tg tl₃) (trivComp tl₄ th))
    (hL' : IsTriv eL'.hom tl₅ (trivComp ta₃ tl₄)) (hs : IsTriv s.hom tc (trivComp tf tl₅)) :
    IsTriv (loopPaste eM N eL R L eL' s).hom (trivComp tr₁ th) (trivComp tc th) := by
  simp only [loopPaste, bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc,
    Category.id_comp, Category.comp_id]
  repeat' first
    | exact hM
    | exact hN
    | exact hL
    | exact hR
    | exact hL₀
    | exact hL'.inv
    | exact hs.inv
    | with_reducible apply IsTriv.whiskerLeft
    | with_reducible apply IsTriv.whiskerRight
    | with_reducible apply IsTriv.comp
    | exact IsTriv.associator_hom
    | exact IsTriv.associator_inv
    | exact IsTriv.leftUnitor_hom
    | exact IsTriv.rightUnitor_hom
    | exact IsTriv.leftUnitor_inv
    | exact IsTriv.rightUnitor_inv
    | exact IsTriv.id

/-- The splitting is determined by the loop. -/
theorem core_loopPaste_injective {R R' : a₁ ≫ h₂ ≫ a₂ ≅ f ≫ a₃ ≫ g} (e : l₃ ≅ 𝟙 o)
    (H : loopPaste eM N eL R L eL' s = loopPaste eM N eL R' L eL' s) : R = R' := by
  have H' := congrArg Iso.hom H
  simp only [loopPaste, bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.id_comp,
    Category.comp_id, cancel_epi, ← Category.assoc, cancel_mono] at H'
  exact Iso.ext (core_whiskerRight_injective e H')

/-- **A cell whose loop is trivialised is trivialised.** -/
theorem core_isTriv_of_loop {R : a₁ ≫ h₂ ≫ a₂ ≅ f ≫ a₃ ≫ g}
    (hM : IsTriv eM.hom tr₁ (trivComp ta₁ tl₁))
    (hN : IsTriv N.hom (trivComp tl₁ th) (trivComp th₂ tl₂))
    (hL : IsTriv eL.hom tl₂ (trivComp ta₂ tl₃))
    (hL₀ : IsTriv L.hom (trivComp tg tl₃) (trivComp tl₄ th))
    (hL' : IsTriv eL'.hom tl₅ (trivComp ta₃ tl₄)) (hs : IsTriv s.hom tc (trivComp tf tl₅))
    (hi : IsTriv i.hom tc tr₁)
    (H : loopPaste eM N eL R L eL' s ≪≫ whiskerRightIso i h = Iso.refl _) :
    IsTriv R.hom (trivComp ta₁ (trivComp th₂ ta₂)) (trivComp tf (trivComp ta₃ tg)) := by
  let T := trivComp ta₁ (trivComp th₂ ta₂) ≪≫ (trivComp tf (trivComp ta₃ tg)).symm
  have hT : IsTriv T.hom (trivComp ta₁ (trivComp th₂ ta₂)) (trivComp tf (trivComp ta₃ tg)) :=
    IsTriv.of_iso _ _
  have h₁ : IsTriv (loopPaste eM N eL R L eL' s).hom (trivComp tr₁ th) (trivComp tc th) := by
    have e : loopPaste eM N eL R L eL' s = (whiskerRightIso i h).symm :=
      Iso.ext ((Iso.comp_hom_eq_id (whiskerRightIso i h)).1 (congrArg Iso.hom H))
    rw [e]
    exact IsTriv.inv (η := whiskerRightIso i h) hi.whiskerRight
  rw [core_loopPaste_injective (R := R) (R' := T) tl₃ (Iso.ext (h₁.eq
    (core_isTriv_loopPaste hM hN hL hT hL₀ hL' hs)))]
  exact hT

/-- A square between trivialised 1-morphisms that is read along two of them. -/
theorem core_isTriv_unconj {u v x y u' v' : o ⟶ o} {n : u ≫ x ≅ y ≫ v} (a : u ≅ u') (b : v ≅ v')
    {tu : u' ≅ 𝟙 o} {tv : v' ≅ 𝟙 o} {tx : x ≅ 𝟙 o} {ty : y ≅ 𝟙 o}
    (hn : IsTriv (whiskerRightIso a.symm x ≪≫ n ≪≫ whiskerLeftIso y b).hom (trivComp tu tx)
      (trivComp ty tv)) : IsTriv n.hom (trivComp (a ≪≫ tu) tx) (trivComp ty (b ≪≫ tv)) := by
  simp only [IsTriv, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Category.assoc, comp_whiskerRight] at hn ⊢
  rw [← hn]
  simp [whisker_exchange_assoc]

/-- The trivialisation that a square determines of one of its sides. -/
theorem core_isTriv_defSquare {u x y : o ⟶ o} (n : u ≫ x ≅ y ≫ 𝟙 o) (e : u ≫ x ≅ 𝟙 o) :
    IsTriv n.hom e (trivComp ((ρ_ y).symm ≪≫ n.symm ≪≫ e) (Iso.refl (𝟙 o))) := by
  simp [IsTriv, unitors_equal]

/-- The trivialisation that a splitting determines is unique. -/
theorem core_trivial_unique {o : Q} {x y p : o ⟶ o} {m : p ≫ x ≅ y ≫ 𝟙 o} {S : y ≅ x ≫ x}
    {ep : p ≅ 𝟙 o} {e e₁ : x ≅ 𝟙 o} {d d₁ : y ≅ 𝟙 o}
    (hm : IsTriv m.hom (trivComp ep e) (trivComp d (Iso.refl (𝟙 o))))
    (hS : IsTriv S.hom d (trivComp e e))
    (hm₁ : IsTriv m.hom (trivComp ep e₁) (trivComp d₁ (Iso.refl (𝟙 o))))
    (hS₁ : IsTriv S.hom d₁ (trivComp e₁ e₁)) : e = e₁ := by
  have key : ∀ {e : x ≅ 𝟙 o} {d : y ≅ 𝟙 o}, IsTriv m.hom (trivComp ep e) (trivComp d (Iso.refl _)) →
      IsTriv S.hom d (trivComp e e) →
      m.hom ≫ (S.hom ≫ e.hom ▷ x ≫ (λ_ x).hom) ▷ 𝟙 o ≫ (ρ_ x).hom = ep.hom ▷ x ≫ (λ_ x).hom := by
    intro e d h h'
    simp only [IsTriv, Iso.trans_hom, whiskerRightIso_hom, Iso.refl_hom, Category.comp_id] at h h'
    rw [← cancel_mono e.hom, Category.assoc, Category.assoc, Category.assoc, ← h, ← h']
    simp [unitors_equal]
  have h := core_whiskerRight_injective (Iso.refl (𝟙 o)) ((cancel_mono (ρ_ x).hom).1
    (by simpa only [Category.assoc] using (cancel_epi m.hom).1 ((key hm hS).trans
      (key hm₁ hS₁).symm)))
  exact Iso.ext (core_whiskerRight_injective e ((cancel_mono (λ_ x).hom).1
    ((cancel_epi S.hom).1 h)))

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {P : LinearModuleEnd k A} {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator P}

/-- A trivialisation of a half-braiding of `P` at the unit, at an object, for which its square at
the unitor and its monoidality cell are trivialised. -/
def TrivialAt (n : FamilySquares (OppEnd.monoidal k A).toTensorAssociator h)
    (R : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h X Y) (m : M)
    (e : (h (OppEnd.monoidal k A).tensorUnit.unit).hom.trans.app m ≅ 𝟙 (P.1.obj m)) : Prop :=
  ∃ d : (h ((OppEnd.monoidal k A).tensorObj (OppEnd.monoidal k A).tensorUnit.unit
      (OppEnd.monoidal k A).tensorUnit.unit)).hom.trans.app m ≅ 𝟙 (P.1.obj m),
    IsTriv (Q := M) (natSquare k A n ((OppEnd.monoidal k A).tensorUnit.lApp
        (OppEnd.monoidal k A).tensorUnit.unit) m).hom
      (trivComp (Q := M) (trivMap P.1.toPseudofunctor (Iso.refl (𝟙 m))) e)
      (trivComp (Q := M) d (Iso.refl (𝟙 (P.1.obj m)))) ∧
    IsTriv (Q := M) (splitIso k A (R (OppEnd.monoidal k A).tensorUnit.unit
        (OppEnd.monoidal k A).tensorUnit.unit) m).hom d
      (trivComp (Q := M) e
        (trivMap (OppEnd.monoidal k A).tensorUnit.unit.1.toPseudofunctor e))

/-- A comparison of the unitors after a half-braiding trivialises it at every object. -/
def readUnitAt (i : h (OppEnd.monoidal k A).tensorUnit.unit ≫
      (OppEnd.monoidal k A).tensorUnit.lApp P ≅ (OppEnd.monoidal k A).tensorUnit.rApp P) (m : M) :
    (h (OppEnd.monoidal k A).tensorUnit.unit).hom.trans.app m ≅ 𝟙 (P.1.obj m) :=
  (ρ_ _).symm ≪≫ cellIso k A i m

/-- **The coherent trivialisation at the unit**, at an object. -/
theorem trivialAt_readUnitAt {n : FamilySquares (OppEnd.monoidal k A).toTensorAssociator h}
    {R : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h X Y}
    {i : h (OppEnd.monoidal k A).tensorUnit.unit ≫
      (OppEnd.monoidal k A).tensorUnit.lApp P ≅ (OppEnd.monoidal k A).tensorUnit.rApp P}
    (H : unitLoop n R ≪≫ whiskerRightIso
      ((tensorRightBy (OppEnd.monoidal k A).toTensorAssociator
        (OppEnd.monoidal k A).tensorUnit.unit).map₂Iso i)
      (h (OppEnd.monoidal k A).tensorUnit.unit) = Iso.refl _) (m : M) :
    TrivialAt k A n R m (readUnitAt k A i m) := by
  let U := OppEnd.monoidal k A
  let I := U.tensorUnit.unit
  let o : M := P.1.obj m
  let r : 𝟙 o ≅ 𝟙 o := Iso.refl (𝟙 o)
  let u := readUnitAt k A i m
  let N := natSquare k A n (U.tensorUnit.lApp I) m
  let tP := trivMap P.1.toPseudofunctor (Iso.refl (𝟙 m))
  let d : (h (U.tensorObj I I)).hom.trans.app m ≅ 𝟙 o :=
    (ρ_ _).symm ≪≫ N.symm ≪≫ trivComp (Q := M) tP u
  have hN : IsTriv (Q := M) N.hom (trivComp (Q := M) tP u) (trivComp (Q := M) d r) :=
    core_isTriv_defSquare (Q := M) N _
  refine ⟨d, hN, ?_⟩
  refine core_isTriv_split (Q := M) (readRight k A (h I) I m) (readLeft k A I (h I) m)
    (R := cellIso k A (R I I) m) ?_
  refine core_isTriv_of_loop (Q := M) (o := o) (eM := cellIso k A (U.twoUnitors.mu P I) m)
    (N := cellIso k A (n (U.tensorUnit.lApp I)) m) (eL := cellIso k A (U.twoUnitors.lambda I P) m)
    (L := cellIso k A (U.tensorUnit.lNat (h I)) m)
    (eL' := cellIso k A (U.twoUnitors.lambda P I) m)
    (s := cellIso k A (rightComp (S := U.toTensorAssociator) (h I) (U.tensorUnit.lApp P) I) m)
    (i := cellIso k A ((tensorRightBy U.toTensorAssociator I).map₂Iso i) m)
    (tr₁ := readRight k A (U.tensorUnit.rApp P) I m) (th := u)
    (tl₁ := readLeft k A P (U.tensorUnit.lApp I) m ≪≫ tP)
    (tc := readRight k A (h I ≫ U.tensorUnit.lApp P) I m ≪≫ trivComp (Q := M) u r)
    (tl₂ := readRight k A (U.tensorUnit.lApp I) P m) (tl₃ := r) (tl₄ := r)
    (tl₅ := readRight k A (U.tensorUnit.lApp P) I m)
    (isTriv_mu k A P I m) ?_ (isTriv_lambda k A I P m) ?_ (isTriv_lambda k A P I m) ?_ ?_ ?_
  · exact core_isTriv_congr (Q := M) (core_isTriv_unconj (Q := M)
      (readLeft k A P (U.tensorUnit.lApp I) m) (readRight k A (U.tensorUnit.lApp I) P m) hN) rfl
      (congrArg (trivComp (Q := M) d) (Iso.trans_refl _))
  · exact core_isTriv_of_isUnitSquare (Q := M) (cellApp_lNat k A (h I) m)
      (congrArg ((ρ_ ((h I).hom.trans.app m)).hom ≫ ·) (Category.comp_id u.hom).symm)
  · exact core_isTriv_congr (Q := M) (core_isTriv_of_reads (Q := M)
      (reads_rightComp k A (h I) (U.tensorUnit.lApp P) I m) (IsTriv.id (Q := M))) rfl
      ((core_trivComp_trans (Q := M) _ _ _ _).trans
        (congrArg (trivComp (Q := M) _) (Iso.trans_refl _)))
  · exact core_isTriv_congr (Q := M) (core_isTriv_of_reads (Q := M)
      (reads_rightMap₂ k A i.hom I m) (core_isTriv_counitOfDef (Q := M) (cellIso k A i m))) rfl
      (Iso.trans_refl _)
  · exact congrArg (fun e ↦ cellIso k A e m) H

variable {k A} in
/-- The coherent trivialisation at the unit is unique. -/
theorem TrivialAt.unique {n : FamilySquares (OppEnd.monoidal k A).toTensorAssociator h}
    {R : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h X Y} {m : M}
    {e e₁ : (h (OppEnd.monoidal k A).tensorUnit.unit).hom.trans.app m ≅ 𝟙 (P.1.obj m)}
    (he : TrivialAt k A n R m e) (he₁ : TrivialAt k A n R m e₁) : e = e₁ := by
  obtain ⟨d, hd, hS⟩ := he
  obtain ⟨d₁, hd₁, hS₁⟩ := he₁
  let I := (OppEnd.monoidal k A).tensorUnit.unit
  exact core_trivial_unique (Q := M)
    (m := natSquare k A n ((OppEnd.monoidal k A).tensorUnit.lApp I) m)
    (S := splitIso k A (R I I) m) hd
    (core_isTriv_congr (Q := M) hS rfl (congrArg (trivComp e) (Iso.trans_refl e))) hd₁
    (core_isTriv_congr (Q := M) hS₁ rfl (congrArg (trivComp e₁) (Iso.trans_refl e₁)))

end FurtherProofs.EmergentFermions

end
