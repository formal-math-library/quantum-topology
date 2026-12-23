/-
A 1-morphism passes a unitor, pasted in a bicategory.
-/
import Canon.HigherFusion.FusionTwo.DrinfeldCentre.Unit
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorMonoidalityCore

/-!
# Pastings around a unitor

The plain cells by which a 1-morphism passes a unitor of a monoidal bicategory
(`HigherFusion.unitorPass`) and the unit passes an object (`HigherFusion.changeUnitor`) satisfy the
modification law when their parts do, and where the unitors, associators and the braid of the unit
are trivialised they are unit squares.

* `FurtherProofs.EmergentFermions.unitorPass_squareComm`: the modification law.
* `FurtherProofs.EmergentFermions.core_isUnitSquare_passRight`,
  `FurtherProofs.EmergentFermions.core_isUnitSquare_passLeft`: its readings.
-/

universe w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Squares

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {b c d p p₁ p₂ p₃ b' c' d' p' p₁' p₂' p₃' : Q}
  {vb : b ⟶ b'} {vc : c ⟶ c'} {vd : d ⟶ d'} {v : p ⟶ p'} {v₁ : p₁ ⟶ p₁'} {v₂ : p₂ ⟶ p₂'}
  {v₃ : p₃ ⟶ p₃'}

/-- The second factor satisfies the modification law. -/
theorem afterInverse_squareComm {A : b ⟶ p} {B : p ⟶ b} {R : b ⟶ c} {L : p ⟶ c} {A' : b' ⟶ p'}
    {B' : p' ⟶ b'} {R' : b' ⟶ c'} {L' : p' ⟶ c'} {c₀ : B ≫ A ≅ 𝟙 p} {c₀' : B' ≫ A' ≅ 𝟙 p'}
    {e : R ≅ A ≫ L} {e' : R' ≅ A' ≫ L'} {nA : vb ≫ A' ≅ A ≫ v} {nB : v ≫ B' ≅ B ≫ vb}
    {nR : vb ≫ R' ≅ R ≫ vc} {nL : v ≫ L' ≅ L ≫ vc}
    (hc : SquareComm (pasteNat nB nA) (idNat v) c₀.hom c₀'.hom)
    (he : SquareComm nR (pasteNat nA nL) e.hom e'.hom) :
    SquareComm nL (pasteNat nB nR) (afterInverse c₀ e).hom (afterInverse c₀' e').hom :=
  (SquareComm.leftUnitor_inv nL).comp (((hc.inv _ _).whiskerRight nL).comp
    ((SquareComm.associator_hom _ _ _).comp ((he.inv _ _).whiskerLeft nB)))

/-- The change of a unitor satisfies the modification law. -/
theorem changeUnitor_squareComm {R : b ⟶ c} {A₁ : b ⟶ p₁} {L₁ : p₁ ⟶ c} {J : c ⟶ p₂} {R₁ : p₂ ⟶ c}
    {H : p₁ ⟶ p₂} {A₂ : p₂ ⟶ p₃} {r : p₃ ⟶ c} {R' : b' ⟶ c'} {A₁' : b' ⟶ p₁'} {L₁' : p₁' ⟶ c'}
    {J' : c' ⟶ p₂'} {R₁' : p₂' ⟶ c'} {H' : p₁' ⟶ p₂'} {A₂' : p₂' ⟶ p₃'} {r' : p₃' ⟶ c'}
    {nR : vb ≫ R' ≅ R ≫ vc} {nA₁ : vb ≫ A₁' ≅ A₁ ≫ v₁} {nL₁ : v₁ ≫ L₁' ≅ L₁ ≫ vc}
    {nJ : vc ≫ J' ≅ J ≫ v₂} {nR₁ : v₂ ≫ R₁' ≅ R₁ ≫ vc} {nH : v₁ ≫ H' ≅ H ≫ v₂}
    {nA₂ : v₂ ≫ A₂' ≅ A₂ ≫ v₃} {nr : v₃ ≫ r' ≅ r ≫ vc} {eL : R ≅ A₁ ≫ L₁} {s : H ≅ L₁ ≫ J}
    {u : 𝟙 c ≅ J ≫ R₁} {eR : R₁ ≅ A₂ ≫ r} {eL' : R' ≅ A₁' ≫ L₁'} {s' : H' ≅ L₁' ≫ J'}
    {u' : 𝟙 c' ≅ J' ≫ R₁'} {eR' : R₁' ≅ A₂' ≫ r'}
    (hL : SquareComm nR (pasteNat nA₁ nL₁) eL.hom eL'.hom)
    (hs : SquareComm nH (pasteNat nL₁ nJ) s.hom s'.hom)
    (hu : SquareComm (idNat vc) (pasteNat nJ nR₁) u.hom u'.hom)
    (hR : SquareComm nR₁ (pasteNat nA₂ nr) eR.hom eR'.hom) :
    SquareComm nR (pasteNat (pasteNat nA₁ (pasteNat nH nA₂)) nr)
      (changeUnitor eL s u eR).hom (changeUnitor eL' s' u' eR').hom := by
  have hs' := hs.inv _ _
  simp only [changeUnitor, bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  repeat' first
    | with_reducible exact hL
    | with_reducible exact hs'
    | with_reducible exact hu
    | with_reducible exact hR
    | with_reducible exact SquareComm.refl _
    | with_reducible apply SquareComm.comp
    | with_reducible apply SquareComm.whiskerLeft
    | with_reducible apply SquareComm.whiskerRight
    | with_reducible exact SquareComm.associator_hom _ _ _
    | with_reducible exact SquareComm.associator_inv _ _ _
    | with_reducible exact SquareComm.leftUnitor_hom _
    | with_reducible exact SquareComm.leftUnitor_inv _
    | with_reducible exact SquareComm.rightUnitor_hom _
    | with_reducible exact (SquareComm.rightUnitor_hom _).inv (ρ_ _) (ρ_ _)

/-- The passage of a unitor satisfies the modification law. -/
theorem unitorPass_squareComm {R : b ⟶ c} {P : b ⟶ p₁} {r : p₁ ⟶ c} {g : c ⟶ d} {G : p₁ ⟶ p₂}
    {q : p₂ ⟶ d} {O : p₂ ⟶ p₃} {L : p₃ ⟶ d} {F : b ⟶ p₃} {R' : b' ⟶ c'} {P' : b' ⟶ p₁'}
    {r' : p₁' ⟶ c'} {g' : c' ⟶ d'} {G' : p₁' ⟶ p₂'} {q' : p₂' ⟶ d'} {O' : p₂' ⟶ p₃'} {L' : p₃' ⟶ d'}
    {F' : b' ⟶ p₃'} {nR : vb ≫ R' ≅ R ≫ vc} {nP : vb ≫ P' ≅ P ≫ v₁} {nr : v₁ ≫ r' ≅ r ≫ vc}
    {ng : vc ≫ g' ≅ g ≫ vd} {nG : v₁ ≫ G' ≅ G ≫ v₂} {nq : v₂ ≫ q' ≅ q ≫ vd}
    {nO : v₂ ≫ O' ≅ O ≫ v₃} {nL : v₃ ≫ L' ≅ L ≫ vd} {nF : vb ≫ F' ≅ F ≫ v₃}
    {τ : R ≅ P ≫ r} {n : G ≫ q ≅ r ≫ g} {e : q ≅ O ≫ L} {κ : F ≅ P ≫ G ≫ O}
    {τ' : R' ≅ P' ≫ r'} {n' : G' ≫ q' ≅ r' ≫ g'} {e' : q' ≅ O' ≫ L'} {κ' : F' ≅ P' ≫ G' ≫ O'}
    (hτ : SquareComm nR (pasteNat nP nr) τ.hom τ'.hom)
    (hn : SquareComm (pasteNat nG nq) (pasteNat nr ng) n.hom n'.hom)
    (he : SquareComm nq (pasteNat nO nL) e.hom e'.hom)
    (hκ : SquareComm nF (pasteNat nP (pasteNat nG nO)) κ.hom κ'.hom) :
    SquareComm (pasteNat nR ng) (pasteNat nF nL) (unitorPass τ n e κ).hom
      (unitorPass τ' n' e' κ').hom := by
  have hn' := hn.inv _ _
  have hκ' := hκ.inv _ _
  simp only [unitorPass, bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  repeat' first
    | with_reducible exact hτ
    | with_reducible exact hn'
    | with_reducible exact he
    | with_reducible exact hκ'
    | with_reducible exact SquareComm.refl _
    | with_reducible apply SquareComm.comp
    | with_reducible apply SquareComm.whiskerLeft
    | with_reducible apply SquareComm.whiskerRight
    | with_reducible exact SquareComm.associator_hom _ _ _
    | with_reducible exact SquareComm.associator_inv _ _ _

end Squares

section Reading

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- The second factor respects trivialisations. -/
theorem core_isTriv_afterInverse {o : Q} {A B R L : o ⟶ o} {c₀ : B ≫ A ≅ 𝟙 o} {e : R ≅ A ≫ L}
    {tA : A ≅ 𝟙 o} {tB : B ≅ 𝟙 o} {tR : R ≅ 𝟙 o} {tL : L ≅ 𝟙 o}
    (hc : IsTriv c₀.hom (trivComp tB tA) (Iso.refl _)) (he : IsTriv e.hom tR (trivComp tA tL)) :
    IsTriv (afterInverse c₀ e).hom tL (trivComp tB tR) :=
  IsTriv.leftUnitor_inv.comp ((IsTriv.whiskerRight hc.inv).comp
    (IsTriv.associator_hom.comp (IsTriv.whiskerLeft he.inv)))

/-- The change of a unitor respects trivialisations. -/
theorem core_isTriv_changeUnitor {o : Q} {R A₁ L₁ J R₁ H A₂ r : o ⟶ o} {eL : R ≅ A₁ ≫ L₁}
    {s : H ≅ L₁ ≫ J} {u : 𝟙 o ≅ J ≫ R₁} {eR : R₁ ≅ A₂ ≫ r} {tR : R ≅ 𝟙 o} {tA₁ : A₁ ≅ 𝟙 o}
    {tL₁ : L₁ ≅ 𝟙 o} {tJ : J ≅ 𝟙 o} {tR₁ : R₁ ≅ 𝟙 o} {tH : H ≅ 𝟙 o} {tA₂ : A₂ ≅ 𝟙 o} {tr : r ≅ 𝟙 o}
    (hL : IsTriv eL.hom tR (trivComp tA₁ tL₁)) (hs : IsTriv s.hom tH (trivComp tL₁ tJ))
    (hu : IsTriv u.hom (Iso.refl _) (trivComp tJ tR₁))
    (hR : IsTriv eR.hom tR₁ (trivComp tA₂ tr)) :
    IsTriv (changeUnitor eL s u eR).hom tR (trivComp (trivComp tA₁ (trivComp tH tA₂)) tr) := by
  simp only [changeUnitor, bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  repeat' first
    | exact hL
    | exact hs.inv
    | exact hu
    | exact hR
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

/-- The passage of a unitor is the identity of the 1-morphism that passes. -/
theorem core_isUnitSquare_unitorPass {o o' : Q} {R P r : o ⟶ o} {g G F : o ⟶ o'} {q O L : o' ⟶ o'}
    {τ : R ≅ P ≫ r} {n : G ≫ q ≅ r ≫ g} {e : q ≅ O ≫ L} {κ : F ≅ P ≫ G ≫ O} {tR : R ≅ 𝟙 o}
    {tP : P ≅ 𝟙 o} {tr : r ≅ 𝟙 o} {rG : G ≅ g} {tq : q ≅ 𝟙 o'} {tO : O ≅ 𝟙 o'} {tL : L ≅ 𝟙 o'}
    (hτ : IsTriv τ.hom tR (trivComp tP tr)) (hn : IsUnitSquare n.hom rG.hom tr tq)
    (he : IsTriv e.hom tq (trivComp tO tL)) :
    IsUnitSquare (unitorPass τ n e κ).inv
      (κ ≪≫ readComp tP (readComp rG tO) ≪≫ λ_ _ ≪≫ ρ_ g).hom tR tL := by
  have h₁ : τ.inv ≫ tR.hom = tP.hom ▷ r ≫ (λ_ r).hom ≫ tr.hom := (Iso.inv_comp_eq _).2 hτ.symm
  have h₂ : e.inv ≫ tq.hom = tO.hom ▷ L ≫ (λ_ L).hom ≫ tL.hom := (Iso.inv_comp_eq _).2 he.symm
  have hU : (unitorPass τ n e κ).inv = κ.hom ▷ L ⊗≫ (P ≫ G) ◁ e.inv ⊗≫ P ◁ n.hom ⊗≫
      τ.inv ▷ g := by
    simp only [unitorPass, bicategoricalIsoComp, Iso.trans_inv, whiskerRightIso_inv,
      whiskerLeftIso_inv, Iso.symm_inv]
    bicategory
  unfold IsUnitSquare at hn ⊢
  rw [hU, ← rightUnitor_naturality, whisker_exchange_assoc]
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = κ.hom ▷ L ⊗≫ (P ≫ G) ◁ e.inv ⊗≫ P ◁ n.hom ⊗≫ (τ.inv ≫ tR.hom) ▷ g ⊗≫ 𝟙 _ := by
      bicategory
    _ = κ.hom ▷ L ⊗≫ (P ≫ G) ◁ e.inv ⊗≫ (P ◁ n.hom ≫ tP.hom ▷ (r ≫ g)) ⊗≫ tr.hom ▷ g ⊗≫ 𝟙 _ := by
      rw [h₁]
      bicategory
    _ = κ.hom ▷ L ⊗≫ (P ◁ G ◁ e.inv ≫ tP.hom ▷ (G ≫ q)) ⊗≫
          (n.hom ≫ tr.hom ▷ g ≫ (λ_ g).hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = κ.hom ▷ L ⊗≫ tP.hom ▷ (G ≫ O ≫ L) ⊗≫ (G ◁ (e.inv ≫ tq.hom) ≫ rG.hom ▷ 𝟙 o') ⊗≫ 𝟙 _ := by
      rw [hn, whisker_exchange]
      bicategory
    _ = _ := by
      rw [h₂, whisker_exchange]
      bicategory

/-- A composite half-braiding with a trivial first factor. -/
abbrev dropFirst {o o' : Q} {H₀ : o ⟶ o} (t : H₀ ≅ 𝟙 o) (g : o ⟶ o') : H₀ ≫ g ≅ g :=
  whiskerRightIso t g ≪≫ λ_ g

/-- A composite half-braiding with a trivial second factor. -/
abbrev dropSecond {o o' : Q} (g : o ⟶ o') {H₀ : o' ⟶ o'} (t : H₀ ≅ 𝟙 o') : g ≫ H₀ ≅ g :=
  whiskerLeftIso g t ≪≫ ρ_ g

/-- The passage of a right unitor is the identity of the 1-morphism that passes. -/
theorem core_isUnitSquare_passRight {o o' : Q} {R A₁ H H₀ A₂ r : o ⟶ o} {g G : o ⟶ o'}
    {q A₃ L : o' ⟶ o'} {τ : R ≅ (A₁ ≫ H ≫ A₂) ≫ r} {n : G ≫ q ≅ r ≫ g} {e : q ≅ A₃ ≫ L}
    {tR : R ≅ 𝟙 o} {tA₁ : A₁ ≅ 𝟙 o} {eH : H ≅ H₀} {tH : H₀ ≅ 𝟙 o} {tA₂ : A₂ ≅ 𝟙 o} {tr : r ≅ 𝟙 o}
    {rG : G ≅ g} {tq : q ≅ 𝟙 o'} {tA₃ : A₃ ≅ 𝟙 o'} {tL : L ≅ 𝟙 o'}
    (hτ : IsTriv τ.hom tR (trivComp (trivComp tA₁ (trivComp (eH ≪≫ tH) tA₂)) tr))
    (hn : IsUnitSquare n.hom rG.hom tr tq) (he : IsTriv e.hom tq (trivComp tA₃ tL)) :
    IsUnitSquare
      (unitorPass τ n e (whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm)).inv
      ((readComp tA₁ (readComp eH (readComp tA₂ (readComp rG tA₃))) ≪≫
        λ_ _ ≪≫ whiskerLeftIso _ (λ_ _ ≪≫ ρ_ _)) ≪≫ dropFirst tH g).hom tR tL := by
  refine (core_isUnitSquare_unitorPass hτ hn he).of_eq rfl ?_
  simp only [readComp, trivComp, dropFirst, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ tA₁.hom ▷ (H ≫ A₂ ≫ G ≫ A₃) ⊗≫ eH.hom ▷ (A₂ ≫ G ≫ A₃) ⊗≫
          (H₀ ◁ (tA₂.hom ▷ (G ≫ A₃) ⊗≫ rG.hom ▷ A₃ ⊗≫ g ◁ tA₃.hom ⊗≫ 𝟙 _) ≫ tH.hom ▷ g) ⊗≫
          𝟙 _ := by bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- The passage of a left unitor is the identity of the 1-morphism that passes. -/
theorem core_isUnitSquare_passLeft {o o' : Q} {R A₁ r : o ⟶ o} {g G : o ⟶ o'}
    {q A₂ H H₀ A₃ L : o' ⟶ o'} {τ : R ≅ A₁ ≫ r} {n : G ≫ q ≅ r ≫ g} {e : q ≅ (A₂ ≫ H ≫ A₃) ≫ L}
    {tR : R ≅ 𝟙 o} {tA₁ : A₁ ≅ 𝟙 o} {tr : r ≅ 𝟙 o} {rG : G ≅ g} {tq : q ≅ 𝟙 o'} {tA₂ : A₂ ≅ 𝟙 o'}
    {eH : H ≅ H₀} {tH : H₀ ≅ 𝟙 o'} {tA₃ : A₃ ≅ 𝟙 o'} {tL : L ≅ 𝟙 o'}
    (hτ : IsTriv τ.hom tR (trivComp tA₁ tr)) (hn : IsUnitSquare n.hom rG.hom tr tq)
    (he : IsTriv e.hom tq (trivComp (trivComp tA₂ (trivComp (eH ≪≫ tH) tA₃)) tL)) :
    IsUnitSquare (unitorPass τ n e (Iso.refl _)).inv
      ((readComp tA₁ (readComp rG (readComp tA₂ (readComp eH tA₃))) ≪≫
        λ_ _ ≪≫ whiskerLeftIso _ (λ_ _ ≪≫ ρ_ _)) ≪≫ dropSecond g tH).hom tR tL := by
  refine (core_isUnitSquare_unitorPass hτ hn he).of_eq rfl ?_
  simp only [readComp, trivComp, dropSecond, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.refl_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ tA₁.hom ▷ (G ≫ A₂ ≫ H ≫ A₃) ⊗≫ rG.hom ▷ (A₂ ≫ H ≫ A₃) ⊗≫
          g ◁ (tA₂.hom ▷ (H ≫ A₃) ⊗≫ eH.hom ▷ A₃ ⊗≫ (H₀ ◁ tA₃.hom ≫ tH.hom ▷ 𝟙 o')) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

end Reading

end FurtherProofs.EmergentFermions
