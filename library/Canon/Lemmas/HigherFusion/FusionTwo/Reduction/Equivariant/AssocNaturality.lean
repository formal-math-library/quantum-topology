/-
The associativity of equivariant objects is natural.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.ActionFunctor
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.AssocHom

/-!
# Naturality of the associativity

The naturality cells of the associativity commute with the squares over the given 1-morphisms.

* `HigherFusion.Reduction.ModuleMerge.isCompat_assocNat`: compatibility.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The image of a square followed by the composition constraint. -/
theorem mapSquare_hom_comp_inv {D : Type u₁} [Bicategory.{w₁, v₁} D] (P : B ⥤ᵖ D) {a a' b b' : B}
    {u : a ⟶ b} {u' : a' ⟶ b'} {x : a ⟶ a'} {y : b ⟶ b'} (n : u ≫ y ≅ x ≫ u') :
    (P.mapSquare n).hom ≫ (P.mapComp x u').inv = (P.mapComp u y).inv ≫ P.map₂ n.hom := by
  simp [Pseudofunctor.mapSquare]

/-- A cube between two squares, read as commuting legs of two pasted squares. -/
theorem legsComm_of_face {a a' b b' a₁ b₁ a₁' b₁' : B} {Q : a ⟶ b} {Q' : a' ⟶ b'}
    {P : a₁ ⟶ b₁} {P' : a₁' ⟶ b₁'} {g : a ⟶ a'} {g₁ : b ⟶ b'} {h : a' ⟶ a₁'}
    {h₁ : b' ⟶ b₁'} {k : a ⟶ a₁} {k₁ : b ⟶ b₁} {j : a₁ ⟶ a₁'} {j₁ : b₁ ⟶ b₁'}
    (S : g ≫ Q' ≅ Q ≫ g₁) (N' : Q' ≫ h₁ ≅ h ≫ P') (N : Q ≫ k₁ ≅ k ≫ P)
    (S' : j ≫ P' ≅ P ≫ j₁) (σ : g ≫ h ≅ k ≫ j) (σ' : g₁ ≫ h₁ ≅ k₁ ≫ j₁)
    (hf : SquareComm (pasteNat S.symm N') (pasteNat N S'.symm) σ.hom σ'.hom) :
    LegsComm (sqVPaste S N'.symm) (sqVPaste N.symm S') σ.hom σ'.hom := by
  unfold SquareComm at hf
  unfold LegsComm
  simp only [pasteNat, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom] at hf ⊢
  symm
  calc
    _ = 𝟙 _ ⊗≫ g ◁ N'.inv ⊗≫ S.hom ▷ h₁ ⊗≫ Q ◁ σ'.hom ⊗≫ (N.hom ≫ N.inv) ▷ j₁ ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ N'.inv ⊗≫ S.hom ▷ h₁ ⊗≫ Q ◁ σ'.hom ⊗≫ N.hom ▷ j₁ ⊗≫
          k ◁ (S'.inv ≫ S'.hom) ⊗≫ N.inv ▷ j₁ ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ N'.inv ⊗≫ S.hom ▷ h₁ ⊗≫ (Q ◁ σ'.hom ≫ (α_ _ _ _).inv ≫ N.hom ▷ j₁ ≫
            (α_ _ _ _).hom ≫ k ◁ S'.inv ≫ (α_ _ _ _).inv) ⊗≫
          k ◁ S'.hom ⊗≫ N.inv ▷ j₁ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ g ◁ N'.inv ⊗≫ (S.hom ≫ S.inv) ▷ h₁ ⊗≫ g ◁ N'.hom ⊗≫ σ.hom ▷ P' ⊗≫
          k ◁ S'.hom ⊗≫ N.inv ▷ j₁ ⊗≫ 𝟙 _ := by rw [hf]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ (N'.inv ≫ N'.hom) ⊗≫ σ.hom ▷ P' ⊗≫
          k ◁ S'.hom ⊗≫ N.inv ▷ j₁ ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A prism between two triples, read as commuting legs of two pasted squares. -/
theorem legsComm_of_prism {X Y W Z S R R' T : B} {χ : X ⟶ S} {χ' : Y ⟶ R}
    {a : S ⟶ T} {g : X ⟶ Y} {g₁ : S ⟶ R} {a' : R ⟶ R'} {x₁ : T ⟶ R'} {p : X ⟶ W}
    {q : W ⟶ T} {p' : Y ⟶ Z} {q' : Z ⟶ R'} {k : W ⟶ Z} (ω : χ ≫ a ≅ p ≫ q)
    (ω' : χ' ≫ a' ≅ p' ≫ q') (Nχ : g ≫ χ' ≅ χ ≫ g₁) (Na : g₁ ≫ a' ≅ a ≫ x₁)
    (Np : g ≫ p' ≅ p ≫ k) (Nq : k ≫ q' ≅ q ≫ x₁)
    (h : g ◁ ω'.hom ≫ (pasteNat Np Nq).hom = (pasteNat Nχ Na).hom ≫ ω.hom ▷ x₁) :
    LegsComm (sqVPaste Nχ ω'.symm) (sqVPaste ω.symm Nq) Np.hom Na.hom := by
  unfold LegsComm
  simp only [pasteNat, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom] at h ⊢
  calc
    _ = 𝟙 _ ⊗≫ g ◁ (ω'.inv ≫ ω'.hom) ⊗≫ Np.hom ▷ q' ⊗≫ p ◁ Nq.hom ⊗≫
          ω.inv ▷ x₁ ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ ω'.inv ⊗≫ (g ◁ ω'.hom ≫ (α_ _ _ _).inv ≫ Np.hom ▷ q' ≫ (α_ _ _ _).hom ≫
          p ◁ Nq.hom ≫ (α_ _ _ _).inv) ⊗≫ ω.inv ▷ x₁ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ g ◁ ω'.inv ⊗≫ Nχ.hom ▷ a' ⊗≫ χ ◁ Na.hom ⊗≫
          (ω.hom ≫ ω.inv) ▷ x₁ ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A pasted pair of squares over an identity, with the composite end split. -/
theorem squareComm_splitEnd {p q r s t p' u : B} {a : p ⟶ q} {I : q ⟶ q} (ε : I ≅ 𝟙 q)
    {X : q ⟶ r} {Y : r ⟶ s} {XY : q ⟶ s} {z : s ⟶ t} {Q : p ⟶ p'} {a' : p' ⟶ r} {χ : p' ⟶ u}
    {w : u ⟶ t} (N : Q ≫ a' ≅ a ≫ X) (ω : χ ≫ w ≅ a' ≫ Y ≫ z) (mc : XY ≅ X ≫ Y)
    (m : I ≫ XY ≅ X ≫ Y) (hm : m.hom = ε.hom ▷ XY ≫ (λ_ XY).hom ≫ mc.hom) :
    SquareComm
      (whiskerRightIso ((ρ_ a).symm ≪≫ whiskerLeftIso a ε.symm) (XY ≫ z) ≪≫
        pasteNat (sqVPaste N.symm m) (α_ a' Y z ≪≫ ω.symm))
      (pasteNat N.symm ω.symm) (𝟙 _) (whiskerRightIso mc z ≪≫ α_ X Y z).hom := by
  simp only [SquareComm, pasteNat, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, hm]
  symm
  calc
    _ = 𝟙 _ ⊗≫ a ◁ (ε.inv ≫ ε.hom) ▷ (XY ≫ z) ⊗≫ a ◁ mc.hom ▷ z ⊗≫ N.inv ▷ (Y ≫ z) ⊗≫
          Q ◁ ω.inv ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end CategoryTheory.Bicategory

namespace HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {A : ModuleTwoCategory MC M}

/-- The square of the action on two inverted squares is the inverse of that on the squares. -/
theorem actNat_symm {a a' b b' : C} {p : a ⟶ a'} {p' : b ⟶ b'} {f : a ⟶ b} {f' : a' ⟶ b'}
    (σ : p ≫ f' ≅ f ≫ p') {x y x' y' : M} {q : x ⟶ x'} {q' : y ⟶ y'} {g : x ⟶ y}
    {g' : x' ⟶ y'} (τ : q ≫ g' ≅ g ≫ q') :
    A.actNat σ.symm τ.symm = (A.actNat σ τ).symm := by
  ext
  simp only [ActionData.actNat, ActionData.actHomIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]
  rfl

namespace ModuleMerge

variable {K : Type} [Mul K] (W : ModuleMerge A K)

/-- The end of the square of the associativity, split. -/
def splitEnd (c d : C) (a : Pointed W.mergeData.T) (i : K) :
    ((W.endo c).pointedObj ((W.endo d).pointedObj a)).pt i ≅
      (actLeft A c).map ((actLeft A d).map (a.pt i)) ≫
        ((actLeft A c).map ((W.F i).χApp d a.obj) ≫ (W.F i).χApp c (A.actObj d a.obj)) :=
  whiskerRightIso ((actLeft A c).mapComp _ _) _ ≪≫ α_ _ _ _

/-- The square of the associativity with its end split. -/
theorem assocSq_split (c d : C) (a : Pointed W.mergeData.T) (i : K) :
    SquareComm (W.assocSq c d a i)
      (pasteNat (A.assocIdNat c d (a.pt i)).symm ((W.F i).ω c d a.obj).symm) (𝟙 _)
      (W.splitEnd c d a i).hom := by
  have hlam : ((actLeft A c).mapSquare ((W.endo d).ptLift a i)).hom =
      ((actLeft A c).mapId (A.actObj d a.obj)).hom ▷ _ ≫ (λ_ _).hom ≫
        ((actLeft A c).mapComp ((actLeft A d).map (a.pt i)) ((W.F i).χApp d a.obj)).hom := by
    change ((actLeft A c).mapComp _ _).inv ≫ (actLeft A c).map₂ (λ_ _).hom ≫ _ = _
    simp [(actLeft A c).map₂_left_unitor]
    rfl
  exact squareComm_splitEnd ((actLeft A c).mapId (A.actObj d a.obj))
    (A.assocIdNat c d (a.pt i)) ((W.F i).ω c d a.obj) _ _ hlam

/-- The square of acting twice on a 1-morphism with its ends split. -/
theorem actSq_split {c c' d d' : C} (f : c ⟶ c') (g : d ⟶ d') {a b : Pointed W.mergeData.T}
    (φ : a ⟶ b) (i : K) :
    SquareComm (W.actSq f (W.actPointed g φ) i)
      (pasteNat (A.actNat (idNat f) (A.actNat (idNat g) (φ.sq i)))
        (pasteNat (A.actNat (idNat f) ((W.F i).χNat g φ.hom))
          ((W.F i).χNat f (A.actHom g φ.hom))))
      (W.splitEnd c d a i).hom (W.splitEnd c' d' b i).hom :=
  ((SquareComm.inv ((actLeft A c).mapComp _ _).symm ((actLeft A c').mapComp _ _).symm
        (actLeft_mapComp_squareComm f (A.actNat (idNat g) (φ.sq i))
          ((W.F i).χNat g φ.hom))).whiskerRight _).comp
    (SquareComm.associator_hom _ _ _)

/-- The naturality cells of the associativity are compatible. -/
theorem isCompat_assocNat {c c' d d' : C} (f : c ⟶ c') (g : d ⟶ d')
    {a b : Pointed W.mergeData.T} (φ : a ⟶ b) :
    Pointed.IsCompat (W.actPointed (MC.tensorHom f g) φ ≫ W.assocPointed c' d' b)
      (W.assocPointed c d a ≫ W.actPointed f (W.actPointed g φ))
      (A.assocNat f g φ.hom).hom := fun i => by
  have h₁ : LegsComm
      (sqVPaste (A.actNat (idNat (MC.tensorHom f g)) (φ.sq i))
        (A.assocIdNat c' d' (b.pt i)).symm)
      (sqVPaste (A.assocIdNat c d (a.pt i)).symm
        (A.actNat (idNat f) (A.actNat (idNat g) (φ.sq i))))
      (A.assocNat f g φ.hom).hom (A.assocNat f g ((W.F i).map φ.hom)).hom := by
    refine legsComm_of_face _ _ _ _ _ _ ?_
    rw [← actNat_symm, ← actNat_symm (idNat f), ← actNat_symm (idNat g)]
    exact A.face_assocNat f g (φ.sq i).symm
  have h₂ : LegsComm
      (sqVPaste ((W.F i).χNat (MC.tensorHom f g) φ.hom) ((W.F i).ω c' d' b.obj).symm)
      (sqVPaste ((W.F i).ω c d a.obj).symm
        (pasteNat (A.actNat (idNat f) ((W.F i).χNat g φ.hom))
          ((W.F i).χNat f (A.actHom g φ.hom))))
      (A.assocNat f g ((W.F i).map φ.hom)).hom
      ((W.F i).toPseudofunctor.mapSquare (A.assocNat f g φ.hom)).hom :=
    legsComm_of_prism _ _ _ _ _ _ ((W.F i).ω_naturality f g φ.hom)
  have h := sqPaste2_legs h₁ h₂
  replace h := Eq.mp (congrArg₂ (fun n m => LegsComm n m _ _) (pasteNat_sqVPaste _ _ _ _)
    (pasteNat_sqVPaste _ _ _ _)) h
  have hQ := (SquareComm.refl (W.actSq (MC.tensorHom f g) φ i)).sqVPaste
    (W.assocSq_split c' d' b i)
  have hcd := (W.assocSq_split c d a i).sqVPaste (W.actSq_split f g φ i)
  refine legsComm_congr_right
    (LegsComm.congr_ends (Iso.refl _) (W.splitEnd c' d' b i).symm
      (SquareComm.inv (Iso.refl _) (W.splitEnd c' d' b i) hQ)
      (SquareComm.inv (Iso.refl _) (W.splitEnd c' d' b i) hcd) h)
    ((W.F i).mapComp _ _).symm ((W.F i).mapComp _ _).symm ?_
  exact (mapSquare_hom_comp_inv (W.F i).toPseudofunctor _).symm

end ModuleMerge

end HigherFusion.Reduction
