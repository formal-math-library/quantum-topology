/-
Endomorphisms and points of the unit on the two factors of `I ⊗ I`.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.PointSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.TransposedSquares

/-!
# The two factors of the unit

The unit object `I` passes itself by the identity of `I ⊗ I`. So an endomorphism of `I` on the left
factor is isomorphic to the same one on the right factor, and a point `g : I ⟶ a` on the left
factor becomes `g` on the right factor when `a` passes `I`. These isomorphisms are natural and
multiplicative, and they turn the interchange of the factors into that of endomorphisms of `I`.

## Main definitions and results

* `FurtherProofs.EmergentFermions.factorIso`: endomorphisms of the unit.
* `FurtherProofs.EmergentFermions.pointFactorIso`: points.
* `FurtherProofs.EmergentFermions.legsComm_factorIso`: the interchange.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- A commuting square of morphisms between conjugates. -/
private theorem conj_comm {C : Type u} [Category.{v} C] {a b c d a' b' c' d' : C} {r : b ≅ a}
    {r' : c ≅ d} {l : b' ≅ a'} {l' : c' ≅ d'} {s : b ⟶ c} {s' : b' ⟶ c'} {x : b ⟶ b'} {x' : c ⟶ c'}
    {y : a ⟶ a'} {y' : d ⟶ d'} (h : r.inv ≫ x = y ≫ l.inv) (h' : r'.inv ≫ x' = y' ≫ l'.inv)
    (hs : s ≫ x' = x ≫ s') : (r.inv ≫ s ≫ r'.hom) ≫ y' = y ≫ l.inv ≫ s' ≫ l'.hom := by
  rw [← reassoc_of% h, ← reassoc_of% hs]
  simp [← cancel_mono l'.inv, ← h']

section OverId

variable {B : Type u} [Bicategory.{w, v} B] {i x y : B} {z : i ⟶ i} (φ : z ≅ 𝟙 i)

/-- A 2-isomorphism to a composite with a 1-morphism isomorphic to an identity, freed of it. -/
def overUnit {f : i ⟶ x} {t : x ⟶ y} {k : i ⟶ y} (n : f ≫ t ≅ z ≫ k) : f ≫ t ≅ k :=
  n ≪≫ whiskerRightIso φ k ≪≫ λ_ k

/-- A square over a 1-morphism isomorphic to an identity, as a 2-isomorphism of its legs. -/
def endOverId {f k : i ⟶ i} (n : f ≫ z ≅ z ≫ k) : f ≅ k :=
  (ρ_ f).symm ≪≫ whiskerLeftIso f φ.symm ≪≫ overUnit φ n

/-- `overUnit` is natural in the legs. -/
theorem overUnit_natural {f f' : i ⟶ x} {t : x ⟶ y} {k k' : i ⟶ y} {n : f ≫ t ≅ z ≫ k}
    {n' : f' ≫ t ≅ z ≫ k'} {s : f ⟶ f'} {s' : k ⟶ k'} (h : LegsComm n n' s s') :
    s ▷ t ≫ (overUnit φ n').hom = (overUnit φ n).hom ≫ s' := by
  unfold LegsComm at h
  simp [overUnit, reassoc_of% h, whisker_exchange_assoc]

/-- `endOverId` is natural in the legs. -/
theorem endOverId_natural {f f' k k' : i ⟶ i} {n : f ≫ z ≅ z ≫ k} {n' : f' ≫ z ≅ z ≫ k'}
    {s : f ⟶ f'} {s' : k ⟶ k'} (h : LegsComm n n' s s') :
    s ≫ (endOverId φ n').hom = (endOverId φ n).hom ≫ s' := by
  simp [endOverId, ← overUnit_natural φ h, whisker_exchange_assoc]

/-- `overUnit` of squares pasted along an end. -/
theorem overUnit_sqVPaste {f k : i ⟶ i} {f' : i ⟶ x} {t : x ⟶ y} {k' : i ⟶ y} (n : f ≫ z ≅ z ≫ k)
    (n' : f' ≫ t ≅ z ≫ k') : (overUnit φ (sqVPaste n n')).hom = (α_ _ _ _).hom ≫
      f ◁ (overUnit φ n').hom ≫ (endOverId φ n).hom ▷ k' := by
  simp only [overUnit, endOverId, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ f ◁ n'.hom ⊗≫ n.hom ▷ k' ⊗≫ φ.hom ▷ (k ≫ k') ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f ◁ n'.hom ⊗≫ f ◁ (φ.hom ≫ φ.inv) ▷ k' ⊗≫ n.hom ▷ k' ⊗≫ φ.hom ▷ (k ≫ k') ⊗≫
        𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = _ := by bicategory

/-- `endOverId` of squares pasted along an end. -/
theorem endOverId_sqVPaste {f k f' k' : i ⟶ i} (n : f ≫ z ≅ z ≫ k) (n' : f' ≫ z ≅ z ≫ k') :
    (endOverId φ (sqVPaste n n')).hom =
      f ◁ (endOverId φ n').hom ≫ (endOverId φ n).hom ▷ k' := by
  rw [endOverId, Iso.trans_hom, Iso.trans_hom, overUnit_sqVPaste]
  simp [endOverId]

/-- A square that is pasted from one over a 1-morphism isomorphic to an identity. -/
theorem eq_endOverId_of_squareComm {f f' : i ⟶ i} {k : i ⟶ x} {v : x ⟶ x} (n : f ≫ z ≅ z ≫ f')
    (m : f' ≫ k ≅ k ≫ v) {l : f ≫ k ≅ k ≫ v} (h : SquareComm l (pasteNat n m)
      ((λ_ k).inv ≫ φ.inv ▷ k) ((λ_ k).inv ≫ φ.inv ▷ k)) :
    l.hom = (endOverId φ n).hom ▷ k ≫ m.hom := by
  unfold SquareComm at h
  rw [← cancel_mono (whiskerRightIso ((λ_ k).symm ≪≫ whiskerRightIso φ.symm k) v).hom]
  refine h.symm.trans ?_
  simp only [pasteNat, endOverId, overUnit, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  symm
  calc _ = 𝟙 _ ⊗≫ f ◁ φ.inv ▷ k ⊗≫ n.hom ▷ k ⊗≫ φ.hom ▷ (f' ≫ k) ⊗≫
        (𝟙 i ◁ m.hom ≫ φ.inv ▷ (k ≫ v)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f ◁ φ.inv ▷ k ⊗≫ n.hom ▷ k ⊗≫ (φ.hom ≫ φ.inv) ▷ (f' ≫ k) ⊗≫ z ◁ m.hom ⊗≫
        𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- An interchange that commutes with a change of one factor commutes with that of the other. -/
private theorem legsComm_of_factor {f f' k k' : i ⟶ i} (j : f ≅ k) (j' : f' ≅ k')
    {s : f ≫ f' ≅ f' ≫ f} {s' : k ≫ k' ≅ k' ≫ k} {n : f ≫ k' ≅ k' ≫ f}
    (h : SquareComm s n j'.hom j'.hom)
    (hs : s.hom ≫ f' ◁ j.hom ≫ j'.hom ▷ k = (f ◁ j'.hom ≫ j.hom ▷ k') ≫ s'.hom) :
    LegsComm s' n j.inv j.inv := by
  unfold SquareComm at h
  unfold LegsComm
  rw [← cancel_mono (k' ◁ j.hom), ← cancel_epi (f ◁ j'.hom ≫ j.hom ▷ k')]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, whiskerLeft_inv_hom, Category.comp_id]
  rw [reassoc_of% h, ← Category.assoc _ _ s'.hom, ← hs, whisker_exchange]

end OverId

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}
  (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit) {a : M}

variable (MC) in
/-- The 1-morphism by which `a` passes the unit through the unit constraints. -/
def passApp (a : M) :
    MC.tensorObj a MC.tensorUnit.unit ⟶ MC.tensorObj MC.tensorUnit.unit a :=
  (passUnit MC).app a

/-- The unit passes itself by the identity. -/
def passUnitSelf : (passUnit MC).app MC.tensorUnit.unit ≅ 𝟙 _ :=
  passUnitIso (λ_ _ ≪≫ θ)

/-- An endomorphism of the unit on the left factor is the same one on the right factor. -/
def factorIso (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) :
    MC.tensorHom p (𝟙 MC.tensorUnit.unit) ≅ MC.tensorHom (𝟙 MC.tensorUnit.unit) p :=
  endOverId (passUnitSelf θ) ((passUnit MC).naturality p)

/-- A point on the left factor, passing the unit, is the same one on the right factor. -/
def pointFactorIso (g : MC.tensorUnit.unit ⟶ a) :
    MC.tensorHom g (𝟙 MC.tensorUnit.unit) ≫ passApp MC a ≅ MC.tensorHom (𝟙 MC.tensorUnit.unit) g :=
  overUnit (passUnitSelf θ) ((passUnit MC).naturality g)

/-- The comparison of the two factors is natural. -/
theorem factorIso_natural {p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} (η : p ⟶ q) :
    rightMap₂ η _ ≫ (factorIso θ q).hom = (factorIso θ p).hom ≫ leftMap₂ _ η :=
  endOverId_natural _ ((passUnit MC).naturality_naturality η)

/-- The comparison of the two factors is multiplicative. -/
theorem factorIso_comp (p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) :
    (rightComp p q _).inv ≫ (factorIso θ (p ≫ q)).hom =
      (MC.tensorHom p (𝟙 _) ◁ (factorIso θ q).hom ≫ (factorIso θ p).hom ▷ MC.tensorHom (𝟙 _) q) ≫
        (leftComp _ p q).inv :=
  (endOverId_natural (passUnitSelf θ) ((passUnit MC).naturality_sqVPaste p q)).trans
    (congrArg (· ≫ (leftComp _ p q).inv) (endOverId_sqVPaste _ _ _))

/-- The comparison of points is natural. -/
theorem pointFactorIso_natural {g g' : MC.tensorUnit.unit ⟶ a} (ζ : g ⟶ g') :
    rightMap₂ ζ _ ▷ passApp MC a ≫ (pointFactorIso θ g').hom =
      (pointFactorIso θ g).hom ≫ leftMap₂ _ ζ :=
  overUnit_natural _ ((passUnit MC).naturality_naturality ζ)

/-- The comparison of the composite of an endomorphism of the unit with a point. -/
theorem pointFactorIso_comp (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit)
    (g : MC.tensorUnit.unit ⟶ a) :
    (rightComp p g _).inv ▷ passApp MC a ≫ (pointFactorIso θ (p ≫ g)).hom =
      ((α_ _ _ _).hom ≫ MC.tensorHom p (𝟙 _) ◁ (pointFactorIso θ g).hom ≫
        (factorIso θ p).hom ▷ MC.tensorHom (𝟙 _) g) ≫ (leftComp _ p g).inv :=
  (overUnit_natural (passUnitSelf θ) ((passUnit MC).naturality_sqVPaste p g)).trans
    (congrArg (· ≫ (leftComp _ p g).inv) (overUnit_sqVPaste _ _ _))

/-- The interchange of the factors, with the second endomorphism read on the left factor. -/
private theorem factorIso_squareComm (p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) :
    SquareComm ((tensorRightBy MC.toTensorAssociator MC.tensorUnit.unit).mapSquare
        (MC.tensorUnit.endSwap θ p q)) (MC.tensorInterchange p q)
      (factorIso θ q).hom (factorIso θ q).hom := by
  obtain ⟨j, hj⟩ := exists_factorIso MC.tensorUnit θ q
  obtain ⟨η, hη⟩ := (bijective_leftMap₂_unit (C := MC) q q).2 (j.inv ≫ (factorIso θ q).hom)
  have e : j.hom ≫ leftMap₂ _ η = (factorIso θ q).hom :=
    (congrArg (j.hom ≫ ·) hη).trans (j.hom_inv_id_assoc _)
  exact (congrArg₂ (SquareComm _ _) e e).mp ((hj p).comp (tensorInterchange_squareComm' p η))

/-- The interchange of the factors is the interchange of endomorphisms of the unit, with the first
endomorphism read on the right factor. -/
theorem legsComm_factorIso (p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) :
    LegsComm ((tensorLeftBy MC.toTensorAssociator MC.tensorUnit.unit).mapSquare
        (MC.tensorUnit.endSwap θ p q)) (MC.tensorInterchange p q)
      (factorIso θ p).inv (factorIso θ p).inv :=
  legsComm_of_factor _ _ (factorIso_squareComm θ p q) <|
    conj_comm (factorIso_comp θ p q) (factorIso_comp θ q p)
      (factorIso_natural θ (MC.tensorUnit.endSwap θ p q).hom)

end FurtherProofs.EmergentFermions

end
