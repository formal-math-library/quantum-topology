import Canon.Lemmas.Bicategory.OmegaStarNaturality
import Canon.Lemmas.HigherFusion.FusionTwo.HomomorphismEndSwap

/-!
# The interchange of endomorphisms of the unit as a law of squares

An endomorphism `f` of the unit passes the right unitor: `f ⊠ 𝟙` before the unitor is `f` after it,
and so does `𝟙 ⊠ g`. These two squares commute up to the interchange of `f ⊠ 𝟙` and `𝟙 ⊠ g` in the
source and the braiding of `f` and `g` in the target. Hence each of the squares is a 2-morphism
compatible with the other endomorphism.

## Main results

* `FurtherProofs.EmergentFermions.vcomp_endSwap`
* `FurtherProofs.EmergentFermions.squareComm_rightSquare`,
  `FurtherProofs.EmergentFermions.squareComm_leftSquare`: the two squares are compatible with
  passing another endomorphism.
* `FurtherProofs.EmergentFermions.squareComm_rightSquare_of_iso`: the same over a 1-morphism
  isomorphic to the unitor.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion HigherFusion.UnitBraiding
open CategoryTheory.Bicategory.EndSquare
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {B : Type u} [Bicategory.{w, v} B] {x i : B} {r : x ⟶ i} {P Q : x ⟶ x} {p q : i ⟶ i}

/-- When two squares over one 1-morphism commute up to `m` and `w`, the second is compatible with
the first. -/
theorem squareComm_of_vcomp (s : P ≫ r ≅ r ≫ p) (t : Q ≫ r ≅ r ≫ q) {m : P ≫ Q ≅ Q ≫ P}
    {w : p ≫ q ≅ q ≫ p}
    (h : vcomp s.hom t.hom ≫ r ◁ w.hom = m.hom ▷ r ≫ vcomp t.hom s.hom) :
    SquareComm (pasteNat m s) (pasteNat s w) t.hom t.hom := by
  simp only [vcomp, Category.assoc] at h
  simp only [SquareComm, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  rw [Iso.eq_inv_comp, reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

/-- The same when they commute in the other order. -/
theorem squareComm_of_vcomp_symm (s : P ≫ r ≅ r ≫ p) (t : Q ≫ r ≅ r ≫ q) {m : Q ≫ P ≅ P ≫ Q}
    {w : q ≫ p ≅ p ≫ q}
    (h : vcomp t.hom s.hom ≫ r ◁ w.hom = m.hom ▷ r ≫ vcomp s.hom t.hom) :
    SquareComm (pasteNat m.symm s) (pasteNat s w.symm) t.hom t.hom := by
  refine squareComm_of_vcomp s t ?_
  rw [Iso.symm_hom, Iso.symm_hom, ← cancel_epi (m.hom ▷ r), ← reassoc_of% h]
  simp

/-- Compatibility with a square over `r` passes to a square over a 1-morphism isomorphic to `r`,
when `w` is natural and whiskering with `r` is bijective on 2-morphisms. -/
theorem squareComm_of_iso {t : x ⟶ i} (δ : t ≅ r) (hr : IsEquivalence r) {s : P ≫ r ≅ r ≫ p}
    (T : P ≫ t ≅ t ≫ p) {m : P ≫ Q ≅ Q ≫ P} {w : p ≫ q ≅ q ≫ p} (ρ : Q ≫ r ≅ r ≫ q)
    (hw : ∀ ω : p ⟶ p, ω ▷ q ≫ w.hom = w.hom ≫ q ◁ ω)
    (h : SquareComm (pasteNat m s) (pasteNat s w) ρ.hom ρ.hom) :
    SquareComm (pasteNat m T) (pasteNat T w) (Q ◁ δ.hom ≫ ρ.hom ≫ δ.inv ▷ q)
      (Q ◁ δ.hom ≫ ρ.hom ≫ δ.inv ▷ q) := by
  obtain ⟨r', ⟨η⟩, ⟨ε⟩⟩ := hr
  let E := (precompEquivalenceOfIso η ε i).fullyFaithfulFunctor
  let s' : P ≫ r ≅ r ≫ p := whiskerLeftIso P δ.symm ≪≫ T ≪≫ whiskerRightIso δ p
  obtain ⟨ω, hω⟩ : ∃ ω : p ≅ p, r ◁ ω.hom = s.inv ≫ s'.hom :=
    ⟨E.preimageIso (s.symm ≪≫ s'), E.map_preimage _⟩
  have hδ : SquareComm T s' δ.hom δ.hom := by simp [SquareComm, s']
  have hs : s' = s ≪≫ whiskerLeftIso r ω := by ext; simp [hω]
  refine (hδ.whiskerLeft m).comp (SquareComm.comp ?_ ((hδ.inv δ δ).whiskerRight w))
  have h₁ : (pasteNat s' w).hom = (pasteNat s w).hom ≫ (r ≫ q) ◁ ω.hom := by
    rw [hs]
    exact (hcomp_middle _ _ _).trans ((congrArg _ (hw _)).trans (hcomp_whiskerLeft _ _ _))
  have h₂ : (pasteNat m s').hom = (pasteNat m s).hom ≫ (Q ≫ r) ◁ ω.hom := by
    rw [hs]
    exact hcomp_whiskerLeft _ _ _
  unfold SquareComm at h ⊢
  rw [h₁, h₂, reassoc_of% h, Category.assoc, whisker_exchange]

end Plain

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} (U : TensorUnit S)
  (θ : U.lApp U.unit ≅ U.rApp U.unit) (f g : U.unit ⟶ U.unit)

/-- The squares of the two unitors at `f` and `g`, pasted in either order, differ by the interchange
of `f` and `g`. -/
theorem vcomp_endSwap :
    vcomp (rightSquare U f).hom (leftSquare U θ g).hom ≫
        U.rApp U.unit ◁ (U.endSwap θ f g).hom =
      (S.tensorInterchange f g).hom ▷ U.rApp U.unit ≫
        vcomp (leftSquare U θ g).hom (rightSquare U f).hom := by
  have h := endTensorLeftFirst_inv_endSwap U θ f g
  rw [endTensorLeftFirst_inv_eq, endTensorRightFirst_inv_eq] at h
  have h₂ : cellPair (ρ_ f).inv (λ_ g).inv ≫
      cellPair ((ρ_ f).hom ≫ (λ_ f).inv) ((λ_ g).hom ≫ (ρ_ g).inv) =
        cellPair (λ_ f).inv (ρ_ g).inv :=
    Prod.ext (Iso.inv_hom_id_assoc _ _) (Iso.inv_hom_id_assoc _ _)
  have h₁ : (S.tensor.map₂ ((ρ_ f).inv ×ₘ (λ_ g).inv) ≫
        (S.tensor.mapComp (f ×ₘ 𝟙 U.unit) (𝟙 U.unit ×ₘ g)).hom) ≫
      (S.tensorInterchange f g).hom = S.tensor.map₂ ((λ_ f).inv ×ₘ (ρ_ g).inv) ≫
        (S.tensor.mapComp (𝟙 U.unit ×ₘ g) (f ×ₘ 𝟙 U.unit)).hom := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact (S.tensor.map₂_comp _ _).symm.trans (congrArg S.tensor.map₂ h₂)
  let E := S.tensor.map₂Iso (Iso.prod (ρ_ f).symm (λ_ g).symm) ≪≫
    S.tensor.mapComp (f ×ₘ 𝟙 U.unit) (𝟙 U.unit ×ₘ g)
  rw [← h₁, Category.assoc, comp_whiskerRight _ (S.tensorInterchange f g).hom, Category.assoc] at h
  exact (Iso.cancel_iso_hom_left (whiskerRightIso E (U.rApp U.unit)) _ _).1 h

variable {f g}

/-- The square of the right unitor at `f` carries the interchange of `f` and `p`, read backwards, to
that of the endomorphisms of the unit. -/
theorem squareComm_rightSquare (p : U.unit ⟶ U.unit) :
    SquareComm (pasteNat (S.tensorInterchange f p).symm (leftSquare U θ p))
      (pasteNat (leftSquare U θ p) (U.endSwap θ f p).symm) (rightSquare U f).hom
      (rightSquare U f).hom := by
  exact squareComm_of_vcomp_symm (leftSquare U θ p) (rightSquare U f) (vcomp_endSwap U θ f p)

/-- The same over any 1-morphism isomorphic to the right unitor, with any square over it. -/
theorem squareComm_rightSquare_of_iso {t : S.tensorObj U.unit U.unit ⟶ U.unit}
    (δ : t ≅ U.rApp U.unit) {p : U.unit ⟶ U.unit} (T : S.tensorHom (𝟙 U.unit) p ≫ t ≅ t ≫ p) :
    SquareComm (pasteNat (S.tensorInterchange f p).symm T) (pasteNat T (U.endSwap θ f p).symm)
      (S.tensorHom f (𝟙 U.unit) ◁ δ.hom ≫ (rightSquare U f).hom ≫ δ.inv ▷ f)
      (S.tensorHom f (𝟙 U.unit) ◁ δ.hom ≫ (rightSquare U f).hom ≫ δ.inv ▷ f) := by
  refine squareComm_of_iso δ ⟨_, ⟨(U.rUnitIso U.unit).symm⟩, ⟨U.rCounitIso U.unit⟩⟩ T
    (rightSquare U f) (fun ω => ?_) (squareComm_rightSquare U θ p)
  have h : f ◁ ω ≫ (U.endSwap θ f p).hom = (U.endSwap θ f p).hom ≫ ω ▷ f :=
    (endSwapBraided U θ).braiding_naturality_right f ω
  rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- The square of the left unitor at `g` carries the interchange of `p` and `g` to that of the
endomorphisms of the unit. -/
theorem squareComm_leftSquare (p : U.unit ⟶ U.unit) :
    SquareComm (pasteNat (S.tensorInterchange p g) (rightSquare U p))
      (pasteNat (rightSquare U p) (U.endSwap θ p g)) (leftSquare U θ g).hom
      (leftSquare U θ g).hom := by
  exact squareComm_of_vcomp (rightSquare U p) (leftSquare U θ g) (vcomp_endSwap U θ p g)

end FurtherProofs.EmergentFermions
