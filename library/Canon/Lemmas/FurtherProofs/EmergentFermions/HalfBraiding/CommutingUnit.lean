/-
Endomorphisms of the unit that commute with a class of endomorphisms of the unit.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.HomomorphismEndSwap
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CommutingAdjoint
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitConstraint
import Canon.TensorCat.Centralizer

/-!
# Endomorphisms of the unit and the centralizer

An endomorphism `p` of the unit object `I` commutes with a class `N` of endomorphisms of `I` exactly
when it centralizes `N`. Indeed the naturality of a cell over `p` at the square of `q` compares the
interchange of `p` and `q` with that of `q` and `p` on `I ⊗ I`.

## Main results

* `legsComm_endSwap`: the braiding of the endomorphisms of the unit from the interchange on `I ⊗ I`.
* `commutesWith_unit_iff`: commuting with `N` is centralizing `N`.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open FarTopology.Fusion UnitBraiding

/-- A square over an endomorphism `p` is pasted from another one and a cell. -/
private theorem exists_squareComm_pasteNat {B : Type u} [Bicategory.{w, v} B] {X I : B} {r : X ⟶ I}
    (hr : IsEquivalence r) {k : X ⟶ X} (ψ : k ≫ r ≅ r) {p₁ p₂ : X ⟶ X} {p : I ⟶ I}
    (R : p₁ ≫ r ≅ r ≫ p) (L : p₂ ≫ r ≅ r ≫ p) :
    ∃ γ : p₁ ≫ k ≅ k ≫ p₂, SquareComm (pasteNat γ L) R ψ.hom ψ.hom := by
  obtain ⟨r', ⟨η⟩, ⟨ε⟩⟩ := hr
  let γ' : (p₁ ≫ k) ≫ r ≅ (k ≫ p₂) ≫ r :=
    α_ _ _ _ ≪≫ whiskerLeftIso p₁ ψ ≪≫ R ≪≫ whiskerRightIso ψ.symm p ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso k L.symm ≪≫ (α_ _ _ _).symm
  have h : ((whiskerRightIsoEquiv η ε _ _).symm γ').hom ▷ r = γ'.hom :=
    congrArg Iso.hom ((whiskerRightIsoEquiv η ε _ _).apply_symm_apply γ')
  refine ⟨(whiskerRightIsoEquiv η ε _ _).symm γ', ?_⟩
  simp only [SquareComm, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, h]
  simp [γ']

/-- Let squares over endomorphisms `p` and `q` carry interchanges to 2-isomorphisms `β` and `β'`.
Then the naturality of a cell `γ` at a square `ν` of `q` says that `β'` is the inverse of `β`. -/
private theorem squareComm_iff_comp_eq_id {B : Type u} [Bicategory.{w, v} B] {X I : B} {r : X ⟶ I}
    (hr : IsEquivalence r) {k : X ⟶ X} (hk : IsEquivalence k) (ψ : k ≫ r ≅ r) {p₁ p₂ q₁ q₂ : X ⟶ X}
    {p q : I ⟶ I} {Rp : p₁ ≫ r ≅ r ≫ p} {Lp : p₂ ≫ r ≅ r ≫ p} {Rq : q₁ ≫ r ≅ r ≫ q}
    {Lq : q₂ ≫ r ≅ r ≫ q} {i : p₁ ≫ q₂ ≅ q₂ ≫ p₁} {j : q₁ ≫ p₂ ≅ p₂ ≫ q₁} {β : p ≫ q ≅ q ≫ p}
    {β' : q ≫ p ≅ p ≫ q} (hi : LegsComm (sqVPaste Rp Lq) (sqVPaste Lq Rp) i.hom β.hom)
    (hj : LegsComm (sqVPaste Rq Lp) (sqVPaste Lp Rq) j.hom β'.hom)
    (hβ : ∀ μ : q ⟶ q, p ◁ μ ≫ β.hom = β.hom ≫ μ ▷ p) (ν : q₂ ≫ k ≅ k ≫ q₁) {γ : p₁ ≫ k ≅ k ≫ p₂}
    (hγ : SquareComm (pasteNat γ Lp) Rp ψ.hom ψ.hom) :
    SquareComm (pasteNat i.symm ν) (pasteNat ν j) γ.hom γ.hom ↔ β.hom ≫ β'.hom = 𝟙 (p ≫ q) := by
  have h₀ (t : q₁ ≫ p₂ ⟶ p₂ ≫ q₁) (s : q ≫ p ⟶ p ≫ q)
      (ht : LegsComm (sqVPaste ν γ) (sqVPaste γ ν) i.inv t)
      (hs : LegsComm (sqVPaste Rq Lp) (sqVPaste Lp Rq) t s) : s = β.inv := by
    obtain ⟨r', ⟨η⟩, ⟨ε⟩⟩ := id hr
    let L' := conjSquare (pasteNat ν Rq) ψ ψ
    have hL : SquareComm (pasteNat ν Rq) L' ψ.hom ψ.hom := conjSquare_squareComm _ ψ ψ
    let μ : q ≅ q := (whiskerLeftIsoEquiv η ε q q).symm (Lq.symm ≪≫ L')
    have hμ : r ◁ μ.hom = Lq.inv ≫ L'.hom :=
      congrArg Iso.hom ((whiskerLeftIsoEquiv η ε q q).apply_symm_apply (Lq.symm ≪≫ L'))
    have h₁ : LegsComm Lq L' (𝟙 q₂) μ.hom := by simp [LegsComm, hμ]
    have h₂ := ht.pasteNat hs
    rw [pasteNat_sqVPaste, pasteNat_sqVPaste] at h₂
    have h₃ := LegsComm.congr_ends ψ ψ (hL.sqVPaste hγ) (hγ.sqVPaste hL) h₂
    have h₄ := (h₁.sqVPaste (LegsComm.refl Rp)).comp h₃
    have h₅ := (LegsComm.inv i β hi).comp ((LegsComm.refl Rp).sqVPaste h₁)
    have h₆ : μ.hom ▷ p ≫ s = β.inv ≫ p ◁ μ.hom := by
      simp only [LegsComm, id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
        Category.comp_id] at h₄ h₅
      exact hr.whiskerLeft_injective ((cancel_epi _).1 (h₄.symm.trans h₅))
    rw [← cancel_epi (μ.hom ▷ p), h₆, Iso.inv_comp_eq, ← Category.assoc, ← hβ]
    simp
  have h₁ : SquareComm (pasteNat i.symm ν) (pasteNat ν j) γ.hom γ.hom ↔
      LegsComm (sqVPaste ν γ) (sqVPaste γ ν) i.inv j.hom := by
    unfold SquareComm LegsComm
    rw [← cancel_epi (α_ q₂ p₁ k).hom, ← cancel_mono (α_ k p₂ q₁).hom, eq_comm]
    refine Iff.of_eq (congrArg₂ (· = ·) ?_ ?_) <;>
      simp [pasteNat, sqVPaste]
  rw [h₁]
  refine ⟨fun h => by rw [h₀ _ _ h hj, Iso.hom_inv_id], fun h => ?_⟩
  obtain ⟨t, ht⟩ := hk.exists_whiskerLeft_eq
    ((sqVPaste ν γ).inv ≫ i.inv ▷ k ≫ (sqVPaste γ ν).hom)
  obtain ⟨s, hs⟩ := hr.exists_whiskerLeft_eq
    ((sqVPaste Rq Lp).inv ≫ t ▷ r ≫ (sqVPaste Lp Rq).hom)
  have ht' : LegsComm (sqVPaste ν γ) (sqVPaste γ ν) i.inv t := by
    rw [LegsComm, ht, Iso.hom_inv_id_assoc]
  have hs' : LegsComm (sqVPaste Rq Lp) (sqVPaste Lp Rq) t s := by
    rw [LegsComm, hs, Iso.hom_inv_id_assoc]
  have e : s = β'.hom := by
    rw [h₀ t s ht' hs', ← cancel_epi β.hom, Iso.hom_inv_id, h]
  have e' : t = j.hom := by
    obtain ⟨r', ⟨η⟩, -⟩ := id hr
    refine eq_of_whiskerRight_eq η.symm ((cancel_mono (sqVPaste Lp Rq).hom).1 ?_)
    exact Eq.trans hs' ((e ▸ hj).symm)
  exact e' ▸ ht'

variable {M : Type u} [Bicategory.{w, v} M]

/-- The interchange of endomorphisms of the unit is the interchange on `I ⊗ I` along the squares of
the unitors. -/
theorem legsComm_endSwap {S : TensorAssociator M} (U : TensorUnit S)
    (θ : U.lApp U.unit ≅ U.rApp U.unit) (f g : U.unit ⟶ U.unit) :
    LegsComm (sqVPaste (rightSquare U f) (leftSquare U θ g))
      (sqVPaste (leftSquare U θ g) (rightSquare U f)) (S.tensorInterchange f g).hom
      (U.endSwap θ f g).hom := by
  let X := (S.tensor.map₂Iso (Iso.prod (ρ_ f) (λ_ g))).symm ≪≫
    S.tensor.mapComp (f ×ₘ 𝟙 U.unit) (𝟙 U.unit ×ₘ g)
  have hX : X.hom ≫ (S.tensorInterchange f g).hom = S.tensor.map₂ ((λ_ f).inv ×ₘ (ρ_ g).inv) ≫
      (S.tensor.mapComp (𝟙 U.unit ×ₘ g) (f ×ₘ 𝟙 U.unit)).hom := by
    simp only [X, TensorAssociator.tensorInterchange, tensorator, TensorAssociator.tensorHomIso,
      Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc]
    rw [PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, ← PrelaxFunctor.map₂_comp_assoc]
    exact congrArg (fun x => S.tensor.map₂ x ≫ _)
      (Prod.ext (Iso.inv_hom_id_assoc _ _) (Iso.inv_hom_id_assoc _ _))
  have h := endTensorLeftFirst_inv_endSwap U θ f g
  rw [endTensorLeftFirst_inv_eq, endTensorRightFirst_inv_eq, ← hX, comp_whiskerRight X.hom,
    Category.assoc, Category.assoc] at h
  exact ((cancel_epi (X.hom ▷ U.rApp U.unit)).1 h).symm

/-- **An endomorphism of the unit commutes with `N` exactly when it centralizes `N`.** -/
theorem commutesWith_unit_iff {MC : MonoidalBicategory M}
    {N : ObjectProperty (EndMonoidal MC.tensorUnit.unit)}
    (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
    (u : TwoHalfBraiding MC MC.tensorUnit.unit) (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) :
    letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
    CommutesWith N u.squares u.squares p ↔ centralizer N p := by
  let _ := UnitBraiding.endSwapBraided MC.tensorUnit θ
  let U := MC.tensorUnit
  have hr : IsEquivalence (U.rApp U.unit) := (TensorComparison.isEquivalence_app U.rightUnitor _).1
  have hk : IsEquivalence (u.app U.unit) := by
    obtain ⟨E, hE⟩ := u.isEquivalence U.unit
    exact (show IsEquivalence (u.braid.app U.unit) from hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩)
  have e := nonempty_app_lApp_iso u
  let ψ : u.app U.unit ≫ U.rApp U.unit ≅ U.rApp U.unit := whiskerLeftIso _ θ.symm ≪≫ e.some
  obtain ⟨γ, hγ⟩ := exists_squareComm_pasteNat hr ψ (rightSquare U p) (leftSquare U θ p)
  have H (q : U.unit ⟶ U.unit) := squareComm_iff_comp_eq_id hr hk ψ (legsComm_endSwap U θ p q)
    (legsComm_endSwap U θ q p) (fun μ => BraidedCategory.braiding_naturality_right p μ)
    (u.squares q) hγ
  exact ⟨fun h q hq => (H q).1 (h.natural e γ q hq), fun h => ⟨γ, fun q hq => (H q).2 (h q hq)⟩⟩

end FurtherProofs.EmergentFermions

end
