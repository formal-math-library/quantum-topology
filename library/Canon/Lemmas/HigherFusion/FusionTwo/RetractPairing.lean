/-
Exact pairings for retracts in finite semisimple 2-categories with a tensor product.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.UniversalPairing
import Canon.Lemmas.HigherFusion.FusionTwo.CoveredIdentity
import Canon.Lemmas.HigherFusion.FusionTwo.Representing
import Canon.Lemmas.StatementNotions.HomotopyOneCategory

/-!
# Exact pairings for retracts

Let `B` be a finite semisimple 2-category and let its objects and classes of 1-morphisms form a
monoidal category in which tensoring with an object comes from a linear pseudofunctor. If the
identity of `X` is a retract of a composite `X ⟶ Z ⟶ X` and `Z` has a dual, then `X` has a dual: the
object that represents the 1-morphisms from `Y ⊗ X` to the unit.

* `CategoryTheory.IsTransposeUniversal.pairingAt_of_dual`: a universal pairing into the unit is
  universal at every object with a dual.
* `HigherFusion.exists_exactPairing_of_retract`: the statement.
-/

universe w w' v u

open CategoryTheory Bicategory MonoidalCategory StatementNotions HomotopyOneCategory

namespace CategoryTheory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- A universal pairing into the unit is universal at every object with a dual. -/
theorem IsTransposeUniversal.pairingAt_of_dual {R M : C} {e : R ⊗ M ⟶ 𝟙_ C}
    (h : IsTransposeUniversal e) (W W' : C) [ExactPairing W W'] :
    IsTransposeUniversal (pairingAt e W) := fun Z => by
  let a := tensorLeftHomEquiv Z W W' R
  let b : ((W' ⊗ Z) ⊗ M ⟶ 𝟙_ C) ≃ (Z ⊗ M ⟶ W) := ((α_ W' Z M).homFromEquiv.trans
    (tensorLeftHomEquiv (Z ⊗ M) W W' (𝟙_ C))).trans (ρ_ W).homToEquiv
  refine (Function.Bijective.of_comp_iff _ a.bijective).1 ?_
  have hab : (fun f : Z ⟶ W ⊗ R => f ▷ M ≫ pairingAt e W) ∘ a = b ∘ fun g => g ▷ M ≫ e :=
    funext fun g => by
      simp only [Function.comp_apply, pairingAt, a, b, tensorLeftHomEquiv, Equiv.coe_fn_mk,
        Equiv.trans_apply, Iso.homFromEquiv_apply, Iso.homToEquiv_apply]
      monoidal
  exact hab ▸ b.bijective.comp (h (W' ⊗ Z))

end CategoryTheory

namespace HigherFusion

variable {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w}
  [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] [IsAlgClosed k] [CharZero k]
  (hB : IsFiniteSemisimpleTwoCategory B k) [MonoidalCategory (HomotopyOneCategory B)]
  (hT : ∀ X : B, ∃ T : B ⥤ᵖ B, T.LocallyLinear k ∧
    ∃ t : ∀ Y : B, (⟨Y⟩ : HomotopyOneCategory B) ⊗ ⟨X⟩ ≅ ⟨T.obj Y⟩,
      ∀ {Y Y' : B} (g : Y ⟶ Y'), homMk g ▷ ⟨X⟩ ≫ (t Y').hom = (t Y).hom ≫ homMk (T.map g))

include hB hT

/-- **A retract of an object with a dual has a dual.** -/
theorem exists_exactPairing_of_retract {X Z : B} (l : X ⟶ Z) (r : Z ⟶ X)
    (s : Retract (𝟙 X) (l ≫ r))
    (hZ : ∃ Z', Nonempty (ExactPairing (⟨Z⟩ : HomotopyOneCategory B) Z')) :
    ∃ R, Nonempty (ExactPairing (⟨X⟩ : HomotopyOneCategory B) R) := by
  obtain ⟨Z', ⟨_⟩⟩ := hZ
  have rep {P Q : B} (f : (⟨P⟩ : HomotopyOneCategory B) ⟶ ⟨Q⟩) : ∃ g : P ⟶ Q, homMk g = f :=
    Quotient.exists_rep f
  have mk {P Q S : B} (f : P ⟶ Q) (g : Q ⟶ S) : homMk (f ≫ g) = homMk f ≫ homMk g := rfl
  obtain ⟨I, ⟨u⟩⟩ : ∃ I : B, Nonempty ((⟨I⟩ : HomotopyOneCategory B) ≅ 𝟙_ _) :=
    ⟨_, ⟨Iso.refl _⟩⟩
  -- the object that represents the 1-morphisms from `Y ⊗ X` to the unit
  obtain ⟨T, hT₁, t, ht⟩ := hT X
  obtain ⟨R, ev, hs, hi⟩ := exists_representing hB T hT₁ I
  let e : (⟨R⟩ : HomotopyOneCategory B) ⊗ ⟨X⟩ ⟶ 𝟙_ _ := (t R).hom ≫ homMk ev ≫ u.hom
  have hm {Y : B} (g : Y ⟶ R) :
      homMk g ▷ ⟨X⟩ ≫ e = (t Y).hom ≫ homMk (T.map g ≫ ev) ≫ u.hom := by
    rw [reassoc_of% ht g, mk, Category.assoc]
  have he : IsTransposeUniversal e := fun ⟨Y⟩ => by
    refine ⟨fun f f' h => ?_, fun q => ?_⟩
    · obtain ⟨g, rfl⟩ := rep f
      obtain ⟨g', rfl⟩ := rep f'
      have h' := (hm g).symm.trans (h.trans (hm g'))
      rw [cancel_epi, cancel_mono] at h'
      exact homMk_eq_iff.2 (hi _ _ _ (homMk_eq_iff.1 h'))
    · obtain ⟨h, hh⟩ := rep ((t Y).inv ≫ q ≫ u.inv)
      obtain ⟨g, hg⟩ := hs _ h
      exact ⟨homMk g, by simp [hm, homMk_eq_iff.2 hg, hh]⟩
  -- the 1-morphisms from the unit to `Y ⊗ R` as 1-morphisms from `X` to `Y`
  obtain ⟨T', hT', t', ht'⟩ := hT R
  obtain ⟨a, ha⟩ := rep ((λ_ (⟨X⟩ : HomotopyOneCategory B)).inv ≫ u.inv ▷ _ ≫ (t I).hom)
  choose b hb using fun Y => rep ((t (T'.obj Y)).inv ≫ (t' Y).inv ▷ ⟨X⟩ ≫ pairingAt e ⟨Y⟩)
  let L (Y : B) := T.mapFunctor I (T'.obj Y) ⋙ precomp _ a ⋙ postcomp _ (b Y)
  have hL {Y : B} (c : I ⟶ T'.obj Y) : homMk ((L Y).obj c) =
      (λ_ (⟨X⟩ : HomotopyOneCategory B)).inv ≫ (u.inv ≫ homMk c ≫ (t' Y).inv) ▷ ⟨X⟩ ≫
        pairingAt e ⟨Y⟩ := by
    have h₁ : homMk ((L Y).obj c) = (homMk a ≫ homMk (T.map c)) ≫ homMk (b Y) := rfl
    rw [h₁, ha, hb]
    simp [← reassoc_of% ht c]
  have hL' {Y Y' : B} (c : I ⟶ T'.obj Y) (p : Y ⟶ Y') :
      Nonempty ((L Y').obj (c ≫ T'.map p) ≅ (L Y).obj c ≫ p) := by
    have h : homMk (T'.map p) ≫ (t' Y').inv = (t' Y).inv ≫ homMk p ▷ ⟨R⟩ := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, ht']
    rw [← homMk_eq_iff, mk, hL, hL, mk, Category.assoc, h]
    simp [pairingAt_naturality]
  have hZ := he.pairingAt_of_dual ⟨Z⟩ Z' (𝟙_ _)
  obtain ⟨c, hc⟩ := exists_lift_of_cover hB hT' L (fun Y => by
      have : (T.mapFunctor I (T'.obj Y)).Additive := ⟨hT₁.map₂_add _ _⟩
      have := precomp_additive k (T.obj (T'.obj Y)) a
      have := postcomp_additive k X (b Y)
      infer_instance) (fun Y => ⟨fun θ r => by
      change (a ◁ T.map₂ (r • θ)) ▷ b Y = r • (a ◁ T.map₂ θ) ▷ b Y
      rw [hT₁.map₂_smul, LocallyLinear.whiskerLeft_smul, LocallyLinear.smul_whiskerRight]⟩)
    (fun c p => (hL' c p).some) (fun _ : Unit => Z) (fun _ c c' h => by
      have h' := homMk_eq_iff.2 h
      rw [hL, hL, cancel_epi] at h'
      have h'' := hZ.1 h'
      rw [cancel_epi, cancel_mono] at h''
      exact homMk_eq_iff.1 h'') (fun _ f => by
      obtain ⟨q, hq⟩ := hZ.2 ((λ_ (⟨X⟩ : HomotopyOneCategory B)).hom ≫ homMk f)
      obtain ⟨c, hc⟩ := rep (u.hom ≫ q ≫ (t' Z).hom)
      refine ⟨c, homMk_eq_iff.1 ?_⟩
      rw [hL, hc, Iso.inv_comp_eq]
      simpa using hq) (fun _ => l) (fun _ => r) (fun _ => s.i) (fun _ => s.r) (by simp)
  -- the one over the identity is the coevaluation
  have hc' := (hL c).symm.trans (homMk_eq_iff.2 hc)
  rw [Iso.inv_comp_eq] at hc'
  obtain ⟨P, -⟩ := exists_exactPairing_of_pairingTransposeRight e (fun f => by
    refine ⟨(u.inv ≫ homMk c ≫ (t' X).inv) ≫
      ((λ_ (⟨X⟩ : HomotopyOneCategory B)).inv ≫ f) ▷ ⟨R⟩, ?_⟩
    change _ ▷ (⟨X⟩ : HomotopyOneCategory B) ≫ pairingAt e _ = _
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc, pairingAt_naturality, reassoc_of% hc',
      show homMk (𝟙 X) = 𝟙 _ from rfl, Category.id_comp, Iso.hom_inv_id_assoc])
      (he.pairingAt_of_dual (𝟙_ _) (𝟙_ _) _).1
  exact ⟨_, ⟨P⟩⟩

end HigherFusion
