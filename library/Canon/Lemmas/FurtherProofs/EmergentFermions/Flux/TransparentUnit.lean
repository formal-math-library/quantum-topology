/-
Endomorphisms of the unit of a braided monoidal bicategory are transparent at the unit.
-/
import Canon.Lemmas.Bicategory.HomomorphismUnitTwist
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.ConeSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.Transparent
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.UnitBraiding
import Canon.Lemmas.FurtherProofs.EmergentFermions.OverBraiding

/-!
# Transparency at the unit

Let `f` be an endomorphism of the unit `I` of a braided monoidal bicategory. The squares of the
unitors put `f ⊗ 1` and `1 ⊗ f` over `f`, and the squares of the braiding of `I` with `I` at `f ⊗ 1`
and at `1 ⊗ f` lie over automorphisms of `f`. By the naturality of the hexagonators these
automorphisms are idempotent, so they are trivial, and the double braiding of `f` with `I` is
trivial.

## Main definitions and results

* `FurtherProofs.EmergentFermions.LiesOver`: squares over an automorphism of `f`.
* `FurtherProofs.EmergentFermions.isTransparentAt_unit`: endomorphisms of the unit are transparent
  at the unit.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {B : Type u} [Bicategory.{w, v} B] {I X Y W : B} {f : I ⟶ I} {t : X ⟶ I} {t' : Y ⟶ I}
  {t'' : W ⟶ I} {g : X ⟶ X} {g' : Y ⟶ Y} {g'' : W ⟶ W} {s : X ⟶ Y} {s' : Y ⟶ W}
  {σ : g ≫ t ≅ t ≫ f} {σ' : g' ≫ t' ≅ t' ≫ f} {σ'' : g'' ≫ t'' ≅ t'' ≫ f}

/-- Let endomorphisms `g` and `g'` lie over `f` by the squares `σ` and `σ'`. A square `N` from `g`
to `g'` **lies over** the automorphism `ω` of `f` when it carries `σ'` to `σ` followed by `ω`. -/
def LiesOver (N : g ≫ s ≅ s ≫ g') (σ : g ≫ t ≅ t ≫ f) (σ' : g' ≫ t' ≅ t' ≫ f) (ω : f ≅ f) : Prop :=
  ∃ ψ : s ≫ t' ≅ t, SquareComm (pasteNat N σ') (σ ≪≫ whiskerLeftIso t ω) ψ.hom ψ.hom

/-- The modification law passes to squares followed by a 2-cell of the second leg. -/
theorem squareComm_trans_leg {a b a' b' : B} {u : a ⟶ a'} {v v' : b ⟶ b'} {x y : a ⟶ b}
    {x' y' : a' ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m : u ≫ y' ≅ y ≫ v} {e : x ⟶ y} {e' : x' ⟶ y'}
    (h : SquareComm n m e e') (ω : v ≅ v') :
    SquareComm (n ≪≫ whiskerLeftIso x ω) (m ≪≫ whiskerLeftIso y ω) e e' := by
  unfold SquareComm at *
  simp only [Iso.trans_hom, whiskerLeftIso_hom]
  rw [reassoc_of% h, Category.assoc, whisker_exchange]

/-- Pasting a square followed by a 2-cell of its second leg. -/
theorem pasteNat_trans_leg {a b c a' b' c' : B} {u : a ⟶ a'} {v : b ⟶ b'} {z z' : c ⟶ c'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'} (n : u ≫ x' ≅ x ≫ v)
    (m : v ≫ y' ≅ y ≫ z) (ω : z ≅ z') :
    pasteNat n (m ≪≫ whiskerLeftIso y ω) = pasteNat n m ≪≫ whiskerLeftIso (x ≫ y) ω := by
  ext
  simp [pasteNat]

/-- Pasted squares lie over the composite automorphism. -/
theorem LiesOver.comp {N : g ≫ s ≅ s ≫ g'} {N' : g' ≫ s' ≅ s' ≫ g''} {ω ω' : f ≅ f}
    (h : LiesOver N σ σ' ω) (h' : LiesOver N' σ' σ'' ω') :
    LiesOver (pasteNat N N') σ σ'' (ω ≪≫ ω') := by
  obtain ⟨ψ, h⟩ := h
  obtain ⟨ψ', h'⟩ := h'
  refine ⟨α_ s s' t'' ≪≫ whiskerLeftIso s ψ' ≪≫ ψ, ?_⟩
  have h₁ := h'.whiskerLeft N
  rw [pasteNat_trans_leg] at h₁
  have h₂ := squareComm_trans_leg h ω'
  have e : (σ ≪≫ whiskerLeftIso t ω) ≪≫ whiskerLeftIso t ω' =
      σ ≪≫ whiskerLeftIso t (ω ≪≫ ω') := by
    ext
    simp
  rw [e] at h₂
  exact (SquareComm.associator_hom N N' σ'').comp (h₁.comp h₂)

/-- Every square lies over some automorphism. -/
theorem exists_liesOver (ht : IsEquivalence t) (N : g ≫ s ≅ s ≫ g') (σ : g ≫ t ≅ t ≫ f)
    (σ' : g' ≫ t' ≅ t' ≫ f) (ψ : s ≫ t' ≅ t) : ∃ ω, LiesOver N σ σ' ω := by
  obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := ht
  let ν : t ≫ f ≅ t ≫ f :=
    σ.symm ≪≫ whiskerLeftIso g ψ.symm ≪≫ pasteNat N σ' ≪≫ whiskerRightIso ψ f
  refine ⟨(whiskerLeftIsoEquiv η ε f f).symm ν, ψ, ?_⟩
  rw [show whiskerLeftIso t ((whiskerLeftIsoEquiv η ε f f).symm ν) = ν from
    (whiskerLeftIsoEquiv η ε f f).apply_symm_apply ν]
  simp [SquareComm, ν]

/-- Isomorphic squares lie over one automorphism, if the endomorphisms of the identity act on both
sides of `f` in the same way. -/
theorem LiesOver.unique (ht : IsEquivalence t)
    (hf : ∀ α : 𝟙 I ⟶ 𝟙 I, (ρ_ f).inv ≫ f ◁ α ≫ (ρ_ f).hom = (λ_ f).inv ≫ α ▷ f ≫ (λ_ f).hom)
    {s₂ : X ⟶ Y} {N : g ≫ s ≅ s ≫ g'} {N₂ : g ≫ s₂ ≅ s₂ ≫ g'} {ω ω' : f ≅ f}
    (h : LiesOver N σ σ' ω) (h' : LiesOver N₂ σ σ' ω') (e : s ≅ s₂)
    (he : SquareComm N N₂ e.hom e.hom) : ω = ω' := by
  obtain ⟨ψ, h⟩ := h
  obtain ⟨ψ', h'⟩ := h'
  obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := id ht
  let κ : t ≅ t := ψ.symm ≪≫ whiskerRightIso e t' ≪≫ ψ'
  let κ' : t ≫ 𝟙 I ≅ t ≫ 𝟙 I := ρ_ t ≪≫ κ ≪≫ (ρ_ t).symm
  let α : 𝟙 I ≅ 𝟙 I := (whiskerLeftIsoEquiv η ε _ _).symm κ'
  have hα : t ◁ α.hom = κ'.hom :=
    congrArg Iso.hom ((whiskerLeftIsoEquiv η ε _ _).apply_symm_apply κ')
  have hκ : κ.hom = (ρ_ t).inv ≫ t ◁ α.hom ≫ (ρ_ t).hom := by
    rw [hα]
    simp [κ']
  have h₁ : SquareComm (σ ≪≫ whiskerLeftIso t ω) (σ ≪≫ whiskerLeftIso t ω') κ.hom κ.hom :=
    (h.inv ψ ψ).comp ((he.whiskerRight σ').comp h')
  have h₂ : t ◁ (((ρ_ f).inv ≫ f ◁ α.hom ≫ (ρ_ f).hom) ≫ ω'.hom) =
      t ◁ (ω.hom ≫ (λ_ f).inv ≫ α.hom ▷ f ≫ (λ_ f).hom) := by
    rw [← cancel_epi σ.hom]
    unfold SquareComm at h₁
    rw [hκ] at h₁
    simp only [Iso.trans_hom, whiskerLeftIso_hom] at h₁
    calc
      _ = 𝟙 _ ⊗≫ (σ.hom ▷ 𝟙 I ≫ (t ≫ f) ◁ α.hom) ⊗≫ t ◁ ω'.hom := by bicategory
      _ = g ◁ ((ρ_ t).inv ≫ t ◁ α.hom ≫ (ρ_ t).hom) ≫ σ.hom ≫ t ◁ ω'.hom := by
        rw [← whisker_exchange]
        bicategory
      _ = _ := by
        rw [h₁]
        bicategory
  have h₃ := ht.whiskerLeft_injective h₂
  rw [← hf, show ω.hom ≫ (ρ_ f).inv ≫ f ◁ α.hom ≫ (ρ_ f).hom =
    ((ρ_ f).inv ≫ f ◁ α.hom ≫ (ρ_ f).hom) ≫ ω.hom by
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
      simp] at h₃
  exact Iso.ext ((cancel_epi ((ρ_ f).symm ≪≫ whiskerLeftIso f α ≪≫ ρ_ f).hom).1
    (by simpa using h₃)).symm

variable {Z Z' : B} {q : X ⟶ Z} {q' : Y ⟶ Z} {h : Z ⟶ Z} {h' : Z' ⟶ Z'} {z : Z ⟶ I} {z' : Z' ⟶ I}

/-- A square that carries squares over `h` to each other lies over the identity of `f`, if `h` lies
over `f`. -/
theorem liesOver_of_squareComm {N : g ≫ s ≅ s ≫ g'} {τ : g ≫ q ≅ q ≫ h} {τ' : g' ≫ q' ≅ q' ≫ h}
    (κ : h ≫ z ≅ z ≫ f) (φ : s ≫ q' ≅ q) (H : SquareComm (pasteNat N τ') τ φ.hom φ.hom) :
    LiesOver N (pasteNat τ κ) (pasteNat τ' κ) (Iso.refl f) := by
  refine ⟨(α_ s q' z).symm ≪≫ whiskerRightIso φ z, ?_⟩
  rw [show pasteNat τ κ ≪≫ whiskerLeftIso (q ≫ z) (Iso.refl f) = pasteNat τ κ by ext; simp]
  exact (SquareComm.associator_inv N τ' κ).comp (H.whiskerRight κ)

/-- A square that is carried to a square over `ω` lies over `ω`. -/
theorem LiesOver.conj {q' : Y ⟶ Z'} {b : Z ⟶ Z'} {T : h ≫ b ≅ b ≫ h'} {κ : h ≫ z ≅ z ≫ f}
    {κ' : h' ≫ z' ≅ z' ≫ f} {ω : f ≅ f} (h₀ : LiesOver T κ κ' ω) {N : g ≫ s ≅ s ≫ g'}
    {τ : g ≫ q ≅ q ≫ h} {τ' : g' ≫ q' ≅ q' ≫ h'} (φ : q ≫ b ≅ s ≫ q')
    (H : SquareComm (pasteNat τ T) (pasteNat N τ') φ.hom φ.hom) :
    LiesOver N (pasteNat τ κ) (pasteNat τ' κ') ω := by
  obtain ⟨ψ, hψ⟩ := h₀
  refine ⟨(α_ s q' z').symm ≪≫ whiskerRightIso φ.symm z' ≪≫ α_ q b z' ≪≫ whiskerLeftIso q ψ, ?_⟩
  have h₁ := hψ.whiskerLeft τ
  rw [pasteNat_trans_leg] at h₁
  exact (SquareComm.associator_inv N τ' κ').comp <| ((H.inv φ φ).whiskerRight κ').comp <|
    (SquareComm.associator_hom τ T κ').comp h₁

/-- The squares to `f` may be changed along isomorphisms. -/
theorem LiesOver.congr {N : g ≫ s ≅ s ≫ g'} {ω : f ≅ f} (h : LiesOver N σ σ' ω) {t₂ : X ⟶ I}
    {t₂' : Y ⟶ I} {σ₂ : g ≫ t₂ ≅ t₂ ≫ f} {σ₂' : g' ≫ t₂' ≅ t₂' ≫ f} (χ : t ≅ t₂) (χ' : t₂' ≅ t')
    (H : SquareComm σ σ₂ χ.hom χ.hom) (H' : SquareComm σ₂' σ' χ'.hom χ'.hom) :
    LiesOver N σ₂ σ₂' ω := by
  obtain ⟨ψ, h⟩ := h
  exact ⟨whiskerLeftIso s χ' ≪≫ ψ ≪≫ χ, (H'.whiskerLeft N).comp (h.comp (squareComm_trans_leg H ω))⟩

/-- The inverse of a square over the identity lies over the identity. -/
theorem LiesOver.inverse {N : g ≫ s ≅ s ≫ g'} (h : LiesOver N σ σ' (Iso.refl f)) {r : Y ⟶ X}
    {N' : g' ≫ r ≅ r ≫ g} (c : r ≫ s ≅ 𝟙 Y)
    (H : SquareComm (pasteNat N' N) (idNat g') c.hom c.hom) : LiesOver N' σ' σ (Iso.refl f) := by
  obtain ⟨ψ, h⟩ := h
  have e {A : B} {k : A ⟶ A} {p : A ⟶ I} (κ : k ≫ p ≅ p ≫ f) :
      κ ≪≫ whiskerLeftIso p (Iso.refl f) = κ := by
    ext
    simp
  rw [e] at h
  refine ⟨whiskerLeftIso r ψ.symm ≪≫ (α_ r s t').symm ≪≫ whiskerRightIso c t' ≪≫ λ_ t', ?_⟩
  rw [e]
  exact ((h.inv ψ ψ).whiskerLeft N').comp <| (SquareComm.associator_inv N' N σ').comp <|
    (H.whiskerRight σ').comp (SquareComm.leftUnitor_hom σ')

/-- A square over the identity from `g` to itself is trivial. -/
theorem LiesOver.exists_iso_id (ht : IsEquivalence t) {s : X ⟶ X} {N : g ≫ s ≅ s ≫ g}
    (h : LiesOver N σ σ (Iso.refl f)) :
    ∃ η : s ≅ 𝟙 X, SquareComm N (idNat g) η.hom η.hom := by
  obtain ⟨ψ, h⟩ := h
  obtain ⟨r, ⟨i⟩, ⟨j⟩⟩ := id ht
  rw [show σ ≪≫ whiskerLeftIso t (Iso.refl f) = σ by ext; simp] at h
  let ν : s ≫ t ≅ 𝟙 X ≫ t := ψ ≪≫ (λ_ t).symm
  let η : s ≅ 𝟙 X := (whiskerRightIsoEquiv i j _ _).symm ν
  have hη : η.hom ▷ t = ν.hom :=
    congrArg Iso.hom ((whiskerRightIsoEquiv i j _ _).apply_symm_apply ν)
  refine ⟨η, ht.whiskerRight_injective (Reduction.squareComm_of_whiskerRight σ ?_)⟩
  rw [hη]
  exact h.comp (SquareComm.leftUnitor_inv σ)

end Plain

open FarTopology.Fusion FurtherNotions.UnitUnique UnitBraiding

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}

variable (MC) in
/-- The endomorphisms of the identity of the unit act in the same way on both sides of an
endomorphism of the unit. -/
theorem whisker_id_unit_comm (f : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit)
    (α : 𝟙 MC.tensorUnit.unit ⟶ 𝟙 MC.tensorUnit.unit) :
    (ρ_ f).inv ≫ f ◁ α ≫ (ρ_ f).hom = (λ_ f).inv ≫ α ▷ f ≫ (λ_ f).hom := by
  obtain ⟨θ⟩ := nonempty_unitorsIso MC
  let _ := endSwapBraided MC.tensorUnit θ
  have h : α ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv = ((λ_ f).hom ≫ (ρ_ f).inv) ≫ f ◁ α := by
    have := BraidedCategory.braiding_naturality_left
      (C := EndMonoidal MC.tensorUnit.unit) (X := 𝟙 MC.tensorUnit.unit)
      (Y := 𝟙 MC.tensorUnit.unit) α f
    have e := braiding_tensorUnit_left (C := EndMonoidal MC.tensorUnit.unit) f
    exact (congrArg (α ▷ f ≫ ·) e).symm.trans (this.trans (congrArg (· ≫ f ◁ α) e))
  rw [← cancel_epi (λ_ f).hom, Iso.hom_inv_id_assoc, ← cancel_mono (ρ_ f).inv]
  simpa using h.symm

section Associators

variable (MC) (f : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit)

/-- The square of the associator at `(f ⊗ 1) ⊗ 1`. -/
theorem liesOver_assocNat_left :
    LiesOver (MC.assocNat f (𝟙 MC.tensorUnit.unit) (𝟙 MC.tensorUnit.unit))
      (pasteNat (MC.tensorUnit.rNat (MC.tensorHom f (𝟙 MC.tensorUnit.unit))) (MC.tensorUnit.rNat f))
      (pasteNat (MC.tensorNat (idNat f) (MC.tensorUnit.rNat (𝟙 MC.tensorUnit.unit)))
        (MC.tensorUnit.rNat f)) (Iso.refl f) :=
  liesOver_of_squareComm _ (MC.twoUnitors.rightApp _ _) (MC.twoUnitors.right_naturality f (𝟙 _))

/-- The square of the associator at `(1 ⊗ f) ⊗ 1`. -/
theorem liesOver_assocNat_middle :
    LiesOver (MC.assocNat (𝟙 MC.tensorUnit.unit) f (𝟙 MC.tensorUnit.unit))
      (pasteNat (MC.tensorUnit.rNat (MC.tensorHom (𝟙 MC.tensorUnit.unit) f)) (MC.tensorUnit.lNat f))
      (pasteNat (MC.tensorNat (idNat (𝟙 MC.tensorUnit.unit)) (MC.tensorUnit.rNat f))
        (MC.tensorUnit.lNat f)) (Iso.refl f) :=
  liesOver_of_squareComm _ (MC.twoUnitors.rightApp _ _) (MC.twoUnitors.right_naturality (𝟙 _) f)

/-- The square of the associator at `(1 ⊗ 1) ⊗ f`. -/
theorem liesOver_assocNat_right :
    LiesOver (MC.assocNat (𝟙 MC.tensorUnit.unit) (𝟙 MC.tensorUnit.unit) f)
      (pasteNat (MC.tensorNat (MC.tensorUnit.rNat (𝟙 MC.tensorUnit.unit)) (idNat f))
        (MC.tensorUnit.lNat f))
      (pasteNat (MC.tensorNat (idNat (𝟙 MC.tensorUnit.unit)) (MC.tensorUnit.lNat f))
        (MC.tensorUnit.lNat f)) (Iso.refl f) :=
  liesOver_of_squareComm _ (MC.twoUnitors.middleApp _ _) (MC.twoUnitors.middle_naturality (𝟙 _) f)

end Associators

/-- An idempotent automorphism is trivial. -/
private theorem eq_refl_of_trans_eq {C : Type*} [Category C] {X : C} {ω : X ≅ X}
    (h : Iso.refl X ≪≫ ω ≪≫ Iso.refl X = ω ≪≫ Iso.refl X ≪≫ ω) : ω = Iso.refl X := by
  have := congrArg Iso.hom h
  simp only [Iso.trans_hom, Iso.refl_hom, Category.id_comp, Category.comp_id] at this
  exact Iso.ext ((cancel_epi ω.hom).1 (this.symm.trans (Category.comp_id _).symm))

variable (Br : BraidedMonoidalBicategory MC.toTensorAssociator MC.pentagonator MC.associahedron
    MC.tensorUnit MC.twoUnitors) (f : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit)

/-- The square of the braiding at `f ⊗ 1` lies over the identity of `f`, by the first
hexagonator. -/
theorem liesOver_bNat_left : LiesOver (Br.braiding.bNat f (𝟙 MC.tensorUnit.unit))
    (MC.tensorUnit.rNat f) (MC.tensorUnit.lNat f) (Iso.refl f) := by
  obtain ⟨θ⟩ := nonempty_unitorsIso MC
  let U := MC.tensorUnit
  let I := U.unit
  let β := Br.braiding
  obtain ⟨ψ⟩ := nonempty_bApp_lApp_iso Br θ I
  have hr := isEquivalence_rApp U I
  obtain ⟨ω, hω⟩ := exists_liesOver hr (β.bNat f (𝟙 I)) (U.rNat f) (U.lNat f) ψ
  have p := hω.conj _ (β.bNat_squareComm (idNat f) (U.rNat (𝟙 I)))
  have q₁ := hω.conj (U.rNat (β.bApp I I)).symm
    ((U.rNat_squareComm (β.bNat f (𝟙 I))).inv (U.rNat _) (U.rNat _))
  have q₃ := (hω.conj (U.lNat (β.bApp I I)).symm
    ((U.lNat_squareComm (β.bNat f (𝟙 I))).inv (U.lNat _) (U.lNat _))).congr
      (U.lNat (U.rApp I)).symm (U.lNat (U.lApp I))
      ((U.lNat_squareComm (U.rNat f)).inv _ _) (U.lNat_squareComm (U.lNat f))
  exact eq_refl_of_trans_eq (((liesOver_assocNat_left MC f).comp
    (p.comp (liesOver_assocNat_right MC f))).unique ((isEquivalence_rApp U _).comp hr)
      (whisker_id_unit_comm MC f) (q₁.comp ((liesOver_assocNat_middle MC f).comp q₃))
      (Br.hexagonators.hexR I I I) (Br.hexagonators.hexR_naturality f (𝟙 I) (𝟙 I))) ▸ hω

/-- The square of the braiding at `1 ⊗ f` lies over the identity of `f`, by the second
hexagonator. -/
theorem liesOver_bNat_right : LiesOver (Br.braiding.bNat (𝟙 MC.tensorUnit.unit) f)
    (MC.tensorUnit.lNat f) (MC.tensorUnit.rNat f) (Iso.refl f) := by
  obtain ⟨θ⟩ := nonempty_unitorsIso MC
  let U := MC.tensorUnit
  let I := U.unit
  let β := Br.braiding
  obtain ⟨ψ⟩ := nonempty_bApp_rApp_iso Br I
  have hl := isEquivalence_lApp U I
  obtain ⟨ω, hω⟩ := exists_liesOver hl (β.bNat (𝟙 I) f) (U.lNat f) (U.rNat f) ψ
  have p := hω.conj _ (β.bNat_squareComm (U.rNat (𝟙 I)) (idNat f))
  have q₁ := (hω.conj (U.lNat (β.bApp I I)).symm
    ((U.lNat_squareComm (β.bNat (𝟙 I) f)).inv (U.lNat _) (U.lNat _))).congr
      (U.lNat (U.lApp I)).symm (U.lNat (U.rApp I))
      ((U.lNat_squareComm (U.lNat f)).inv _ _) (U.lNat_squareComm (U.rNat f))
  have q₃ := hω.conj (U.rNat (β.bApp I I)).symm
    ((U.rNat_squareComm (β.bNat (𝟙 I) f)).inv (U.rNat _) (U.rNat _))
  have a₁ := (liesOver_assocNat_right MC f).inverse (MC.assocCounitIso I I I)
    (MC.assocCounitIso_squareComm _ _ _)
  have a₂ := (liesOver_assocNat_middle MC f).inverse (MC.assocCounitIso I I I)
    (MC.assocCounitIso_squareComm _ _ _)
  have a₃ := (liesOver_assocNat_left MC f).inverse (MC.assocCounitIso I I I)
    (MC.assocCounitIso_squareComm _ _ _)
  have h₃ : IsEquivalence (MC.tensorHom (𝟙 I) (U.lApp I)) :=
    SymBicatGeneral.isEquivalence_tensorHom MC.toTensorAssociator (.id _) hl
  exact eq_refl_of_trans_eq ((a₁.comp (p.comp a₃)).unique (h₃.comp hl)
      (whisker_id_unit_comm MC f) (q₁.comp (a₂.comp q₃))
      (Br.hexagonators.hexS I I I) (Br.hexagonators.hexS_naturality (𝟙 I) (𝟙 I) f)) ▸ hω

/-- **Endomorphisms of the unit are transparent at the unit.** -/
theorem isTransparentAt_unit : IsTransparentAt Br f MC.tensorUnit.unit := by
  have h₀ := (liesOver_bNat_left Br f).comp (liesOver_bNat_right Br f)
  rw [Iso.refl_trans] at h₀
  obtain ⟨η, h⟩ := h₀.exists_iso_id (isEquivalence_rApp MC.tensorUnit _)
  refine ⟨η, ?_⟩
  simp only [SquareComm, idNat, Iso.trans_hom, Iso.symm_hom] at h
  have h₁ := h =≫ (λ_ _).hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h₁
  exact h₁.symm

end FurtherProofs.EmergentFermions
