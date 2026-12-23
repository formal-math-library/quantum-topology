/-
Cells that are multiples of crossings.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TensorCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.CompositeValues
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.CrossingTensor

/-!
# Cells that are multiples of crossings

In the delooping of a fermion, let two half-braidings consist of lines. The cells over a 1-morphism
let its object pass these lines. When they are multiples of crossings, so are their composites and
tensor products, and they are compatible with all 2-morphisms.

## Main definition

* `FurtherProofs.EmergentFermions.FermionDelooping.Crosses`

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.cellCompatible_of_crosses`
* `FurtherProofs.EmergentFermions.FermionDelooping.Crosses.tensor`
-/

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions

open StepDelooping HigherFusion

section Units

variable {M : Type u} [Category.{v} M] [MonoidalCategory M]

theorem conj_crossTensor {X X' Y Y' A A' A'' Z Z' : M} (e : Z ≅ X ⊗ Y) (s : X ⊗ A' ≅ A ⊗ X')
    (t : Y ⊗ A'' ≅ A' ⊗ Y') (e' : X' ⊗ Y' ≅ Z') :
    e.hom ▷ A'' ≫ (α_ X Y A'').hom ≫ X ◁ t.hom ≫ (α_ X A' Y').inv ≫ s.hom ▷ Y' ≫
        (α_ A X' Y').hom ≫ A ◁ e'.hom =
      (whiskerRightIso e A'' ≪≫ crossTensor s t ≪≫ whiskerLeftIso A e').hom := by
  simp

variable [BraidedCategory M]

theorem comp_units (X Y : M) : ((𝟙 (X ⊗ Y) ⊗ₘ (λ_ (𝟙_ M)).inv) ≫ tensorμ X Y (𝟙_ M) (𝟙_ M)) ≫
    ((ρ_ X).hom ⊗ₘ (ρ_ Y).hom) = (ρ_ (X ⊗ Y)).hom := by
  rw [tensorμ, braiding_tensorUnit_right]
  monoidal

theorem units_comp (X Y : M) : (((ρ_ (𝟙_ M)).inv ⊗ₘ 𝟙 (X ⊗ Y)) ≫ tensorμ (𝟙_ M) (𝟙_ M) X Y) ≫
    ((λ_ X).hom ⊗ₘ (λ_ Y).hom) = (λ_ (X ⊗ Y)).hom := by
  rw [tensorμ, braiding_tensorUnit_left]
  monoidal

end Units

namespace FermionDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {P : LineCrossing F} {K : Type w} [Group K] {c : CentralInvolution K} {x : AssociatorCochain c}

section Cells

variable {A B C : FermionDelooping F c} {h : BraidFamily (tensorAssociator P x) A}
  {h' : BraidFamily (tensorAssociator P x) B} {h'' : BraidFamily (tensorAssociator P x) C}
  [∀ k, IsLine (h k)] [∀ k, IsLine (h' k)] [∀ k, IsLine (h'' k)] {f f' : A ⟶ B} {g : B ⟶ C}
  {γ : CellOver (tensorAssociator P x) h h' f} {k : FermionDelooping F c} {b : ZMod 2} {y z z' : ℂ}

/-- The cell at an object is a multiple of a crossing. -/
def Crosses (b : ZMod 2) (γ : CellOver (tensorAssociator P x) h h' f) (k : FermionDelooping F c)
    (z : ℂ) : Prop :=
  P.HasCrossing b (ρ_ (Hom.obj f)) (λ_ (Hom.obj f)) (IsLine.iso (f := h' k)) (IsLine.iso (f := h k))
    (morIso (γ k)) z

/-- **Cells that are multiples of crossings are compatible with all 2-morphisms.** -/
theorem cellCompatible_of_crosses {δ : CellOver (tensorAssociator P x) h h' f'}
    (b : FermionDelooping F c → ZMod 2) {z : FermionDelooping F c → ℂ} (hz : ∀ k, z k ≠ 0)
    (hγ : ∀ k, Crosses (b k) γ k (z k)) (hδ : ∀ k, Crosses (b k) δ k (z k)) (η : f ⟶ f') :
    CellCompatible γ δ η := fun k =>
  (hγ k).slides (hδ k) (hz k) (η := mor η ⊗ₘ 𝟙 (𝟙_ M)) (η' := 𝟙 (𝟙_ M) ⊗ₘ mor η) (ξ := mor η)
    (by simp) (by simp)

/-- A cell between lines is a multiple of a crossing. -/
theorem Value.crosses [IsLine f] (hγ : Value (γ k).hom y)
    (hz : z * y = sign (b * IsLine.charge f) * sign (IsLine.charge f * IsLine.charge (h k))) :
    Crosses b γ k z :=
  .of_value (FermionLines.HasValue.rightUnitor (IsLine.iso (f := f)))
    (FermionLines.HasValue.leftUnitor (IsLine.iso (f := f))) hγ hz

variable (h) in
theorem crosses_idCell (b : ZMod 2) (k : FermionDelooping F c) : Crosses b (idCell h) k 1 :=
  Value.crosses (y := 1) (.congr ((Value.whiskerRight (.tensorIdIso P x A k) _).comp
    ((Value.leftUnitor (h k)).comp (((Value.rightUnitor (h k)).inv (one_mul 1)).comp
      (.whiskerLeft _ ((Value.tensorIdIso P x k A).inv (one_mul 1)))))) (by simp)) (by simp)

theorem Crosses.comp {δ : CellOver (tensorAssociator P x) h' h'' g} (hγ : Crosses b γ k z)
    (hδ : Crosses b δ k z') : Crosses b (compCell γ δ) k (z * z') :=
  (LineCrossing.HasCrossing.tensor hγ hδ).congr
    (morIso (rightComp (S := tensorAssociator P x) f g k))
    (morIso (leftComp (S := tensorAssociator P x) k f g)).symm (Iso.ext (comp_units _ _).symm)
    (Iso.ext (units_comp _ _).symm) (Iso.ext (conj_crossTensor (morIso (rightComp f g k))
      (morIso (γ k)) (morIso (δ k)) (morIso (leftComp k f g).symm)))

theorem Crosses.of_iso {δ : CellOver (tensorAssociator P x) h h' f'} (hγ : Crosses b γ k z)
    (η : f ≅ f') (hη : CellCompatible γ δ η.hom) : Crosses b δ k z :=
  LineCrossing.HasCrossing.of_slides hγ (η := morIso η ⊗ᵢ Iso.refl (𝟙_ M))
    (η' := Iso.refl (𝟙_ M) ⊗ᵢ morIso η) (ξ := morIso η) (hη k) (by simp) (by simp)

end Cells

theorem IsRead.hasCrossing {A B A' B' : FermionDelooping F c} {u : A ⟶ A'} {v : B ⟶ B'} {f : A ⟶ B}
    {f' : A' ⟶ B'} [IsLine f] [IsLine f'] {n : u ≫ f' ≅ f ≫ v} {w : Hom.obj u ≅ Hom.obj v}
    (h : IsRead n w) (P : LineCrossing F) {σ : M} {e : ZMod 2} (hσ : F.HasCharge e σ)
    {p : Hom.obj u ≅ σ} {q : Hom.obj v ≅ σ} (hp : p = w ≪≫ q) :
    P.HasCrossing 0 p q (IsLine.iso (f := f')) (IsLine.iso (f := f)) (morIso n) 1 := by
  obtain ⟨_, _, hl', hl, h⟩ := h
  exact .of_reads h hl' hl hσ hp

namespace Crosses

variable [InverseLines P x] {A B A' B' : FermionDelooping F c}
  {h : BraidFamily (tensorAssociator P x) A} {k : BraidFamily (tensorAssociator P x) B}
  {h' : BraidFamily (tensorAssociator P x) A'} {k' : BraidFamily (tensorAssociator P x) B'}
  [∀ l, IsLine (h l)] [∀ l, IsLine (k l)] [∀ l, IsLine (h' l)] [∀ l, IsLine (k' l)] {f : A ⟶ A'}
  {g : B ⟶ B'} {γ : CellOver (tensorAssociator P x) h h' f}
  {δ : CellOver (tensorAssociator P x) k k' g} {l : FermionDelooping F c} {b b' e : ZMod 2}
  {y y' z z' : ℂ} (hA : ∀ m n, x.charge A.elt m n = 0 ∧ x.charge m A.elt n = 0)
  (hA' : ∀ m n, x.charge A'.elt m n = 0 ∧ x.charge m A'.elt n = 0)

include hA hA'

/-- The tensor product of cells when the lines of each one pass the other object by braidings. -/
theorem tensor_of_braiding (he : F.HasCharge e (Hom.obj f ⊗ Hom.obj g)) (hγ : Crosses b γ l z)
    (hδ : Crosses b' δ l z')
    (hf : P.HasCrossing b' (Iso.refl (Hom.obj f)) (Iso.refl _) (IsLine.iso (f := k l))
      (IsLine.iso (f := k l)) (β_ _ _) y)
    (hg : P.HasCrossing b (Iso.refl (Hom.obj g)) (Iso.refl _) (IsLine.iso (f := h' l))
      (IsLine.iso (f := h' l)) (β_ _ _).symm y') :
    Crosses (b' + b) (tensorCell γ δ) l
      (y * z' * (z * y') * pairScalar e (IsLine.charge (k l)) b' b) := by
  have h₁ (m : K) : x.twist A.elt m = 0 := by
    simpa [(hA _ _).1] using (x.charge_shift 0 0 1 A.elt m 1).symm
  have h₂ (m : K) : x.twist m A.elt = 0 := by
    simpa [(hA _ _).2] using (x.charge_shift 0 0 1 m A.elt 1).symm
  have a₁ (X Y : M) : ρ_ (X ⊗ Y) = α_ X Y (𝟙_ M) ≪≫ (Iso.refl X ⊗ᵢ ρ_ Y) := by
    ext
    simp
  have a₂ (X Y : M) : Iso.refl X ⊗ᵢ λ_ Y = (α_ X (𝟙_ M) Y).symm ≪≫ (ρ_ X ⊗ᵢ Iso.refl Y) := by
    ext
    simp
  have a₃ (X Y : M) : λ_ X ⊗ᵢ Iso.refl Y = α_ (𝟙_ M) X Y ≪≫ λ_ (X ⊗ Y) := by
    ext
    simp
  have n₁ := (IsRead.assocNat (P := P) f g (𝟙 l) (hA _ _).1 (hA' _ _).1 (h₁ _)).hasCrossing P he
    (p := ρ_ _) (q := .refl _ ⊗ᵢ ρ_ _) (a₁ _ _)
  have n₂ := (IsRead.assocInvNat (P := P) f (𝟙 l) g (hA _ _).1 (hA' _ _).1 (h₁ _)).hasCrossing P he
    (p := .refl _ ⊗ᵢ λ_ _) (q := ρ_ _ ⊗ᵢ .refl _) (a₂ _ _)
  have n₃ := (IsRead.assocNat (P := P) (𝟙 l) f g (hA _ _).2 (hA' _ _).2 (h₂ _)).hasCrossing P he
    (p := λ_ _ ⊗ᵢ .refl _) (q := λ_ _) (a₃ _ _)
  have n := n₁.pair he ((hf.tensor_left hδ).pair he (n₂.pair he ((hγ.tensor_right hg).pair he n₃)))
  have h₃ (a b : ZMod 2) : pairScalar e a b 0 = 1 := by simp [pairScalar]
  have h₄ (b : ZMod 2) : pairScalar e 0 0 b = 1 := by simp [pairScalar]
  simp only [charge_assocApp, charge_assocInvApp, (hA _ _).1, h₃, h₄, zero_add, add_zero, one_mul,
    mul_one] at n
  exact n

/-- **The tensor product of two cells is a multiple of a crossing**, if the second one starts at
lines of charge zero. -/
theorem tensor (hk : IsLine.charge (k l) = 0) (he : F.HasCharge e (Hom.obj g))
    (hγ : Crosses b γ l z) (hδ : Crosses b δ l z') :
    Crosses b (tensorCell γ δ) l (z * (z' * sign (e * IsLine.charge (h' l)))) := by
  obtain ⟨e', he'⟩ : ∃ e, F.HasCharge e (Hom.obj f) :=
    (Hom.isStep f).elim (fun hf => ⟨0, .of_isZero hf⟩) fun ⟨e, he, _⟩ => ⟨e, he⟩
  have h₁ := tensor_of_braiding (b' := 0) hA hA' (he'.tensor F.hasCharge_unit) hγ
    (crosses_idCell k 0 l) (.braiding he' _) (.braiding_unit_symm P b _)
  have h₂ := tensor_of_braiding (b := 0) hA' hA' (F.hasCharge_unit.tensor he)
    (crosses_idCell h' 0 l) hδ (.braiding_unit P b _) (.braiding_symm he _)
  simp only [pairScalar, hk, zero_add, add_zero, one_mul, mul_one, mul_zero, zero_mul, sign_zero,
    if_true] at h₁ h₂
  let η : (tensorAssociator P x).tensorHom f (𝟙 B) ≫ (tensorAssociator P x).tensorHom (𝟙 A') g ≅
      (tensorAssociator P x).tensorHom f g :=
    Bicategory.tensorator (tensorAssociator P x).tensor f (𝟙 A') (𝟙 B) g ≪≫
      (tensorAssociator P x).tensorHomIso (Bicategory.rightUnitor f) (Bicategory.leftUnitor g)
  exact (h₁.comp h₂).of_iso η ((cellCompatible_compCell_tensorCell γ (idCell k) (idCell h') δ).comp
    (cellCompatible_tensorCell (FarTopology.Fusion.cellCompatible_rightUnitor γ)
      (FarTopology.Fusion.cellCompatible_leftUnitor δ)))

end Crosses

end FermionDelooping

end FurtherProofs.EmergentFermions
