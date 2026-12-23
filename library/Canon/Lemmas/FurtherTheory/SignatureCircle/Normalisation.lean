/-
The signature weights of the unitors of a balanced pseudomonoid are a normalisation of its unit.
-/
import Canon.Lemmas.Bordism.Oriented.TwoGluingUnique
import Canon.Lemmas.FurtherTheory.SignatureCircle.ForcedWeights
import Canon.Lemmas.FurtherTheory.SignatureCircle.SignatureDetermines
import Canon.Lemmas.FurtherTheory.SignatureCircle.UnitShift
import Canon.Lemmas.FurtherTheory.SignatureCircle.UnitTransport
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid.BordismCells

/-!
# Normalising the unit of the circle

The class of bordisms of a composite of 2-cells depends on the classes of its factors only.  So
changing the unit of a balanced pseudomonoid along an automorphism over the class of the identity
changes the signature weights of the two unitors and nothing else.  Where signatures determine
closed 4-manifolds up to bordism, there are such automorphisms of every signature.

## Main results

* `FurtherTheory.SignatureCircle.exists_changeUnit_isCirclePseudomonoid`: one of them leads to the
  circle pseudomonoid.
* `FurtherTheory.SignatureCircle.exists_changeUnit_not_isCirclePseudomonoid`: others lead out of it.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig
open BordismPresentation.Signature
open Bordism.ComponentwiseSignatureBordismBicategory.IsCirclePseudomonoid
open scoped CategoryTheory.Prod Manifold

noncomputable section

namespace FurtherTheory.SignatureCircle

section BicategoryCells

variable {m : ℕ} {C : Type 1} [Bicategory.{1, 1} C] {obj : C → ClosedOrientedManifold m}
  {hom : ∀ {a b : C}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : C} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : BicategoryCells m C obj hom hom₂)
include K

/-- The class of a vertical composite depends on the classes of the factors. -/
theorem hom₂_comp_congr {a b : C} {f g h : a ⟶ b} {η η' : f ⟶ g} {θ θ' : g ⟶ h}
    (hη : hom₂ η = hom₂ η') (hθ : hom₂ θ = hom₂ θ') : hom₂ (η ≫ θ) = hom₂ (η' ≫ θ') :=
  (K.isVComp η θ).unique (hη ▸ hθ ▸ K.isVComp η' θ')

/-- The class of a whiskered 2-cell depends on the class of the 2-cell. -/
theorem hom₂_whiskerRight_congr {a b c : C} {f f' : a ⟶ b} {η η' : f ⟶ f'}
    (hη : hom₂ η = hom₂ η') (g : b ⟶ c) : hom₂ (η ▷ g) = hom₂ (η' ▷ g) := by
  have h := K.isHComp η (𝟙 g)
  have h' := K.isHComp η' (𝟙 g)
  rw [whiskerLeft_id, Category.comp_id] at h h'
  exact h.unique (hη ▸ h')

end BicategoryCells

section MonoidalCells

variable {m : ℕ} {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells m M obj hom hom₂)
include K

/-- The class of a tensor product of 2-cells depends on the classes of the factors. -/
theorem hom₂_tensor_congr {a a' b b' : M.carrier} {f f' : a ⟶ a'} {g g' : b ⟶ b'}
    {η η' : f ⟶ f'} {θ θ' : g ⟶ g'} (hη : hom₂ η = hom₂ η') (hθ : hom₂ θ = hom₂ θ') :
    hom₂ (M.monoidal.tensor.map₂ (η ×ₘ θ : (f ×ₘ g) ⟶ (f' ×ₘ g'))) =
      hom₂ (M.monoidal.tensor.map₂ (η' ×ₘ θ' : (f ×ₘ g) ⟶ (f' ×ₘ g'))) := by
  obtain ⟨W, hW⟩ := Quot.exists_rep (hom₂ η)
  obtain ⟨W', hW'⟩ := Quot.exists_rep (hom₂ θ)
  exact eq_of_heq ((K.hom₂_tensor η θ W W' hW.symm hW'.symm).trans
    (K.hom₂_tensor η' θ' W W' (hη.symm.trans hW.symm) (hθ.symm.trans hW'.symm)).symm)

/-- An automorphism of the unit over the class of the identity keeps the classes of both unitors. -/
theorem hom₂_changeUnit (P : BalancedPseudomonoid M) {s : P.one ≅ P.one}
    (hs : hom₂ s.hom = hom₂ (𝟙 P.one)) :
    hom₂ (changeUnit P s).leftUnit.hom = hom₂ P.leftUnit.hom ∧
      hom₂ (changeUnit P s).rightUnit.hom = hom₂ P.rightUnit.hom := by
  have hid : ∀ {a a' b b' : M.carrier} (f : a ⟶ a') (g : b ⟶ b'),
      M.monoidal.tensor.map₂ (𝟙 f ×ₘ 𝟙 g : (f ×ₘ g) ⟶ (f ×ₘ g)) = 𝟙 _ :=
    fun f g => tensorMap₂_id M.monoidal.tensor f g
  have hl := hom₂_comp_congr K.toBicategoryCells (hom₂_whiskerRight_congr K.toBicategoryCells
    (hom₂_tensor_congr K hs (rfl : hom₂ (𝟙 (𝟙 P.carrier)) = _)) P.mul)
      (rfl : hom₂ P.leftUnit.hom = _)
  have hr := hom₂_comp_congr K.toBicategoryCells (hom₂_whiskerRight_congr K.toBicategoryCells
    (hom₂_tensor_congr K (rfl : hom₂ (𝟙 (𝟙 P.carrier)) = _) hs) P.mul)
      (rfl : hom₂ P.rightUnit.hom = _)
  rw [hid, id_whiskerRight, Category.id_comp] at hl hr
  exact ⟨hl, hr⟩

end MonoidalCells

/-- Being the circle pseudomonoid of the oriented bordism bicategory depends, for the unitors, on
their classes only. -/
theorem isCirclePseudomonoid_changeUnit {M : SymMonBicat.{1, 1, 1}}
    {obj : M.carrier → ClosedOrientedManifold 1}
    {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
    {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
    (K : MonoidalCells 1 M obj hom hom₂) {P : BalancedPseudomonoid M}
    (hP : K.IsCirclePseudomonoid P) {s : P.one ≅ P.one} (hs : hom₂ s.hom = hom₂ (𝟙 P.one)) :
    K.IsCirclePseudomonoid (changeUnit P s) := by
  obtain ⟨hl, hr⟩ := hom₂_changeUnit K P hs
  obtain ⟨hc, ι, κ, h⟩ := K.isCirclePseudomonoid_iff_isCircleCells.1 hP
  refine K.isCirclePseudomonoid_iff_isCircleCells.2 ⟨hc, ι, κ, ?_⟩
  unfold MonoidalCells.IsCircleCells at h ⊢
  beta_reduce at h ⊢
  rw [hl, hr]
  exact h

variable {B : ComponentwiseSignatureBordismBicategory}

variable {P : BalancedPseudomonoid B.toSymMonBicat}

/-- Changing the unit along an automorphism adds its signature to that of the left unitor. -/
theorem hasTotalSignature_leftUnit_changeUnit {s : P.one ≅ P.one} {k n : ℤ}
    (hs : HasTotalSignature (B := B) s.hom k)
    (hl : HasTotalSignature (B := B) P.leftUnit.hom n) :
    HasTotalSignature (B := B) (changeUnit P s).leftUnit.hom (k + n) := by
  have W := isWeighting B
  have h := (W.whiskerRight P.mul (W.tensor hs (W.id (𝟙 P.carrier)))).comp hl
  rwa [add_zero] at h

/-- **The weights of the unitors are a normalisation of the unit.**  A balanced pseudomonoid which
is the circle in the oriented bordism bicategory, on a disc and with a multiplication and a unit
bounded by balls, becomes the circle of the componentwise-signature bordism bicategory when its
unitors are composed with an automorphism of its unit over the class of the identity. -/
theorem exists_changeUnit_isCirclePseudomonoid (h₄ : Function.Injective signatureHom)
    (hP : B.cells.IsCirclePseudomonoid P) (hd : IsDiscBounded (B.obj P.carrier))
    (hm : IsBallBounded (B.hom P.mul)) (hu : IsBallBounded (B.hom P.one)) :
    ∃ s : P.one ≅ P.one, (B.hom₂ s.hom).bordismClass = (B.hom₂ (𝟙 P.one)).bordismClass ∧
      B.IsCirclePseudomonoid (changeUnit P s) := by
  have := tietzeExtension_of_isDiscBounded hd
  have := tietzeExtension_of_isBallBounded hm
  have := tietzeExtension_of_isBallBounded hu
  have := nonempty_of_tietzeExtension (B.obj P.carrier).bounding.carrier
  have := tietzeExtension_hom_id hd
  have := tietzeExtension_hom_tensor_comp P.one (𝟙 P.carrier) P.mul
  have := tietzeExtension_hom_lApp (M := B) (a := P.carrier)
  have := preconnectedSpace_of_tietzeExtension
    (B.hom (B.toSymMonBicat.monoidal.tensorHom P.one (𝟙 P.carrier) ≫ P.mul)).bounding.carrier
  have := preconnectedSpace_of_tietzeExtension
    (B.hom (B.toSymMonBicat.monoidal.tensorUnit.lApp P.carrier)).bounding.carrier
  have : Nonempty (B.obj (B.toSymMonBicat.monoidal.tensorObj
      B.toSymMonBicat.monoidal.tensorUnit.unit P.carrier)).bounding.carrier :=
    ‹Nonempty (B.obj P.carrier).bounding.carrier›.map (B.boundSumInr _ P.carrier)
  obtain ⟨x, hx⟩ := Quot.exists_rep (B.hom₂ P.leftUnit.hom)
  obtain ⟨n, hn⟩ :=
    x.bounding.exists_isSignature_restrictOpens finrank_closedModel ⊤ isClosed_univ
  obtain ⟨s, hs, hs'⟩ := exists_iso_hasTotalSignature (weightsDetermine h₄ _ _) P.one (-n)
  replace hs := hs.trans (B.cells.hom₂_id P.one).symm
  have h0 := hasTotalSignature_leftUnit_changeUnit (P := P) hs'
    ⟨isTargetGoodCell_of_tietzeExtension _, x, hx, hn⟩
  rw [neg_add_cancel] at h0
  have hz : (B.hom₂ (changeUnit P s).leftUnit.hom).HasZeroSignature :=
    HasTotalSignature.hasZeroSignature
      (f := B.toSymMonBicat.monoidal.tensorHom P.one (𝟙 P.carrier) ≫ P.mul)
      (g := B.toSymMonBicat.monoidal.tensorUnit.lApp P.carrier) h0
  obtain ⟨ha, hb, ht, hlr⟩ :=
    hasZeroSignature_of_isBallBounded (P := changeUnit P s) hd hm hu
  exact ⟨s, hs, isCirclePseudomonoid_changeUnit B.cells hP hs, hd, hm, hu, ha, hz, hlr.1 hz, hb, ht⟩

/-- Other automorphisms of the unit of the circle, over the same class, lead out of it: all the
bordisms, the bounding surface and the bounding 3-manifolds are those of the circle, and the
weights of the unitors are not zero. -/
theorem exists_changeUnit_not_isCirclePseudomonoid (h₄ : Function.Injective signatureHom)
    (h : B.IsCirclePseudomonoid P) :
    ∃ s : P.one ≅ P.one, B.cells.IsCirclePseudomonoid (changeUnit P s) ∧
      ¬ B.IsCirclePseudomonoid (changeUnit P s) := by
  obtain ⟨hP, hd, -, hu, -, hl, -⟩ := h
  have := tietzeExtension_of_isDiscBounded hd
  have := tietzeExtension_of_isBallBounded hu
  have := tietzeExtension_hom_lApp (M := B) (a := P.carrier)
  obtain ⟨s, hs, hs'⟩ := exists_iso_hasTotalSignature (weightsDetermine h₄ _ _) P.one 1
  have h1 := hasTotalSignature_leftUnit_changeUnit hs'
    (.of_hasZeroSignature hl (isTargetGoodCell_of_tietzeExtension _))
  exact ⟨s, isCirclePseudomonoid_changeUnit B.cells hP (hs.trans (B.cells.hom₂_id P.one).symm),
    fun h' => one_ne_zero (h1.unique (.of_hasZeroSignature h'.2.2.2.2.2.1 h1.1))⟩

end FurtherTheory.SignatureCircle
