/-
The Drinfeld centre of a fusion 2-category with invertible simple objects meets all of them.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ConnectedDual
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.SimpleCover
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.EvenHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.MeetingCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.OddHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.ExistsMark
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InvertibleMarks
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.Invariance
import Canon.Lemmas.FurtherProofs.EmergentFermions.Simples.GroupInverse

/-!
# The centre meets every simple object

Let the simple objects of a fusion 2-category form a finite group under the tensor product. Every
fusion 2-category has the Drinfeld centre of a connected one, so each simple object has a nonzero
1-morphism to an image of the centre. If the unit has a single nontrivial simple endomorphism `s`,
an involution, then simple objects are marked by cells over `s`, and for each mark there is a
nonzero 1-morphism from an image of the centre that commutes with the marks.

## Main results

* `FurtherProofs.EmergentFermions.exists_even_hom_of_isDrinfeldCentre`
-/

universe w₀ w w₁ v v₁ u u₁

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction FarTopology.Fusion Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {k : Type w₀} [Field k]
  [IsAlgClosed k] [CharZero k] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br MD}
  (hD : IsFusionTwoCategory k MD) (hK : K.IsDrinfeldCentre) {Γ : Type} [Group Γ] [Finite Γ]
  {R : Γ → D} (hs : ∀ g, Simple (𝟙 (R g)))
  (hR : ∀ X : D, Simple (𝟙 X) → ∃ g, Nonempty (Bicategory.Equivalence X (R g)))
  (h₁ : ∃ e : MD.tensorUnit.unit ⟶ R 1, Bicategory.IsEquivalence e)
  (p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (a * b)) (hp : ∀ a b, Bicategory.IsEquivalence (p a b))
include hD hK hs hR h₁ hp

/-- **Every marked simple object receives a nonzero 1-morphism from an image of the centre that
commutes with the marks.** -/
theorem exists_even_hom_of_isDrinfeldCentre {U : CentreUnit MD}
    {s : (unitBraided U).obj ⟶ (unitBraided U).obj} [Simple s] (hs₀ : IsEmpty (s ≅ 𝟙 _))
    (hs₁ : ∀ t : (unitBraided U).obj ⟶ (unitBraided U).obj, Simple t →
      Nonempty (t ≅ 𝟙 _) ∨ Nonempty (t ≅ s))
    {μ : s ≫ s ≅ 𝟙 (unitBraided U).obj}
    {m : ∀ b, CellAt U.braiding.app U.braiding.app s (K.obj b)}
    (hm : ∀ b, IsMarkOf (K.halfBraiding b).squares (m b)) {X : D} (hX : Simple (𝟙 X))
    {κ : CellAt U.braiding.app U.braiding.app s X} (hκ : IsInvolutive μ κ) :
    ∃ (b : Z) (x : K.obj b ⟶ X), ¬ IsZero x ∧
      CellsCommute U.braiding.squares U.braiding.squares x (m b) κ := by
  have := hD.isLinear.toLocallyLinear
  have hM₀ := hD.isFiniteSemisimpleTwoCategory
  obtain ⟨M, _, _, _, _, A, _, hM, hA, ⟨F⟩, _, hE, hconn⟩ :=
    exists_connected_dual_of_freeRetraction hD
  have L := centreLaws_of_isFusionTwoCategory hE
  let _ := preadditiveHalfBraided hE.isLinear
  let _ := linearHalfBraided hE.isLinear
  obtain ⟨x₀, hx₀⟩ := hA.1
  obtain ⟨-, -, K', hK', hl⟩ :=
    (isLinearDrinfeldCentre_dual_iff hD hE hM F hx₀).2 (L.isLinearDrinfeldCentre hE.isLinear)
  have hRc := exists_cover_of_simple hM₀ hR
  have hcov := exists_cover_of_meets hM₀ hRc hs fun g =>
    exists_hom_centre_of_connected hE hconn L hD hK' hl hRc hs h₁ p hp g
  choose m' hm' hm'' using fun b => exists_isInvolutive_isMarkOf (U := U) μ (K'.halfBraiding b)
  have hs₂ (η : 𝟙 _ ⟶ s) : η = 0 := by
    have := hD.simple_unit
    by_contra h
    have := (hM₀.isFiniteSemisimple _ _).isIso_of_ne_zero h
    exact hs₀.false (asIso η).symm
  have hodd := exists_not_cellsCommute hE hconn L hD hK' hl hcov hs₂ (Simple.not_isZero s) hm''
  have hmark (g : Γ) : ∃ κ : CellAt U.braiding.app U.braiding.app s (R g), IsInvolutive μ κ := by
    obtain ⟨Y, ⟨e⟩, ⟨e'⟩⟩ := exists_inverse_of_group hR h₁ p hp (hs g)
    exact exists_isInvolutive_of_invertible hD μ hs₀ hs₁ e e'
  obtain ⟨g, ⟨e⟩⟩ := hR X hX
  obtain ⟨κ', hκ', he⟩ := exists_isInvolutive_of_isEquivalence (e := e.inv)
    ⟨e.hom, ⟨e.counit.symm⟩, ⟨e.unit.symm⟩⟩ hκ
  obtain ⟨b', x, hx, hxc⟩ := exists_even_hom hD hcov hm'' hm' hodd hRc hs hp hmark g hκ'
  obtain ⟨b, f, e', he'⟩ := hK.exists_equivalence (K'.obj b') (K'.halfBraiding b')
  have hf : Bicategory.IsEquivalence f.hom := he' ▸ ⟨e'.inv, ⟨e'.unit⟩, ⟨e'.counit⟩⟩
  exact ⟨b, f.hom ≫ x ≫ e.inv, fun h => hx (isZero_of_comp_isEquivalence k (e := e.inv)
      ⟨e.hom, ⟨e.counit.symm⟩, ⟨e.unit.symm⟩⟩ (isZero_of_isEquivalence_comp k hf h)),
    CellsCommute.comp (X := unitBraided U) (X' := unitBraided U)
      ((hm b).cellsCommute (hm'' b') f.natural)
      (CellsCommute.comp (X := unitBraided U) (X' := unitBraided U) hxc he)⟩

end FurtherProofs.EmergentFermions
