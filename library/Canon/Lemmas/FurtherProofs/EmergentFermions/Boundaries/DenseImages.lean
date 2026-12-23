import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.DenseUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.ImageRetracts
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.UnitImages
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundary.OddSummand
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.SemisimpleHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.MarkedCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.TransparentHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.CommutesWithMark
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Fusion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Simples.GroupInverse

/-!
# The images of the centre are dense in the marked objects

Let the simple objects of a fusion 2-category form a finite group under the tensor product, and let
the unit have a single nontrivial simple endomorphism `s`. If the point particles of the Drinfeld
centre are those of a supergroup with fermions, then every 1-morphism between images of the centre
that commutes with the marks is a retract of an image. Indeed the centre is that of a connected
fusion 2-category, so that its 1-morphisms are a finite semisimple category and its unit meets the
transparent summands of all objects.

* `FurtherProofs.EmergentFermions.exists_retract_map_marked`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction FarTopology.Fusion Limits
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {MD : MonoidalBicategory D}

/-- A 1-morphism, carried along two equivalences and back. -/
theorem nonempty_iso_conj {x y x' y' : D} {g : x ⟶ x'} {f : x' ⟶ x} {g' : y ⟶ y'}
    {f' : y' ⟶ y} (e : g ≫ f ≅ 𝟙 x) (e' : g' ≫ f' ≅ 𝟙 y) (u : x ⟶ y) :
    Nonempty (u ≅ g ≫ (f ≫ u ≫ g') ≫ f') :=
  ⟨(λ_ _).symm ≪≫ whiskerRightIso e.symm u ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ e'.symm ≪⊗≫
    Iso.refl _⟩

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear ℂ (a ⟶ b)]
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)]

/-- **The images of the centre are dense in the marked objects.** -/
theorem exists_retract_map_marked {S : FiniteSupergroup.{0}} (hS : S.IsFermionic)
    (hZ : HasPointParticles ℂ MZ S) (hD : IsFusionTwoCategory ℂ MD) {K : CentralHomomorphism Br MD}
    (hK : K.IsDrinfeldCentre) (hKl : K.toPseudofunctor.IsLinear ℂ) {Γ : Type} [Group Γ] [Finite Γ]
    {R : Γ → D} (hs : ∀ g, Simple (𝟙 (R g)))
    (hR : ∀ X : D, Simple (𝟙 X) → ∃ g, Nonempty (Bicategory.Equivalence X (R g)))
    (h₁ : ∃ e : MD.tensorUnit.unit ⟶ R 1, Bicategory.IsEquivalence e)
    (p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (a * b)) (hp : ∀ a b, Bicategory.IsEquivalence (p a b))
    {U : CentreUnit MD} {s : (unitBraided U).obj ⟶ (unitBraided U).obj} [Simple s]
    (hs₀ : IsEmpty (s ≅ 𝟙 _))
    (hs₁ : ∀ t : (unitBraided U).obj ⟶ (unitBraided U).obj, Simple t →
      Nonempty (t ≅ 𝟙 _) ∨ Nonempty (t ≅ s))
    {μ : s ≫ s ≅ 𝟙 (unitBraided U).obj} {m : ∀ z, (marked μ).Mark (K.obj z)}
    (hm : (marked μ).Lifts K m) (hm' : ∀ z, IsMarkOf (K.halfBraiding z).squares (m z).1)
    {a b : Z} (u : hm.central.obj a ⟶ hm.central.obj b) :
    ∃ f : a ⟶ b, Nonempty (Retract u (hm.central.map f)) := by
  have := hD.isLinear.toLocallyLinear
  -- the centre of a connected fusion 2-category
  obtain ⟨M, _, _, _, _, A, _, hM, hA, ⟨F⟩, _, hE, hconn⟩ :=
    exists_connected_dual_of_freeRetraction hD
  have L := centreLaws_of_isFusionTwoCategory hE
  let _ := preadditiveHalfBraided hE.isLinear
  let _ := linearHalfBraided hE.isLinear
  have := locallyLinear_halfBraided hE.isLinear
  obtain ⟨x₀, hx₀⟩ := hA.1
  obtain ⟨-, -, K', hK', hl⟩ :=
    (isLinearDrinfeldCentre_dual_iff hD hE hM F hx₀).2 (L.isLinearDrinfeldCentre hE.isLinear)
  obtain ⟨m₀, hm₀, hm₁⟩ := exists_lifts_marked μ K'
  -- its images are dense
  have key {a' b'} (u' : hm₀.central.obj a' ⟶ hm₀.central.obj b') :
      ∃ f : a' ⟶ b', Nonempty (Retract u' (hm₀.central.map f)) := by
    have hP := isFusionTwoCategory_marked μ hD fun X hX => exists_inverse_of_group hR h₁ p hp hX
    have hl' : hm₀.central.toPseudofunctor.IsLinear ℂ :=
      ⟨fun a b => ⟨Restriction.Cell.ext (hl.additive a b).map_add⟩,
        fun a b => ⟨fun η r => Restriction.Cell.ext ((hl.linear a b).map_smul η r)⟩⟩
    have h0 {X Y : HalfBraided (LinearModuleEnd.monoidal ℂ A)} {f : X ⟶ Y} :
        IsZero f ↔ IsZero (TwoHalfBraiding.Hom.hom f) := by
      rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
      exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
    obtain ⟨v, t, ht, ht', ⟨r⟩⟩ := exists_simple_retract_map hS hZ hD K.toMonoidalHomomorphism hKl
    obtain ⟨v', t', ht, ht', ⟨r'⟩⟩ := exists_simple_retract_map_of_isDrinfeldCentre
      (centreLaws_of_isFusionTwoCategory hD) hK hK' ht ht' r
    have hss X Y := isFiniteSemisimple_halfBraided hE hconn (X := X) (Y := Y)
    have hadj {X Y} (f : X ⟶ Y) := hasAdjoints_halfBraided hE hconn f
    refine exists_retract_map hss hadj hP hm₀.central.toMonoidalHomomorphism hl'
      (fun X hX => exists_hom_to_marked_image hD hK' hs hR h₁ p hp hs₀ hs₁ hm₀ hm₁ hX)
      (exists_retract_map_of_unit hss hadj (fun ε r hε h => ?_)
        (fun b => nonempty_doubleBraiding_unit_iso L.braided b) hP hm₀.central hl'
        (fun u => commutesWith_marked hm₀ hD hs₁ hm₁ u) fun q => ?_) u'
    · obtain ⟨w, hw⟩ := exists_hom_of_transparent hE hconn L ε r (fun h => hε (h0.2 h)) h
      exact ⟨w, fun h => hw (h0.1 h)⟩
    · obtain ⟨v, ⟨r⟩⟩ := exists_retract_map_unit hs₁ (hss _ _)
        (hD.isFiniteSemisimpleTwoCategory.isFiniteSemisimple _ _) hl ht ht' r'
        (Restriction.Hom.hom q)
      exact ⟨v, ⟨⟨r.i⟩, ⟨r.r⟩, Restriction.Cell.ext r.retract⟩⟩
  -- equivalences of half-braided objects carry this to the given centre
  have hX (c : Z) : ∃ (c' : HalfBraided (LinearModuleEnd.monoidal ℂ A))
      (f : (toHalfBraided K').obj c' ⟶ (toHalfBraided K).obj c)
      (g : (toHalfBraided K).obj c ⟶ (toHalfBraided K').obj c'), Nonempty (g ≫ f ≅ 𝟙 _) := by
    obtain ⟨c', f, e, he⟩ := hK'.exists_equivalence (K.obj c) (K.halfBraiding c)
    obtain ⟨g, -, ε⟩ := isEquivalence_of_below (X := (toHalfBraided K').obj c')
      (Y := (toHalfBraided K).obj c) f (he ▸ ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩)
    exact ⟨c', f, g, ε⟩
  obtain ⟨a', f, g, ⟨ε⟩⟩ := hX a
  obtain ⟨b', f', g', ⟨ε'⟩⟩ := hX b
  let u₀ := Restriction.Hom.hom u
  obtain ⟨v, ⟨r⟩⟩ := key (a' := a') (b' := b')
    ⟨TwoHalfBraiding.Hom.hom f ≫ u₀ ≫ TwoHalfBraiding.Hom.hom g',
      (marked μ).comp_mem ((hm₁ a').cellsCommute (hm' a) (TwoHalfBraiding.Hom.natural f))
        ((marked μ).comp_mem u.mem
          ((hm' b).cellsCommute (hm₁ b') (TwoHalfBraiding.Hom.natural g')))⟩
  obtain ⟨i⟩ := nonempty_iso_conj (isoVal ε) (isoVal ε') u₀
  obtain ⟨v, ⟨r⟩⟩ := exists_retract_map_of_hom hK (g ≫ (toHalfBraided K').map v ≫ f')
    ((Retract.ofIso i).trans (((r.map (Restriction.homForget _ _)).map (postcomp _ _)).map
      (precomp _ (TwoHalfBraiding.Hom.hom g))))
  exact ⟨v, ⟨⟨r.i⟩, ⟨r.r⟩, Restriction.Cell.ext r.retract⟩⟩

end FurtherProofs.EmergentFermions
