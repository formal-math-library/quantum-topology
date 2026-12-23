/-
The images of the Drinfeld centre of a fusion 2-category without line operators are dense.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.DenseImages

/-!
# Dense images of the centre

Let the unit of a fusion 2-category have no simple endomorphism but the identity. Then its simple
objects form a finite group, and the centre meets all of them. So the images of the centre cover
all objects, and every 1-morphism between images is a retract of an image.

* `HigherFusion.CentreNondegenerate.exists_simple_group`: the group of simple objects.
* `HigherFusion.CentreNondegenerate.exists_dense`: the images are dense.
-/

universe w₀ w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory FarTopology.Fusion Limits FurtherProofs.EmergentFermions
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.CentreNondegenerate

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {MD : MonoidalBicategory D} {k : Type w₀} [Field k]
  [IsAlgClosed k] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]

/-- If the unit has no simple endomorphism but the identity, the simple objects form a finite group
under the tensor product. -/
theorem exists_simple_group (hD : IsFusionTwoCategory k MD)
    (hΩ : ∀ s : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit, Simple s → Nonempty (s ≅ 𝟙 _)) :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Finite Γ) (R : Γ → D), (∀ g, Simple (𝟙 (R g))) ∧
      (∀ X : D, Simple (𝟙 X) → ∃ g, Nonempty (Bicategory.Equivalence X (R g))) ∧
      (∃ e : MD.tensorUnit.unit ⟶ R 1, Bicategory.IsEquivalence e) ∧
      ∃ p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (a * b),
        ∀ a b, Bicategory.IsEquivalence (p a b) := by
  have := hD.isLinear.toLocallyLinear
  obtain ⟨Γ, _, _, R, hs, -, hR, hmul, e, he⟩ := exists_group_simpleClasses hD hΩ
  let σ : Shrink.{0} Γ ≃* Γ := Shrink.mulEquiv
  have hmul' (a b : Shrink.{0} Γ) :
      Equivalent D (MD.tensorObj (R (σ a)) (R (σ b))) (R (σ (a * b))) := by
    rw [map_mul]
    exact hmul _ _
  choose p hp using hmul'
  refine ⟨Shrink.{0} Γ, inferInstance, inferInstance, fun g => R (σ g), fun g => hs _,
    fun X hX => ?_, ?_, p, hp⟩
  · obtain ⟨g, f, f', ⟨η⟩, ⟨ε⟩⟩ := hR X hX
    refine ⟨σ.symm g, ?_⟩
    beta_reduce
    rw [σ.apply_symm_apply]
    exact ⟨.mkOfAdjointifyCounit η ε⟩
  · beta_reduce
    rw [map_one]
    exact ⟨e, he⟩

variable [CharZero k] {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

/-- **The images of the centre are dense**: they cover all objects, and every 1-morphism between
images is a retract of an image. -/
theorem exists_dense (hD : IsFusionTwoCategory k MD)
    (hΩ : ∀ s : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit, Simple s → Nonempty (s ≅ 𝟙 _))
    {K : CentralHomomorphism Br MD} (hK : K.IsDrinfeldCentre) :
    (∀ z : D, ∃ c : ObjectCover K.obj z, ∑ i, c.part i = 𝟙 (𝟙 z)) ∧
      ∀ {a b : Z} (u : K.obj a ⟶ K.obj b), ∃ f : a ⟶ b, Nonempty (Retract u (K.map f)) := by
  have := hD.isLinear.toLocallyLinear
  have hM₀ := hD.isFiniteSemisimpleTwoCategory
  obtain ⟨Γ, _, _, R, hs, hR, h₁, p, hp⟩ := exists_simple_group hD hΩ
  have hRc := exists_cover_of_simple hM₀ hR
  -- the centre of a connected fusion 2-category
  obtain ⟨M, _, _, _, _, A, _, hM, hA, ⟨F⟩, _, hE, hconn⟩ :=
    Reduction.exists_connected_dual_of_freeRetraction hD
  have L := centreLaws_of_isFusionTwoCategory hE
  let _ := preadditiveHalfBraided hE.isLinear
  let _ := linearHalfBraided hE.isLinear
  have := locallyLinear_halfBraided hE.isLinear
  obtain ⟨x₀, hx₀⟩ := hA.1
  obtain ⟨-, -, K', hK', hl⟩ :=
    (isLinearDrinfeldCentre_dual_iff hD hE hM F hx₀).2 (L.isLinearDrinfeldCentre hE.isLinear)
  have hmeet (g : Γ) := exists_hom_centre_of_connected hE hconn L hD hK' hl hRc hs h₁ p hp g
  have h0 {X Y : HalfBraided (LinearModuleEnd.monoidal k A)} {f : X ⟶ Y} :
      IsZero f ↔ IsZero (TwoHalfBraiding.Hom.hom f) := by
    rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
    exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
  have hss X Y := isFiniteSemisimple_halfBraided hE hconn (X := X) (Y := Y)
  have hadj {X Y} (f : X ⟶ Y) := hasAdjoints_halfBraided hE hconn f
  have key {a' b'} (u' : K'.obj a' ⟶ K'.obj b') :
      ∃ f : a' ⟶ b', Nonempty (Retract u' (K'.map f)) := by
    refine exists_retract_map hss hadj hD K'.toMonoidalHomomorphism hl (fun X hX => ?_)
      (exists_retract_map_of_unit hss hadj (fun ε r hε h => ?_)
        (fun b => nonempty_doubleBraiding_unit_iso L.braided b) hD K' hl
        (fun u => FurtherProofs.EmergentFermions.CommutesWith.of_simple hD fun p hp =>
          FurtherProofs.EmergentFermions.CommutesWith.id_unit.of_iso (hΩ p hp).some.symm)
        fun q => ?_) u'
    · obtain ⟨g, ⟨e⟩⟩ := hR X hX
      obtain ⟨b, x, hx⟩ := hmeet g
      exact ⟨b, e.hom ≫ x, fun h => hx (isZero_of_isEquivalence_comp k
        ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩ h)⟩
    · obtain ⟨w, hw⟩ := exists_hom_of_transparent hE hconn L ε r (fun h => hε (h0.2 h)) h
      exact ⟨w, fun h => hw (h0.1 h)⟩
    · have := (hss L.monoidal.tensorUnit.unit L.monoidal.tensorUnit.unit).1
      have := (hM₀.isFiniteSemisimple (K'.obj L.monoidal.tensorUnit.unit)
        (K'.obj L.monoidal.tensorUnit.unit)).1
      have := hl.additive L.monoidal.tensorUnit.unit L.monoidal.tensorUnit.unit
      refine exists_retract_obj_of_simple (K'.mapFunctor _ _) (fun S hS => ?_) q
      obtain ⟨e⟩ := hΩ _ ((simple_conj K'.ι).1.2 hS)
      obtain ⟨i⟩ := (simple_conj K'.ι).2 (𝟙 _)
        ⟨e ≪≫ K'.ι.unit ≪≫ whiskerLeftIso K'.ι.hom (λ_ _).symm⟩
      let r : K'.map (𝟙 L.monoidal.tensorUnit.unit) ≅ S := K'.mapId _ ≪≫ i.symm
      exact ⟨𝟙 _, r.hom, fun h => Simple.not_isZero S ((IsZero.iff_id_eq_zero S).2
        (r.inv_hom_id.symm.trans ((congrArg (r.inv ≫ ·) h).trans comp_zero)))⟩
  -- equivalences of half-braided objects carry this to the given centre
  have hX (c : Z) : ∃ (c' : HalfBraided (LinearModuleEnd.monoidal k A))
      (f : (toHalfBraided K').obj c' ⟶ (toHalfBraided K).obj c)
      (g : (toHalfBraided K).obj c ⟶ (toHalfBraided K').obj c'), Nonempty (g ≫ f ≅ 𝟙 _) := by
    obtain ⟨c', f, e, he⟩ := hK'.exists_equivalence (K.obj c) (K.halfBraiding c)
    obtain ⟨g, -, ε⟩ := isEquivalence_of_below (X := (toHalfBraided K').obj c')
      (Y := (toHalfBraided K).obj c) f (he ▸ ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩)
    exact ⟨c', f, g, ε⟩
  refine ⟨exists_cover_of_meets hM₀ hRc hs fun g => ?_, fun {a b} u => ?_⟩
  · obtain ⟨b', x, hx⟩ := hmeet g
    obtain ⟨b, f, e, he⟩ := hK.exists_equivalence (K'.obj b') (K'.halfBraiding b')
    exact ⟨b, x ≫ e.inv, fun h => hx (isZero_of_comp_isEquivalence k
      ⟨e.hom, ⟨e.counit.symm⟩, ⟨e.unit.symm⟩⟩ h)⟩
  · obtain ⟨a', f, g, ⟨ε⟩⟩ := hX a
    obtain ⟨b', f', g', ⟨ε'⟩⟩ := hX b
    obtain ⟨v, ⟨r⟩⟩ := key (a' := a') (b' := b')
      (TwoHalfBraiding.Hom.hom f ≫ u ≫ TwoHalfBraiding.Hom.hom g')
    obtain ⟨i⟩ := nonempty_iso_conj (isoVal ε) (isoVal ε') u
    exact exists_retract_map_of_hom hK (g ≫ (toHalfBraided K').map v ≫ f')
      ((Retract.ofIso i).trans ((r.map (postcomp _ _)).map
        (precomp _ (TwoHalfBraiding.Hom.hom g))))

end HigherFusion.CentreNondegenerate
