import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Retracts
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.TransparentSummand

/-!
# 1-morphisms from the image of the unit are retracts of images

Let `K : Z → P` be a central homomorphism along which all 1-morphisms from the image of the unit
commute with the endomorphisms of the unit. Such a 1-morphism `u : K 1 → K b` makes the
endomorphisms of the unit transparent along the simple summands `ε` of the identity of `b` that it
meets, so `ε` is met by a 1-morphism `w : 1 → b`. By an adjoint `m` of `w ≫ ε`, the 1-morphism
`u ≫ K ε` is a retract of `(u ≫ K m) ≫ K (w ≫ ε)`, and `u ≫ K m` is an endomorphism of the image of
the unit.

## Main results

* `FurtherProofs.EmergentFermions.exists_retract_map_of_unit`
-/

universe w₀ w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Limits HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {P : Type u₂} [Bicategory.{w₂, v₂} P] {MP : MonoidalBicategory P}
  {k : Type w₀} [Field k]
  [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)] [LocallyLinear k Z]
  [∀ a b : P, Preadditive (a ⟶ b)] [∀ a b : P, Linear k (a ⟶ b)]

/-- Every 1-morphism from the image of the unit is a retract of an image. -/
theorem exists_retract_map_of_unit (hZ : ∀ a b : Z, Linear.IsFiniteSemisimple k (a ⟶ b))
    (hadj : ∀ {a b : Z} (f : a ⟶ b), HasAdjoints f)
    (hcomp : ∀ {b : Z} (ε : b ⟶ b), Retract ε (𝟙 b) → ¬ IsZero ε →
      (∀ f, ∃ η : (doubleBraiding Br.braiding).app (MZ.tensorUnit.unit, b) ≅ 𝟙 _,
        HigherFusion.CommutesWith (doubleBraiding Br.braiding) η η (f ×ₘ ε)) →
      ∃ w : MZ.tensorUnit.unit ⟶ b, ¬ IsZero (w ≫ ε))
    (hη : ∀ b, Nonempty ((doubleBraiding Br.braiding).app (MZ.tensorUnit.unit, b) ≅ 𝟙 _))
    (hP : IsFusionTwoCategory k MP) (K : CentralHomomorphism Br MP)
    (hK : K.toPseudofunctor.IsLinear k)
    (hcomm : ∀ {b : Z} (u : K.obj MZ.tensorUnit.unit ⟶ K.obj b), CommutesWith ⊤
      (K.halfBraiding MZ.tensorUnit.unit).squares (K.halfBraiding b).squares u)
    (hdom : ∀ p : K.obj MZ.tensorUnit.unit ⟶ K.obj MZ.tensorUnit.unit,
      ∃ v : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit, Nonempty (Retract p (K.map v)))
    {b : Z} (u : K.obj MZ.tensorUnit.unit ⟶ K.obj b) :
    ∃ f : MZ.tensorUnit.unit ⟶ b, Nonempty (Retract u (K.map f)) := by
  let I := MZ.tensorUnit.unit
  have := hP.isLinear.toLocallyLinear
  have hP' := hP.isFiniteSemisimpleTwoCategory
  have := (hZ I b).1
  have := (hZ b b).1
  have := (hP'.isFiniteSemisimple (K.obj I) (K.obj b)).1
  have := hK.additive I b
  have := hK.additive b b
  refine exists_retract_obj_of_simple (K.mapFunctor I b) (fun u hu => ?_) u
  have := precomp_additive k (K.obj b) u
  -- a simple summand of the identity that the 1-morphism meets
  obtain ⟨ε, hε, r, hε'⟩ := exists_simple_retract_obj (K.mapFunctor b b ⋙ precomp (K.obj b) u)
    (X := 𝟙 b) fun h => Simple.not_isZero u
      (h.of_iso ((ρ_ u).symm ≪≫ whiskerLeftIso u (K.mapId b).symm))
  obtain ⟨w, hw⟩ := hcomp ε r (fun h => Simple.not_isZero ε h) fun f =>
    transparent_of_hom hZ hadj hP K hK ε r (hη b) hε' (hcomm u) f
  obtain ⟨⟨m, ⟨adj⟩⟩, -⟩ := hadj (w ≫ ε)
  -- it is a retract of a composite through the unit
  obtain ⟨s, hs⟩ := exists_section_of_simple (counit_comp_r_ne_zero (k := k) r hw adj)
  obtain ⟨v, ⟨q⟩⟩ := hdom (u ≫ K.map m)
  let R₁ : Retract (u ≫ K.map ε) (K.map (v ≫ w ≫ ε)) :=
    ((Retract.mk s _ hs).map (K.mapFunctor b b ⋙ precomp (K.obj b) u)).trans <|
      (Retract.ofIso (whiskerLeftIso u (K.mapComp m (w ≫ ε)) ≪≫ (α_ _ _ _).symm)).trans <|
      (q.map (postcomp (K.obj I) (K.map (w ≫ ε)))).trans <|
      Retract.ofIso (K.mapComp v (w ≫ ε)).symm
  let R₂ : Retract (u ≫ K.map ε) u :=
    (r.map (K.mapFunctor b b ⋙ precomp (K.obj b) u)).trans <|
      Retract.ofIso (whiskerLeftIso u (K.mapId b) ≪≫ ρ_ u)
  refine ⟨v ≫ w ≫ ε, R₁.r ≫ R₂.i, fun h => hε' ((IsZero.iff_id_eq_zero (u ≫ K.map ε)).2 ?_)⟩
  have h : R₁.r ≫ R₂.i = 0 := h
  calc 𝟙 (u ≫ K.map ε) = R₁.i ≫ (R₁.r ≫ R₂.i) ≫ R₂.r := by simp
    _ = 0 := by rw [h, zero_comp, comp_zero]

end FurtherProofs.EmergentFermions
