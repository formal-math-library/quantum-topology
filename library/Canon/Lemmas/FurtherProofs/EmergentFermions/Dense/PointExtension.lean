/-
Pseudofunctors extend from objects that meet all simple ones.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.ReadingSplitting
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.SimpleCover
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.SimpleExtension
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.MeetingCover

/-!
# Extension of pseudofunctors from objects that meet the simple ones

Let given objects of a finite semisimple 2-category have a nonzero 1-morphism to each simple object.
Then they cover every object, and every object has a covered reading in any finite semisimple
2-category to which the given objects are mapped. So linear pseudofunctors extend from them.

## Main results

* `FurtherProofs.EmergentFermions.exists_cover_of_points`: the given objects cover.
* `FurtherProofs.EmergentFermions.exists_covered_of_cover`: covered objects have covered readings.
* `FurtherProofs.EmergentFermions.exists_pseudofunctor_of_meets`: the extension.
-/

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory Limits HigherFusion
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : D, Preadditive (a ⟶ b)] {k : Type w} [Field k]
  [∀ a b : M, Linear k (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k M]
  [LocallyLinear k D] (hM : IsFiniteSemisimpleTwoCategory M k)
  (hD : IsFiniteSemisimpleTwoCategory D k)

include hM

/-- Objects with a nonzero 1-morphism to each simple object cover every object. -/
theorem exists_cover_of_points [IsAlgClosed k] {ι : Type u₃} {R : ι → M}
    (hR : ∀ X : M, Simple (𝟙 X) → ∃ (i : ι) (x : R i ⟶ X), ¬ IsZero x) (X : M) :
    ∃ c : ObjectCover R X, ∑ i, c.part i = 𝟙 (𝟙 X) := by
  have := hM.hasFiniteDirectSums
  refine exists_cover_of_meets hM (R := fun Y : {Y : M // Simple (𝟙 Y)} => Y.1)
    (exists_cover_of_simple hM fun Y hY => ⟨⟨Y, hY⟩, ⟨Bicategory.Equivalence.id Y⟩⟩)
    Subtype.property (fun Y => ?_) X
  obtain ⟨i, x, hx⟩ := hR Y.1 Y.2
  obtain ⟨⟨y, ⟨adj⟩⟩, -⟩ := hM.hasAdjoints x
  exact ⟨i, y, fun hy => counit_ne_zero (k := k) adj hx ((isZero_comp_of_left hy x).eq_of_src _ _)⟩

include hD

/-- **Objects that the given objects cover have covered readings.** -/
theorem exists_covered_of_cover {ι : Type u₃} {R : ι → M} {K : ObjectFunctor R D}
    (hK : ∀ i j, (K.map i j).Additive) {X : M} (c : ObjectCover R X)
    (hc : ∑ i, c.part i = 𝟙 (𝟙 X)) : ∃ P : Reading K, P.IsCovered ∧ P.obj = X := by
  have := hM.hasFiniteDirectSums
  have := hD.hasFiniteDirectSums
  obtain ⟨S⟩ := FamilyDirectSum.exists_of_hasFiniteDirectSums M c.index fun i => R (c.obj i)
  obtain ⟨x, y, ⟨r⟩⟩ := c.exists_retract_directSum hc S
  obtain ⟨P, d, ⟨e⟩, hd, hd', -⟩ := Reading.exists_covered hK S
  obtain ⟨⟨z, ⟨adj⟩⟩, -⟩ := hM.hasAdjoints (e.inv ≫ x)
  let i : y ≫ x ≅ (y ≫ e.hom) ≫ e.inv ≫ x := whiskerLeftIso y ((λ_ x).symm ≪≫
    whiskerRightIso e.unit x ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm
  obtain ⟨s, hs⟩ := exists_section_of_retract adj (r.trans (Retract.ofIso i))
  exact Reading.exists_covered_of_adjunction k d hd hd' hK
    (fun a b => (hD.isFiniteSemisimple a b).1.toIsIdempotentComplete) hD.separableMonadsSplit adj hs

/-- **Pseudofunctors extend from objects that meet all simple ones.** -/
theorem exists_pseudofunctor_of_meets [IsAlgClosed k] {B : Type u₃} [Bicategory.{w₃, v₃} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] (H : B ⥤ᵖ M)
    [∀ a b : B, (H.mapFunctor a b).IsEquivalence] (hH : H.LocallyLinear k) (K : B ⥤ᵖ D)
    (hK : K.LocallyLinear k)
    (hall : ∀ X : M, Simple (𝟙 X) → ∃ (b : B) (x : H.obj b ⟶ X), ¬ IsZero x) :
    ∃ (G : M ⥤ᵖ D) (τ : K ⟶ H.comp G), G.LocallyLinear k ∧
      ∀ b, Bicategory.IsEquivalence (τ.app b) :=
  exists_pseudofunctor_of_covered hD H hH K hK fun O hO _ X => by
    obtain ⟨c, hc⟩ := exists_cover_of_points hM hall X
    obtain ⟨P, hP, rfl⟩ := exists_covered_of_cover hM hD hO c hc
    exact ⟨P, hP, ⟨Bicategory.Equivalence.id _⟩⟩

end FurtherProofs.EmergentFermions

end
