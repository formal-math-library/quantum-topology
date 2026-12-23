/-
A simple object whose conjugation fixes the 2-morphisms between images of the centre.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Invertible
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.PermutedCopies
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.SimpleCover

/-!
# Simple objects that fix the 2-morphisms between images

Let the simple objects of a fusion 2-category be `R g` for the elements `g` of a finite group, with
`R g ⊗ R h ≃ R (g h)`. If conjugation by a simple object fixes all 2-morphisms between the images of
endomorphisms of the unit of the Drinfeld centre, the object lies in the component of the unit
(`FurtherProofs.EmergentFermions.exists_hom_unit_of_related`): the copies of the identity in the
sum that the group permutes are fixed.
-/

universe w₀ w₁ w v₁ v u₁ u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion Limits
open HigherFusion.Reduction (nonempty_pointRetraction_trans)

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {k : Type w₀} [Field k]
  [IsAlgClosed k] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] {Z : Type u₁}
  [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z} {Br : BraidedMonoidalBicategory
    MZ.toTensorAssociator MZ.pentagonator MZ.associahedron MZ.tensorUnit MZ.twoUnitors}

/-- A simple object at which all 2-morphisms between images are compatible receives a nonzero
1-morphism from the unit. -/
theorem exists_hom_unit_of_related (hD : IsFusionTwoCategory k MD) {K : CentralHomomorphism Br MD}
    (hK : K.IsDrinfeldCentre) {Γ : Type} [Group Γ] [Finite Γ] {R : Γ → D}
    (hR : ∀ g, Simple (𝟙 (R g)))
    (hR' : ∀ X : D, Simple (𝟙 X) → ∃ g, Nonempty (Bicategory.Equivalence X (R g)))
    (h₁ : ∃ e : MD.tensorUnit.unit ⟶ R 1, Bicategory.IsEquivalence e)
    (p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (a * b)) (hp : ∀ a b, Bicategory.IsEquivalence (p a b))
    {X : D} (hX : Simple (𝟙 X)) (h : ∀ {f g : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit}
      (φ : K.map f ⟶ K.map g), Related (K.cell f) (K.cell g) X φ φ) :
    ∃ x : MD.tensorUnit.unit ⟶ X, ¬ IsZero x := by
  have := hD.isLinear.toLocallyLinear
  have hM := hD.isFiniteSemisimpleTwoCategory
  obtain ⟨N, hN, hN₁, hN₂⟩ := exists_subgroup_of_components hD hR p hp
  let _ : Fintype (Γ ⧸ N) := Fintype.ofFinite _
  obtain ⟨t, ι, π, h₀, h₀', -, hι⟩ := exists_permuted_unit hD hK (exists_cover_of_simple hM hR') p
    hp (QuotientGroup.mk' N) (fun x hx => QuotientGroup.eq.2 (hN₁ x hx)) MZ.tensorUnit.unit
  obtain ⟨g, ⟨E⟩⟩ := hR' X hX
  obtain ⟨e, he⟩ := h₁
  have hE := nonempty_pointRetraction_of_isEquivalence (f := E.hom) ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩
  have hinv {m : Γ} (hm : m = 1) {T : D} {P : T ⟶ R m} (hP : Bicategory.IsEquivalence P) :
      Equivalent D MD.tensorUnit.unit T := by
    subst hm
    obtain ⟨l, ⟨u⟩, ⟨v⟩⟩ := hP
    exact ⟨e ≫ l, he.comp ⟨P, ⟨v.symm⟩, ⟨u.symm⟩⟩⟩
  have hu : Bicategory.IsEquivalence ((K.halfBraiding MZ.tensorUnit.unit).braid.app (R g)) := by
    obtain ⟨l, hl⟩ := (K.halfBraiding MZ.tensorUnit.unit).isEquivalence (R g)
    exact hl ▸ ⟨l.inv, ⟨l.unit⟩, ⟨l.counit⟩⟩
  have hιg : ι 1 = ι (1 * QuotientGroup.mk' N g) :=
    (existsUnique_related (K.cell (𝟙 _)) (K.cell t) (hinv (mul_inv_cancel g) (hp _ _))
      (hinv (inv_mul_cancel g) (hp _ _)) hu (ι 1)).unique
      ((h (ι 1)).of_pointRetraction (K.cell_natural _) (K.cell_natural _) hE.1.some) (hι g 1)
  have hK₁ : ¬ IsZero (K.map (𝟙 MZ.tensorUnit.unit)) := fun h => by
    have := hD.simple_unit
    have : Simple (𝟙 (K.obj MZ.tensorUnit.unit)) := Reduction.simple_id_of_equivalent
      ⟨K.ι.inv, K.ι.hom, ⟨K.ι.counit.symm⟩, ⟨K.ι.unit.symm⟩⟩
    exact Simple.not_isZero _ (h.of_iso (K.mapId _).symm)
  have hg : QuotientGroup.mk' N g = 1 := by
    by_contra hg
    refine hK₁ ((IsZero.iff_id_eq_zero _).2 ?_)
    rw [← h₀ 1, hιg, h₀' _ _ (by rwa [one_mul])]
  obtain ⟨r⟩ := hN₂ (g := 1) (h := g) (by simpa using (QuotientGroup.eq_one_iff g).1 hg)
  obtain ⟨r₁⟩ := (nonempty_pointRetraction_of_isEquivalence he).1
  obtain ⟨r₂⟩ := nonempty_pointRetraction_trans r hE.2.some
  obtain ⟨r₃⟩ := nonempty_pointRetraction_trans r₁ r₂
  exact ⟨r₃.point, (not_isZero_of_pointRetraction k r₃ (Simple.not_isZero _)).2⟩

end FurtherProofs.EmergentFermions
