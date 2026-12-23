import Canon.Lemmas.InfinityCat.Operators.SectionColour
import Canon.Lemmas.LanglandsTheory.RankOne.CyclicPicard.Classes

/-!
# Invertible connective complexes and the Picard group

Over a discrete algebra the invertible connective complexes up to isomorphism in the homotopy
category are the elements of the Picard group of the algebra.

## Main definitions and results

* `LanglandsTheory.RankOne.CyclicPicard.HasClass X c`: the object `X` is the invertible complex of
  the class `c`.
* `LanglandsTheory.RankOne.CyclicPicard.HasClass.nonempty_iso_iff`: classes tell objects apart.
* `LanglandsTheory.RankOne.CyclicPicard.exists_hasClass_of_iso_tensor`: invertible objects have
  classes, inverse objects inverse ones.
-/

universe u

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.Operators DerivedGeometry
open DerivedGeometry.PerfectStacks
open scoped TensorProduct

noncomputable section

namespace LanglandsTheory.RankOne.CyclicPicard

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}


/-- The object is a complex that is locally the unit, with the class `c`. -/
def HasClass (X : HomotopyMod R) (c : CommRing.Pic R.1.zeroHomology) : Prop :=
  ∃ Q : SemifreeModule R.1.obj, Nonempty (X ≅ moduleColour R Q) ∧ IsLocallyUnit Q ∧
    Nonempty (Q.toDGModule.homology 0 ≃ₗ[R.1.zeroHomology] c)

variable (hR : ∀ n ≠ 0, R.1.obj.deg n = ⊥) {X Y : HomotopyMod R}
  {c d : CommRing.Pic (CommDGAlgCat.zeroHomology R.1)}

theorem HasClass.of_iso (h : HasClass X c) (i : Y ≅ X) : HasClass Y c := by
  obtain ⟨Q, ⟨j⟩, hQ, e⟩ := h
  exact ⟨Q, ⟨i ≪≫ j⟩, hQ, e⟩

include hR in
/-- Classes tell objects apart. -/
theorem HasClass.nonempty_iso_iff (h : HasClass X c) (h' : HasClass Y d) :
    Nonempty (X ≅ Y) ↔ c = d := by
  obtain ⟨P, ⟨i⟩, hP, ⟨eP⟩⟩ := h
  obtain ⟨Q, ⟨j⟩, hQ, ⟨eQ⟩⟩ := h'
  refine ⟨fun ⟨a⟩ => CommRing.Pic.ext_iff.2 ?_, fun hcd => ?_⟩
  · let b := i.symm ≪≫ a ≪≫ j
    obtain ⟨f, hf⟩ := exists_chainColourHom_eq b.hom
    obtain ⟨g, hg⟩ := exists_chainColourHom_eq b.inv
    have h₁ : (homologyHom g).comp (homologyHom f) = LinearMap.id := by
      rw [← homologyHom_comp, ← homologyHom_id]
      exact homologyHom_eq_of_colour_eq (by
        rw [chainColourHom_comp, hf, hg, Iso.hom_inv_id, chainColourHom_id])
    have h₂ : (homologyHom f).comp (homologyHom g) = LinearMap.id := by
      rw [← homologyHom_comp, ← homologyHom_id]
      exact homologyHom_eq_of_colour_eq (by
        rw [chainColourHom_comp, hf, hg, Iso.inv_hom_id, chainColourHom_id])
    exact ⟨eP.symm ≪≫ₗ LinearEquiv.ofLinearMap (homologyHom f) (homologyHom g) h₂ h₁ ≪≫ₗ eQ⟩
  · subst hcd
    obtain ⟨b⟩ := nonempty_iso_of_homology_equiv (fun n hn => hP.homologyVanishes hR hn)
      (fun n hn => hQ.homologyVanishes hR hn) (eP ≪≫ₗ eQ.symm)
    exact ⟨i ≪≫ b ≪≫ j.symm⟩

include hR in
/-- The class of a tensor product is the product of the classes. -/
theorem HasClass.tensor (h : HasClass X c) (h' : HasClass Y d) : HasClass (X ⊗ Y) (c * d) := by
  obtain ⟨P, ⟨i⟩, hP, ⟨eP⟩⟩ := h
  obtain ⟨Q, ⟨j⟩, hQ, ⟨eQ⟩⟩ := h'
  obtain ⟨e⟩ := nonempty_homology_pairTensor_equiv hR hP hQ
  refine ⟨pairTensor P Q, ⟨tensorIso i j ≪≫ (pairTensorIso P Q).symm⟩, hP.pairTensor hR hQ, ?_⟩
  rw [CommRing.Pic.mul_eq_tensor]
  exact ⟨e.symm ≪≫ₗ TensorProduct.congr eP eQ ≪≫ₗ (CommRing.Pic.mk.linearEquiv R.1.zeroHomology
      _).symm⟩

include hR in
/-- The unit has the trivial class. -/
theorem hasClass_unit : HasClass (𝟙_ (HomotopyMod R)) 1 := by
  have : Module.Invertible R.1.zeroHomology ((unitComplex R).toDGModule.homology 0) :=
    .congr (unitValue hR)
  obtain ⟨j⟩ := nonempty_unit_iso (R := R)
  refine ⟨unitComplex R, ⟨j.symm⟩,
    isLocallyUnit_of_invertible hR (fun _ hn => homologyVanishes_unitComplex hR hn), ?_⟩
  rw [← CommRing.Pic.mk_self]
  exact ⟨(unitValue hR).symm ≪≫ₗ (CommRing.Pic.mk.linearEquiv R.1.zeroHomology
      R.1.zeroHomology).symm⟩

include hR in
/-- The class of a power is the power of the class. -/
theorem HasClass.linePower (h : HasClass X c) :
    ∀ n : ℕ, HasClass (DerivedGeometry.PerfectStacks.linePower X n) (c ^ n)
  | 0 => (pow_zero c).symm ▸ hasClass_unit hR
  | n + 1 => (pow_succ' c n).symm ▸ h.tensor hR (HasClass.linePower h n)

include hR in
/-- Every class is that of a connective complex. -/
theorem exists_hasClass (c : CommRing.Pic R.1.zeroHomology) :
    ∃ Q : SemifreeModule R.1.obj, (∀ m < 0, Q.toDGModule.HomologyVanishes m) ∧
      HasClass (moduleColour R Q) c := by
  obtain ⟨Q, hQ, ⟨e⟩⟩ := exists_semifree_of_zeroHomologyModule (IsSemifree.deg_eq_bot R.2) c
  have : Module.Invertible R.1.zeroHomology (Q.toDGModule.homology 0) := .congr e.symm
  exact ⟨Q, fun m hm => hQ m hm.ne, Q, ⟨Iso.refl _⟩, isLocallyUnit_of_invertible hR hQ, ⟨e⟩⟩

include hR in
/-- Mutually inverse connective objects have mutually inverse classes. -/
theorem exists_hasClass_of_iso_tensor {P Q : SemifreeModule R.1.obj}
    (hP : ∀ m < 0, P.toDGModule.HomologyVanishes m)
    (hQ : ∀ m < 0, Q.toDGModule.HomologyVanishes m) (i : X ≅ moduleColour R P)
    (j : Y ≅ moduleColour R Q) (φ : X ⊗ Y ≅ 𝟙_ (HomotopyMod R)) :
    ∃ c, HasClass X c ∧ HasClass Y c⁻¹ := by
  obtain ⟨u⟩ := nonempty_unit_iso (R := R)
  let ψ : moduleColour R P ⊗ moduleColour R Q ≅ moduleColour R (unitComplex R) :=
    tensorIso i.symm j.symm ≪≫ φ ≪≫ u.symm
  have hP' := isLocallyUnit_of_iso_tensor hR hP hQ ψ
  have hQ' := isLocallyUnit_of_iso_tensor hR hQ hP (β_ _ _ ≪≫ ψ)
  have := hP'.invertible_homology hR
  have := hQ'.invertible_homology hR
  have hc : HasClass X (CommRing.Pic.mk R.1.zeroHomology (P.toDGModule.homology 0)) :=
    ⟨P, ⟨i⟩, hP', ⟨(CommRing.Pic.mk.linearEquiv R.1.zeroHomology _).symm⟩⟩
  have hd : HasClass Y (CommRing.Pic.mk R.1.zeroHomology (Q.toDGModule.homology 0)) :=
    ⟨Q, ⟨j⟩, hQ', ⟨(CommRing.Pic.mk.linearEquiv R.1.zeroHomology _).symm⟩⟩
  have h := ((hc.tensor hR hd).nonempty_iso_iff hR (hasClass_unit hR)).1 ⟨φ⟩
  exact ⟨_, hc, (eq_inv_of_mul_eq_one_right h).symm ▸ hd⟩

end LanglandsTheory.RankOne.CyclicPicard

end
