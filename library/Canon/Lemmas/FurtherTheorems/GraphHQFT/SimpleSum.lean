/-
Sums over the isomorphism classes of the simple objects of one degree.
-/
import Canon.Lemmas.DefectTQFT.GModular.KirbyColour
import Canon.Lemmas.TensorCat.VecG.CharacterPivotal
import Canon.Lemmas.TensorCat.VecG.RepresentativeFamily

/-!
# Sums over the simple objects of one degree

* `FurtherTheorems.GraphHQFT.finsum_simple_eq_sum`: a sum over the isomorphism classes of the simple
  objects of one degree is a sum over a representative family.
* `FurtherTheorems.GraphHQFT.finsum_simple_gradingOfHom`: for `Vec_G^ω`, graded along a surjection and
  with the pivotal structure of a character, a sum of a function of the left and the right dimension
  is a sum over the kernel.
-/

namespace FurtherTheorems.GraphHQFT

open CategoryTheory MonoidalCategory PivotalCategoryB TensorCat

universe w w' v u

/-- A sum over the isomorphism classes of the simple objects of degree `g`, of a function that is
the same on isomorphic objects, is the sum over a representative family. -/
theorem finsum_simple_eq_sum {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] {γ : Grading G C} {g : G}
    {n : ℕ} {I : Fin n → C} (hI : γ.IsRepresentativeSimples k g I) {M : Type*} [AddCommMonoid M]
    (d : C → M) (hd : ∀ X Y : C, Nonempty (X ≅ Y) → d X = d Y) :
    ∑ᶠ c ∈ Quotient.mk (isIsomorphicSetoid C) '' {i | γ.component g i ∧ IsSimpleObject k i},
      d c.out = ∑ i, d (I i) :=
  (finsum_mem_image_quotient_out (P := fun i => γ.component g i ∧ IsSimpleObject k i)
    (fun i => ⟨hI.mem i, hI.end_scalar i⟩)
    (fun _ _ h => DefectTQFT.KirbyColour.eq_of_iso hI h.some)
    (fun _ h => DefectTQFT.KirbyColour.exists_iso_member hI h.1 h.2) d hd).trans
    (finsum_eq_sum_of_fintype _)

/-- In `Vec_G^ω`, graded along a surjection `φ` and with the pivotal structure of a character `χ`,
the simple objects of degree `1` are the lines of the elements of the kernel, and the left and the
right dimension of such a line are `χ⁻¹` and `χ`. -/
theorem finsum_simple_gradingOfHom {k : Type u} [Field k] {G : Type v} [Group G] [Finite G]
    {ω : groupCohomology.mulCocycles₃ G kˣ} {Z : Type w} [Group Z] (χ : G →* kˣ) {φ : G →* Z}
    (hφ : Function.Surjective φ) {M : Type*} [AddCommMonoid M] (f : k → k → M) :
    letI := VecG.characterPivotal (ω := ω) χ
    ∑ᶠ c ∈ Quotient.mk (isIsomorphicSetoid (VecG k ω)) ''
        {i | (VecG.gradingOfHom (ω := ω) φ).component 1 i ∧ IsSimpleObject k i},
      f (endScalar k (leftTrace (𝟙 c.out))) (endScalar k (rightTrace (𝟙 c.out))) =
        ∑ᶠ g : φ.ker, f ((χ g)⁻¹ : kˣ) (χ g) := by
  let _ := VecG.characterPivotal (ω := ω) χ
  let e : {g : G // φ g = 1} ≃ Fin (Nat.card φ.ker) := Finite.equivFin φ.ker
  have h0 : 𝟙 (𝟙_ (VecG k ω)) ≠ 0 := VecG.id_single_ne_zero 1
  refine (finsum_simple_eq_sum (VecG.isRepresentativeSimples_fibre φ hφ 1 e)
    (fun X => f (endScalar k (leftTrace (𝟙 X))) (endScalar k (rightTrace (𝟙 X)))) ?_).trans ?_
  · rintro X Y ⟨e⟩
    rw [← e.hom_inv_id, leftTrace_comp_comm, rightTrace_comp_comm, e.inv_hom_id]
  · rw [← finsum_eq_sum_of_fintype]
    refine finsum_eq_of_bijective e.symm e.symm.bijective fun i => ?_
    rw [VecG.characterPivotal_leftTrace_id_single, VecG.characterPivotal_rightTrace_id_single,
      endScalar_smul_id k h0, endScalar_smul_id k h0]

end FurtherTheorems.GraphHQFT
