import Canon.Lemmas.CharacterVariety.GroupSkein
import Canon.Lemmas.Links3.CharacterVariety.BrumfielHilden
import Mathlib.RingTheory.Congruence.Basic

/-!
# Classes of the elements of the algebra of Brumfiel and Hilden

The class `[g]` of an element of a group in its skein algebra depends only on the element of the
algebra of Brumfiel and Hilden that `g` gives.

## Main result

* `Skein.BrumfielHilden.exists_skeinClass`
-/

namespace Skein.BrumfielHilden

open CharacterVariety GroupSkeinAlgebra

variable (R : Type*) [CommRing R] {G : Type*} [Group G]

/-- The product rule for a factor in the middle. -/
private theorem skein_middle (a b h : G) :
    GroupSkeinAlgebra.of R (a * h * b) + GroupSkeinAlgebra.of R (a * h⁻¹ * b) =
      GroupSkeinAlgebra.of R h * GroupSkeinAlgebra.of R (b * a) := by
  rw [of_mul_of, mul_assoc, of_mul_comm a, mul_assoc a, of_mul_comm a, mul_assoc, mul_assoc,
    ← of_inv (h⁻¹ * _), _root_.mul_inv_rev, inv_inv, of_mul_comm _ h]

/-- The linear extension of the classes `[g]` to the group algebra. -/
private noncomputable def skeinClass : MonoidAlgebra R G →ₗ[R] GroupSkeinAlgebra R G :=
  Finsupp.linearCombination R (GroupSkeinAlgebra.of R) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

private theorem skeinClass_single (g : G) (r : R) :
    skeinClass R (MonoidAlgebra.single g r) = r • GroupSkeinAlgebra.of R g := by
  simp [skeinClass]

private theorem skeinClass_rel {x y : MonoidAlgebra R G} (h : brumfielHildenRel R G x y)
    (u v : MonoidAlgebra R G) : skeinClass R (u * x * v) = skeinClass R (u * y * v) := by
  obtain ⟨g, h, rfl, rfl⟩ := h
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp only [zero_mul]
  | add u u' hu hu' => simp only [add_mul, map_add, hu, hu']
  | single a r =>
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp only [mul_zero]
    | add v v' hv hv' => rw [mul_add _ v, mul_add _ v, map_add, map_add, hv, hv']
    | single b s =>
      have h1 := skein_middle R (a * g) b h
      have h2 := skein_middle R a (g * b) h
      rw [mul_assoc g, of_mul_comm g, mul_assoc b, ← h1] at h2
      simp only [mul_assoc] at h2
      simp only [MonoidAlgebra.of_apply, mul_add, add_mul, MonoidAlgebra.single_mul_single, map_add,
        skeinClass_single, mul_one, ← smul_add, mul_assoc, h2]

/-- The classes `[g]` of the elements of a group extend to a linear map from the algebra of Brumfiel
and Hilden to the skein algebra. -/
theorem exists_skeinClass : ∃ θ : BrumfielHilden R G →ₗ[R] GroupSkeinAlgebra R G,
    ∀ g, θ (of R G g) = GroupSkeinAlgebra.of R g := by
  let c : RingCon (MonoidAlgebra R G) :=
    { r := fun x y => ∀ u v, skeinClass R (u * x * v) = skeinClass R (u * y * v)
      iseqv := ⟨fun _ _ _ => rfl, fun h u v => (h u v).symm, fun h h' u v => (h u v).trans (h' u v)⟩
      add' := fun h h' u v => by simp only [mul_add, add_mul, map_add, h u v, h' u v]
      mul' := fun {x y z w} h h' u v => by
        have h1 := h u (z * v)
        have h2 := h' (u * y) v
        simp only [mul_assoc] at h1 h2 ⊢
        rw [h1, h2] }
  let τ : c.Quotient →ₗ[R] GroupSkeinAlgebra R G :=
    { toFun := Quotient.lift (skeinClass R) fun x y h => by simpa using h 1 1
      map_add' := Quotient.ind₂ fun _ _ => map_add _ _ _
      map_smul' := fun r => Quotient.ind fun _ => map_smul _ r _ }
  refine ⟨τ ∘ₗ (RingQuot.liftAlgHom R (s := brumfielHildenRel R G)
    ⟨c.mkₐ R, fun _ _ h => Quotient.sound (skeinClass_rel R h)⟩).toLinearMap, fun g => ?_⟩
  refine (congrArg τ (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _)).trans ?_
  exact (skeinClass_single R g 1).trans (one_smul _ _)

end Skein.BrumfielHilden
