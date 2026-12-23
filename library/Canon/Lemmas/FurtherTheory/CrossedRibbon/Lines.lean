import Canon.Lemmas.DefectTQFT.GModular.KirbyColour
import Canon.Lemmas.TensorCat.PointedSkelCrossed
import Canon.Lemmas.TensorCat.PointedSkelPivotal
import Canon.TensorCat.FusionGraded
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The lines of a group as a fusion graded category

The skeletal category `TensorCat.PointedSkel k A` of the one-dimensional spaces labelled by a group
`A` has no direct sums.

* `FurtherTheory.isRepresentativeSet_lines`: graded along a surjection with finite kernel it is
  represented by the lines of the fibres.
* `FurtherTheory.isFusionGraded_lines_iff`: this is the only case in which it is fusion graded.
-/

universe w w' u

namespace FurtherTheory

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

variable {k : Type w} [Field k] {A : Type u} [Group A] {G : Type w'} [Group G] {d : A →* G}

/-- The fibres of a homomorphism with finite kernel are finite. -/
theorem finite_fibre [Finite d.ker] (g : G) : Finite {a : A // d a = g} := by
  rcases isEmpty_or_nonempty {a : A // d a = g} with h | ⟨⟨b, hb⟩⟩
  · infer_instance
  · refine Finite.of_injective (β := d.ker)
      (fun a => ⟨b⁻¹ * a.1, by simp [MonoidHom.mem_ker, hb, a.2]⟩) fun a a' h => Subtype.ext ?_
    simpa using congrArg Subtype.val h

omit [Group A] in
/-- The endomorphisms of a line are exactly the scalars. -/
theorem bijective_algebraMap_end_line (X : PointedSkel k A) :
    Function.Bijective (algebraMap k (End X)) := by
  have h : ∀ r : k, (algebraMap k (End X) r : X ⟶ X).1 = r := fun r => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (PointedSkel.smul_val r (𝟙 X)).trans (mul_one r)
  exact ⟨fun r s hrs => by rw [← h r, hrs, h s], fun f => ⟨f.1, PointedSkel.hom_ext (h _)⟩⟩

/-- Graded along a surjection with finite kernel, the lines are represented by those of the
fibres. -/
theorem isRepresentativeSet_lines [Finite d.ker] (hd : Function.Surjective d) :
    (PointedSkel.grading k d).IsRepresentativeSet k (fun g => Nat.card {a : A // d a = g})
      fun g i => ⟨(haveI := finite_fibre (d := d) g
        (Finite.equivFin {a : A // d a = g}).symm i).1⟩ := by
  have := fun g => finite_fibre (d := d) g
  refine Grading.isRepresentativeSet_of_components (fun g => ?_) ?_ (fun g i => ?_)
    (fun g i => bijective_algebraMap_end_line _) (fun g i j hij f => ?_) fun g X hX => ?_
  · obtain ⟨a, ha⟩ := hd g
    exact Nat.card_pos_iff.2 ⟨⟨⟨a, ha⟩⟩, inferInstance⟩
  · refine ⟨Finite.equivFin {a : A // d a = 1} ⟨1, map_one d⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    rfl
  · exact ((Finite.equivFin {a : A // d a = g}).symm i).2
  · exact PointedSkel.hom_ext (PointedSkel.val_eq_zero f fun h =>
      hij ((Finite.equivFin {a : A // d a = g}).symm.injective (Subtype.ext h)))
  · refine ⟨1, fun _ => Finite.equivFin {a : A // d a = g} ⟨X.as, hX⟩,
      (limitBiconeOfUnique _).bicone, ⟨(limitBiconeOfUnique _).isBilimit⟩,
      ⟨PointedSkel.scalarIso ?_ 1⟩⟩
    change X.as = ((Finite.equivFin {a : A // d a = g}).symm
      (Finite.equivFin {a : A // d a = g} ⟨X.as, hX⟩)).1
    rw [Equiv.symm_apply_apply]

/-- The members of a representative family of lines are numbered by the fibre. -/
theorem exists_equiv_fibre_lines {g : G} {n : ℕ} {I : Fin n → PointedSkel k A}
    (hI : (PointedSkel.grading k d).IsRepresentativeSimples k g I) :
    ∃ e : Fin n ≃ {a : A // d a = g}, ∀ i, (I i).as = (e i).1 := by
  refine ⟨Equiv.ofBijective (fun i => ⟨(I i).as, hI.mem i⟩) ⟨fun i j h => ?_, fun a => ?_⟩,
    fun _ => rfl⟩
  · exact DefectTQFT.KirbyColour.eq_of_iso hI
      (PointedSkel.scalarIso (congrArg Subtype.val h) 1)
  · obtain ⟨i, ⟨e⟩⟩ := DefectTQFT.KirbyColour.exists_iso_member hI (X := ⟨a.1⟩) a.2
      (bijective_algebraMap_end_line _)
    refine ⟨i, Subtype.ext ?_⟩
    by_contra h
    have h0 : e.hom.1 = 0 := PointedSkel.val_eq_zero e.hom (Ne.symm h)
    have h1 := congrArg Subtype.val e.hom_inv_id
    rw [PointedSkel.comp_val, h0, PointedSkel.id_val] at h1
    simp at h1

/-- **The lines of a group graded along a homomorphism are fusion graded exactly when it is
surjective with finite kernel.** -/
theorem isFusionGraded_lines_iff [PivotalCategoryB (PointedSkel k A)] :
    IsFusionGraded k (PointedSkel.grading k d) ↔ Function.Surjective d ∧ Finite d.ker := by
  constructor
  · intro h
    obtain ⟨n, I, hI⟩ := h.exists_representativeSet
    refine ⟨fun g => ⟨_, hI.mem g ⟨0, hI.nonempty g⟩⟩, ?_⟩
    obtain ⟨e, -⟩ := exists_equiv_fibre_lines (hI.isRepresentativeSimples 1)
    exact Finite.of_equiv _ e
  · rintro ⟨hd, hk⟩
    exact isFusionGraded_of_isRepresentativeSet inferInstance (isRepresentativeSet_lines hd)

/-- The trace of an automorphism of a line is not zero. -/
theorem scalarTrace_iso_line_ne_zero [PivotalCategoryB (PointedSkel k A)] {X : PointedSkel k A}
    (f : X ≅ X) : PivotalCategoryB.scalarTrace k f.hom ≠ 0 := by
  have h1 : f.hom.1 * f.inv.1 = 1 :=
    (PointedSkel.comp_val _ _).symm.trans (congrArg Subtype.val f.hom_inv_id)
  have h2 : PivotalCategoryB.leftTrace f.hom =
      ((PivotalCategoryB.pivotalIso X).inv.1 * f.hom.1) • 𝟙 (𝟙_ (PointedSkel k A)) :=
    PointedSkel.hom_ext (by simp [PointedSkel.leftTrace_val])
  rw [PivotalCategoryB.scalarTrace, h2, endScalar_smul_id k (PointedSkel.id_ne_zero _)]
  exact mul_ne_zero (right_ne_zero_of_mul_eq_one (PointedSkel.pivotalIso_hom_val_mul_inv_val X))
    (left_ne_zero_of_mul_eq_one h1)

end FurtherTheory
