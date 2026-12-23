import Canon.Lemmas.TambaraYamagami.ModelGrading
import Canon.Lemmas.TensorCat.GradingDual
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.TensorCat.GFusion

/-!
# Tambara–Yamagami categories as graded fusion categories

With the spherical structure of a square root `δ` of `|A|` the category `TY(A, χ, τ)`, graded by
the group with two elements, is a graded fusion category whose simple objects have dimension `1`
in degree `1` and `δ` in the other degree.

* `FurtherTheory.TambaraYamagami.isRepresentativeSet_simples`: the labels give a representative set
  of simple objects.
* `FurtherTheory.TambaraYamagami.exists_isGFusion`: the graded fusion category and the dimensions.
-/

universe u v

namespace FurtherTheory.TambaraYamagami

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open _root_.TambaraYamagami

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] [Fintype A] [DecidableEq A]

variable (A) in
/-- The number of labels of a degree. -/
def rank (g : Multiplicative (ZMod 2)) : ℕ :=
  Fintype.card {s : Option A // degree s = g}

/-- The numbering of the labels of a degree. -/
noncomputable def label (g : Multiplicative (ZMod 2)) (i : Fin (rank A g)) : Option A :=
  ((Fintype.equivFin {s : Option A // degree s = g}).symm i).1

omit [CommGroup A] [DecidableEq A] in
theorem degree_label (g : Multiplicative (ZMod 2)) (i : Fin (rank A g)) :
    degree (label g i) = g :=
  ((Fintype.equivFin {s : Option A // degree s = g}).symm i).2

omit [CommGroup A] [DecidableEq A] in
theorem label_injective (g : Multiplicative (ZMod 2)) :
    Function.Injective (label (A := A) g) :=
  Subtype.val_injective.comp (Equiv.injective _)

omit [CommGroup A] [DecidableEq A] in
theorem exists_label {g : Multiplicative (ZMod 2)} {s : Option A} (hs : degree s = g) :
    ∃ i, label g i = s :=
  ⟨Fintype.equivFin {s : Option A // degree s = g} ⟨s, hs⟩, by simp [label]⟩

/-- The simple objects of a degree. -/
noncomputable def simples (d : Datum k A) (g : Multiplicative (ZMod 2)) (i : Fin (rank A g)) :
    (TY d).1 :=
  (realization d).X (label g i)

/-- The endomorphisms of the object of a label are exactly the scalars. -/
theorem bijective_algebraMap_end_X (d : Datum k A) (s : Option A) :
    Function.Bijective (algebraMap k (End ((realization d).X s))) := by
  refine ⟨fun c c' h => ?_, fun f => ⟨(realization d).coeff s f, ?_⟩⟩
  · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
    have h' := congrArg ((realization d).coeff s) h
    rwa [End.one_def, (realization d).coeff_smul_id, (realization d).coeff_smul_id] at h'
  · rw [Algebra.algebraMap_eq_smul_one, End.one_def, ← (realization d).eq_coeff_smul s f]

/-- The objects of the labels are a representative set of simple objects. -/
theorem isRepresentativeSet_simples (d : Datum k A) :
    (grading d).IsRepresentativeSet k (rank A) (simples d) where
  nonempty g := by
    obtain ⟨s, hs⟩ : ∃ s : Option A, degree s = g := by
      rcases (by decide : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1) g with
        rfl | rfl
      · exact ⟨some 1, rfl⟩
      · exact ⟨none, rfl⟩
    obtain ⟨i, -⟩ := exists_label hs
    exact i.pos
  unit_mem := by
    obtain ⟨i, hi⟩ := exists_label (A := A) (s := some 1) rfl
    exact ⟨i, congrArg (realization d).X hi⟩
  mem g i := (grading_component_X_iff d _ g).2 (degree_label g i)
  end_scalar g i := bijective_algebraMap_end_X d _
  eq_zero := by
    rintro ⟨g, i⟩ ⟨h, j⟩ hne f
    refine (realization d).hom_eq_zero _ _ (fun e : label g i = label h j => hne ?_) f
    obtain rfl : g = h := by rw [← degree_label g i, ← degree_label h j, e]
    exact congrArg (Sigma.mk g) (label_injective g e)
  exists_decomposition X := by
    obtain ⟨n, c, b, hb, e⟩ := (realization_generates d).exists_bicone _ X
    choose t ht using fun a => show ∃ t : Σ g, Fin (rank A g), c a = label t.1 t.2 from
      (exists_label (A := A) (s := c a) rfl).elim fun i hi => ⟨⟨_, i⟩, hi.symm⟩
    obtain rfl : c = fun a => label (t a).1 (t a).2 := funext ht
    exact ⟨n, t, b, hb, e⟩

/-- **A graded fusion category that is not pointed.**  For every square root `δ` of `|A|` there is
a spherical structure that makes `TY(A, χ, τ)` a graded fusion category in which the simple
objects have dimension `1` in degree `1` and `δ` in the other degree. -/
theorem exists_isGFusion (d : Datum k A) (δ : k) (hδ : δ ^ 2 = (Fintype.card A : k)) :
    ∃ (_ : RightRigidCategory (TY d).1) (_ : PivotalCategoryB (TY d).1)
      (_ : IsAdditiveSpherical k (TY d).1), (grading d).IsGFusion k ∧
        ∀ g i, PivotalCategoryB.scalarDim k (simples d g i) = if g = 1 then 1 else δ := by
  obtain ⟨r, p, hs, h1, h2⟩ := exists_isSpherical_dim_TY d δ hδ
  have hF := isFusion d
  refine ⟨r, p, ⟨hF.unit_end, hF.finite_hom⟩,
    ⟨inferInstance, (grading d).dual_mem, inferInstance, _, _, isRepresentativeSet_simples d⟩,
    fun g i => ?_⟩
  have h0 : 𝟙 (𝟙_ (TY d).1) ≠ 0 := Grading.id_ne_zero_of_end_bijective hF.unit_end
  have key : ∀ s, PivotalCategoryB.scalarDim k ((realization d).X s) =
      if degree s = 1 then 1 else δ := by
    rintro (_ | a)
    · rw [PivotalCategoryB.scalarDim, h2, endScalar_smul_id k h0]
      exact (if_neg ofAdd_one_ne_one).symm
    · rw [PivotalCategoryB.scalarDim, h1, endScalar_id k h0]
      exact (if_pos rfl).symm
  exact (key _).trans (by rw [degree_label])

end FurtherTheory.TambaraYamagami
