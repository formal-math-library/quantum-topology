/-
The direct sums of simple objects of one degree form a grading.
-/
import Canon.Lemmas.TensorCat.WeaklyIntegralGrading
import Canon.Published2.GradedFusion.Component
import Canon.TensorCat.FusionGrading

/-!
# The decomposition of a fusion category defined by the degrees of its simple objects

* `Published2.GradedFusion.component_ofSimpleClassDegree`,
  `Published2.GradedFusion.exists_grading`: a grading of a fusion category in the sense of
  degrees has a decomposition whose component of degree `g` consists of the direct sums of
  simple objects of degree `g`.
-/

universe w w' v u

namespace Published2.GradedFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]

include k in
/-- In a fusion category a simple object with a non-zero morphism to an object is a direct
summand of it. -/
private theorem nonempty_retract {Z W : C} [Simple Z] {f : Z ⟶ W} (hf : f ≠ 0) :
    Nonempty (Retract Z W) := by
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k W
  obtain ⟨i, hi⟩ : ∃ i, f ≫ e.hom ≫ b.π i ≠ 0 := by
    by_contra! h
    refine hf ((cancel_mono e.hom).1 ?_)
    rw [zero_comp, ← Category.comp_id (f ≫ e.hom), ← IsBilimit.total hb, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [← Category.assoc, Category.assoc f, h i, zero_comp]
  have := hS i
  have := isIso_of_hom_simple hi
  exact ⟨⟨f, e.hom ≫ b.π i ≫ inv (f ≫ e.hom ≫ b.π i), by
    rw [← Category.assoc, ← Category.assoc, Category.assoc f, IsIso.hom_inv_id]⟩⟩

/-- In a grading of a fusion category in the sense of degrees, the degree is multiplicative on the
classes with a non-zero fusion multiplicity. -/
theorem deg_eq_mul_of_fusionCoeff (γ : FusionGrading k G C) (x y z : SimpleClass C)
    (h : fusionCoeff k x.out y.out z.out ≠ 0) : γ.deg z = γ.deg x * γ.deg y := by
  have := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h)
  obtain ⟨f, hf⟩ := exists_ne (0 : z.out ⟶ x.out ⊗ y.out)
  simpa only [SimpleClass.mk_out] using
    γ.deg_eq_mul x.out y.out z.out (nonempty_retract (k := k) hf)

/-- In the decomposition by the simple constituents, the component of degree `g` consists of the
direct sums of finitely many simple objects of degree `g`. -/
theorem component_ofSimpleClassDegree (γ : FusionGrading k G C) :
    (Grading.ofSimpleClassDegree k γ.deg (deg_eq_mul_of_fusionCoeff γ)).component =
      component γ := by
  let δ := Grading.ofSimpleClassDegree k γ.deg (deg_eq_mul_of_fusionCoeff γ)
  have hs (g : G) (X : C) [Simple X] : δ.component g X ↔ γ.deg (SimpleClass.mk X) = g := by
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
    have h := ofSimpleClasses_out_iff k {a | γ.deg a = g} (SimpleClass.mk X)
    exact ⟨fun h' ↦ h.1 (δ.of_iso e.symm h'), fun h' ↦ δ.of_iso e (h.2 h')⟩
  refine funext fun g ↦ funext fun X ↦ propext ⟨fun h ↦ ?_, ?_⟩
  · have := IsLocallyFinite.hasKernels k C
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k X
    refine ⟨n, S, b, ⟨hb⟩, ⟨e⟩, fun i ↦ ⟨hS i, ?_⟩⟩
    have := hS i
    exact (hs g (S i)).1 (δ.of_retract (b.ι i ≫ e.inv) (e.hom ≫ b.π i) (by simp) h)
  · rintro ⟨n, S, b, ⟨hb⟩, ⟨e⟩, hS⟩
    refine δ.of_iso e.symm (δ.biproduct_mem g b hb fun i ↦ ?_)
    obtain ⟨_, hi⟩ := hS i
    exact (hs g (S i)).2 hi

/-- A grading of a fusion category in the sense of degrees has a decomposition whose component
of degree `g` consists of the direct sums of finitely many simple objects of degree `g`. -/
theorem exists_grading (γ : FusionGrading k G C) :
    ∃ δ : Grading G C, δ.component = component γ :=
  ⟨_, component_ofSimpleClassDegree γ⟩

end Published2.GradedFusion
