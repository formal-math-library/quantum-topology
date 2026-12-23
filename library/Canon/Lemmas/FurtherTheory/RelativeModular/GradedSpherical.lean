/-
Degrees for the simple objects of a relative spherical category over the trivial group.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.SphericalBasicData

/-!
# Degrees for the simple objects

A relative spherical category over the trivial group whose simple objects are given degrees in an
abelian group, so that the degrees are a grading, is relative spherical over that group, with all
degrees generic and the same modified dimension.

* `FurtherTheory.GradedSpherical.mem_of_ne_zero`: a simple object with a non-zero morphism from an
  object of degree `g` has degree `g`.
* `FurtherTheory.GradedSpherical.isRelativeSpherical`: the category over the larger group.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory RelativeModular ModifiedTrace

universe w₁ w v u

namespace FurtherTheory.GradedSpherical

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C}

/-- A simple object with a non-zero morphism from an object of degree `g` has degree `g`. -/
theorem mem_of_ne_zero (h𝒞 : IsGrading 𝒞) (hdeg : ∀ V : C, IsSimple k V → ∃ g, 𝒞 g V) {g : G}
    {V W : C} (hV : 𝒞 g V) (hW : IsSimple k W) {f : V ⟶ W} (hf : f ≠ 0) : 𝒞 g W := by
  obtain ⟨g', hg'⟩ := hdeg W hW
  by_cases h : g = g'
  · exact h ▸ hg'
  · exact (hf (h𝒞.eq_zero_of_ne hV hg' h f)).elim

variable [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] {d : C → k}

/-- Degrees for the simple objects of a relative spherical category over the trivial group. -/
theorem isRelativeSpherical
    (h : IsAmbidextrousSpherical k (fun _ : PUnit.{1} => (⊤ : ObjectProperty C)) ∅ d)
    (h𝒞 : IsGrading 𝒞) (hdeg : ∀ V : C, IsSimple k V → ∃ g, 𝒞 g V) :
    IsAmbidextrousSpherical k 𝒞 ∅ d := by
  have hgen {V : C} (hV : IsGenericSimple k 𝒞 ∅ V) :
      IsGenericSimple k (fun _ : PUnit.{1} => (⊤ : ObjectProperty C)) ∅ V :=
    ⟨hV.1, ⟨⟩, Set.notMem_empty _, trivial⟩
  refine .of_ambidextrous h.unit_simple ⟨by simp, fun s => ?_⟩ h𝒞 ?_ (fun g _ V hV => ?_)
    (fun g _ V W _ _ => h.generic_hom_eq_zero ⟨⟩ (Set.notMem_empty _) V W trivial trivial)
    (fun g _ => ?_) (fun V hV => h.dim_ne_zero V (hgen hV))
    (fun V hV => h.dim_rightDual V (hgen hV))
    fun V W hV hW => h.ambidextrous V W (hgen hV) (hgen hW)
  · simp only [Set.vadd_set_empty, Set.iUnion_empty]
    exact Set.empty_ne_univ
  · obtain ⟨g, hg⟩ := hdeg _ h.unit_simple
    have hgg := mem_of_ne_zero h𝒞 hdeg (h𝒞.tensor_mem hg hg) h.unit_simple
      (f := (λ_ (𝟙_ C)).hom) fun h0 => h.unit_simple.id_ne_zero
        (by rw [← (λ_ (𝟙_ C)).inv_hom_id, h0, comp_zero])
    by_cases h0 : g + g = g
    · rwa [add_eq_left.1 h0] at hg
    · exact (h.unit_simple.id_ne_zero (h𝒞.eq_zero_of_ne hgg hg h0 _)).elim
  · obtain ⟨n, W, b, rfl, hl, hW⟩ := h.generic_semisimple ⟨⟩ (Set.notMem_empty _) V trivial
    exact ⟨n, W, b, rfl, hl, fun i => ⟨mem_of_ne_zero h𝒞 hdeg hV (hW i).2 (f := b.π i)
      fun h0 => (hW i).2.id_ne_zero (by rw [← bicone_ι_π_self b i, h0, comp_zero]), (hW i).2⟩⟩
  · obtain ⟨n, S, -, hS⟩ := h.generic_finite ⟨⟩ (Set.notMem_empty _)
    exact ⟨n, S, fun V _ => hS V trivial⟩

end FurtherTheory.GradedSpherical
