import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Loci cut out by equations and an open condition

In an affine scheme, the points at which given functions vanish and which lie in a given open set
are those of a scheme, an open subscheme of a closed subscheme.

* `AlgebraicGeometry.exists_mono_locus`: the morphisms into such a locus are the morphisms that
  satisfy the equations and land in the open set.
* `AlgebraicGeometry.isRepresentable_of_locus`: a functor whose elements are these morphisms is
  representable.
-/

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

/-- Equations `s` and an open set `U` of an affine scheme cut out a subscheme: a morphism factors
through it, in one way, when it satisfies the equations and lands in `U`. -/
theorem exists_mono_locus {X : Scheme.{u}} [IsAffine X] (s : Set Γ(X, ⊤)) (U : X.Opens) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X), Mono i ∧ LocallyOfFiniteType i ∧ ∀ (T : Scheme.{u}) (x : T ⟶ X),
      (∃ g : T ⟶ Z, g ≫ i = x) ↔ (∀ f ∈ s, x.appTop f = 0) ∧ ∀ t, x t ∈ U := by
  let J := Scheme.IdealSheafData.ofIdealTop (Ideal.span s)
  have hJ (T : Scheme.{u}) (x : T ⟶ X) : J ≤ x.ker ↔ ∀ f ∈ s, x.appTop f = 0 := by
    rw [Scheme.ker_of_isAffine]
    exact (map_le_map_iff Scheme.IdealSheafData.equivOfIsAffine.symm).trans Ideal.span_le
  refine ⟨(J.subschemeι ⁻¹ᵁ U).toScheme, (J.subschemeι ⁻¹ᵁ U).ι ≫ J.subschemeι, inferInstance,
    inferInstance, fun T x => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨g, rfl⟩
    refine ⟨(hJ _ _).1 ?_, fun t => (g t).2⟩
    rw [← Category.assoc]
    exact J.ker_subschemeι.symm.le.trans (Scheme.Hom.le_ker_comp _ _)
  · have hx : J.subschemeι.ker ≤ x.ker := J.ker_subschemeι.le.trans ((hJ _ _).2 h.1)
    have hf := IsClosedImmersion.lift_fac J.subschemeι x hx
    have hr : Set.range (IsClosedImmersion.lift J.subschemeι x hx) ⊆
        Set.range (J.subschemeι ⁻¹ᵁ U).ι := by
      rintro _ ⟨t, rfl⟩
      rw [Scheme.Opens.range_ι]
      change J.subschemeι (IsClosedImmersion.lift J.subschemeι x hx t) ∈ U
      rw [← Scheme.Hom.comp_apply, hf]
      exact h.2 t
    exact ⟨IsOpenImmersion.lift _ _ hr, by rw [IsOpenImmersion.lift_fac_assoc, hf]⟩

/-- A functor on schemes is representable when its elements are the points of an affine scheme that
satisfy given equations and lie in a given open set. -/
theorem isRepresentable_of_locus {F : Scheme.{u}ᵒᵖ ⥤ Type u} {X : Scheme.{u}} [IsAffine X]
    (s : Set Γ(X, ⊤)) (U : X.Opens) (j : F ⟶ yoneda.obj X)
    (hj : ∀ S : Scheme.{u}, Function.Injective (j.app (op S)))
    (h : ∀ (S : Scheme.{u}) (x : S ⟶ X), (∃ q, j.app (op S) q = x) ↔
      (∀ f ∈ s, x.appTop f = 0) ∧ ∀ t, x t ∈ U) : F.IsRepresentable := by
  obtain ⟨Z, i, _, -, hi⟩ := exists_mono_locus s U
  have key (S : Scheme.{u}) (g : S ⟶ Z) : ∃ q, j.app (op S) q = g ≫ i :=
    (h S _).2 ((hi S _).1 ⟨g, rfl⟩)
  choose q hq using key
  refine ⟨Z, ⟨⟨fun {S} => .ofBijective (q S) ⟨fun g g' hg => ?_, fun p => ?_⟩,
    fun {S S'} f g => ?_⟩⟩⟩
  · rw [← cancel_mono i, ← hq, ← hq, hg]
  · obtain ⟨g, hg⟩ := (hi S _).2 ((h S _).1 ⟨p, rfl⟩)
    exact ⟨g, hj S ((hq S g).trans hg)⟩
  · refine hj S ((hq S _).trans ?_)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (j.naturality f.op) (q S' g)).symm
    change (f ≫ g) ≫ i = f ≫ j.app (op S') (q S' g)
    rw [hq, Category.assoc]

end AlgebraicGeometry
