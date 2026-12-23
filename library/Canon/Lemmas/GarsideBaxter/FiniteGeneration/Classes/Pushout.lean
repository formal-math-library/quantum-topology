import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Prod

/-!
# Pushing a short exact sequence of modules out along a map of its first term

The pushed out sequence is short exact and its class is the composite of the class with the map.

## Main statements

* `GarsideBaxter.FiniteGeneration.exists_pushout`: the pushed out sequence, with the map to it and
  the relation of the classes.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits

namespace GarsideBaxter.FiniteGeneration

variable {B : Type u} [Ring B] {W J Z W' : ModuleCat.{u} B} {f : W ⟶ J} {g : J ⟶ Z}
  {w : f ≫ g = 0}

/-- **Pushout of a short exact sequence** along `θ : W ⟶ W'`. -/
theorem exists_pushout (h : (ShortComplex.mk f g w).ShortExact) (θ : W ⟶ W') :
    ∃ (J' : ModuleCat.{u} B) (f' : W' ⟶ J') (g' : J' ⟶ Z) (q : J ⟶ J') (w' : f' ≫ g' = 0)
      (h' : (ShortComplex.mk f' g' w').ShortExact),
      f ≫ q = θ ≫ f' ∧ q ≫ g' = g ∧
        h.extClass.comp (Ext.mk₀ θ) (add_zero 1) = h'.extClass := by
  let R : Submodule B (W' × J) := LinearMap.range ((-θ.hom).prod f.hom)
  have hgf : ∀ x, g (f x) = 0 := fun x => ConcreteCategory.congr_hom w x
  have hR : R ≤ LinearMap.ker (g.hom.comp (LinearMap.snd B W' J)) := by
    rintro _ ⟨x, rfl⟩
    exact hgf x
  let f' : W' ⟶ ModuleCat.of B ((W' × J) ⧸ R) :=
    ModuleCat.ofHom (R.mkQ.comp (LinearMap.inl B W' J))
  let g' : ModuleCat.of B ((W' × J) ⧸ R) ⟶ Z := ModuleCat.ofHom (R.liftQ _ hR)
  let q : J ⟶ ModuleCat.of B ((W' × J) ⧸ R) :=
    ModuleCat.ofHom (R.mkQ.comp (LinearMap.inr B W' J))
  have w' : f' ≫ g' = 0 := by
    ext x
    exact map_zero g.hom
  have h' : (ShortComplex.mk f' g' w').ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · refine (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun y => ?_
      obtain ⟨⟨a, x⟩, rfl⟩ := R.mkQ_surjective y
      refine ⟨fun hx => ?_, ?_⟩
      · obtain ⟨z, hz⟩ :=
          ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h.exact x).1 hx
        refine ⟨a + θ z, (Submodule.Quotient.eq R).2 ⟨-z, Prod.ext ?_ ?_⟩⟩
        · show -θ.hom (-z) = a + θ z - a
          rw [map_neg, neg_neg, add_sub_cancel_left]
        · show f (-z) = 0 - x
          rw [map_neg, zero_sub]
          exact congrArg Neg.neg hz
      · rintro ⟨a', ha⟩
        rw [← ha]
        exact ConcreteCategory.congr_hom w' a'
    · refine (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun a ha => ?_)
      obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero R).1 ha
      have hz0 : z = 0 := (ModuleCat.mono_iff_injective f).1 h.mono_f
        ((congrArg Prod.snd hz).trans (map_zero f.hom).symm)
      rw [← show -θ.hom z = a from congrArg Prod.fst hz, hz0, map_zero, neg_zero]
    · refine (ModuleCat.epi_iff_surjective _).2 fun z => ?_
      obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective g).1 h.epi_g z
      exact ⟨R.mkQ (0, x), hx⟩
  have hfq : f ≫ q = θ ≫ f' := by
    ext x
    refine (Submodule.Quotient.eq R).2 ⟨x, Prod.ext ?_ ?_⟩
    · exact (zero_sub (θ x)).symm
    · exact (sub_zero (f x)).symm
  have hqg : q ≫ g' = g := rfl
  refine ⟨_, f', g', q, w', h', hfq, hqg, ?_⟩
  exact (ShortComplex.ShortExact.extClass_naturality h h'
    { τ₁ := θ
      τ₂ := q
      τ₃ := 𝟙 Z
      comm₁₂ := hfq.symm
      comm₂₃ := hqg.trans (Category.comp_id g).symm }).trans (Ext.mk₀_id_comp _)

end GarsideBaxter.FiniteGeneration
