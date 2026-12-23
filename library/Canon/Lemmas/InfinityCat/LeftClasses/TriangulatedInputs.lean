import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Canon.Lemmas.InfinityCat.LeftClasses.Family
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# The inputs of compactness in a category equivalent to a triangulated one

A morphism killed by everything that kills `g` is killed by the cone of `g`, so lifts along `g`.
A morphism into a coproduct fixed by a projection to finitely many summands meets finitely many
summands.

## Main results

* `InfinityCat.LeftClass.liftsAlong_of_isEquivalence`;
* `InfinityCat.LeftClass.meetsFinitely_of_factorsFiniteSums`.
-/

universe w u

open CategoryTheory Limits Pretriangulated
open CategoryTheory.Triangulated.CompactThick

namespace InfinityCat.LeftClass

variable {D : Type u} [Category D] [Preadditive D]

/-- An object compact in a category meets coproducts finitely. -/
theorem meetsFinitely_of_factorsFiniteSums {X : D} (hX : factorsFiniteSums.{w} D X) :
    MeetsFinitely.{w} X := by
  intro J _ Y c hc α
  classical
  let σ := equivShrink.{w} J
  let Y' : Shrink.{w} J → D := fun j => Y (σ.symm j)
  let c' : Cofan Y' := Cofan.mk c.pt fun j => c.inj (σ.symm j)
  have key : ∀ (t : Cofan Y') {i i' : Shrink.{w} J} (e : i = i'),
      eqToHom (congrArg Y' e) ≫ t.inj i' = t.inj i := by
    rintro t i i' rfl
    simp
  have hc' : IsColimit c' := Cofan.IsColimit.mk c'
    (fun t => Cofan.IsColimit.desc hc fun j =>
      eqToHom (congrArg Y (σ.symm_apply_apply j)).symm ≫ t.inj (σ j))
    (fun t j => (Cofan.IsColimit.fac hc _ (σ.symm j)).trans
      (key t (σ.apply_symm_apply j).symm))
    (fun t m hm => Cofan.IsColimit.hom_ext hc _ _ fun j => by
      rw [Cofan.IsColimit.fac]
      obtain ⟨i, rfl⟩ := σ.symm.surjective j
      exact (hm i).trans (key t (σ.apply_symm_apply i).symm).symm)
  have : HasCoproduct Y' := ⟨⟨⟨c', hc'⟩⟩⟩
  let e : c.pt ≅ ∐ Y' := hc'.coconePointUniqueUpToIso (coproductIsCoproduct Y')
  have he : ∀ j, c.inj (σ.symm j) ≫ e.hom = Sigma.ι Y' j := fun j =>
    hc'.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct Y') ⟨j⟩
  obtain ⟨s, hs⟩ := hX Y' (α ≫ e.hom)
  refine ⟨s.image σ.symm, fun Z h hh => ?_⟩
  have h0 : sigmaRestrict Y' s ≫ e.inv ≫ h = 0 := Sigma.hom_ext _ _ fun j => by
    rw [comp_zero]
    by_cases hj : j ∈ s
    · rw [← Category.assoc, ι_sigmaRestrict_of_mem _ hj, ← he, Category.assoc,
        e.hom_inv_id_assoc]
      exact hh _ (Finset.mem_image_of_mem _ hj)
    · rw [← Category.assoc, ι_sigmaRestrict_of_notMem _ hj, zero_comp]
  calc α ≫ h = (α ≫ e.hom) ≫ e.inv ≫ h := by simp
    _ = (α ≫ e.hom) ≫ sigmaRestrict Y' s ≫ e.inv ≫ h := by
      rw [← Category.assoc _ (sigmaRestrict Y' s), hs]
    _ = 0 := by rw [h0, comp_zero]

variable {T : Type*} [Category T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  (F : D ⥤ T) [F.IsEquivalence] [F.Additive]

include F

/-- In a category equivalent to a triangulated one every object lifts along morphisms. -/
theorem liftsAlong_of_isEquivalence (X : D) : LiftsAlong X := by
  intro A B g α h
  obtain ⟨Z, f, δ, hT⟩ := distinguished_cocone_triangle (F.map g)
  let i : F.obj (F.objPreimage Z) ≅ Z := F.objObjPreimageIso Z
  obtain ⟨f', hf⟩ := F.map_surjective (f ≫ i.inv)
  have hgf : g ≫ f' = 0 := F.map_injective (by
    rw [F.map_comp, hf, F.map_zero, ← Category.assoc]
    exact (congrArg (· ≫ i.inv) (comp_distTriang_mor_zero₁₂ _ hT)).trans zero_comp)
  have hα : F.map α ≫ f = 0 := by
    have h' := congrArg F.map (h _ f' hgf)
    rw [F.map_comp, hf, F.map_zero, ← Category.assoc] at h'
    exact (cancel_mono i.inv).1 (h'.trans zero_comp.symm)
  obtain ⟨β, hβ⟩ := Triangle.coyoneda_exact₂ _ hT (F.map α) hα
  obtain ⟨β', rfl⟩ := F.map_surjective β
  exact ⟨β', F.map_injective ((F.map_comp _ _).trans hβ.symm)⟩

end InfinityCat.LeftClass
