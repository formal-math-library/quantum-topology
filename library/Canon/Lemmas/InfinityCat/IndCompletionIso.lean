import Canon.InfinityCat.FilteredExtension
import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.SSet.CompactIso
import Canon.Lemmas.SSet.ConeSpaceInitial

/-!
# Ind-completions along isomorphisms

Exhibiting an Ind-completion, and preserving filtered colimits, are unchanged when the map is
composed with isomorphisms of simplicial sets.

## Main results

* `InfinityCat.isFullyFaithful_iso_comp_iso`
* `InfinityCat.IsIndCompletion.of_iso`
* `InfinityCat.PreservesFilteredColimits.iso_comp_iso`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped Cardinal

namespace InfinityCat

variable {C C' D D' : SSet.{u}}

/-- The map of mapping spaces of a map is the congruence of mapping spaces along it. -/
theorem mapHomSpace_eq_homSpaceCongrHom (f : C ⟶ D) (x y : C _⦋0⦌) :
    SSet.Quasicategory.mapHomSpace f x y = homSpaceCongrHom f x y :=
  rfl

/-- The map of mapping spaces of a composite is the composite of those of the factors. -/
theorem homSpaceCongrHom_comp {E : SSet.{u}} (f : C ⟶ D) (g : D ⟶ E) (x y : C _⦋0⦌) :
    homSpaceCongrHom (f ≫ g) x y =
      homSpaceCongrHom f x y ≫ homSpaceCongrHom g (f.app _ x) (f.app _ y) := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine (pullback.lift_fst _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (homSpaceCongrHom f x y ≫ ·) (pullback.lift_fst _ _ _)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ (ihom Δ[1]).map g) (pullback.lift_fst _ _ _)).symm
  exact (congrArg (pullback.fst _ _ ≫ ·) (Functor.map_comp _ f g)).trans
    (Category.assoc _ _ _).symm

/-- Full faithfulness is unchanged by composing with isomorphisms on both sides. -/
theorem isFullyFaithful_iso_comp_iso [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory]
    [D'.Quasicategory] {f : C ⟶ D} (hf : SSet.Quasicategory.IsFullyFaithful f) (a : C' ≅ C)
    (b : D ≅ D') : SSet.Quasicategory.IsFullyFaithful (a.hom ≫ f ≫ b.hom) := by
  intro x y
  obtain ⟨g, ⟨H₀⟩, ⟨H₁⟩⟩ := hf (a.hom.app _ x) (a.hom.app _ y)
  rw [mapHomSpace_eq_homSpaceCongrHom, homSpaceCongrHom_comp, homSpaceCongrHom_comp]
  set A := homSpaceCongrHom a.hom x y
  set B := homSpaceCongrHom b.hom (f.app _ (a.hom.app _ x)) (f.app _ (a.hom.app _ y))
  set M := homSpaceCongrHom f (a.hom.app _ x) (a.hom.app _ y)
  let iA := @asIso _ _ _ _ A (isIso_homSpaceCongrHom a.hom x y)
  let iB := @asIso _ _ _ _ B (isIso_homSpaceCongrHom b.hom _ _)
  refine ⟨iB.inv ≫ g ≫ iA.inv, ⟨?_⟩, ⟨?_⟩⟩
  · exact
      { h := A ▷ Δ[1] ≫ H₀.h ≫ iA.inv
        h₀ := by
          rw [ι₀_comp_assoc, H₀.h₀_assoc, mapHomSpace_eq_homSpaceCongrHom]
          change A ≫ (M ≫ g) ≫ iA.inv = (A ≫ M ≫ B) ≫ iB.inv ≫ g ≫ iA.inv
          simp only [Category.assoc]
          rw [show B ≫ iB.inv ≫ g ≫ iA.inv = g ≫ iA.inv from iB.hom_inv_id_assoc _]
        h₁ := by
          rw [ι₁_comp_assoc, H₀.h₁_assoc]
          exact iA.hom_inv_id
        rel := by
          ext n z
          exact z.1.2.elim }
  · exact
      { h := iB.inv ▷ Δ[1] ≫ H₁.h ≫ B
        h₀ := by
          change ι₀ ≫ iB.inv ▷ Δ[1] ≫ H₁.h ≫ B = _
          rw [ι₀_comp_assoc, H₁.h₀_assoc, mapHomSpace_eq_homSpaceCongrHom]
          change iB.inv ≫ (g ≫ M) ≫ B = (iB.inv ≫ g ≫ iA.inv) ≫ A ≫ M ≫ B
          simp only [Category.assoc]
          rw [show iA.inv ≫ A ≫ M ≫ B = M ≫ B from iA.inv_hom_id_assoc _]
        h₁ := by
          change ι₁ ≫ iB.inv ▷ Δ[1] ≫ H₁.h ≫ B = _
          rw [ι₁_comp_assoc, H₁.h₁_assoc]
          exact iB.inv_hom_id
        rel := by
          ext n z
          exact z.1.2.elim }

/-- A map isomorphic to one that exhibits an Ind-completion exhibits one. -/
theorem IsIndCompletion.of_iso {f : C ⟶ D} (h : IsIndCompletion.{w} f) (a : C ≅ C')
    (b : D ≅ D') {f' : C' ⟶ D'} (hf' : a.hom ≫ f' = f ≫ b.hom) : IsIndCompletion.{w} f' := by
  obtain ⟨_, _, hcol, hff, hcpt, hgen⟩ := h
  have := quasicategory_of_iso a
  have := quasicategory_of_iso b
  obtain rfl : f' = a.symm.hom ≫ f ≫ b.hom :=
    ((cancel_epi a.hom).1 (hf'.trans (by simp)))
  refine ⟨inferInstance, inferInstance, fun K hK p hfil => ?_,
    isFullyFaithful_iso_comp_iso hff _ _, fun x => ?_, fun P hP hcl y => ?_⟩
  · obtain ⟨c, hc⟩ := hcol K hK (p ≫ b.inv) hfil
    have hp : (p ≫ b.inv) ≫ b.hom = p := by rw [Category.assoc, b.inv_hom_id, Category.comp_id]
    rw [← hp]
    exact ⟨_, (isHomInitial_iff_of_iso (asIso (coconeSpaceMap b.hom (p ≫ b.inv))) c).2 hc⟩
  · exact (hcpt (a.inv.app _ x)).app_of_iso b
  · have key := hgen (fun z => P (b.hom.app _ z)) (fun z => ?_) (fun K hK p c hfil hc hk => ?_)
      (b.inv.app _ y)
    · rwa [Iso.inv_hom_id_app_apply] at key
    · have hz := hP (a.hom.app _ z)
      rw [← Iso.hom_inv_id_app_apply a (op ⦋0⦌) z]
      exact hz
    · have := hcl K hK (p ≫ b.hom) ((coconeSpaceMap b.hom p).app _ c) hfil
        ((isHomInitial_iff_of_iso (asIso (coconeSpaceMap b.hom p)) c).2 hc) hk
      rwa [coconeApex_coconeSpaceMap] at this

/-- Preservation of filtered colimits is unchanged by composing with isomorphisms. -/
theorem PreservesFilteredColimits.iso_comp_iso {F : C ⟶ D}
    (hF : PreservesFilteredColimits.{w} F) (a : C' ≅ C) (b : D ≅ D') :
    PreservesFilteredColimits.{w} (a.hom ≫ F ≫ b.hom) := fun K hK _ _ hfil hc =>
  (mapsToColimit_of_isIso a.hom hc).comp fun c₁ hc₁ =>
    (hF K hK _ c₁ hfil hc₁).comp fun _ hc₂ => mapsToColimit_of_isIso b.hom hc₂

end InfinityCat
