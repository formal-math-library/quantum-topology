import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.ColimitIso

/-!
# Colimits in the fibres of a pullback of the truth values

A fibre of a pullback of the truth values along the nerve of a functor to pointed finite sets is
the nerve of the partial order of families of truth values, so a cocone in it is a colimit cocone
exactly when each member of the family at its vertex implies that the member at some vertex of the
diagram holds.

## Main results

* `InfinityCat.PropFam.isColimitCocone_fibre_iff`
* `InfinityCat.PropFam.exists_isColimitCocone_pullFibre`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.PropFam

variable {B : Type u} [Category.{0} B] {Φ : B ⥤ FinPtd.{u}} {C : SSet.{u}}
  {t : C ⟶ nerve PropFam.{u}} {r : C ⟶ nerve B} (sq : IsPullback t r proj.{u} (baseMap Φ))

/-- The family of truth values of a vertex of a fibre. -/
noncomputable def fibreMem (b : B) (z : (fibre r (nerveVertex b) : SSet.{u}) _⦋0⦌) :
    Fin (Φ.obj b).card → Prop :=
  (nerveEquiv ((pullFibreIso sq b).inv.app _ z)).mem

/-- The family of the vertex of a family is that family. -/
theorem fibreMem_fibreVertex (b : B) (p : Fin (Φ.obj b).card → Prop) :
    fibreMem sq b (fibreVertex sq b p) = p := by
  rw [fibreMem, ← pullFibreIso_hom_app sq b p]
  exact congrArg (fun z => (nerveEquiv z).mem)
    (((pullFibreIso sq b).app (op ⦋0⦌)).toEquiv.symm_apply_apply _)

/-- In a fibre a cocone with vertex `x` is a colimit cocone exactly when it ends at `x` and each
member at `x` that holds holds at some vertex of the diagram. -/
theorem isColimitCocone_fibre_iff {K : SSet.{u}} (b : B)
    (h : K ⊗ Δ[1] ⟶ (fibre r (nerveVertex b) : SSet.{u}))
    (x : (fibre r (nerveVertex b) : SSet.{u}) _⦋0⦌) :
    IsColimitCocone h x ↔ ι₁ ≫ h = const x ∧
      ∀ a, fibreMem sq b x a → ∃ k : K _⦋0⦌, fibreMem sq b ((ι₀ ≫ h).app _ k) a := by
  let F := ((pullFibreIso sq b).symm ≪≫ fibreFamiliesIso (Φ.obj b).card).hom
  let P := ULift.{u} (Fin (Φ.obj b).card → Prop)
  have hy : F.app _ x = nerveEquiv.symm (nerveEquiv (F.app _ x)) :=
    (nerveEquiv.symm_apply_apply _).symm
  have hconst : ι₁ ≫ h = const x ↔ ι₁ ≫ h ≫ F = const (F.app _ x) := by
    constructor
    · exact fun hx => ι₁_comp_comp_eq_const F hx
    · intro hx
      exact (cancel_mono F).1 ((Category.assoc _ _ _).trans (hx.trans (const_comp _ _).symm))
  rw [← isColimitCocone_comp_iso_iff F h x, hy, isColimitCocone_nerve_iff, ← hy, ← hconst]
  refine and_congr_right fun hx => ?_
  constructor
  · intro hl a ha
    by_contra hne
    let y : P := ⟨fun a' => a' ≠ a ∧ fibreMem sq b x a'⟩
    have hyb : y ∈ upperBounds (Set.range fun k : K _⦋0⦌ =>
        nerveEquiv ((ι₀ ≫ h ≫ F).app _ k)) := by
      rintro _ ⟨k, rfl⟩ a' ha'
      exact ⟨fun e => hne ⟨k, e ▸ ha'⟩, hl.1 ⟨k, rfl⟩ a' ha'⟩
    exact (hl.2 hyb a ha).1 rfl
  · intro hsup
    refine ⟨?_, fun y hyb a ha => ?_⟩
    · rintro _ ⟨k, rfl⟩
      refine (nerve_homotopy_le (h ≫ F) k).trans (le_of_eq ?_)
      rw [hconst.1 hx]
      exact congrArg nerveEquiv (const_app_zero _ k)
    · obtain ⟨k, hk⟩ := hsup a ha
      exact hyb ⟨k, rfl⟩ a hk

include sq in
/-- Every diagram in a fibre has a colimit cocone, whose members are the disjunctions. -/
theorem exists_isColimitCocone_pullFibre {K : SSet.{u}} (b : B)
    (D : K ⟶ (fibre r (nerveVertex b) : SSet.{u})) :
    ∃ (h : K ⊗ Δ[1] ⟶ (fibre r (nerveVertex b) : SSet.{u}))
      (x : (fibre r (nerveVertex b) : SSet.{u}) _⦋0⦌), ι₀ ≫ h = D ∧ IsColimitCocone h x := by
  let e := (pullFibreIso sq b).symm ≪≫ fibreFamiliesIso (Φ.obj b).card
  let x : ULift.{u} (Fin (Φ.obj b).card → Prop) :=
    ⟨fun a => ∃ k : K _⦋0⦌, (nerveEquiv ((D ≫ e.hom).app _ k)).down a⟩
  obtain ⟨h, h₀, hc⟩ := exists_isColimitCocone_nerve (D ≫ e.hom) x
    ⟨by rintro _ ⟨k, rfl⟩ a ha; exact ⟨k, ha⟩,
      fun y hy a ⟨k, hk⟩ => hy ⟨k, rfl⟩ a hk⟩
  exact ⟨h ≫ e.inv, _,
    by rw [← Category.assoc, h₀, Category.assoc, e.hom_inv_id, Category.comp_id],
    hc.comp_iso e.symm⟩

end InfinityCat.PropFam
