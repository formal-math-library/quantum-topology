/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.AltSliceArrows
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.EquivalencePullback
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowsFromColimit
import Canon.Lemmas.InfinityCat.PointedObjectsZero
import Canon.FurtherNotions.ColimitSlice.Proofs

/-!
# Pointed objects as objects under a final object

For a final object `x` of an infinity-category `C`, the pointed objects of `C` are the objects under
`x`.  The pointed objects are the arrows out of any final objects.  These form a contractible space,
so all pointed objects are equivalent to the fibre over `x`, the arrows out of `x`.

## Main results

* `FurtherNotions.PointedObjects.exists_isEquivalence_sliceUnderVertex`: the equivalence over `C`.
-/

universe u

noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat ComparisonTheorems.ColimitSlice

namespace FurtherNotions.PointedObjects

variable {C : SSet.{u}}

/-- The space of final objects. -/
abbrev finalObjects (C : SSet.{u}) : C.Subcomplex :=
  SSet.fullSubcomplex C (IsHomTerminal C)

/-- The space of final objects is contractible if there is one. -/
theorem hasLiftingProperty_finalObjects [Quasicategory C] {x : C _⦋0⦌} (hx : IsHomTerminal C x) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      (SSet.stdSimplex.isTerminalObj₀.from (finalObjects C : SSet.{u})) := by
  refine ⟨fun {σ τ} sq => ?_⟩
  cases n with
  | zero =>
    refine ⟨⟨⟨SSet.yonedaEquiv.symm ⟨x, (vertex_mem_fullSubcomplex_iff_pred _ x).2 hx⟩, ?_,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩
    ext
  | succ n =>
    obtain ⟨l, hl⟩ := (isStronglyFinal_iff_isHomTerminal _).2 ((vertex_mem_fullSubcomplex_iff_pred
      _ _).1 (σ.app _ (boundaryVertex n (Fin.last (n + 1)))).2) n (σ ≫ (finalObjects C).ι) rfl
    have hr : Subcomplex.range l ≤ finalObjects C := by
      rintro d _ ⟨z, rfl⟩ v
      rw [← NatTrans.naturality_apply l v.op z]
      have hz : (Δ[n + 1] : SSet.{u}).map v.op z ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := by
        simp [boundary_obj_eq_univ]
      exact (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ _ => φ.app _ ⟨_, hz⟩) hl).symm ▸
        (vertex_mem_fullSubcomplex_iff_pred _ _).1 (σ.app _ ⟨_, hz⟩).2
    exact ⟨⟨⟨Subcomplex.lift l hr, (cancel_mono (finalObjects C).ι).1
      (by rw [Category.assoc, Subcomplex.lift_ι, hl]),
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩

/-- An arrow is a pointed object exactly if its source is final. -/
theorem mem_pointedObjectCategory_iff {d : SimplexCategoryᵒᵖ}
    {z : ((ihom (Δ[1] : SSet.{u})).obj C).obj d} :
    z ∈ (pointedObjectCategory C).obj d ↔ (arrowEnd C 0).app d z ∈ (finalObjects C).obj d := by
  refine forall_congr' fun v => ?_
  rw [← NatTrans.naturality_apply (arrowEnd C 0) v.op z]
  exact iff_of_eq (congrArg (IsHomTerminal C) (evalAt_app_eq_homOfVertex_app _ _).symm)

/-- The source of a pointed object, a final object. -/
def source (C : SSet.{u}) : (pointedObjectCategory C : SSet.{u}) ⟶ finalObjects C :=
  Subcomplex.lift ((pointedObjectCategory C).ι ≫ arrowEnd C 0) (by
    rintro d _ ⟨z, rfl⟩
    exact mem_pointedObjectCategory_iff.1 z.2)

@[reassoc]
theorem source_ι (C : SSet.{u}) :
    source C ≫ (finalObjects C).ι = (pointedObjectCategory C).ι ≫ arrowEnd C 0 :=
  Subcomplex.lift_ι _ _

/-- The pointed objects are the arrows whose source is final. -/
theorem isPullback_source (C : SSet.{u}) :
    IsPullback (pointedObjectCategory C).ι (source C) (arrowEnd C 0) (finalObjects C).ι :=
  IsPullback.mk' (source_ι C).symm
    (fun _ _ _ h _ => (cancel_mono (pointedObjectCategory C).ι).1 h) fun _ a b w =>
      ⟨Subcomplex.lift a (by
        rintro d _ ⟨z, rfl⟩
        refine mem_pointedObjectCategory_iff.2 ?_
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app w d) z).symm ▸ (b.app d z).2),
        Subcomplex.lift_ι _ _, (cancel_mono (finalObjects C).ι).1 ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (source_ι C)).trans ((Subcomplex.lift_ι_assoc _ _ _).trans w)))⟩

variable [Quasicategory C] {x : C _⦋0⦌}

/-- The pointed objects are their product with the space of final objects. -/
theorem isEquivalence_lift_source (hx : IsHomTerminal C x) :
    InfinityCat.IsEquivalence
      (CartesianMonoidalCategory.lift (source C) (𝟙 (pointedObjectCategory C : SSet.{u}))) := by
  have : Quasicategory (finalObjects C : SSet.{u}) := fullSubcomplex_isQuasicategory _
  have : Quasicategory (pointedObjectCategory C : SSet.{u}) := fullSubcomplex_isQuasicategory _
  have : Quasicategory ((finalObjects C : SSet.{u}) ⊗ (pointedObjectCategory C : SSet.{u})) :=
    quasicategory_tensorObj _ _
  refine InfinityCat.IsEquivalence.of_comp_right (F' := snd _ _)
    (isEquivalence_of_trivialFibration _ fun n => ⟨fun {σ τ} sq => ?_⟩)
    (by rw [lift_snd]; exact isEquivalence_of_isIso _)
  have := hasLiftingProperty_finalObjects hx n
  have sq' : CommSq (σ ≫ fst _ _) (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      (SSet.stdSimplex.isTerminalObj₀.from (finalObjects C : SSet.{u}))
      (SSet.stdSimplex.isTerminalObj₀.from _) := ⟨SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨⟨⟨CartesianMonoidalCategory.lift sq'.lift τ, CartesianMonoidalCategory.hom_ext _ _
    (by rw [Category.assoc, lift_fst, sq'.fac_left]) (by rw [Category.assoc, lift_snd, sq.w]),
    lift_snd _ _⟩⟩⟩

/-- The arrows out of a final object are the pointed objects, up to equivalence. -/
theorem exists_isEquivalence_slice (hx : IsHomTerminal C x) :
    ∃ e : LeftLocalization.slice x ⟶ (pointedObjectCategory C : SSet.{u}),
      InfinityCat.IsEquivalence e ∧ e ≫ (pointedObjectCategory C).ι = pullback.snd _ _ := by
  have : Quasicategory (pointedObjectCategory C : SSet.{u}) := fullSubcomplex_isQuasicategory _
  have : Quasicategory (finalObjects C : SSet.{u}) := fullSubcomplex_isQuasicategory _
  have := HomInitial.quasicategory_point.{u}
  have hr : InfinityCat.IsIsofibration (source C) :=
    (isIsofibration_arrowEnd_zero C).of_isPullback (isPullback_source C)
  let y : (Δ[0] : SSet.{u}) ⟶ finalObjects C :=
    SSet.const ⟨x, (vertex_mem_fullSubcomplex_iff_pred _ x).2 hx⟩
  have h := (isEquivalence_lift_source hx).pullback_lift hr y
  have sq := ((IsPullback.of_hasPullback y (source C)).flip.paste_horiz (isPullback_source C)).flip
  rw [show y ≫ (finalObjects C).ι = SSet.const x from SSet.const_comp _ _] at sq
  let i := (IsPullback.of_hasPullback (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
    (arrowSource C)).isoIsPullback _ _ sq
  have hi : i.hom ≫ pullback.snd y (source C) ≫ (pointedObjectCategory C).ι = pullback.snd _ _ :=
    IsPullback.isoIsPullback_hom_snd _ _ _ _
  have := h.1
  have : Quasicategory (LeftLocalization.slice x) := quasicategory_of_iso i.symm
  refine ⟨i.hom ≫ pullback.snd y (source C), (isEquivalence_of_isIso i.hom).comp ?_,
    (Category.assoc _ _ _).trans hi⟩
  have : IsIso (snd (Δ[0] : SSet.{u}) (pointedObjectCategory C : SSet.{u})) :=
    ⟨CartesianMonoidalCategory.lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _),
      CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by simp), lift_snd _ _⟩
  simpa using h.comp (isEquivalence_of_isIso (snd (Δ[0] : SSet.{u}) _))

/-- **Pointed objects.**  For a final object `x` of an infinity-category `C` the undercategory
`C_{x/}` is equivalent to the pointed objects of `C`, over `C`. -/
theorem exists_isEquivalence_sliceUnderVertex (hx : IsHomTerminal C x) :
    ∃ e : SSet.sliceUnderVertex x ⟶ (pointedObjectCategory C : SSet.{u}),
      InfinityCat.IsEquivalence e ∧
        e ≫ pointedObjectCategory.forget C = projection (SSet.const x) := by
  have := LeftLocalization.isIso_altSliceOfSlice x
  obtain ⟨e, he, he'⟩ := exists_isEquivalence_slice hx
  refine ⟨comparison _ ≫ inv (LeftLocalization.altSliceOfSlice x) ≫ e,
    (isEquivalence_comparison _).comp ((isEquivalence_of_isIso _).comp he), ?_⟩
  have h : inv (LeftLocalization.altSliceOfSlice x) ≫ LeftLocalization.sliceEnd x =
      altSlice.forget _ := by
    rw [IsIso.inv_comp_eq]
    exact (altSlice.lift_forget' _ _ _ _).symm
  have h' : e ≫ pointedObjectCategory.forget C = LeftLocalization.sliceEnd x :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ arrowTarget C) he')
  refine Eq.trans ?_ (comparison_comp_apex _)
  exact (Category.assoc _ _ _).trans (congrArg (comparison _ ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (inv _ ≫ ·) h').trans h)))

end FurtherNotions.PointedObjects
