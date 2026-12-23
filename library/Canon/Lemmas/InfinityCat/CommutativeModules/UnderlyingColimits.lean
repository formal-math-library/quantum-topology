import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Colimits in the underlying infinity-category of a presentable module

The underlying infinity-category of a module over a symmetric monoidal infinity-category is its
fibre over the set without points, which is that of its restriction along the cut functor.  In a
module in presentable infinity-categories it has small colimits, and so sums in the homotopy
category.

See more: Lurie, *Higher algebra*, Section 4.8.4.

## Main results

* `InfinityCat.IsPresentableCommutativeModule.hasColimitsOfShape_fibre`
* `InfinityCat.IsPresentableCommutativeModule.exists_sum_fibre`
* `InfinityCat.exists_sum_of_hasColimitsOfShape`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

/-- An isomorphism transports colimits of a shape. -/
theorem hasColimitsOfShape_of_isIso {K X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f]
    (hX : HasColimitsOfShape K X) : HasColimitsOfShape K Y := fun p => by
  obtain ⟨h, x, h₀, hh⟩ := hX (p ≫ inv f)
  refine ⟨h ≫ f, f.app _ x, ?_, (isColimitCocone_comp_iso_iff f h x).2 hh⟩
  rw [← Category.assoc, h₀, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- A colimit of a diagram on two points is a sum in the homotopy category. -/
theorem exists_sum_of_hasColimitsOfShape {X : SSet.{u}} [Quasicategory X]
    (hX : HasColimitsOfShape (DiscreteDiagram.sset (ULift.{u} Bool)) X) (x x' : X _⦋0⦌) :
    ∃ (s : X _⦋0⦌) (i : HomotopyCategory.mk (V := (truncation 2).obj X) x ⟶ HomotopyCategory.mk s)
      (i' : HomotopyCategory.mk (V := (truncation 2).obj X) x' ⟶ HomotopyCategory.mk s),
      ∀ (z : X _⦋0⦌) (p : HomotopyCategory.mk (V := (truncation 2).obj X) x ⟶
          HomotopyCategory.mk z)
        (q : HomotopyCategory.mk (V := (truncation 2).obj X) x' ⟶ HomotopyCategory.mk z),
        ∃! t, i ≫ t = p ∧ i' ≫ t = q := by
  let y : ULift.{u} Bool → X _⦋0⦌ := fun b => bif b.down then x else x'
  obtain ⟨h, s, h₀, hh⟩ := hX (DiscreteDiagram.hom y)
  obtain ⟨L⟩ := DiscreteDiagram.nonempty_isColimit_cofan hh
  let obj : ULift.{u} Bool → ((truncation 2).obj X).HomotopyCategory := fun b =>
    HomotopyCategory.mk ((ι₀ ≫ h).app _ b)
  have hy : ∀ b, HomotopyCategory.mk (V := (truncation 2).obj X) (y b) = obj b := fun b => by
    refine congrArg HomotopyCategory.mk ?_
    exact ((congrArg (fun φ : DiscreteDiagram.sset (ULift.{u} Bool) ⟶ X =>
      φ.app (op ⦋0⦌) b) h₀).trans (DiscreteDiagram.hom_app_zero y b)).symm
  let leg : ∀ b, obj b ⟶ HomotopyCategory.mk (V := (truncation 2).obj X) s := fun b =>
    Cofan.inj (Cofan.mk _ fun s' => HomotopyCategory.homMk
      (DiscreteDiagram.leg hh s').toTruncated) b
  refine ⟨s, eqToHom (hy ⟨true⟩) ≫ leg ⟨true⟩, eqToHom (hy ⟨false⟩) ≫ leg ⟨false⟩,
    fun z p q => ?_⟩
  let g : ∀ b, obj b ⟶ HomotopyCategory.mk (V := (truncation 2).obj X) z := fun b =>
    match b with
    | ULift.up true => eqToHom (hy (ULift.up true)).symm ≫ p
    | ULift.up false => eqToHom (hy (ULift.up false)).symm ≫ q
  refine ⟨Cofan.IsColimit.desc L g, ⟨?_, ?_⟩, fun t ⟨ht, ht'⟩ => ?_⟩
  · rw [Category.assoc, Cofan.IsColimit.fac L g ⟨true⟩, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  · rw [Category.assoc, Cofan.IsColimit.fac L g ⟨false⟩, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  · refine Cofan.IsColimit.hom_ext L _ _ fun b => ?_
    rw [Cofan.IsColimit.fac L g b]
    rcases b with ⟨_ | _⟩
    · simp only [g, ← ht', Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rfl
    · simp only [g, ← ht, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rfl

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- **The underlying infinity-category of a presentable module has small colimits.** -/
theorem IsPresentableCommutativeModule.hasColimitsOfShape_fibre
    (hM : IsPresentableCommutativeModule.{w} q s r) {K : SSet.{u}}
    (hK : ∀ n, Small.{w} (K.obj n)) :
    HasColimitsOfShape K (fibre s (NMarked.pt 0) : SSet.{u}) := by
  obtain ⟨h, -, ⟨_, hP⟩, -⟩ := hM
  let r' := commutativeModuleRestrictionToMonoidal q s r h.comp_eq
  have hsq : IsPullback (pullback.fst s NMarked.cut) (r' ≫ associativeMonoidal q) s
      NMarked.cut := by
    rw [show r' ≫ associativeMonoidal q = pullback.snd s NMarked.cut from pullback.lift_snd _ _ _]
    exact IsPullback.of_hasPullback _ _
  have hv : NMarked.cut.{u}.app _ (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌) = NMarked.pt 0 :=
    ComposableArrows.ext₀ rfl
  rw [← hv]
  exact hasColimitsOfShape_of_isIso (fibreIsoOfIsPullback hsq _).hom (hP.hasColimitsOfShape hK)

/-- The underlying infinity-category of a presentable module has sums in its homotopy category. -/
theorem IsPresentableCommutativeModule.exists_sum_fibre
    (hM : IsPresentableCommutativeModule.{w} q s r)
    [Quasicategory (fibre s (NMarked.pt 0) : SSet.{u})]
    (x x' : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌) :
    ∃ (y : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌)
      (i : HomotopyCategory.mk (V := (truncation 2).obj (fibre s (NMarked.pt 0) : SSet.{u})) x ⟶ HomotopyCategory.mk y)
      (i' : HomotopyCategory.mk (V := (truncation 2).obj (fibre s (NMarked.pt 0) : SSet.{u})) x' ⟶ HomotopyCategory.mk y),
      ∀ (z : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌)
        (p : HomotopyCategory.mk (V := (truncation 2).obj (fibre s (NMarked.pt 0) : SSet.{u})) x ⟶ HomotopyCategory.mk z)
        (p' : HomotopyCategory.mk (V := (truncation 2).obj (fibre s (NMarked.pt 0) : SSet.{u})) x' ⟶ HomotopyCategory.mk z),
        ∃! t, i ≫ t = p ∧ i' ≫ t = p' :=
  exists_sum_of_hasColimitsOfShape (hM.hasColimitsOfShape_fibre fun _ =>
    small_map (Equiv.ulift.{u, 0}.trans Equiv.ulift.{w, 0}.symm)) x x'

end InfinityCat
