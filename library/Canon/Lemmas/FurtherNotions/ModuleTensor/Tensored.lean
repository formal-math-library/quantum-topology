import Canon.Lemmas.InfinityCat.BilinearDomain.PointTarget
import Canon.Lemmas.FurtherNotions.ModuleFunctors.CutSteps

/-!
# Bilinear functors for infinity-categories tensored over a monoidal one

An infinity-category tensored over a monoidal one, from the right or from the left, lies over the
sets with a marked point by the cuts of intervals.  For two of them the bilinear domain over the
intervals is their fibre product, the two-sided bar construction, and the bilinear functors with
values over a point are the balanced functors that preserve small colimits in each variable.

See more: Lurie, *Higher algebra*, Lemma 4.8.4.3.

## Main results

* `InfinityCat.mono_cut` and `InfinityCat.mono_cutFirst`: a chain of intervals is determined by the
  sets of their steps.
* `InfinityCat.isPullback_tensored_intervals`
* `InfinityCat.isBilinearFunctor_tensored_iff`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-! ### Intervals and their steps -/

/-- Functors with the same composite with a faithful functor that is injective on objects are
equal. -/
theorem functor_eq_of_comp_eq {J C D : Type*} [Category* J] [Category* C] [Category* D]
    {K : C ⥤ D} [K.Faithful] (hK : Function.Injective K.obj) {F G : J ⥤ C} (h : F ⋙ K = G ⋙ K) :
    F = G := by
  obtain ⟨Fo, Fm, hF, hF'⟩ := F
  obtain ⟨Go, Gm, hG, hG'⟩ := G
  obtain rfl : Fo = Go := funext fun j => hK (congrArg (fun H => H.obj j) h)
  obtain rfl : @Fm = @Gm := by
    funext j k a
    exact K.map_injective (eq_of_heq (congr_arg_heq (fun H : J ⥤ D => H.map a) h))
  rfl

namespace MarkedFin

/-- An interval is determined by the number of its steps. -/
theorem cut_obj_injective : Function.Injective cut.{u}.obj := by
  rintro ⟨⟨X⟩⟩ ⟨⟨Y⟩⟩ h
  have h' : ∏ k, (X k).len = ∏ k, (Y k).len := congrArg (fun S : MarkedFin.{u} Unit => S.card) h
  rw [Fin.prod_univ_one, Fin.prod_univ_one] at h'
  obtain rfl : X = Y := funext fun k => by
    obtain rfl := Subsingleton.elim k 0
    exact SimplexCategory.ext h'
  rfl

/-- A map of intervals is determined by where the steps go. -/
instance faithful_cut : cut.{u}.Faithful where
  map_injective {X Y} f g h := by
    refine Quiver.Hom.unop_inj (funext fun k => ?_)
    obtain rfl := Subsingleton.elim k 0
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v => ?_))
    have key (c : Fin (X.unop.shape 0).len) :
        (f.unop 0).toOrderHom v ≤ c.castSucc ↔ (g.unop 0).toOrderHom v ≤ c.castSucc := by
      let d : DeltaN.Cell X.unop.shape := fun k => Fin.cast (by rw [Subsingleton.elim k 0]) c
      have hd := congrFun h (DeltaN.cellEquiv X.unop.shape d)
      change cutPos f.unop _ = cutPos g.unop _ at hd
      rw [Equiv.symm_apply_apply] at hd
      exact (FurtherNotions.isAfter_cutPos f.unop d v).symm.trans
        ((iff_of_eq (congrArg (fun x => FurtherNotions.IsAfter Y.unop x v) hd)).trans
          (FurtherNotions.isAfter_cutPos g.unop d v))
    refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
    · have := (key ((g.unop 0).toOrderHom v |>.castPred (Fin.ne_last_of_lt hlt))).2 (by simp)
      exact absurd this (by simpa using hlt)
    · have := (key ((f.unop 0).toOrderHom v |>.castPred (Fin.ne_last_of_lt hlt))).1 (by simp)
      exact absurd this (by simpa using hlt)

open NMarked in
/-- Exchanging the base point and the marked point loses nothing. -/
theorem markBase_keepFst_injective {n : ℕ} : Function.Injective
    fun x : MarkedPos Unit n => x.markBase.relabel keepFst := by
  intro x y h
  rcases x with _ | i | k <;> rcases y with _ | j | l <;>
    simp_all [MarkedPos.markBase, MarkedPos.relabel, keepFst]

/-- The functor that exchanges the base point and the marked point is faithful. -/
instance faithful_markBase_keepFst :
    (markBase.{u} ⋙ MarkedFin.relabel NMarked.keepFst).Faithful where
  map_injective h := funext fun i => markBase_keepFst_injective (congrFun h i)

end MarkedFin

/-- A chain of intervals is determined by the sets of their steps. -/
instance mono_cut : Mono NMarked.cut.{u} :=
  ⟨fun f g h => by
    ext Δ x
    exact functor_eq_of_comp_eq MarkedFin.cut_obj_injective (congrArg (fun φ => φ.app Δ x) h)⟩

/-- The same holds for the sets of steps read for actions from the right. -/
instance mono_cutFirst : Mono NMarked.cutFirst.{u} :=
  ⟨fun f g h => by
    ext Δ x
    refine functor_eq_of_comp_eq (K := MarkedFin.cut ⋙ MarkedFin.markBase ⋙
      MarkedFin.relabel NMarked.keepFst) (fun x y e => MarkedFin.cut_obj_injective ?_)
        (congrArg (fun φ => φ.app Δ x) h)
    exact e⟩

/-! ### The two-sided bar construction -/

variable {A M N E : SSet.{u}}

/-- Over a monomorphism of indices the index of an object is determined by the object. -/
theorem overIndex_comp_mono {V B : SSet.{u}} (c : B ⟶ NMarked.{u} Unit) [Mono c] (s : M ⟶ B)
    (r : M ⟶ V) : overIndex (s ≫ c) r c = pullback.fst (s ≫ c) c ≫ lift r s := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  rw [overIndex_snd, Category.assoc, lift_snd, ← cancel_mono c, Category.assoc, pullback.condition]

variable (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) (l : N ⟶ A)

/-- **The two-sided bar construction.**  For an infinity-category tensored from the right over a
monoidal one and one tensored from the left, the bilinear domain over the intervals is their fibre
product. -/
theorem isPullback_tensored_intervals :
    IsPullback
      (bilinearDomain.fstVar ((r ≫ p) ≫ NMarked.cutFirst) r ((l ≫ p) ≫ NMarked.cut) l .intervals)
      (bilinearDomain.sndVar _ _ _ _ .intervals) r l := by
  have h : IsPullback
      (bilinearDomain.fstVar ((r ≫ p) ≫ NMarked.cutFirst) r ((l ≫ p) ≫ NMarked.cut) l .intervals)
      (bilinearDomain.sndVar _ _ _ _ .intervals) (lift r (r ≫ p)) (lift l (l ≫ p)) :=
    (IsPullback.of_hasPullback (overIndex ((r ≫ p) ≫ NMarked.cutFirst) r NMarked.cutFirst)
      (overIndex ((l ≫ p) ≫ NMarked.cut) l NMarked.cut)).of_iso (Iso.refl _)
        (asIso (pullback.fst _ _)) (asIso (pullback.fst _ _)) (Iso.refl _)
        (Category.id_comp _).symm (Category.id_comp _).symm
        ((Category.comp_id _).trans (overIndex_comp_mono _ _ _))
        ((Category.comp_id _).trans (overIndex_comp_mono _ _ _))
  exact IsPullback.mk' (bilinearDomain.sndVar_comp_algebra _ _ _ _ _).symm
    (fun T φ ψ => h.hom_ext) fun T f g k => h.exists_lift f g
      (CartesianMonoidalCategory.hom_ext _ _ (by simpa using k) (by simp [reassoc_of% k]))

/-- **Bilinear functors of tensored infinity-categories.**  For an infinity-category `M` tensored
from the right over a monoidal one and one `N` tensored from the left, the bilinear functors over
the intervals with values over a point are the functors on the fibre product of `M` and `N` that are
balanced and preserve small colimits in each variable. -/
theorem isBilinearFunctor_tensored_iff [Quasicategory E]
    (F : bilinearDomain ((r ≫ p) ≫ NMarked.cutFirst) r ((l ≫ p) ≫ NMarked.cut) l ⟶ E) :
    IsBilinearFunctor.{w} ((r ≫ p) ≫ NMarked.cutFirst) r ((l ≫ p) ≫ NMarked.cut) l (toPoint E)
        (toPoint E) .intervals (toPoint _) (toPoint _) F ↔
      IsBalancedCocontinuous.{w} p r l
        ((isPullback_tensored_intervals p r l).isoPullback.inv ≫ F) := by
  rw [isBilinearFunctor_toPoint_iff]
  let J := (isPullback_tensored_intervals p r l).isoPullback
  let i := asIso (pullback.fst ((r ≫ p) ≫ NMarked.cutFirst.{u}) NMarked.cutFirst)
  let j := asIso (pullback.fst ((l ≫ p) ≫ NMarked.cut.{u}) NMarked.cut)
  have hr : i.hom ≫ r ≫ p =
      overIndex ((r ≫ p) ≫ NMarked.cutFirst) r NMarked.cutFirst ≫ snd _ _ := by
    simp [i, overIndex_comp_mono]
  have hl : j.hom ≫ l ≫ p = overIndex ((l ≫ p) ≫ NMarked.cut) l NMarked.cut ≫ snd _ _ := by
    simp [j, overIndex_comp_mono]
  have h₁ : J.hom ≫ pullback.fst r l = pullback.fst _ _ ≫ i.hom := IsPullback.isoPullback_hom_fst _
  have h₂ : J.hom ≫ pullback.snd r l = pullback.snd _ _ ≫ j.hom := IsPullback.isoPullback_hom_snd _
  refine ⟨fun h => h.iso_comp_of_iso J.symm i.symm j.symm (CommSq.horiz_inv ⟨h₁⟩).w
    (CommSq.horiz_inv ⟨h₂⟩).w ((Iso.inv_comp_eq i).2 hr.symm) ((Iso.inv_comp_eq j).2 hl.symm),
    fun h => ?_⟩
  simpa using h.iso_comp_of_iso J i j h₁ h₂ hr hl

end InfinityCat
