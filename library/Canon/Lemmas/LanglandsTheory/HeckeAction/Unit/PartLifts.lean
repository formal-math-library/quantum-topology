import Canon.InfinityCat.RestrictedFamily
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.NerveSubcomplex
import Canon.Lemmas.LanglandsTheory.Family.KeptPositions
import Canon.Lemmas.LanglandsSpectral.HK.Family.PartPointsFaces

/-!
# Points over parts that lift to other parts

Maps to the nerve of a category lift along a functor that is injective on objects, full and
faithful when their objects do.  So sections agree when they agree on a face that has all parts,
and points over the operation of a kept position are kept points.

## Main results

* `LanglandsTheory.exists_nerveLift`: lifts of maps to nerves.
* `LanglandsTheory.eq_of_restrict_eq`: sections that agree on a face with all parts.
* `LanglandsTheory.exists_comp_keep`: kept points over parts.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat
open LanglandsSpectral (operationPoints restrict_obj_injective exists_hom_of_restrict)

noncomputable section

namespace LanglandsTheory

/-- A map to a nerve with all objects in the image of a functor lifts along it. -/
theorem exists_nerveLift {C C' : Type w} [Category.{0} C] [Category.{0} C'] (F : C ⥤ C') [F.Full]
    [F.Faithful] (hF : Function.Injective F.obj) {Y : SSet.{w}} (c : Y ⟶ nerve C')
    (hc : ∀ (d : SimplexCategoryᵒᵖ) (y : Y.obj d) i, ∃ x, F.obj x = (c.app d y).obj i) :
    ∃ c₁ : Y ⟶ nerve C, c₁ ≫ nerveMap F = c := by
  have hex : ∀ (d : SimplexCategoryᵒᵖ) (y : Y.obj d),
      ∃ G : (nerve C).obj d, (nerveMap F).app d G = c.app d y := fun d y => by
    choose x hx using hc d y
    refine ⟨
      { obj := x
        map := fun f => F.preimage (eqToHom (hx _) ≫ (c.app d y).map f ≫ eqToHom (hx _).symm)
        map_id := fun i => F.map_injective (by
          rw [F.map_preimage, F.map_id]
          erw [CategoryTheory.Functor.map_id]
          simp)
        map_comp := fun f g => F.map_injective (by
          rw [F.map_preimage, F.map_comp, F.map_preimage, F.map_preimage]
          erw [CategoryTheory.Functor.map_comp]
          simp) }, ?_⟩
    refine CategoryTheory.Functor.ext hx fun i j f => ?_
    change F.map (F.preimage _) = _
    rw [Functor.map_preimage]
    rfl
  choose G hG using hex
  refine ⟨{ app := fun d => ↾G d, naturality := fun d d' f => ConcreteCategory.hom_ext _ _ fun y => ?_ },
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => hG d y⟩
  refine nerveMap_app_injective F hF d' ?_
  change (nerveMap F).app d' (G d' (Y.map f y)) = (nerveMap F).app d' ((nerve C).map f (G d y))
  rw [hG, NatTrans.naturality_apply c f y, NatTrans.naturality_apply (nerveMap F) f (G d y), hG]

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {n m : ℕ} {σ : ComposableArrows O n}

/-- **Maps out of points over parts agree** when they do on a face that has all parts. -/
theorem eq_of_restrict_eq {E : SSet.{w}} (θ : Fin (m + 1) →o Fin (n + 1))
    (hθ : Function.Injective θ)
    (hall : ∀ x : SubOperation π σ, ∃ x', (SubOperation.restrict σ θ).obj x' = x)
    {s t : partPoints ω σ ⟶ E}
    (h : partPoints.restrict ω σ θ ≫ s = partPoints.restrict ω σ θ ≫ t) : s = t := by
  have : (SubOperation.restrict (π := π) σ θ).Full :=
    ⟨fun f => ⟨(exists_hom_of_restrict σ hθ f).some,
      Subsingleton.elim (α := SubOperation.Hom _ _) _ _⟩⟩
  obtain ⟨c₁, hc₁⟩ := exists_nerveLift _ (restrict_obj_injective σ hθ)
    (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω) fun _ _ _ => hall _
  let r : partPoints ω σ ⟶ partPoints ω (σ.whiskerLeft θ.monotone.functor) :=
    pullback.lift c₁ (pullback.snd _ _) (by
      rw [← pullback.condition, ← hc₁, Category.assoc]
      rfl)
  have hr : r ≫ partPoints.restrict ω σ θ = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((pullback.lift_fst_assoc _ _ _ _).trans (hc₁.trans (Category.id_comp _).symm)))
    · exact (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm))
  simpa [reassoc_of% hr] using congrArg (r ≫ ·) h

variable {O' : Type w} [Category.{0} O'] {π' : O' ⥤ FinPtd.{w}} {Φ : O ⥤ O'}
  (ι : PositionEmbedding Φ π π') {W' : SSet.{w}} {ω' : W' ⟶ nerve (Operation π')}
  (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))

/-- The kept parts are injective on objects. -/
theorem keep_obj_injective : Function.Injective (SubOperation.keep ι σ).obj := by
  rintro ⟨f, l, la, h₁, h₂, r⟩ ⟨f', l', la', h₁', h₂', r'⟩ e
  obtain rfl : f = f' := congrArg SubOperation.first e
  obtain rfl : l = l' := congrArg SubOperation.level e
  obtain rfl : la = la' := congrArg SubOperation.last e
  injection e with _ _ _ hroot
  exact congrArg (SubOperation.mk f l la h₁ h₂) ((ι.strictMono _).injective hroot)

/-- A map between kept parts is one of kept parts. -/
theorem full_keep : (SubOperation.keep ι σ).Full :=
  ⟨fun {x y} f => ⟨⟨f.first_le, f.level_le, f.last_le, by
    obtain ⟨a', ha', hb'⟩ := (ι.map_eq_some _ _ _).1 f.map_root
    obtain rfl := (ι.strictMono _).injective ha'
    exact hb'⟩, Subsingleton.elim (α := SubOperation.Hom _ _) _ _⟩⟩

/-- **Points over the operation of a kept position are kept points.** -/
theorem exists_comp_keep {κ : KeptOperation ι} [IsIso (keptPointsAt ι α hω κ)]
    (hinj : Function.Injective (KeptOperation.toWhole ι).obj) [(KeptOperation.toWhole ι).Faithful]
    {Y : SSet.{w}} (c : Y ⟶ partPoints ω σ)
    (hc : (c ≫ pullback.snd _ _) ≫ ω =
      SSet.const (nerveEquiv.symm ((KeptOperation.toWhole ι).obj κ)))
    (hparts : ∀ x : SubOperation π σ,
      (SubOperation.toOperation σ).obj x = (KeptOperation.toWhole ι).obj κ →
        ∃ x', (SubOperation.keep ι σ).obj x' = x) :
    ∃ c' : Y ⟶ partPoints ω' (σ ⋙ Φ), c' ≫ partPoints.keep ι α hω σ = c ∧
      c' ≫ pullback.snd _ _ = pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
        (c ≫ pullback.snd _ _) ((SSet.comp_const _ _).trans hc.symm) ≫
          inv (keptPointsAt ι α hω κ) ≫ pullback.snd _ _ := by
  have := full_keep (σ := σ) ι
  have : (SubOperation.keep ι σ).Faithful :=
    ⟨fun _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _⟩
  have hfst : c ≫ pullback.fst _ _ ≫ nerveMap (SubOperation.toOperation σ) =
      SSet.const (nerveEquiv.symm ((KeptOperation.toWhole ι).obj κ)) := by
    rw [pullback.condition, ← Category.assoc, hc]
  obtain ⟨c₁, hc₁⟩ := exists_nerveLift _ (keep_obj_injective ι) (c ≫ pullback.fst _ _)
    fun d y i => hparts _ (congrArg (fun G : ComposableArrows (Operation π) _ => G.obj i)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hfst d) y))
  have hk : c₁ ≫ nerveMap (SubOperation.toKeptOperation ι σ) =
      SSet.const (nerveEquiv.symm κ) := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y =>
      nerveMap_app_injective _ hinj d ?_
    have h₁ : (c₁ ≫ nerveMap (SubOperation.keep ι σ)) ≫ nerveMap (SubOperation.toOperation σ) =
        SSet.const (nerveEquiv.symm ((KeptOperation.toWhole ι).obj κ)) := by
      rw [hc₁, Category.assoc, hfst]
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) y).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app ((SSet.const_comp
        (nerveEquiv.symm κ) (nerveMap (KeptOperation.toWhole ι)) :
          (SSet.const _ : Y ⟶ _) ≫ _ = _).trans (congrArg SSet.const
            (ComposableArrows.ext₀ rfl))).symm d) y))
    rfl
  let z : Y ⟶ operationPoints ω' ((KeptOperation.toKept ι).obj κ) :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
      (c ≫ pullback.snd _ _) ((SSet.comp_const _ _).trans hc.symm) ≫ inv (keptPointsAt ι α hω κ)
  have hw : c₁ ≫ nerveMap (SubOperation.toOperation (σ ⋙ Φ)) =
      (z ≫ pullback.snd _ _) ≫ ω' := by
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((z ≫= pullback.condition.symm).trans
      ((Category.assoc _ _ _).symm.trans (SSet.comp_const _ _)))).symm
    rw [← SubOperation.toKeptOperation_toKept ι σ]
    refine (congrArg (· ≫ nerveMap (KeptOperation.toKept ι)) hk).trans ?_
    exact (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  refine ⟨pullback.lift c₁ (z ≫ pullback.snd _ _) hw, ?_,
    (pullback.lift_snd _ _ _).trans (Category.assoc _ _ _)⟩
  refine pullback.hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (partPoints.keep_fst ι α hω σ)).trans
      ((pullback.lift_fst_assoc _ _ _ _).trans hc₁))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (partPoints.keep_snd ι α hω σ)).trans ?_)
    have e : pullback.lift c₁ (z ≫ pullback.snd _ _) hw ≫ partPoints.toKept ι σ =
        z ≫ toKeptPoints ι κ := by
      refine pullback.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
          ((pullback.lift_fst_assoc _ _ _ _).trans (hk.trans ?_)))
        exact ((Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (pullback.lift_fst _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans (SSet.comp_const _ _)))).symm
      · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
          ((pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
            (congrArg (z ≫ ·) (pullback.lift_snd _ _ _))).symm))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ α) e).trans
      ((Category.assoc _ _ _).trans ?_))
    have hK : keptPointsAt ι α hω κ ≫ pullback.snd _ _ = toKeptPoints ι κ ≫ α :=
      pullback.lift_snd _ _ _
    refine ((congrArg (z ≫ ·) hK).symm).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id_assoc _ _)).trans
      (pullback.lift_snd _ _ _))

end LanglandsTheory

end
