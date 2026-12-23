import Canon.Lemmas.InfinityCat.MappingBaseChangePullback

/-!
# Restriction of mapping objects to a base with unique lifts

For a map of bases with unique lifts from the first vertex, restriction is an isomorphism from the
pullback of the mapping object of two families to the mapping object of their pullbacks.  So the map
of mapping objects that such a map of bases induces is an inverse of restriction.

## Main results

* `InfinityCat.mappingFibration.isIso_comap`: restriction is an isomorphism.
* `InfinityCat.mappingFibration.lift_comap_pushBase_eq`: `pushBase` by the inverse of restriction.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.mappingFibration

section Restriction

variable {S S' : SSet.{u}} {s : S' ⟶ S} (hs : IsDiscreteLeftFibration s) {N W : Over S}
  (q : (Over.map s).obj ((Over.pullback s).obj N) ⟶ N) (hq : q.left = pullback.fst N.hom s)

include hq

/-- Lifting the arrow of a triple to the new base and forgetting the lift gives the triple back. -/
theorem triplesLift_triplesAlong_fst {K : SSet.{u}} (σ : K ⟶ S') (τ : K ⟶ S) (h : σ ≫ s = τ) :
    triplesLift hs (𝟙 ((Over.pullback s).obj N)) σ τ h ≫ triplesAlong s q σ τ h = 𝟙 _ := by
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
  · simp only [triplesLift, triplesAlong, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc, Category.id_comp]
  · simp only [triplesLift, triplesAlong, liftedArrow, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc, pullback.lift_snd, pullback.lift_snd_assoc, hs.arrowsLift_map,
      Category.id_comp]
  · simp only [triplesLift, triplesAlong, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc, Category.id_comp, Over.id_left, hq]
    refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ?_
    exact pullback.lift_fst _ _ _

/-- Restriction to the new base, followed by the map back to the old one. -/
theorem comap_pushBase_fst (w : (Over.map s).obj ((Over.pullback s).obj W) ⟶ W)
    (hw : w.left = pullback.fst W.hom s) :
    (comap s q W).left ≫ (pushBase hs (𝟙 _) w).left = pullback.fst _ _ := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun p => ?_)
  let σ := SSet.yonedaEquiv.symm ((pullback.snd (mappingFibration N W).hom s).app n p)
  let x : MappingSimplex N W n := (pullback.fst (mappingFibration N W).hom s).app n p
  have hσ : σ ≫ s = x.base := pairBase_comp s p
  change pushSimplex hs (𝟙 _) w (comapSimplex s q σ x hσ) = x
  obtain ⟨τ, a⟩ := x
  obtain rfl : σ ≫ s = τ := hσ
  refine congrArg (MappingSimplex.mk (σ ≫ s)) (Over.OverMorphism.ext ?_)
  change triplesLift hs (𝟙 _) σ _ rfl ≫ pullback.lift
    (triplesAlong s q σ (σ ≫ s) rfl ≫ a.left) _ _ ≫ w.left = a.left
  rw [hw, pullback.lift_fst, ← Category.assoc, triplesLift_triplesAlong_fst hs q hq]
  exact Category.id_comp _

/-- **Restriction to a base with unique lifts from the first vertex loses nothing.** -/
theorem isIso_comap (hs : IsDiscreteLeftFibration s) (W : Over S) : IsIso (comap s q W) := by
  let w : (Over.map s).obj ((Over.pullback s).obj W) ⟶ W :=
    Over.homMk (pullback.fst _ _) pullback.condition
  have hP := isPullback_pushBase hs (𝟙 ((Over.pullback s).obj N)) w (IsPullback.of_hasPullback _ _)
  have e : (comap s q W).left =
      ((IsPullback.of_hasPullback (mappingFibration N W).hom s).isoIsPullback _ _ hP).hom :=
    hP.hom_ext ((comap_pushBase_fst hs q hq w rfl).trans
      (IsPullback.isoIsPullback_hom_fst _ _ _ _).symm)
      ((Over.w (comap s q W)).trans (IsPullback.isoIsPullback_hom_snd _ _ _ _).symm)
  have : IsIso ((Over.forget S').map (comap s q W)) := by
    change IsIso (comap s q W).left
    rw [e]
    infer_instance
  exact isIso_of_reflects_iso _ (Over.forget S')

end Restriction

/-- The restriction of a simplex given by its image in the mapping object and in the new base. -/
theorem lift_comap_app {S S' : SSet.{u}} (s : S' ⟶ S) {N W : Over S} {N₁ : Over S'}
    (g : (Over.map s).obj N₁ ⟶ N) {K : SSet.{u}} (a : K ⟶ (mappingFibration N W).left) (b : K ⟶ S')
    (h : a ≫ (mappingFibration N W).hom = b ≫ s) {n : SimplexCategoryᵒᵖ} (p : K.obj n)
    {σ : SSet.stdSimplex.obj n.unop ⟶ S'} {x : MappingSimplex N W n}
    (hσ : SSet.yonedaEquiv σ = b.app n p) (hx : a.app n p = x) (hσx : σ ≫ s = x.base) :
    (pullback.lift a b h ≫ (comap s g W).left).app n p = comapSimplex s g σ x hσx := by
  refine comapSimplex_congr s g ?_ ?_
  · exact (congrArg SSet.yonedaEquiv.symm
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ h) n) p).trans
        hσ.symm)).trans (Equiv.symm_apply_apply _ _)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ h) n) p).trans hx

variable {S₀ S' S B : SSet.{u}} {i : S₀ ⟶ S'} {s : S' ⟶ S} (hs : IsDiscreteLeftFibration s)
  {t : S' ⟶ B} {N W : Over S} {N' : Over S'} {M V : Over B} (h : (Over.pullback s).obj N ⟶ N')
  (c : (Over.map t).obj N' ⟶ M) (q : (Over.map (i ≫ s)).obj ((Over.pullback (i ≫ s)).obj N) ⟶ N)

/-- The lift of the arrow of a triple that comes from the new base. -/
theorem triplesAlong_liftedArrow {K : SSet.{u}} (σ : K ⟶ S₀) :
    triplesAlong (i ≫ s) q σ (σ ≫ i ≫ s) rfl ≫ liftedArrow hs N (σ ≫ i) (σ ≫ i ≫ s)
      (Category.assoc _ _ _) = pullback.fst _ _ ≫ pullback.snd _ _ ≫
        (ihom (Δ[1] : SSet.{u})).map i := by
  refine hs.arrows_hom_ext ?_ ?_
  · simp only [Category.assoc, liftedArrow_source, map_arrowSource, triplesAlong,
      pullback.lift_fst_assoc, pullback.condition_assoc]
  · simp only [liftedArrow, Category.assoc, hs.arrowsLift_map, pullback.lift_snd, triplesAlong,
      pullback.lift_fst_assoc, Functor.map_comp]

/-- The end of that lift. -/
theorem triplesAlong_liftedArrow_target {K : SSet.{u}} (σ : K ⟶ S₀) (τ : K ⟶ S)
    (hτ : σ ≫ i ≫ s = τ) :
    triplesAlong (i ≫ s) q σ τ hτ ≫ liftedArrow hs N (σ ≫ i) τ ((Category.assoc _ _ _).trans hτ) ≫
      arrowTarget S' = pullback.snd _ _ ≫ ((Over.pullback (i ≫ s)).obj N).hom ≫ i := by
  subst hτ
  rw [← Category.assoc, triplesAlong_liftedArrow, Category.assoc, Category.assoc, map_arrowTarget]
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).symm.trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i) pullback.condition).trans ?_)
  exact Category.assoc _ _ _

variable (hq : q.left = pullback.fst N.hom (i ≫ s))
  (r : (Over.map (i ≫ t)).obj ((Over.pullback (i ≫ s)).obj N) ⟶ M)
  (hr : r.left = pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ i)
    (pullback.condition.trans (Category.assoc _ _ _).symm) ≫ h.left ≫ c.left)

include hq hr

/-- Triples over a base, moved to another one through a third. -/
theorem triplesAlong_triplesLift_triplesAlong {K : SSet.{u}} (σ : K ⟶ S₀) (τ : K ⟶ S)
    (hτ : σ ≫ i ≫ s = τ) :
    triplesAlong (i ≫ s) q σ τ hτ ≫ triplesLift hs h (σ ≫ i) τ ((Category.assoc _ _ _).trans hτ) ≫
        triplesAlong t c (σ ≫ i) (σ ≫ i ≫ t) (Category.assoc _ _ _) =
      triplesAlong (i ≫ t) r σ (σ ≫ i ≫ t) rfl := by
  subst hτ
  have e := triplesAlong_liftedArrow hs q σ
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
  · simp only [triplesAlong, triplesLift, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc]
  · have f₁ : ∀ {T₁ T₂ : SSet.{u}} {u : T₁ ⟶ T₂} {P : Over T₁} {Q : Over T₂}
        (g : (Over.map u).obj P ⟶ Q) (a : K ⟶ T₁) (b : K ⟶ T₂) (hab : a ≫ u = b),
        triplesAlong u g a b hab ≫ pullback.fst _ _ ≫ pullback.snd _ _ =
          pullback.fst _ _ ≫ pullback.snd _ _ ≫ (ihom (Δ[1] : SSet.{u})).map u :=
      fun _ _ _ _ => by
        simp only [triplesAlong, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd]
    have e'' : triplesLift hs h (σ ≫ i) (σ ≫ i ≫ s) (Category.assoc _ _ _) ≫
        pullback.fst _ _ ≫ pullback.snd _ _ = liftedArrow hs N (σ ≫ i) (σ ≫ i ≫ s)
          (Category.assoc _ _ _) := by
      simp only [triplesLift, pullback.lift_fst_assoc, pullback.lift_snd]
    simp only [Category.assoc, f₁]
    rw [reassoc_of% e'', reassoc_of% e, Functor.map_comp]
  · have f₂ : ∀ {T₁ T₂ : SSet.{u}} {u : T₁ ⟶ T₂} {P : Over T₁} {Q : Over T₂}
        (g : (Over.map u).obj P ⟶ Q) (a : K ⟶ T₁) (b : K ⟶ T₂) (hab : a ≫ u = b),
        triplesAlong u g a b hab ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g.left :=
      fun _ _ _ _ => pullback.lift_snd _ _ _
    have e' : triplesLift hs h (σ ≫ i) (σ ≫ i ≫ s) (Category.assoc _ _ _) ≫ pullback.snd _ _ =
        pullback.lift (pullback.snd _ _) (liftedArrow hs N (σ ≫ i) (σ ≫ i ≫ s)
          (Category.assoc _ _ _) ≫ arrowTarget S') (liftedArrow_target hs N _ _ _).symm ≫ h.left :=
      pullback.lift_snd _ _ _
    simp only [Category.assoc, f₂, reassoc_of% e', hr]
    simp only [← Category.assoc]
    refine congrArg (· ≫ c.left) (congrArg (· ≫ h.left) (pullback.hom_ext ?_ ?_))
    · simp only [Category.assoc, pullback.lift_fst, f₂, hq]
    · simp only [Category.assoc, pullback.lift_snd]
      exact triplesAlong_liftedArrow_target hs q σ _ rfl

variable (w : (Over.map s).obj ((Over.pullback t).obj V) ⟶ W)
  (w₀ : (Over.pullback (i ≫ t)).obj V ⟶ (Over.pullback (i ≫ s)).obj W)
  (hw : w₀.left ≫ pullback.fst _ _ = pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ i)
    (pullback.condition.trans (Category.assoc _ _ _).symm) ≫ w.left)

include hw

/-- Restriction of a moved mapping object. -/
theorem lift_comap_pushBase {K : SSet.{u}} (a : K ⟶ (mappingFibration M V).left) (b : K ⟶ S₀)
    (h₁ : a ≫ (mappingFibration M V).hom = b ≫ i ≫ t) (h₂) :
    pullback.lift (pullback.lift a (b ≫ i) (h₁.trans (Category.assoc _ _ _).symm) ≫
        (comap t c V).left ≫ (pushBase hs h w).left) b h₂ ≫ (comap (i ≫ s) q W).left =
      pullback.lift a b h₁ ≫ (comap (i ≫ t) r V ≫ postcomp _ w₀).left := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun p => ?_)
  let σ := SSet.yonedaEquiv.symm (b.app n p)
  have hσ : SSet.yonedaEquiv σ = b.app n p := Equiv.apply_symm_apply _ _
  obtain ⟨x, hx⟩ : ∃ x : MappingSimplex M V n, a.app n p = x := ⟨_, rfl⟩
  have hσx : σ ≫ i ≫ t = x.base := SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, hσ]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) p).symm.trans
      (congrArg ((mappingFibration M V).hom.app n) hx))
  obtain ⟨τ, f⟩ := x
  obtain rfl : σ ≫ i ≫ t = τ := hσx
  have e₁ := lift_comap_app t c a (b ≫ i) (h₁.trans (Category.assoc _ _ _).symm) p
    (σ := σ ≫ i) ((SSet.yonedaEquiv_comp _ _).trans (congrArg (i.app n) hσ)) hx
    (Category.assoc _ _ _)
  refine (lift_comap_app (i ≫ s) q _ b h₂ p hσ (congrArg
    (fun z : MappingSimplex N' _ n => pushSimplex hs h w z) e₁)
    (Category.assoc _ _ _).symm).trans ?_
  refine Eq.trans ?_ (congrArg
    (fun z : MappingSimplex _ _ n => MappingSimplex.mk z.base (z.map ≫ w₀))
    (lift_comap_app (i ≫ t) r a b h₁ p hσ hx rfl)).symm
  refine congrArg (MappingSimplex.mk σ) (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · refine (pullback.lift_fst _ _ _).trans ?_
    change triplesAlong (i ≫ s) q σ ((σ ≫ i) ≫ s) _ ≫ triplesLift hs h (σ ≫ i) _ rfl ≫
      pullback.lift (triplesAlong t c (σ ≫ i) (σ ≫ i ≫ t) _ ≫ f.left) (pullback.snd _ _ ≫ N'.hom)
        _ ≫ w.left = (pullback.lift (triplesAlong (i ≫ t) r σ (σ ≫ i ≫ t) _ ≫ f.left)
          (pullback.snd _ _ ≫ ((Over.pullback (i ≫ s)).obj N).hom) _ ≫ w₀.left) ≫ pullback.fst _ _
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hw)).symm
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).symm.trans ((Category.assoc _ _ _).symm.trans
      (Eq.trans (congrArg (· ≫ w.left) (pullback.hom_ext ?_ ?_)) (Category.assoc _ _ _)))
    · simp only [Category.assoc, pullback.lift_fst]
      rw [← triplesAlong_triplesLift_triplesAlong hs h c q hq r hr σ _ (Category.assoc _ _ _).symm]
      simp only [Category.assoc]
    · simp only [Category.assoc, pullback.lift_snd, triplesLift_snd, pullback.lift_snd_assoc]
      exact triplesAlong_liftedArrow_target hs q σ _ _
  · refine (pullback.lift_snd _ _ _).trans ?_
    exact ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Over.w w₀)).trans (pullback.lift_snd _ _ _))).symm

omit hq hr hw

/-- Moving a mapping object through a third base, by the inverse of restriction. -/
theorem lift_comap_pushBase_eq {s₀ : S₀ ⟶ S} {t₀ : S₀ ⟶ B} (hs₀ : i ≫ s = s₀) (ht₀ : i ≫ t = t₀)
    (q : (Over.map s₀).obj ((Over.pullback s₀).obj N) ⟶ N) (hq : q.left = pullback.fst N.hom s₀)
    [IsIso (comap s₀ q W)] (r : (Over.map t₀).obj ((Over.pullback s₀).obj N) ⟶ M)
    (hr : r.left = pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ i)
      (by rw [Category.assoc, hs₀, pullback.condition]) ≫ h.left ≫ c.left)
    (w₀ : (Over.pullback t₀).obj V ⟶ (Over.pullback s₀).obj W)
    (hw : w₀.left ≫ pullback.fst _ _ = pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ i)
      (by rw [Category.assoc, ht₀, pullback.condition]) ≫ w.left)
    {K : SSet.{u}} (a : K ⟶ (mappingFibration M V).left) (b : K ⟶ S₀)
    (h₁ : a ≫ (mappingFibration M V).hom = b ≫ t₀) :
    pullback.lift a (b ≫ i) (by rw [Category.assoc, ht₀, h₁]) ≫
        (comap t c V).left ≫ (pushBase hs h w).left =
      pullback.lift a b h₁ ≫ (comap t₀ r V ≫ postcomp _ w₀ ≫ inv (comap s₀ q W)).left ≫
        pullback.fst _ _ := by
  subst hs₀ ht₀
  have h₂ : (pullback.lift a (b ≫ i) (h₁.trans (Category.assoc _ _ _).symm) ≫
      (comap t c V).left ≫ (pushBase hs h w).left) ≫ (mappingFibration N W).hom = b ≫ i ≫ s := by
    have e₁ : (comap t c V).left ≫ (mappingFibration N' ((Over.pullback t).obj V)).hom =
        pullback.snd _ _ := Over.w (comap t c V)
    have e₂ : (pushBase hs h w).left ≫ (mappingFibration N W).hom =
        (mappingFibration N' ((Over.pullback t).obj V)).hom ≫ s := Over.w (pushBase hs h w)
    simp only [Category.assoc, e₂, reassoc_of% e₁]
    exact (pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _)
  have key := lift_comap_pushBase hs h c q hq r hr w w₀ hw a b h₁ h₂
  have e : (comap (i ≫ s) q W).left ≫ (inv (comap (i ≫ s) q W)).left = 𝟙 _ :=
    congrArg CommaMorphism.left (IsIso.hom_inv_id (comap (i ≫ s) q W))
  have key' := congrArg (· ≫ (inv (comap (i ≫ s) q W)).left ≫ pullback.fst _ _) key
  simp only [Category.assoc, reassoc_of% e, pullback.lift_fst] at key'
  rw [key']
  simp only [Over.comp_left, Category.assoc]

end InfinityCat.mappingFibration

end
