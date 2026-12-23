import Canon.Lemmas.InfinityCat.PrLExchange.AdjunctionCartesian

/-!
# Right adjointable squares from one adjunction

Let a square in the base of a fibration be read as an arrow between two families over `Δ¹`.  If
both families have the same homotopy category and the pushforward from the first to the second has
a right adjoint over `Δ¹` that keeps coCartesian arrows, then the square is right adjointable.

## Main results

* `InfinityCat.isRightAdjointableSquare_of_preservesCartesianAlong`
* `InfinityCat.isRightAdjointableSquare_of_adjunction`
-/

universe v w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {X S : SSet.{u}} {q : X ⟶ S}

/-- The family of infinity-categories over a square. -/
abbrev squareFamily (q : X ⟶ S) (τ : Δ[1] ⊗ Δ[1] ⟶ S) :
    pullback q ((prodStdSimplex.isoNerve.{u} 1 1).inv ≫ τ) ⟶ nerve SquareCorner.{u} :=
  pullback.snd _ _

/-- An edge of a family over a category is Cartesian if its class in the homotopy category is. -/
theorem isCartesianEdge_app_of_isCartesian_homMk [Quasicategory S] {P : Type u} [Category.{u} P]
    {g₀ : nerve P ⟶ S} (hq : IsCoCartesianFibration q)
    (hq' : IsCoCartesianFibration (opFunctor.map q))
    [InnerFibration (pullback.snd q g₀)] {x y : (pullback q g₀) _⦋0⦌} (a : Edge x y) {i j : P}
    (f : i ⟶ j) (hf : (pullback.snd q g₀).app _ a.edge = ComposableArrows.mk₁ f)
    (h : (indexFunctor (pullback.snd q g₀)).IsCartesian f (HomotopyCategory.homMk a.toTruncated)) :
    SSet.IsCartesianEdge q ((pullback.fst q g₀).app _ a.edge) := by
  let p := pullback.snd q g₀
  have sq : IsPullback (pullback.fst q g₀) p q g₀ := IsPullback.of_hasPullback _ _
  have : Quasicategory (pullback q g₀) := quasicategory_of_innerFibration p
  have hpa : q.app _ ((pullback.fst q g₀).app _ a.edge) = g₀.app _ (p.app _ a.edge) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) a.edge
  obtain ⟨b, hb₀, hbq, hb⟩ := exists_isCartesianEdge_of_op hq'
    ((pullback.fst q g₀).app _ ((pullback q g₀).δ 0 a.edge)) (g₀.app _ (p.app _ a.edge)) (by
      rw [← hpa, δ_naturality_apply, δ_naturality_apply])
  obtain ⟨b', hb', hb'p⟩ := exists_app_of_isPullback sq b (p.app _ a.edge) hbq
  have h₀ : (pullback q g₀).δ 0 b' = (pullback q g₀).δ 0 a.edge :=
    app_ext_of_isPullback sq (by rw [δ_naturality_apply, hb', hb₀])
      (by rw [δ_naturality_apply, hb'p, δ_naturality_apply])
  have ν : SSet.IsCartesianEdge p a.edge :=
    isCartesianEdge_of_isCartesian_homMk (ν := a) (e := Edge.mk b' rfl (h₀.trans a.tgt_eq))
      hf (hb'p.trans hf) (IsCartesianEdge.of_isPullback sq (hb'.symm ▸ hb))
  exact IsCartesianEdge.app_of_isPullback sq hq.1 ν hb hbq hb₀

/-- **A square is right adjointable** if it preserves Cartesian arrows in the homotopy category of
its family. -/
theorem isRightAdjointableSquare_of_preservesCartesianAlong [Quasicategory S]
    (hq : IsCoCartesianFibration q) (hq' : IsCoCartesianFibration (opFunctor.map q))
    {τ : Δ[1] ⊗ Δ[1] ⟶ S} [InnerFibration (squareFamily q τ)]
    (h : (indexFunctor (squareFamily q τ)).PreservesCartesianAlong
      (cornerLe (i := 0) (j := 0) (k := 1) (l := 0))
      (cornerLe (i := 0) (j := 0) (k := 0) (l := 1))
      (cornerLe (i := 1) (j := 0) (k := 1) (l := 1))
      (cornerLe (i := 0) (j := 1) (k := 1) (l := 1))) :
    IsRightAdjointableSquare q τ := by
  let e := prodStdSimplex.isoNerve.{u} 1 1
  let g₀ := e.inv ≫ τ
  let p := pullback.snd q g₀
  have sq : IsPullback (pullback.fst q g₀) p q g₀ := IsPullback.of_hasPullback _ _
  have : Quasicategory (pullback q g₀) := quasicategory_of_innerFibration (squareFamily q τ)
  refine isRightAdjointableSquare_of_forall hq fun g hg hgc => ?_
  obtain ⟨s, hs, hs₀, hc⟩ := hq.exists_coCartesian_homotopy g τ hg.symm
  refine ⟨s, hs, hs₀, hc, ?_⟩
  let z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ pullback q g₀ :=
    pullback.lift s e.hom (hs.trans (e.hom_inv_id_assoc τ).symm)
  have hz : z ≫ p = e.hom := pullback.lift_snd _ _ _
  have hzs : z ≫ pullback.fst q g₀ = s := pullback.lift_fst _ _ _
  have hzp (i j k l : Fin 2) (h₁ : i ≤ k) (h₂ : j ≤ l) :
      p.app _ ((unitSquareEdge i j k l h₁ h₂).map z).edge =
        ComposableArrows.mk₁ (cornerLe.{u} h₁ h₂) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hz _) _).trans
      (isoNerve_unitSquareEdge i j k l h₁ h₂)
  have hzt (x : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋1⦌) :
      (pullback.fst q g₀).app _ (z.app _ x) = s.app _ x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hzs _) x
  have c (i : Fin 2) : IsCoCartesianEdge p
      ((unitSquareEdge i 0 i 1 le_rfl (by decide)).map z).edge := by
    exact .of_isPullback sq ((congrArg (IsCoCartesianEdge q) ((hzt _).trans
      (yonedaEquiv_const_comp s i).symm)).mpr (hc _))
  have d : SSet.IsCartesianEdge p ((unitSquareEdge 0 0 1 0).map z).edge := by
    exact IsCartesianEdge.of_isPullback sq ((congrArg (SSet.IsCartesianEdge q) ((hzt _).trans
      ((yonedaEquiv_ι_comp s 0).symm.trans (congrArg SSet.yonedaEquiv hs₀)))).mpr hgc)
  have hk := InfinityCat.IsCartesianEdge.isStronglyCartesian_homMk d _
    (hzp 0 0 1 0 (by decide) le_rfl)
  have key := h _ inferInstance _ _ _
    ((c 0).isStronglyCocartesian_homMk _ (hzp 0 0 0 1 le_rfl (by decide)))
    ((c 1).isStronglyCocartesian_homMk _ (hzp 1 0 1 1 le_rfl (by decide)))
    (isHomLift_homMk p ((unitSquareEdge 0 1 1 1).map z) _ (hzp 0 1 1 1 (by decide) le_rfl))
    (homMk_square_comm z).symm
  exact (congrArg (SSet.IsCartesianEdge q) ((hzt _).trans (yonedaEquiv_ι_comp s 1).symm)).mp
    (isCartesianEdge_app_of_isCartesian_homMk hq hq' _ _ (hzp 0 1 1 1 (by decide) le_rfl) key)

/-- **A square is right adjointable** if the pushforward between its two rows has a right adjoint
that keeps coCartesian arrows. -/
theorem isRightAdjointableSquare_of_adjunction [Quasicategory S] (hq : IsCoCartesianFibration q)
    (hq' : IsCoCartesianFibration (opFunctor.map q)) {τ : Δ[1] ⊗ Δ[1] ⟶ S}
    [InnerFibration (squareFamily q τ)] {C : Type w} [Category.{v} C] (P : C ⥤ Fin 2)
    (J : Fin 2 → C ⥤ ((truncation 2).obj
      (pullback q ((prodStdSimplex.isoNerve.{u} 1 1).inv ≫ τ))).HomotopyCategory)
    (hJ : ∀ i c, (indexFunctor (squareFamily q τ)).obj ((J i).obj c) = squareCorner i (P.obj c))
    (hfull : ∀ i, (J i).Full) (hfaithful : ∀ i, (J i).Faithful)
    (hsurj : ∀ i j x, (indexFunctor (squareFamily q τ)).obj x = squareCorner i j →
      ∃ c, Nonempty ((J i).obj c ≅ x))
    {A T : C ⥤ C} (adj : A ⊣ T) (hT : ∀ c, P.obj (T.obj c) = P.obj c)
    (hTc : ∀ {c d : C} (f : c ⟶ d), (indexFunctor (squareFamily q τ)).IsStronglyCocartesian
        ((indexFunctor (squareFamily q τ)).map ((J 0).map f)) ((J 0).map f) →
      (indexFunctor (squareFamily q τ)).IsStronglyCocartesian
        ((indexFunctor (squareFamily q τ)).map ((J 0).map (T.map f))) ((J 0).map (T.map f)))
    (α : J 0 ⟶ A ⋙ J 1) (hA : ∀ c, P.obj (A.obj c) = P.obj c)
    (hα : ∀ c, (indexFunctor (squareFamily q τ)).IsStronglyCocartesian
      ((indexFunctor (squareFamily q τ)).map (α.app c)) (α.app c)) :
    IsRightAdjointableSquare q τ :=
  isRightAdjointableSquare_of_preservesCartesianAlong hq hq'
    (preservesCartesianAlong_of_adjunction (hasCocartesianLifts_indexFunctor _
      (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hq))
      hJ hfull hfaithful hsurj adj hT hTc α hA hα)

end InfinityCat

end
