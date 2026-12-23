import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting

/-!
# Base change of coCartesian fibrations along equivalences

The pullback of a coCartesian fibration along an equivalence of quasicategories is equivalent to
its total space (compare Lurie, *Higher topos theory*, 3.3.1.3): lifts to the pullback of two maps
are naturally equivalent as soon as their images are, and transport along an inverse of the
equivalence gives an inverse over the base.

## Main results

* `InfinityCat.areNaturallyEquivalent_of_comp_isPullback`
* `InfinityCat.IsCoCartesianFibration.exists_isEquivalence_lift_of_isPullback`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

namespace InfinityCat

variable {X' X S' S K : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}

/-- The vertex of the maps `K ⟶ Z` of a map, pushed forward along a map out of `Z`. -/
theorem ihom_map_app_yonedaEquiv_curry {Z W : SSet.{u}} (φ : Z ⟶ W) (f : K ⟶ Z) :
    ((ihom K).map φ).app _ (SSet.yonedaEquiv (curry (fst K Δ[0] ≫ f))) =
      SSet.yonedaEquiv (curry (fst K Δ[0] ≫ f ≫ φ)) := by
  rw [← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc]

/-- The homotopy of an edge of maps has the ends of the edge as its ends. -/
theorem ι_comp_uncurry_edge {Z : SSet.{u}} {f₀ f₁ : K ⟶ Z}
    (e : Edge (X := (ihom K).obj Z) (SSet.yonedaEquiv (curry (fst K Δ[0] ≫ f₀)))
      (SSet.yonedaEquiv (curry (fst K Δ[0] ≫ f₁)))) :
    ι₀ ≫ uncurry (SSet.yonedaEquiv.symm e.edge) = f₀ ∧
      ι₁ ≫ uncurry (SSet.yonedaEquiv.symm e.edge) = f₁ := by
  have hge : SSet.yonedaEquiv (curry (uncurry (SSet.yonedaEquiv.symm e.edge))) = e.edge := by
    rw [curry_uncurry, Equiv.apply_symm_apply]
  have hend : ∀ (j : Fin 2) (f : K ⟶ Z),
      ((ihom K).obj Z).δ j.rev e.edge = SSet.yonedaEquiv (curry (fst K Δ[0] ≫ f)) →
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
        uncurry (SSet.yonedaEquiv.symm e.edge) = f := fun j f hf => by
    rw [← hge, δ_rev_yonedaEquiv_curry] at hf
    have h' := congrArg (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ ·)
      (curry_injective (SSet.yonedaEquiv.injective hf))
    simpa only [lift_fst_assoc, Category.id_comp] using h'
  exact ⟨hend 0 f₀ e.src_eq, hend 1 f₁ e.tgt_eq⟩

/-- The components of the homotopy of an edge of maps are its evaluations. -/
theorem yonedaEquiv_component_uncurry {Z : SSet.{u}} (k : K _⦋0⦌) (e : ((ihom K).obj Z) _⦋1⦌) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ uncurry (SSet.yonedaEquiv.symm e)) =
      (evalAt Z k).app _ e := by
  rw [uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp, evalAt]
  simp [← Category.assoc]

/-- For the pullback of a coCartesian fibration along an equivalence of quasicategories, two maps
into the pullback are naturally equivalent as soon as their composites to the total space are. -/
theorem areNaturallyEquivalent_of_comp_isPullback (sq : IsPullback t p' p g)
    (hp : IsCoCartesianFibration p) (hg : IsEquivalence g) {f₀ f₁ : K ⟶ X'}
    (h : AreNaturallyEquivalent (f₀ ≫ t) (f₁ ≫ t)) : AreNaturallyEquivalent f₀ f₁ := by
  obtain ⟨_, _, -⟩ := id hg
  have := hp.1
  have hp' := hp.of_isPullback sq
  have := hp'.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  have : Quasicategory X' := quasicategory_of_innerFibration p'
  obtain ⟨H, h₀, h₁, hH⟩ := h
  let ψ := (ihom K).map g
  let π := (ihom K).map p
  -- the homotopy as an edge of maps, and its image as an edge between images of maps to `S'`
  let ε : Edge (X := (ihom K).obj X) (SSet.yonedaEquiv (curry (fst K Δ[0] ≫ f₀ ≫ t)))
      (SSet.yonedaEquiv (curry (fst K Δ[0] ≫ f₁ ≫ t))) :=
    Edge.mk (SSet.yonedaEquiv (curry H))
      ((δ_rev_yonedaEquiv_curry H 0).trans
        (congrArg (fun q => SSet.yonedaEquiv (curry (fst K Δ[0] ≫ q))) h₀))
      ((δ_rev_yonedaEquiv_curry H 1).trans
        (congrArg (fun q => SSet.yonedaEquiv (curry (fst K Δ[0] ≫ q))) h₁))
  have hends : ∀ f : K ⟶ X',
      π.app _ (SSet.yonedaEquiv (curry (fst K Δ[0] ≫ f ≫ t))) =
        ψ.app _ (SSet.yonedaEquiv (curry (fst K Δ[0] ≫ f ≫ p'))) := fun f => by
    rw [ihom_map_app_yonedaEquiv_curry, ihom_map_app_yonedaEquiv_curry, Category.assoc,
      Category.assoc, sq.w]
  let E : Edge (ψ.app _ (SSet.yonedaEquiv (curry (fst K Δ[0] ≫ f₀ ≫ p'))))
      (ψ.app _ (SSet.yonedaEquiv (curry (fst K Δ[0] ≫ f₁ ≫ p')))) :=
    Edge.mk (π.app _ ε.edge) ((ε.map π).src_eq.trans (hends f₀))
      ((ε.map π).tgt_eq.trans (hends f₁))
  -- an edge of maps to `S'` with the same class
  have := isEquivalence_hoFunctor_map (hg.ihom_map K)
  obtain ⟨m, hm⟩ := this.full.map_surjective
    (X := Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom K).obj S'))
      (SSet.yonedaEquiv (curry (fst K Δ[0] ≫ f₀ ≫ p'))))
    (Y := Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom K).obj S'))
      (SSet.yonedaEquiv (curry (fst K Δ[0] ≫ f₁ ≫ p'))))
    (Truncated.HomotopyCategory.homMk E.toTruncated)
  obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq (E := (ihom K).obj S') m
  obtain ⟨T⟩ := (TwoCells.nonempty_compStruct_iff E (Edge.id _) (b.map ψ)).2 (by
    refine ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
      ((Category.comp_id _).trans ?_))
    exact ((congrArg (hoFunctor.map ψ).toFunctor.map hb).trans hm).symm)
  -- lift the homotopy between the edges
  obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_triangle_over π ε.edge
    (Edge.id (SSet.yonedaEquiv (curry (fst K Δ[0] ≫ f₁ ≫ t)))).edge
    (ε.tgt_eq.trans (Edge.id _).src_eq.symm) T.simplex T.d₂ (by
      rw [T.d₀]
      exact (congrArg _ (hends f₁).symm).trans (σ_naturality_apply π 0 _).symm)
  let ε' : Edge (X := (ihom K).obj X) (SSet.yonedaEquiv (curry (fst K Δ[0] ≫ f₀ ≫ t)))
      (SSet.yonedaEquiv (curry (fst K Δ[0] ≫ f₁ ≫ t))) :=
    Edge.mk (((ihom K).obj X).δ 1 σ)
      ((δ_comp_δ_self_apply (i := (1 : Fin 2)) σ).trans
        ((congrArg _ hσ₂).trans ε.src_eq))
      ((δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).symm.trans
        ((congrArg _ hσ₀).trans (Edge.id _).tgt_eq))
  have hε'inv : ((ihom K).obj X).IsInvertibleEdge ε'.edge := by
    rw [SSet.isInvertibleEdge_iff_isIso_homMk]
    have hc := Truncated.HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (e₀₁ := ε) (e₁₂ := Edge.id _) (e₀₂ := ε') σ hσ₂ hσ₀ rfl).toTruncated
    rw [← hc]
    have := (SSet.isInvertibleEdge_iff_isIso_homMk ε).1
      (IsInvertibleTransformation.isInvertibleEdge_curry hH)
    have : IsIso (Truncated.HomotopyCategory.homMk
        (Edge.id (SSet.yonedaEquiv (curry (fst K Δ[0] ≫ f₁ ≫ t)))).toTruncated) :=
      SSet.isIso_homMk_of_invStruct (Edge.InvStruct.invStructId _)
    infer_instance
  have hπε' : π.app _ ε'.edge = ψ.app _ b.edge :=
    (δ_naturality_apply π 1 σ).trans ((congrArg _ hσ).trans T.d₁)
  -- pair the two homotopies
  have hw : uncurry (SSet.yonedaEquiv.symm ε'.edge) ≫ p =
      uncurry (SSet.yonedaEquiv.symm b.edge) ≫ g := by
    rw [← uncurry_natural_right, ← uncurry_natural_right, SSet.yonedaEquiv_symm_comp,
      SSet.yonedaEquiv_symm_comp]
    exact congrArg (fun e => uncurry (SSet.yonedaEquiv.symm e)) hπε'
  obtain ⟨u₀, u₁⟩ := ι_comp_uncurry_edge ε'
  obtain ⟨v₀, v₁⟩ := ι_comp_uncurry_edge b
  refine ⟨sq.lift _ _ hw, sq.hom_ext ?_ ?_, sq.hom_ext ?_ ?_, fun k => ?_⟩
  · rw [Category.assoc, sq.lift_fst, u₀]
  · rw [Category.assoc, sq.lift_snd, v₀]
  · rw [Category.assoc, sq.lift_fst, u₁]
  · rw [Category.assoc, sq.lift_snd, v₁]
  let e : Edge (X := X') _ _ := Edge.mk'
    (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ sq.lift _ _ hw))
  refine (isInvertibleEdge_iff_edge e).2 ?_
  have hte : X.IsInvertibleEdge (t.app _ e.edge) := by
    refine (congrArg X.IsInvertibleEdge ?_).mpr
      (LocalizationExistence.isInvertibleEdge_app (evalAt X k) hε'inv)
    rw [← yonedaEquiv_component_uncurry]
    change t.app _ (SSet.yonedaEquiv _) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.lift_fst]
  refine IsCoCartesianEdge.isInvertibleEdge_of_base hp'.1 e ?_ ?_
  · exact IsCoCartesianEdge.of_isPullback sq
      (isCoCartesianEdge_of_isInvertibleEdge hp.1 (e.map t) hte)
  · refine (isInvertibleEdge_iff_edge (e.map p')).1 (hg.isInvertibleEdge_of_map _
      ((isInvertibleEdge_iff_edge _).2 ?_))
    refine (congrArg S.IsInvertibleEdge ?_).mpr
      (LocalizationExistence.isInvertibleEdge_app p hte)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) e.edge).symm

/-- The pullback of a coCartesian fibration along an equivalence `g` of quasicategories is
equivalent to its total space: for a map `g'` with `g' ≫ g` naturally equivalent to the identity
there is an equivalence from the total space to the pullback over `g'`. -/
theorem IsCoCartesianFibration.exists_isEquivalence_lift_of_isPullback
    (hp : IsCoCartesianFibration p) (sq : IsPullback t p' p g) (hg : IsEquivalence g)
    {g' : S ⟶ S'} (hgg' : AreNaturallyEquivalent (𝟙 S) (g' ≫ g)) :
    IsEquivalence t ∧ ∃ j : X ⟶ X', j ≫ p' = p ≫ g' ∧ IsEquivalence j := by
  obtain ⟨_, _, -⟩ := id hg
  have := hp.1
  have := (hp.of_isPullback sq).1
  have : Quasicategory X := quasicategory_of_innerFibration p
  have : Quasicategory X' := quasicategory_of_innerFibration p'
  obtain ⟨H, h₀, h₁, hH⟩ := hgg'
  obtain ⟨L, hL, hL₀, hLco⟩ := hp.exists_coCartesian_homotopy (𝟙 X) (p ▷ Δ[1] ≫ H) (by
    rw [ι₀_comp_assoc, h₀, Category.comp_id, Category.id_comp])
  have hr : AreNaturallyEquivalent (𝟙 X) (ι₁ ≫ L) := by
    refine ⟨L, hL₀, rfl, fun k => (isInvertibleEdge_iff_edge _).2 ?_⟩
    refine IsCoCartesianEdge.isInvertibleEdge_of_base hp.1
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ L))) (hLco k) ?_
    refine (congrArg S.IsInvertibleEdge ?_).mpr
      ((isInvertibleEdge_iff_edge _).1 (hH (p.app _ k)))
    change p.app _ (SSet.yonedaEquiv _) = SSet.yonedaEquiv _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hL, lift_whiskerRight_assoc, const_comp]
  have hw : (ι₁ ≫ L) ≫ p = (p ≫ g') ≫ g := by
    rw [Category.assoc, hL, ι₁_comp_assoc, h₁, Category.assoc]
  let j := sq.lift _ _ hw
  have hjt : j ≫ t = ι₁ ≫ L := sq.lift_fst _ _ _
  have htj : AreNaturallyEquivalent (𝟙 X') (t ≫ j) := by
    refine areNaturallyEquivalent_of_comp_isPullback sq hp hg ?_
    have := hr.comp_left t
    rwa [Category.comp_id, ← hjt, ← Category.assoc, ← Category.id_comp t] at this
  have hjt' : AreNaturallyEquivalent (j ≫ t) (𝟙 X) := hjt ▸ hr.symm
  exact ⟨⟨inferInstance, inferInstance, j, htj, hjt'⟩, j, sq.lift_snd _ _ _,
    ⟨inferInstance, inferInstance, t, hjt'.symm, htj.symm⟩⟩

end InfinityCat
