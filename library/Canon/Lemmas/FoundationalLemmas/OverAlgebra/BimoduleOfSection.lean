import Canon.Lemmas.FoundationalLemmas.OverAlgebra.AlgebraSection
import Canon.Lemmas.InfinityCat.LabelledBimodules

/-!
# The bimodule of a section over the bimodule operad

For a functor `P : E ⥤ BM` with an inert section `Φ`, the section is a right module over its
second algebra among the left modules over its first.

* `FoundationalLemmas.OverAlgebra.exists_bimodule_ofSection`: the bimodule exists.
* `FoundationalLemmas.OverAlgebra.modulesOfSection_toModule`: its underlying functor is `Φ` after
  `Pr(m, -)`.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace FoundationalLemmas.OverAlgebra

open SSet

variable {E : Type} [Category.{0} E] {P : E ⥤ BM} {Φ : BM ⥤ E} (h : InertSection P Φ)

include h in
/-- The left modules `Φ(Pr(-, X))` preserve inert edges. -/
theorem range_modulesOfSection :
    Subcomplex.range (pullback.lift (curry (prNerveMap ≫ sectionNerve Φ)) (𝟙 _) (by
      rw [← curry_natural_right, Category.assoc, h.over, Category.comp_id, Category.id_comp]) :
        rmNerve.{u} ⟶ leftModuleFamily (overBM.{u} P)) ≤
      relativeLeftModuleOperad (overBM.{u} P) :=
  SSet.OverAlgebra.range_le_largestWith_zero _ fun x e he => by
    rw [← NatTrans.comp_app_apply, pullback.lift_fst, SSet.OverAlgebra.mapOfVertex_curry_app]
    obtain ⟨x⟩ := x
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
    exact (h.edge _ (DisjointCopies.isInertOver_bmProj_pr X e he).1).1

/-- The left modules `Φ(Pr(-, X))`. -/
def modulesOfSection : rmNerve.{u} ⟶ leftModuleOperadOver (overBM P) (algebraOfSection h 0) :=
  pullback.lift (Subcomplex.lift _ (range_modulesOfSection h)) (𝟙 _) (by
    refine (cancel_mono (minusAlgebraOperad (overBM.{u} P)).ι).1 (pullback.hom_ext ?_ ?_)
    · simp only [relativeLeftModuleOperad.toMinusAlgebras, algebraRightModuleLift,
        Category.assoc, Category.id_comp, Subcomplex.lift_ι_assoc, pullback.lift_fst]
      rw [pullback.lift_fst_assoc, curry_pre_app, toHom_algebraOfSection, algebraMapOf,
        ← Category.assoc, assToLM_whiskerRight_prNerveMap]
      simp only [Category.assoc]
    · simp only [relativeLeftModuleOperad.toMinusAlgebras, algebraRightModuleLift,
        Category.assoc, Category.id_comp, Subcomplex.lift_ι_assoc, pullback.lift_snd,
        relativeLeftModuleOperad.proj])

/-- The left modules lie over `RM^⊗`. -/
theorem modulesOfSection_proj :
    modulesOfSection.{u} h ≫ leftModuleOperadOver.proj _ _ = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- The functor of the left modules is `Φ` after `Pr`. -/
theorem modulesOfSection_fst :
    modulesOfSection.{u} h ≫ leftModuleOperadOver.toLeftModule _ _ ≫
      (relativeLeftModuleOperad _).ι ≫ pullback.fst _ _ = curry (prNerveMap ≫ sectionNerve Φ) := by
  simp only [modulesOfSection, leftModuleOperadOver.toLeftModule, pullback.lift_fst_assoc,
    Subcomplex.lift_ι_assoc, pullback.lift_fst]

/-- The modules underlying the left modules are `Φ` after `Pr(m, -)`. -/
theorem modulesOfSection_toModule :
    modulesOfSection.{u} h ≫ leftModuleOperadOver.toModule _ _ =
      prModuleSlice ≫ sectionNerve Φ := by
  rw [modulesOfSection, leftModuleOperadOver.toModule, leftModuleOperadOver.toLeftModule,
    pullback.lift_fst_assoc, relativeLeftModuleOperad.forget, pullback.lift_fst,
    Subcomplex.lift_ι_assoc, pullback.lift_fst_assoc, ← Category.assoc (curry _), comp_lift,
    comp_const, Category.comp_id, ← Category.id_comp (curry _), ← lift_whiskerLeft,
    Category.assoc, whiskerLeft_curry_ihom_ev_app]
  rfl

include h in
/-- An inert edge of `RM^⊗` beside a degenerate edge of `LM^⊗` goes to a coCartesian edge with a
morphism that cancels. -/
theorem section_pr_edge {e : rmNerve.{u} _⦋1⦌} (he : IsInertOver rmProj e)
    (l : lmNerve.{u} _⦋0⦌) :
    InfinityCat.IsCoCartesianEdge (overBM P)
        ((prNerveMap ≫ sectionNerve Φ).app _ (lmNerve.{u}.σ 0 l, e)) ∧
      CancelsOver P ((prNerveMap ≫ sectionNerve Φ).app _ (lmNerve.{u}.σ 0 l, e)) :=
  (h.edge _ (LabelledBimodules.inert_bmProj_prNerveMap (lmNerve.{u}.σ 0 l, e)
    (LabelledBimodules.inert_lmProj_σ l) he.1)).2

/-- A horn of left modules whose first edge is that of an inert edge extends over any simplex of
`RM^⊗` that extends its projection. -/
theorem exists_extension {n : ℕ} {e : rmNerve.{u} _⦋1⦌} (he : IsInertOver rmProj e)
    (σ : (Λ[n + 2, 0] : SSet.{u}) ⟶ leftModuleOperadOver (overBM P) (algebraOfSection h 0))
    (hσ : σ.app _ (InfinityCat.hornInitialEdge n) = (modulesOfSection h).app _ e)
    (l₀ : (Δ[n + 2] : SSet.{u}) ⟶ rmNerve.{u})
    (hl₀ : Λ[n + 2, 0].ι ≫ l₀ = σ ≫ leftModuleOperadOver.proj _ _) :
    ∃ l, Λ[n + 2, 0].ι ≫ l = σ ∧ l ≫ leftModuleOperadOver.proj _ _ = l₀ := by
  set G : lmNerve.{u} ⊗ leftModuleOperadOver (overBM P) (algebraOfSection h 0) ⟶
      SSet.uliftFunctor.{u}.obj (nerve E) :=
    uncurry (leftModuleOperadOver.toLeftModule _ _ ≫ (relativeLeftModuleOperad _).ι ≫
      pullback.fst _ _) with hG
  have hsec : lmNerve.{u} ◁ modulesOfSection h ≫ G = prNerveMap ≫ sectionNerve Φ := by
    rw [hG, ← uncurry_natural_left, modulesOfSection_fst, uncurry_curry]
  set hornMap := lmNerve.{u} ◁ σ ≫ G with hhornMap
  have hfirst : ∀ t : lmNerve.{u} _⦋0⦌,
      hornMap.app _ (lmNerve.{u}.σ 0 t, InfinityCat.hornInitialEdge n) =
        (prNerveMap ≫ sectionNerve Φ).app _ (lmNerve.{u}.σ 0 t, e) := fun t => by
    refine Eq.trans (congrArg (fun z => G.app (op ⦋1⦌) ((lmNerve.{u}.σ 0 t, z) : (lmNerve.{u} ⊗
      leftModuleOperadOver (overBM P) (algebraOfSection h 0) : SSet.{u}) _⦋1⦌)) hσ) ?_
    exact congrArg (fun φ : lmNerve.{u} ⊗ rmNerve.{u} ⟶ _ =>
      φ.app (op ⦋1⦌) (lmNerve.{u}.σ 0 t, e)) hsec
  have hover : hornMap ≫ overBM P =
      lmNerve.{u} ◁ Λ[n + 2, 0].ι ≫ lmNerve.{u} ◁ l₀ ≫ prNerveMap := by
    refine curry_injective ?_
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hl₀, curry_natural_left, hhornMap, hG,
      ← uncurry_natural_left, ← uncurry_natural_right, curry_uncurry]
    simp only [Category.assoc, pullback.condition]
    rw [← leftModuleOperadOver.fst_proj, relativeLeftModuleOperad.proj]
    simp only [Category.assoc]
  obtain ⟨fill, hfill, hfillOver⟩ := InfinityCat.exists_lift_horn_zero_family
    (innerFibration_uliftFunctor_nerveMap P) hornMap (lmNerve.{u} ◁ l₀ ≫ prNerveMap) hover
    fun t => by
      rw [hfirst t]
      exact (section_pr_edge h he t).1
  set l₁ : (Δ[n + 2] : SSet.{u}) ⟶ leftModuleFamily (overBM.{u} P) :=
    pullback.lift (curry fill) l₀ (by
      rw [← curry_natural_right, hfillOver, curry_natural_left]) with hl₁
  have hhorn : Λ[n + 2, 0].ι ≫ l₁ =
      σ ≫ leftModuleOperadOver.toLeftModule _ _ ≫ (relativeLeftModuleOperad _).ι := by
    refine pullback.hom_ext ?_ ?_
    · rw [hl₁, Category.assoc, pullback.lift_fst, ← curry_natural_left, hfill, hhornMap, hG,
        ← uncurry_natural_left, curry_uncurry]
      simp only [Category.assoc]
    · rw [hl₁, Category.assoc, pullback.lift_snd, hl₀, ← leftModuleOperadOver.fst_proj,
        relativeLeftModuleOperad.proj]
      simp only [Category.assoc]
  have hle : Subcomplex.range l₁ ≤ relativeLeftModuleOperad (overBM.{u} P) :=
    SSet.OverAlgebra.range_le_largestWith_zero _ fun d => by
      have h1 : l₁.app _ d = (σ ≫ leftModuleOperadOver.toLeftModule _ _ ≫
          (relativeLeftModuleOperad _).ι).app _ (LabelledBimodules.hornVertex n d) := by
        rw [← hhorn]
        exact congrArg (fun z => l₁.app (op ⦋0⦌) z) (LabelledBimodules.ι_hornVertex d).symm
      rw [h1]
      exact SSet.OverAlgebra.of_mem_largestWith_zero ((leftModuleOperadOver.toLeftModule _ _).app _
        (σ.app _ (LabelledBimodules.hornVertex n d))).2
  refine ⟨pullback.lift (Subcomplex.lift l₁ hle) l₀ ?_, ?_, pullback.lift_snd _ _ _⟩
  · refine (cancel_mono (minusAlgebraOperad (overBM.{u} P)).ι).1 (pullback.hom_ext ?_ ?_)
    · simp only [relativeLeftModuleOperad.toMinusAlgebras, algebraRightModuleLift,
        Category.assoc, Subcomplex.lift_ι_assoc, pullback.lift_fst]
      rw [hl₁, pullback.lift_fst_assoc, curry_pre_app, ← curry_natural_left]
      refine congrArg curry (hom_ext_horn (P := P) ?_ ?_ ?_)
      · simp only [Category.assoc]
        rw [hfillOver, ← whisker_exchange_assoc, assToLM_whiskerRight_prNerveMap,
          toHom_algebraOfSection, algebraMapOf_over h]
      · rw [whisker_exchange_assoc, hfill]
        apply curry_injective
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, hl₀, ← curry_pre_app, hhornMap, hG,
          ← uncurry_natural_left, curry_uncurry, curry_natural_left]
        have hc := congrArg (· ≫ (minusAlgebraOperad (overBM.{u} P)).ι ≫ pullback.fst _ _)
          (pullback.condition (f := relativeLeftModuleOperad.toMinusAlgebras (overBM.{u} P))
            (g := algebraRightModuleLift _ (algebraOfSection h 0)))
        simp only [Category.assoc, algebraRightModuleLift_comp_fst,
          relativeLeftModuleOperad.toMinusAlgebras, Subcomplex.lift_ι_assoc,
          pullback.lift_fst] at hc
        simp only [Category.assoc]
        exact congrArg (σ ≫ ·) hc
      · intro k
        have hk : (assToLM ▷ Δ[n + 2] ≫ fill).app _
            (assNerve.{u}.σ 0 k, Λ[n + 2, 0].ι.app _ (InfinityCat.hornInitialEdge n)) =
            (prNerveMap ≫ sectionNerve Φ).app _ (lmNerve.{u}.σ 0 (assToLM.app _ k), e) := by
          rw [← hfirst, ← hfill]
          exact congrArg (fun z => fill.app (op ⦋1⦌)
            ((z, Λ[n + 2, 0].ι.app _ (InfinityCat.hornInitialEdge n)) :
              (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}) _⦋1⦌)) (SSet.σ_naturality_apply assToLM 0 k)
        rw [hk]
        exact (section_pr_edge h he _).2
    · simp only [relativeLeftModuleOperad.toMinusAlgebras, algebraRightModuleLift,
        Category.assoc, Category.comp_id, Subcomplex.lift_ι_assoc, pullback.lift_snd,
        relativeLeftModuleOperad.proj, hl₁]
  · refine pullback.hom_ext ((cancel_mono (relativeLeftModuleOperad _).ι).1 ?_) ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, Subcomplex.lift_ι, hhorn,
        leftModuleOperadOver.toLeftModule]
      simp only [Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, hl₀]
      rfl

/-- The left modules send inert edges to inert edges. -/
theorem isInertOver_modulesOfSection (e : rmNerve.{u} _⦋1⦌) (he : IsInertOver rmProj e) :
    IsInertOver (leftModuleOperadOver.proj (overBM.{u} P) (algebraOfSection h 0) ≫ rmProj)
      ((modulesOfSection h).app _ e) := by
  have hv : (leftModuleOperadOver.proj _ _).app _ ((modulesOfSection h).app _ e) = e :=
    congrArg (fun φ : rmNerve.{u} ⟶ rmNerve.{u} => φ.app (op ⦋1⦌) e) (modulesOfSection_proj h)
  refine ⟨?_, fun n σ τ hσ sq => ?_⟩
  · change FinPointed.inert (rmProj.app _ ((leftModuleOperadOver.proj _ _).app _ _)).down.hom
    rw [hv]
    exact he.1
  obtain ⟨⟨l₀⟩⟩ := he.2 n (σ ≫ leftModuleOperadOver.proj _ _) τ
    (by rw [NatTrans.comp_app_apply, hσ, hv]) ⟨by rw [Category.assoc, sq.w]⟩
  obtain ⟨l, hl, hl'⟩ := exists_extension h he σ hσ l₀.l l₀.fac_left
  exact ⟨⟨{ l := l, fac_left := hl, fac_right := by rw [← Category.assoc, hl', l₀.fac_right] }⟩⟩

/-- The right module of a section among the left modules. -/
def rightModuleOfSection :
    (rightModuleObjects (leftModuleOperadOver.proj (overBM.{u} P) (algebraOfSection h 0)) :
      SSet.{u}) _⦋0⦌ :=
  ⟨SSet.yonedaEquiv (pullback.lift (curry (fst rmNerve.{u} Δ[0] ≫ modulesOfSection h)) (𝟙 _) (by
      rw [Category.id_comp, ← SSet.yonedaEquiv_symm_zero (SSet.yonedaEquiv _),
        Equiv.symm_apply_apply,
        ← curry_natural_right, Category.assoc, modulesOfSection_proj])),
    SSet.ArrowVertex.mem_largestWith_zero.2 fun e he => by
      rw [LabelledBimodules.toHom_ofHom _ (modulesOfSection_proj h)]
      exact isInertOver_modulesOfSection h e he⟩

/-- The map of the right module of a section is its left modules. -/
theorem toHom_rightModuleOfSection :
    relativeFunctorSpace.toHom ((rightModuleObjects _).ι.app _ (rightModuleOfSection.{u} h)) =
      modulesOfSection h :=
  LabelledBimodules.toHom_ofHom _ (modulesOfSection_proj h)

/-- A section gives a right module over its second algebra among the left modules over its first,
whose underlying functor is the section after `Pr(m, -)`. -/
theorem exists_bimodule_ofSection :
    ∃ v : (bimoduleObjectsOver (overBM.{u} P) (algebraOfSection h 0) (algebraOfSection h 1)) _⦋0⦌,
      relativeFunctorSpace.toHom ((rightModuleObjects _).ι.app _ ((pullback.fst _ _ :
        bimoduleObjectsOver (overBM.{u} P) (algebraOfSection h 0) (algebraOfSection h 1) ⟶
          rightModuleObjects _).app _ v)) ≫ leftModuleOperadOver.toModule _ _ =
        prModuleSlice ≫ sectionNerve Φ := by
  have hR : (bimoduleAlgebraRestriction _ _).app _ (rightModuleOfSection h) =
      (bmSideAlgebras (overBM.{u} P) 1).ι.app _ (algebraOfSection h 1) := by
    refine SSet.yonedaEquiv.symm.injective
      (pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    refine congrArg _ ?_
    have hinj : ∀ {A D : SSet.{u}} (v w : ((ihom A).obj D) _⦋0⦌),
        mapOfVertex v = mapOfVertex w → v = w := fun {A D} v w hvw => by
      have key : ∀ x : ((ihom A).obj D) _⦋0⦌,
          fst A (Δ[0] : SSet.{u}) ≫ mapOfVertex x = uncurry (SSet.yonedaEquiv.symm x) := fun x => by
        rw [mapOfVertex, ← Category.assoc,
          show fst A (Δ[0] : SSet.{u}) ≫ lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) = 𝟙 _
            from CartesianMonoidalCategory.hom_ext _ _ (by simp)
              (stdSimplex.isTerminalObj₀.hom_ext _ _), Category.id_comp]
      exact SSet.yonedaEquiv.symm.injective (uncurry_injective (by rw [← key, ← key, hvw]))
    refine hinj _ _ ?_
    rw [← NatTrans.comp_app_apply, bimoduleAlgebraRestriction_fst]
    refine Eq.trans ?_ (toHom_algebraOfSection h 1).symm
    have hrhs : assToRM.{u} ≫ modulesOfSection h ≫ leftModuleOperadOver.toModule _ _ =
        algebraMapOf Φ 1 := by
      rw [modulesOfSection_toModule, ← Category.assoc, assToRM_prModuleSlice]
    rw [← hrhs, ← toHom_rightModuleOfSection h]
    have hcomp : ∀ {A A' D F : SSet.{u}} (g : A' ⟶ A) (φ : D ⟶ F) (w : ((ihom A).obj D) _⦋0⦌),
        mapOfVertex (((pre g).app D ≫ (ihom A').map φ).app _ w) = g ≫ mapOfVertex w ≫ φ := by
      intro A A' D F g φ w
      rw [← Category.assoc, ← SSet.OverAlgebra.mapOfVertex_pre_app g w, NatTrans.comp_app_apply,
        mapOfVertex, mapOfVertex, Category.assoc, ← uncurry_natural_right,
        SSet.yonedaEquiv_symm_comp]
    exact hcomp _ _ _
  refine ⟨SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm (rightModuleOfSection h)) (𝟙 Δ[0])
    (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hR,
        DisjointCopies.const_app_zero]))), ?_⟩
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply,
    toHom_rightModuleOfSection,
    modulesOfSection_toModule]

end FoundationalLemmas.OverAlgebra

end
