import Canon.InfinityCat.CorrespondenceFamilyPullback
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Pullback of families on correspondences along homotopic maps of spaces

A map `h : W' ⊗ J ⟶ W` over the operations and over the base pulls a simplex of a family on
correspondences and a simplex of `J` back to a simplex: at a part of a chain the simplex of `J`
is read at the level of the part.  So maps of spaces that are joined by an invertible edge of such
a `J` give pullbacks that are naturally equivalent over the operators.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry I*, Chapter 7.

## Main definitions and results

* `LanglandsTheory.familyCylinder`: the map of the product of the family with `J`.
* `LanglandsTheory.areNaturallyEquivalentOver_familyCylinder`: pullbacks along maps joined by an
  invertible edge, over a base under which the cylinder is constant.
* `LanglandsTheory.areNaturallyEquivalentOver_pullback`: the case of the operators.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n m : ℕ}

/-- The level of the parts of a chain, as a map to the simplex of the levels. -/
def levelPath (σ : ComposableArrows O n) :
    nerve (SubOperation π σ) ⟶ (Δ[n] : SSet.{w}) where
  app _ := ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => (x.obj i).level, fun _ _ h => (x.map (homOfLE h)).level_le⟩)
  naturality _ _ _ := rfl

/-- The level of a part of a restricted chain. -/
theorem restrict_levelPath (σ : ComposableArrows O n) (τ : Fin (m + 1) →o Fin (n + 1)) :
    nerveMap (SubOperation.restrict σ τ) ≫ levelPath σ =
      levelPath (π := π) (σ.whiskerLeft τ.monotone.functor) ≫
        SSet.stdSimplex.map (SimplexCategory.Hom.mk τ) :=
  rfl

variable {B E W W' J : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B} (p : E ⟶ B ⊗ NFin.{w})
  (h : W' ⊗ J ⟶ W) (hω : h ≫ ω = fst _ _ ≫ ω') (hβ : h ≫ β = fst _ _ ≫ β')

/-- The point of `W'` and the value of a simplex of `J` at the level. -/
def levelPair (σ : ComposableArrows O n) (r : Δ[n] ⟶ J) : partPoints ω' σ ⟶ W' ⊗ J :=
  lift (pullback.snd _ _) (pullback.fst _ _ ≫ levelPath σ ≫ r)

/-- The map of points over the parts of a chain along `h` and a simplex of `J`. -/
def cylinderPoints (σ : ComposableArrows O n) (r : Δ[n] ⟶ J) :
    partPoints ω' σ ⟶ partPoints ω σ :=
  pullback.lift (pullback.fst _ _) (levelPair σ r ≫ h)
    (by rw [Category.assoc, hω, levelPair, lift_fst_assoc]; exact pullback.condition)

include hβ in
/-- It keeps the base. -/
theorem cylinderPoints_base (σ : ComposableArrows O n) (r : Δ[n] ⟶ J) :
    cylinderPoints h hω σ r ≫ partPoints.base ω β σ = partPoints.base ω' β' σ := by
  refine (comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_)
  · refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
    rw [Category.assoc, hβ, levelPair, lift_fst_assoc]
  · exact pullback.lift_fst_assoc _ _ _ _

/-- It commutes with restriction of chains. -/
theorem restrict_cylinderPoints (σ : ComposableArrows O n) (r : Δ[n] ⟶ J)
    (τ : Fin (m + 1) →o Fin (n + 1)) :
    cylinderPoints h hω (σ.whiskerLeft τ.monotone.functor)
        (SSet.stdSimplex.map (SimplexCategory.Hom.mk τ) ≫ r) ≫ partPoints.restrict ω σ τ =
      partPoints.restrict ω' σ τ ≫ cylinderPoints h hω σ r := by
  have e₁ : partPoints.restrict ω' σ τ ≫ pullback.fst _ ω' =
      pullback.fst _ ω' ≫ nerveMap (SubOperation.restrict σ τ) := pullback.lift_fst _ _ _
  have e₂ : partPoints.restrict ω' σ τ ≫ pullback.snd _ ω' = pullback.snd _ ω' :=
    pullback.lift_snd _ _ _
  have e₃ : partPoints.restrict ω' σ τ ≫ levelPair σ r =
      levelPair (σ.whiskerLeft τ.monotone.functor)
        (SSet.stdSimplex.map (SimplexCategory.Hom.mk τ) ≫ r) := by
    refine (comp_lift _ _ _).trans (congrArg₂ lift e₂ ?_)
    rw [← Category.assoc, e₁, Category.assoc, reassoc_of% restrict_levelPath σ τ]
  refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation σ)) (g := ω) ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine (pullback.lift_fst_assoc _ _ _ _).trans (e₁.symm.trans ?_)
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine (pullback.lift_snd _ _ _).trans ((congrArg (· ≫ h) e₃.symm).trans ?_)
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm.trans (Category.assoc _ _ _).symm)

include hβ in
/-- It takes sections to sections. -/
theorem isCorrespondenceSection_cylinderPoints {σ : ComposableArrows O n} (r : Δ[n] ⟶ J)
    {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s) :
    IsCorrespondenceSection ω' β' p σ (cylinderPoints h hω σ r ≫ s) := by
  refine ⟨by rw [Category.assoc, hs.1, cylinderPoints_base h hω hβ], fun e he => hs.2 _ ?_⟩
  have h₁ : cylinderPoints h hω σ r ≫ pullback.fst (nerveMap (SubOperation.toOperation σ)) ω =
      pullback.fst _ ω' := pullback.lift_fst _ _ _
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋1⦌)) e
  rw [NatTrans.comp_app_apply] at h₂
  exact (congrArg SubOperation.IsLevelEdge h₂).mpr he

/-- **The cylinder of pullbacks** of a family on correspondences along a map `h : W' ⊗ J ⟶ W`. -/
def familyCylinder : correspondenceFamily ω β p ⊗ J ⟶ correspondenceFamily ω' β' p where
  app _ := ↾fun x => ⟨x.1.1, cylinderPoints h hω x.1.1 (SSet.yonedaEquiv.symm x.2) ≫ x.1.2.1,
    isCorrespondenceSection_cylinderPoints p h hω hβ _ x.1.2.2⟩
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine CorrespondenceSimplex.mk_congr ?_ _ _
    have e : SSet.yonedaEquiv.symm (J.map θ x.2) =
        SSet.stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm x.2 :=
      SSet.yonedaEquiv.injective (by
        rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
        rfl)
    change cylinderPoints h hω _ (SSet.yonedaEquiv.symm (J.map θ x.2)) ≫
        partPoints.restrict ω x.1.1 θ.unop.toOrderHom ≫ x.1.2.1 =
      partPoints.restrict ω' x.1.1 θ.unop.toOrderHom ≫
        cylinderPoints h hω x.1.1 (SSet.yonedaEquiv.symm x.2) ≫ x.1.2.1
    rw [e, ← Category.assoc, ← Category.assoc,
      ← restrict_cylinderPoints h hω x.1.1 (SSet.yonedaEquiv.symm x.2) θ.unop.toOrderHom]
    rfl

/-- The cylinder lies over the operators. -/
theorem familyCylinder_proj :
    familyCylinder p h hω hβ ≫ correspondenceFamily.proj ω' β' p =
      fst _ _ ≫ correspondenceFamily.proj ω β p :=
  rfl

/-- At a point of `J` the cylinder is pullback along `h` at that point. -/
theorem lift_familyCylinder (j : J _⦋0⦌) {g : W' ⟶ W} (hg : lift (𝟙 W') (SSet.const j) ≫ h = g)
    (hgω : g ≫ ω = ω') (hgβ : g ≫ β = β') :
    lift (𝟙 _) (SSet.const j) ≫ familyCylinder p h hω hβ =
      correspondenceFamily.pullback p g hgω hgβ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  refine congrArg (· ≫ x.2.1) ?_
  refine pullback.hom_ext ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm) ?_
  refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)
  rw [← hg, ← Category.assoc, comp_lift, Category.comp_id, levelPair, SSet.comp_const]
  refine congrArg (fun z => lift _ z ≫ h) ?_
  have : SSet.yonedaEquiv.symm ((SSet.const j : _ ⟶ J).app d x) = SSet.const j :=
    SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply]; rfl)
  exact (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) this).trans (SSet.comp_const _ _))).trans
    (SSet.comp_const _ _)

include hω hβ in
/-- Pullbacks along maps joined by an invertible edge are naturally equivalent over every base
under which the cylinder of pullbacks is constant. -/
theorem areNaturallyEquivalentOver_familyCylinder {Z : SSet.{w}}
    (q : correspondenceFamily ω' β' p ⟶ Z) [SSet.InnerFibration q]
    {c : correspondenceFamily ω β p ⟶ Z} (hq : familyCylinder p h hω hβ ≫ q = fst _ _ ≫ c)
    {g₀ g₁ : W' ⟶ W} {j₀ j₁ : J _⦋0⦌} (ε : SSet.Edge j₀ j₁) (hε : IsInvertibleEdge ε)
    (hg₀ : lift (𝟙 W') (SSet.const j₀) ≫ h = g₀) (hg₁ : lift (𝟙 W') (SSet.const j₁) ≫ h = g₁)
    (hω₀ : g₀ ≫ ω = ω') (hβ₀ : g₀ ≫ β = β')
    (hω₁ : g₁ ≫ ω = ω') (hβ₁ : g₁ ≫ β = β') :
    AreNaturallyEquivalentOver q
      (correspondenceFamily.pullback p g₀ hω₀ hβ₀) (correspondenceFamily.pullback p g₁ hω₁ hβ₁) := by
  let e : (Δ[1] : SSet.{w}) ⟶ J := SSet.yonedaEquiv.symm ε.edge
  have he : ∀ i : Fin 2, SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ e =
      (SSet.const (![j₀, j₁] i) : correspondenceFamily ω β p ⟶ J) := fun i => by
    rw [SSet.const_comp]
    refine congrArg SSet.const ?_
    fin_cases i
    · refine Eq.trans ?_ ε.src_eq
      refine congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => J.map φ.op ε.edge) ?_
      ext a
      fin_cases a
      rfl
    · refine Eq.trans ?_ ε.tgt_eq
      refine congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => J.map φ.op ε.edge) ?_
      ext a
      fin_cases a
      rfl
  have hc : correspondenceFamily.pullback p g₀ hω₀ hβ₀ ≫ q = c := by
    rw [← lift_familyCylinder p h hω hβ j₀ hg₀ hω₀ hβ₀, Category.assoc, hq, lift_fst_assoc,
      Category.id_comp]
  refine areNaturallyEquivalentOver_of_transformation
    (correspondenceFamily ω β p ◁ e ≫ familyCylinder p h hω hβ) ?_ ?_ ?_ fun x => ?_
  · rw [← lift_familyCylinder p h hω hβ j₀ hg₀ hω₀ hβ₀, ← Category.assoc]
    refine congrArg (· ≫ familyCylinder p h hω hβ) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerLeft_fst, SSet.ι₀_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, SSet.ι₀_snd, lift_snd]
      exact he 0
  · rw [← lift_familyCylinder p h hω hβ j₁ hg₁ hω₁ hβ₁, ← Category.assoc]
    refine congrArg (· ≫ familyCylinder p h hω hβ) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerLeft_fst, SSet.ι₁_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, SSet.ι₁_snd, lift_snd]
      exact he 1
  · rw [Category.assoc, hq, whiskerLeft_fst_assoc, hc]
  · let ψ : J ⟶ correspondenceFamily ω' β' p :=
      lift (SSet.const x) (𝟙 J) ≫ familyCylinder p h hω hβ
    refine isInvertibleEdge_of_edge_eq ?_ (hε.map ψ)
    change ψ.app _ ε.edge = _
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv ε.edge, ← SSet.yonedaEquiv_comp]
    refine congrArg SSet.yonedaEquiv ?_
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ familyCylinder p h hω hβ) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc, whiskerLeft_fst, lift_fst]
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
        lift_snd_assoc, Category.id_comp]

include hω hβ in
/-- **Pullbacks along maps joined by an invertible edge are naturally equivalent over the
operators.** -/
theorem areNaturallyEquivalentOver_pullback
    [SSet.InnerFibration (correspondenceFamily.proj ω' β' p)]
    {g₀ g₁ : W' ⟶ W} {j₀ j₁ : J _⦋0⦌} (ε : SSet.Edge j₀ j₁) (hε : IsInvertibleEdge ε)
    (hg₀ : lift (𝟙 W') (SSet.const j₀) ≫ h = g₀) (hg₁ : lift (𝟙 W') (SSet.const j₁) ≫ h = g₁)
    (hω₀ : g₀ ≫ ω = ω') (hβ₀ : g₀ ≫ β = β') (hω₁ : g₁ ≫ ω = ω') (hβ₁ : g₁ ≫ β = β') :
    AreNaturallyEquivalentOver (correspondenceFamily.proj ω' β' p)
      (correspondenceFamily.pullback p g₀ hω₀ hβ₀) (correspondenceFamily.pullback p g₁ hω₁ hβ₁) :=
  areNaturallyEquivalentOver_familyCylinder p h hω hβ _ (familyCylinder_proj p h hω hβ) ε hε
    hg₀ hg₁ hω₀ hβ₀ hω₁ hβ₁

/-- Pullback along the identity does nothing. -/
theorem correspondencePullback_id :
    correspondenceFamily.pullback p (𝟙 W) (Category.id_comp ω) (Category.id_comp β) = 𝟙 _ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine CorrespondenceSimplex.mk_congr ((congrArg (· ≫ x.2.1) (pullback.hom_ext ?_ ?_)).trans
    (Category.id_comp _)) _ _
  · exact (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm
  · exact (pullback.lift_snd _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Pullbacks compose contravariantly. -/
theorem correspondencePullback_comp {W'' : SSet.{w}} {ω'' : W'' ⟶ nerve (Operation π)}
    {β'' : W'' ⟶ B} (g : W' ⟶ W) (g' : W'' ⟶ W') (hω₀ : g ≫ ω = ω') (hβ₀ : g ≫ β = β')
    (hω₁ : g' ≫ ω' = ω'') (hβ₁ : g' ≫ β' = β'') :
    correspondenceFamily.pullback p g hω₀ hβ₀ ≫ correspondenceFamily.pullback p g' hω₁ hβ₁ =
      correspondenceFamily.pullback p (g' ≫ g) (by rw [Category.assoc, hω₀, hω₁])
        (by rw [Category.assoc, hβ₀, hβ₁]) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.2.1) (pullback.hom_ext ?_ ?_))
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_fst _ _ _))).trans (pullback.lift_fst _ _ _).symm
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (pullback.lift_snd _ _ _)).trans
        (Category.assoc _ _ _))))).trans (pullback.lift_snd _ _ _).symm

end LanglandsTheory
