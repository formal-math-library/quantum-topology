import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.LineChange

/-!
# From the two charts to the projective line

The de Rham prestack of the union of the two standard charts has the sheaves of that of the
projective line over every point, and that of the final scheme is the point.  So a bound on pushes
from the union over the point gives the bound on pushes from the projective line over the final
scheme.

## Main results

* `LanglandsTheory.mem_pointsOver_compl_range_chart`: the points off the first chart;
* `LanglandsTheory.lineBound_of_union`: the bound.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicGeometry InfinityCat
  InfinityFoundations DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k]

/-- A field point that misses the image of the first chart of the union lies over the complement
of the first chart of the projective line. -/
theorem mem_pointsOver_compl_range_chart {T : Prestack k}
    (f : T ⟶ deRhamOfFunctor.obj (⨆ j, LineCover.chartImage k j).toFunctor)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {p : (dgPoints T : SSet.{u + 1}) _⦋0⦌}
    (hp : (dgPoints.algebra T).app _ p = algebraVertex R) (hR : IsFieldAlgebra R)
    (h : (Hom.points f).app _ p.1.1 ∉
      Set.range ((Hom.points (deRhamOfFunctor.map (LineCover.toUnion k 0))).app (op ⦋0⦌))) :
    p ∈ pointsOver (X₀ := Over.mk (projectiveLine k).hom) (W := ClassicalPrestack.ofFunctor
        ((Scheme.schemePoints (CommRingCat.of k)).obj (Over.mk (projectiveLine k).hom)))
      (BasedFunctor.id _) (f ≫ deRhamOfFunctor.map (⨆ j, LineCover.chartImage k j).ι)
      (Set.range (projectiveLine.chart k 0))ᶜ := by
  let X := Over.mk (projectiveLine k).hom
  have : IsSeparated X.hom := inferInstanceAs (IsSeparated (projectiveLine k).hom)
  have : LocallyOfFiniteType X.hom := inferInstanceAs (LocallyOfFiniteType (projectiveLine k).hom)
  have : QuasiCompact X.hom := inferInstanceAs (QuasiCompact (projectiveLine k).hom)
  have : IsOpenImmersion (projectiveLine.chart k 0) := inferInstance
  have hcut := Kashiwara.cutOut_pointsLandingIn (X₀ := X) (W := ClassicalPrestack.ofFunctor
    ((Scheme.schemePoints (CommRingCat.of k)).obj X)) (BasedFunctor.id _)
    (U := Set.range (projectiveLine.chart k 0))
    (projectiveLine.chart k 0).isOpenEmbedding.isOpen_range
  refine (hcut.mem_or_mem_of_isField
    (f ≫ deRhamOfFunctor.map (⨆ j, LineCover.chartImage k j).ι) hp hR.1).resolve_right
    fun hmem => h ?_
  let x := (Hom.points f).app _ p.1.1
  let e := deRhamPointAt (⨆ j, LineCover.chartImage k j).toFunctor x
  let g : ((algSpec (CommRingCat.of k)).obj (op e.1)).left ⟶ (projectiveLine k).left :=
    (e.2.1 : _ ⟶ X).left
  have he : Set.range g ⊆ Set.range (projectiveLine.chart k 0) := hmem
  let l := IsOpenImmersion.lift (projectiveLine.chart k 0) g he
  let q : (algSpec (CommRingCat.of k)).obj (op e.1) ⟶
      LanglandsStatement.ProjectiveLine.chartLine k :=
    Over.homMk l (by
      change l ≫ _ = _
      exact (congrArg (l ≫ ·) (projectiveLine.chart_hom k 0).symm).trans
        ((IsOpenImmersion.lift_fac_assoc (projectiveLine.chart k 0) g he _).trans
          (Over.w (e.2.1 : _ ⟶ X))))
  refine (range_deRhamMap_ofFunctorMap _ (LineCover.injective_toUnion k 0)).ge (op ⦋0⦌)
    fun v => ?_
  obtain rfl : v = 𝟙 ⦋0⦌ := SimplexCategory.isTerminalZero.hom_ext _ _
  have hid : ((ClassicalPrestack.ofFunctor
      (⨆ j, LineCover.chartImage k j).toFunctor).deRham.points.map (𝟙 ⦋0⦌ : ⦋0⦌ ⟶ ⦋0⦌).op) x = x :=
    ConcreteCategory.congr_hom ((ClassicalPrestack.ofFunctor
      (⨆ j, LineCover.chartImage k j).toFunctor).deRham.points.map_id (op ⦋0⦌)) x
  rw [deRhamImage]
  refine hid.symm ▸ ⟨LanglandsStatement.ProjectiveLine.chartCoordinateAt q, Subtype.ext ?_⟩
  refine (congrArg (· ≫ LanglandsStatement.ProjectiveLine.chartIncl k 0)
    (LanglandsStatement.ProjectiveLine.chartPointOf_chartCoordinateAt q)).trans ?_
  exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac (projectiveLine.chart k 0) g he)

/-- A bound on pushes from `Y` over the point is one on pushes from `X` over an isomorphic base, if
`Y ⟶ X` has the same sheaves over every algebra. -/
private theorem fieldBound_of_toPoint {X Y Z : Prestack k} (a : Y ⟶ X) (p₀ : X ⟶ Z)
    (τ : Z ⟶ point k) [IsIso τ] {A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    (s : Prestack.Spec A ⟶ Z)
    (ha : (sheafPullback (fibreProduct.mapLeft (g := s ≫ τ) a
      (hom_eq_toPoint (a ≫ toPoint X)))).IsEquivalence) {m m' : ℤ}
    {P : qcohHo.obj (op (fibreProduct (toPoint Y) (s ≫ τ))) → Prop}
    (h : ∀ M : qcohHo.obj (op (fibreProduct (toPoint Y) (s ≫ τ))), fieldBound _ m M → P M →
      ∀ (N : qcohHo.obj (op (pathReplacement (s ≫ τ)))) (η : M ⟶ (sheafPullback
        (fibreProduct.toPathReplacement _ (s ≫ τ))).obj N), (sheafPullback
          (fibreProduct.toPathReplacement _ (s ≫ τ))).IsUniversalArrowTo η → fieldBound _ m' N)
    {M : qcohHo.obj (op (fibreProduct p₀ s))} (hM : fieldBound _ m M)
    (hP : ∀ e : fibreProduct (toPoint Y) (s ≫ τ) ⟶ fibreProduct p₀ s,
      e ≫ fibreProduct.fst p₀ s = fibreProduct.fst _ (s ≫ τ) ≫ a → P ((sheafPullback e).obj M))
    {N : qcohHo.obj (op (pathReplacement s))}
    {η : M ⟶ (sheafPullback (fibreProduct.toPathReplacement p₀ s)).obj N}
    (hη : (sheafPullback (fibreProduct.toPathReplacement p₀ s)).IsUniversalArrowTo η) :
    fieldBound _ m' ((sheafPullback (pathReplacement.incl s)).obj N) := by
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have : SSet.InnerFibration (moduleFamilyProj k) := hfam.1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let σ := fibreProduct.fst (toPoint X) τ
  have hσ : IsPointwiseEquivalence σ := isPointwiseEquivalence_of_rlp
    ((isPointwiseEquivalence_of_rlp (have : IsIso (Hom.points τ) :=
      inferInstanceAs (IsIso ((Over.forget _).map ((ObjectProperty.ι _).map τ)))
      MorphismProperty.rlp_of_isIso _ _)).rlp_monomorphisms_fst (toPoint X))
  have hσw : σ ≫ p₀ = fibreProduct.snd (toPoint X) τ := by
    rw [← cancel_mono τ]
    exact (hom_eq_toPoint _).trans (hom_eq_toPoint _).symm
  have hσe : (sheafPullback (fibreProduct.mapLeft (g := s) σ hσw)).IsEquivalence := by
    have key : ∀ {q : fibreProduct (toPoint X) τ ⟶ Z} (hq : σ ≫ p₀ = q),
        (sheafPullback (fibreProduct.mapLeft (g := s) σ hq)).IsEquivalence := by
      rintro _ rfl
      exact hσ.isEquivalence_qcohHo_map_mapLeft p₀ s
    exact key hσw
  let e := fibreProduct.mapLeft (g := s ≫ τ) a (hom_eq_toPoint (a ≫ toPoint X)) ≫
    fibreProduct.pasteSnd (toPoint X) τ s ≫ fibreProduct.mapLeft σ hσw
  have : (sheafPullback e).IsEquivalence := by
    have := isEquivalence_qcohHo_map_pasteSnd (toPoint X) τ s
    rw [show sheafPullback e = _ from
      (sheafPullback_comp _ _).trans (congrArg (· ⋙ _) (sheafPullback_comp _ _))]
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _
      (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ ‹_› ‹_›) ‹_›
  let ι : pathReplacement (s ≫ τ) ⟶ pathReplacement s :=
    fibreProduct.snd (𝟙 _) (s ≫ τ) ≫ pathReplacement.incl s
  have : (sheafPullback ι).IsEquivalence := isEquivalence_qcohHo_map_snd_incl τ s
  have hsq : e ≫ fibreProduct.toPathReplacement p₀ s =
      fibreProduct.toPathReplacement (toPoint Y) (s ≫ τ) ≫ ι := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (mapLeft_comp_toPathReplacement hσw)).trans
        (fibreProduct.pasteSnd_toPathReplacement (toPoint X) τ s)))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ι) (mapLeft_comp_toPathReplacement _))
  have hfst : e ≫ fibreProduct.fst p₀ s = fibreProduct.fst _ (s ≫ τ) ≫ a := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (fibreProduct.mapLeft_fst σ hσw)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) (fibreProduct.lift_fst _ _ _)).trans
          (fibreProduct.mapRight_fst _ _)))))).trans ?_
    exact fibreProduct.mapLeft_fst _ _
  have hN := h _ (fieldBound_sheafPullback e hM) (hP e hfst) _ _
    ((CategoryTheory.Functor.IsUniversalArrowTo.map_equivalence_congr_iff
      (sheafPullback_square hsq) η).2 hη)
  exact (congrArg (fieldBound _ m') (sheafPullback_obj_eq (φ := pathReplacement.incl s)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pathReplacement.incl s)
      (pathReplacement.incl_snd _)).trans (Category.id_comp _))) N)).mp
    (fieldBound_sheafPullback (pathReplacement.incl (s ≫ τ)) hN)

/-- The de Rham prestack of the final scheme is the point. -/
private theorem isIso_toPoint_final :
    IsIso (toPoint ((schemeDeRham k).obj (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) := by
  have := isIso_proj_schemeDeRham_final (k := k)
  let τ := toPoint ((schemeDeRham k).obj (Over.mk (𝟙 (Spec (CommRingCat.of k)))))
  have : IsIso ((Over.forget _).map τ.hom) := this
  have : IsIso ((ObjectProperty.ι _).map τ) :=
    show IsIso τ.hom from isIso_of_reflects_iso τ.hom (Over.forget _)
  exact isIso_of_reflects_iso τ (ObjectProperty.ι _)

/-- **The bound over the projective line from the bound over the union of its charts.** -/
theorem lineBound_of_union {m m' : ℤ}
    (h : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra R →
      ∀ (s : Prestack.Spec ((toAnimated k).app _ (algebraVertex R)) ⟶ point k)
        (M : qcohHo.obj (op (fibreProduct
          (toPoint (deRhamOfFunctor.obj (⨆ j, LineCover.chartImage k j).toFunctor)) s))),
        fieldBound _ m M →
        (∀ (R' : {R : CommDGAlgCat.{u} k // IsSemifree R})
          (p : (dgPoints (fibreProduct
            (toPoint (deRhamOfFunctor.obj (⨆ j, LineCover.chartImage k j).toFunctor)) s) :
              SSet.{u + 1}) _⦋0⦌),
          (dgPoints.algebra _).app _ p = algebraVertex R' → IsFieldAlgebra R' →
          (Hom.points (fibreProduct.fst
            (toPoint (deRhamOfFunctor.obj (⨆ j, LineCover.chartImage k j).toFunctor)) s)).app _
              p.1.1 ∉
            Set.range ((Hom.points (deRhamOfFunctor.map (LineCover.toUnion k 0))).app (op ⦋0⦌)) →
          ∀ d a, ((valueTuple _ M.as.as p).obj a).toDGModule.HomologyVanishes d) →
        ∀ (N : qcohHo.obj (op (pathReplacement s)))
          (η : M ⟶ (sheafPullback (fibreProduct.toPathReplacement _ s)).obj N),
          (sheafPullback (fibreProduct.toPathReplacement _ s)).IsUniversalArrowTo η →
            fieldBound _ m' N) :
    lineBound (k := k) m m' := by
  intro R hR s M hM hzero N η hη
  have := isIso_toPoint_final (k := k)
  refine fieldBound_of_toPoint (k := k) (deRhamOfFunctor.map (⨆ j, LineCover.chartImage k j).ι) _
    (toPoint ((schemeDeRham k).obj (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) s
    (LineCover.isEquivalence_sheafPullback_union k (isEquivalence_toAnimated k) _ _) (h R hR _) hM
    (fun e hfst R' p hp hR' hoff d => ?_) hη
  refine zeroAtFieldPoints_sheafPullback (X := Over.mk (projectiveLine k).hom)
    (fibreProduct.fst _ s) e hzero R' p hp hR' ?_ d
  exact (congrArg (fun r => p ∈ pointsOver _ r _) hfst).mpr
    (mem_pointsOver_compl_range_chart _ hp hR' hoff)

end LanglandsTheory

end
