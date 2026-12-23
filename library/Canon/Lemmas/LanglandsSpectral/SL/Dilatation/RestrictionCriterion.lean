import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationRestrict
import Canon.Lemmas.InfinityCat.EvaluationEquivalence
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseInitial
import Canon.Lemmas.InfinityCat.LocalAlongLifts
import Canon.Lemmas.Export.Higher.PullbackMapInvariance
import Canon.Lemmas.InfinityCat.ReflectiveRestriction

/-!
# Extensions of a family of maps along a map of ends

Let `j : D ⟶ N` be a monomorphism over a quasicategory, `W` a left fibration and `σ` a family over
`V` of maps from `D` to `W`.  The fibre product of `σ` with restriction along `j` consists of the
extensions of the family to `N`.  A left fibration `T` over `V` with an extension `φ` of the family
maps to it; if `φ` identifies the maps to `T` from representables with the extensions, the map is
a fibrewise weak equivalence, so a strongly initial vertex of `T` gives one of the fibre product.

## Main definitions and results

* `LanglandsSpectral.MappingFamilies.extensions`, `LanglandsSpectral.MappingFamilies.extensionMap`.
* `LanglandsSpectral.MappingFamilies.exists_isStronglyInitial_pullback_precomp`: the criterion.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace LanglandsSpectral.MappingFamilies

open InfinityCat InfinityCat.mappingFibration

variable {S : SSet.{u}} {N D W V : Over S} (j : D ⟶ N)

/-- Evaluation after restriction of the ends. -/
theorem pairsEnd_evalMap (W : Over S) :
    pairsEnd j (mappingFibration N W) ≫ evalMap N W =
      pairsMap (precomp j W).left (Over.w (precomp j W)) D.hom ≫ evalMap D W := by
  have hN : evalMap N W = (uncurry (𝟙 (mappingFibration N W))).left := by
    refine Eq.trans (Category.id_comp _).symm (congrArg (· ≫ evalMap N W) ?_)
    exact pullback.hom_ext
      ((Category.id_comp _).trans ((Category.comp_id _).symm.trans (pullback.lift_fst _ _ _).symm))
      ((Category.id_comp _).trans (pullback.lift_snd _ _ _).symm)
  have hD : (uncurry (precomp j W)).left =
      pairsMap (precomp j W).left (Over.w (precomp j W)) D.hom ≫ evalMap D W := rfl
  rw [hN, ← hD, ← constTriple_adjunctMap, ← constTriple_adjunctMap,
    ← reassoc_of% constTriple_endMap j (mappingFibration N W), ← adjunctMap_precomp,
    Category.id_comp]

/-- The pairs of maps out of `X` are natural in the ends. -/
theorem pairsEnd_evaluationPair (Y X : Over S) :
    (pairsEnd j X ▷ mapOver X.hom Y.hom) ≫ evaluationPair (N := N) X =
      evaluationPair (N := D) X ≫ pairsEnd j Y := by
  refine pullback.hom_ext ?_ ?_
  · simp only [pairsEnd, Category.assoc, evaluationPair_fst, pullback.lift_fst,
      ← comp_whiskerRight_assoc]
  · simp only [pairsEnd, Category.assoc, evaluationPair_snd, evaluationPair_snd_assoc,
      pullback.lift_snd, whiskerRight_fst_assoc]

/-- Evaluation followed by restriction of the ends. -/
theorem evaluationMap_precomp_pairsEnd {Y : Over S} (ε : pullback Y.hom N.hom ⟶ W.left)
    (hε : ε ≫ W.hom = pullback.snd Y.hom N.hom ≫ N.hom) (X : Over S) :
    evaluationMap ε hε X ≫ mapOver.precomp (pairsEnd j X) (pairsEnd_hom j X) W.hom =
      evaluationMap (K := Y) (N := D) (pairsEnd j Y ≫ ε)
        (by rw [Category.assoc, hε, pairsEnd_hom]) X := by
  refine mapOver.hom_ext _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
    whisker_exchange_assoc, whiskerLeft_evaluationMap_ev, whiskerLeft_evaluationMap_ev,
    ← Category.assoc, pairsEnd_evaluationPair, Category.assoc]

omit j in
/-- Composition with a map over the base acts by evaluation along the map of pairs. -/
theorem postcomp_evaluationMap' {Y Z : Over S} (p : Y ⟶ Z) (ε : pullback Z.hom N.hom ⟶ W.left)
    (hε : ε ≫ W.hom = pullback.snd Z.hom N.hom ≫ N.hom) (X : Over S) :
    mapOver.postcomp X.hom p.left (Over.w p) ≫ evaluationMap ε hε X =
      evaluationMap (pairsMap p.left (Over.w p) N.hom ≫ ε)
        (by rw [Category.assoc, hε, pairsMap_hom]) X := by
  refine mapOver.hom_ext _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_evaluationMap_ev,
    whiskerLeft_evaluationMap_ev, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ ε) (pullback.hom_ext ?_ ?_)
  · simp only [evaluationPair, pairsMap, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc, whisker_exchange_assoc, mapOver.whiskerLeft_postcomp_ev]
  · simp only [evaluationPair, pairsMap, Category.assoc, pullback.lift_snd, whiskerLeft_fst_assoc]

omit j in
/-- The pairs of maps over `V` lie over those of the map to `V`. -/
theorem forgetLift_evaluationPair {X Y : Over S} (ξ : X ⟶ V) (p : Y ⟶ V) :
    (pullback X.hom N.hom ◁ mapOver.forgetLift p.left (Over.w p) ξ.left (Over.w ξ)) ≫
        evaluationPair X ≫ pairsMap p.left (Over.w p) N.hom =
      fst _ _ ≫ pairsMap ξ.left (Over.w ξ) N.hom := by
  refine pullback.hom_ext ?_ ?_
  · simp only [pairsMap, Category.assoc, pullback.lift_fst, evaluationPair_fst_assoc]
    rw [whisker_exchange_assoc, mapOver.forgetLift,
      reassoc_of% (mapOver.whiskerLeft_curry_ev X.hom Y.hom (mapOver.ev ξ.left p.left)
        (by rw [← Over.w p, reassoc_of% mapOver.ev_comp ξ.left p.left, Over.w ξ])),
      mapOver.ev_comp, whiskerRight_fst_assoc]
  · simp only [pairsMap, Category.assoc, pullback.lift_snd, evaluationPair_snd,
      whiskerLeft_fst_assoc]

variable (σ : V ⟶ mappingFibration D W)

/-- The family of maps out of `D`, evaluated. -/
abbrev familyEval : pullback V.hom D.hom ⟶ W.left :=
  pairsMap σ.left (Over.w σ) D.hom ≫ evalMap D W

theorem familyEval_hom : familyEval σ ≫ W.hom = pullback.snd V.hom D.hom ≫ D.hom := by
  rw [Category.assoc, evalMap_hom, pairsMap_hom]

/-- The family pulled back along `ξ`, as a point of the maps out of `X ×_S D`. -/
def familyPoint {X : Over S} (ξ : X ⟶ V) :
    (Δ[0] : SSet.{u}) ⟶ mapOver (pullback.snd X.hom D.hom ≫ D.hom) W.hom :=
  mapOver.curry _ _ (fst _ _ ≫ pairsMap ξ.left (Over.w ξ) D.hom ≫ familyEval σ)
    (by rw [Category.assoc, Category.assoc, familyEval_hom, pairsMap_hom])

/-- The extensions to `N` of the family pulled back along `ξ`. -/
abbrev extensions {X : Over S} (ξ : X ⟶ V) : SSet.{u} :=
  pullback (mapOver.precomp (pairsEnd j X) (pairsEnd_hom j X) W.hom) (familyPoint σ ξ)

variable {j σ}

/-- Evaluation along an extension lands in the extensions. -/
theorem forgetLift_evaluationMap_precomp {X Y : Over S} (ξ : X ⟶ V) (p : Y ⟶ V)
    (ε : pullback Y.hom N.hom ⟶ W.left) (hε : ε ≫ W.hom = pullback.snd Y.hom N.hom ≫ N.hom)
    (hc : pairsEnd j Y ≫ ε = pairsMap p.left (Over.w p) D.hom ≫ familyEval σ) :
    (mapOver.forgetLift p.left (Over.w p) ξ.left (Over.w ξ) ≫ evaluationMap ε hε X) ≫
        mapOver.precomp (pairsEnd j X) (pairsEnd_hom j X) W.hom =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ familyPoint σ ξ := by
  rw [Category.assoc, evaluationMap_precomp_pairsEnd]
  refine mapOver.hom_ext _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_evaluationMap_ev,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, familyPoint,
    mapOver.whiskerLeft_curry_ev, whiskerLeft_fst_assoc, hc,
    reassoc_of% forgetLift_evaluationPair (N := D) ξ p]

/-- **Evaluation along an extension**, on maps over `V`. -/
def extensionMap {X Y : Over S} (ξ : X ⟶ V) (p : Y ⟶ V)
    (ε : pullback Y.hom N.hom ⟶ W.left) (hε : ε ≫ W.hom = pullback.snd Y.hom N.hom ≫ N.hom)
    (hc : pairsEnd j Y ≫ ε = pairsMap p.left (Over.w p) D.hom ≫ familyEval σ) :
    mapOver ξ.left p.left ⟶ extensions j σ ξ :=
  pullback.lift (mapOver.forgetLift p.left (Over.w p) ξ.left (Over.w ξ) ≫ evaluationMap ε hε X)
    (SSet.stdSimplex.isTerminalObj₀.from _) (forgetLift_evaluationMap_precomp ξ p ε hε hc)

variable (j σ)

/-- **The criterion.**  A left fibration over `V` with an extension of the family that is
universal at representables, which meet every vertex up to an invertible edge, gives the fibre
product a strongly initial vertex with its own. -/
theorem exists_isStronglyInitial_pullback_precomp [SSet.Quasicategory S] [Mono j.left]
    (hW : SSet.leftFibrations W.hom) (hV : SSet.leftFibrations V.hom) {T : Over S} (p : T ⟶ V)
    (hp : SSet.leftFibrations p.left) {t₀ : T.left _⦋0⦌} (ht₀ : IsStronglyInitial t₀)
    (φ : pullback T.hom N.hom ⟶ W.left) (hφ : φ ≫ W.hom = pullback.snd T.hom N.hom ≫ N.hom)
    (hc : pairsEnd j T ≫ φ = pairsMap p.left (Over.w p) D.hom ≫ familyEval σ)
    (h : ∀ x : V.left _⦋0⦌, ∃ (X : Over S) (ξ : X ⟶ V) (t : X.left _⦋0⦌),
      SSet.leftFibrations X.hom ∧ SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u}) ⟶ X.left) ∧
        (∃ e : SSet.Edge (ξ.left.app _ t) x, InfinityCat.IsInvertibleEdge e) ∧
          HigherCat.IsWeakEquivalence (extensionMap ξ p φ hφ hc)) :
    ∃ c : (pullback (precomp j W).left σ.left) _⦋0⦌, IsStronglyInitial c := by
  let r := precomp j W
  let pP := pullback.snd r.left σ.left
  have sqP := IsPullback.of_hasPullback r.left σ.left
  have hr : SSet.leftFibrations r.left := leftFibrations_precomp j hW
  have hpP : SSet.leftFibrations pP :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sqP hr
  let P : Over S := Over.mk (pP ≫ V.hom)
  let q : P ⟶ V := Over.homMk pP rfl
  let f : P ⟶ mappingFibration N W := Over.homMk (pullback.fst r.left σ.left) (by
    rw [← Over.w r, ← Category.assoc, pullback.condition, Category.assoc, Over.w σ]
    rfl)
  let εP : pullback P.hom N.hom ⟶ W.left := pairsMap f.left (Over.w f) N.hom ≫ evalMap N W
  have hεP : εP ≫ W.hom = pullback.snd P.hom N.hom ≫ N.hom := by
    rw [Category.assoc, evalMap_hom, pairsMap_hom]
  have hcP : pairsEnd j P ≫ εP = pairsMap q.left (Over.w q) D.hom ≫ familyEval σ := by
    have e : pairsEnd j P ≫ pairsMap f.left (Over.w f) N.hom =
        pairsMap f.left (Over.w f) D.hom ≫ pairsEnd j (mappingFibration N W) := by
      refine pullback.hom_ext ?_ ?_ <;>
        simp only [pairsEnd, pairsMap, Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    rw [← Category.assoc (pairsEnd j P), e, Category.assoc, pairsEnd_evalMap, familyEval,
      ← Category.assoc, ← Category.assoc (pairsMap q.left _ _)]
    refine congrArg (· ≫ evalMap D W) (pullback.hom_ext ?_ ?_) <;>
      simp only [pairsMap, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc]
    exact congrArg (pullback.fst P.hom D.hom ≫ ·) pullback.condition
  have hMN := leftFibrations_hom (N := N) hW
  have hMD := leftFibrations_hom (N := D) hW
  have : SSet.KanComplex (Δ[0] : SSet.{u}) :=
    (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (𝟙 _) SSet.stdSimplex.isTerminalObj₀).2
      inferInstance
  have hPw : ∀ {X : Over S} (ξ : X ⟶ V), SSet.leftFibrations X.hom →
      HigherCat.IsWeakEquivalence (extensionMap ξ q εP hεP hcP) := by
    intro X ξ hX
    have := mono_pairsEnd j X
    have := hW.fibration_precomp (pairsEnd j X) (pairsEnd_hom j X)
    have := mapOver.fibration_postcomp hMD hr (Over.w r) X.hom
    have := hMN.kanComplex_mapOver X.hom
    have := hMD.kanComplex_mapOver X.hom
    have := hW.kanComplex_mapOver (pullback.snd X.hom N.hom ≫ N.hom)
    have := hW.kanComplex_mapOver (pullback.snd X.hom D.hom ≫ D.hom)
    let G := evaluationMap (evalMap D W) (evalMap_hom D W) X
    let A := evaluationMap (evalMap N W) (evalMap_hom N W) X
    have hσ : (ξ.left ≫ σ.left) ≫ (mappingFibration D W).hom = X.hom := by
      rw [Category.assoc, Over.w σ, Over.w ξ]
    have hf : mapOver.postcomp X.hom r.left (Over.w r) ≫ G =
        A ≫ mapOver.precomp (pairsEnd j X) (pairsEnd_hom j X) W.hom := by
      rw [postcomp_evaluationMap', evaluationMap_precomp_pairsEnd]
      congr 1
      exact (pairsEnd_evalMap j W).symm
    have hg : mapOver.curry X.hom (mappingFibration D W).hom (fst X.left Δ[0] ≫ ξ.left ≫ σ.left)
        (by rw [Category.assoc, hσ]) ≫ G = 𝟙 _ ≫ familyPoint σ ξ := by
      refine mapOver.hom_ext _ _ ?_
      rw [Category.id_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        whiskerLeft_evaluationMap_ev, familyPoint, mapOver.whiskerLeft_curry_ev, familyEval]
      simp only [← Category.assoc]
      refine congrArg (· ≫ evalMap D W) (pullback.hom_ext ?_ ?_)
      · simp only [pairsMap, Category.assoc, pullback.lift_fst, evaluationPair_fst,
          pullback.lift_fst_assoc]
        rw [whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, whiskerRight_fst_assoc]
      · simp only [pairsMap, Category.assoc, pullback.lift_snd, evaluationPair_snd,
          whiskerLeft_fst_assoc]
    let ω : mapOver (ξ.left ≫ σ.left) r.left ⟶ extensions j σ ξ :=
      pullback.lift (mapOver.forgetLift r.left (Over.w r) _ hσ ≫ A)
        (SSet.stdSimplex.isTerminalObj₀.from _) (by
          rw [Category.assoc, ← hf, reassoc_of% (mapOver.isPullback_postcomp_fibre (Over.w r)
            (ξ.left ≫ σ.left) hσ).w, hg, Category.id_comp])
    have hω : HigherCat.IsWeakEquivalence ω :=
      Export.isWeakEquivalence_of_isPullback_cospan
        (isHomotopyEquivalence_evaluationMap_eval (N := N) X hX hW).isWeakEquivalence
        (HigherCat.isWeakEquivalence_of_isIso (𝟙 _))
        (isHomotopyEquivalence_evaluationMap_eval (N := D) X hX hW).isWeakEquivalence hf hg
        (mapOver.isPullback_postcomp_fibre (Over.w r) (ξ.left ≫ σ.left) hσ)
        (IsPullback.of_hasPullback _ _) (pullback.lift_fst _ _ _)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    have e : extensionMap ξ q εP hεP hcP = (mapOverIsoOfIsPullback sqP ξ.left).hom ≫ ω := by
      refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      have e' : mapOver.forgetLift q.left (Over.w q) ξ.left (Over.w ξ) ≫
          mapOver.postcomp X.hom f.left (Over.w f) = (mapOverIsoOfIsPullback sqP ξ.left).hom ≫
            mapOver.forgetLift r.left (Over.w r) (ξ.left ≫ σ.left) hσ := by
        refine mapOver.hom_ext _ _ ?_
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.forgetLift,
          mapOverIsoOfIsPullback, mapOver.whiskerLeft_postcomp_ev,
          reassoc_of% mapOver.whiskerLeft_curry_ev]
        rfl
      refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ ((congrArg (_ ≫ ·)
        (pullback.lift_fst _ _ _).symm).trans (Category.assoc _ _ _).symm))
      refine ((congrArg (_ ≫ ·) (postcomp_evaluationMap' f (evalMap N W) (evalMap_hom N W)
        X).symm).trans (Category.assoc _ _ _).symm).trans ?_
      exact (congrArg (· ≫ A) e').trans (Category.assoc _ _ _)
    rw [e]
    exact (HigherCat.isWeakEquivalence_of_isIso (mapOverIsoOfIsPullback sqP ξ.left).hom).comp hω
  -- the map from `T`
  have hT : SSet.leftFibrations T.hom := Over.w p ▸
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ hp hV
  have := mono_pairsEnd j T
  have := hW.fibration_precomp (pairsEnd j T) (pairsEnd_hom j T)
  have := hW.kanComplex_mapOver (pullback.snd T.hom N.hom ≫ N.hom)
  have := hW.kanComplex_mapOver (pullback.snd T.hom D.hom ≫ D.hom)
  have : SSet.KanComplex (mapOver p.left q.left) := hpP.kanComplex_mapOver p.left
  have : Fibration (pullback.snd (mapOver.precomp (pairsEnd j T) (pairsEnd_hom j T) W.hom)
      (familyPoint σ p)) :=
    HigherCat.fibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have hKE : SSet.KanComplex (extensions j σ p) :=
    CobordismProgram.kanComplex_of_fibration (pullback.snd
      (mapOver.precomp (pairsEnd j T) (pairsEnd_hom j T) W.hom) (familyPoint σ p))
  obtain ⟨g, -, hg⟩ := (hPw p hT).exists_homotopyInverse
  obtain ⟨G⟩ := HigherCat.nonempty_homotopy_of_mk_eq hg
  let φv : (Δ[0] : SSet.{u}) ⟶ extensions j σ p :=
    pullback.lift (mapOver.curry _ _ (fst _ _ ≫ φ) (by rw [Category.assoc, hφ])) (𝟙 _) (by
      refine mapOver.hom_ext _ _ ?_
      rw [Category.id_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev,
        whiskerRight_fst_assoc, familyPoint, mapOver.whiskerLeft_curry_ev, hc])
  obtain ⟨l, hl₀, hl₁⟩ := exists_edge_of_homotopy G φv
  obtain ⟨t, ht⟩ : ∃ t, t = φv ≫ g := ⟨_, rfl⟩
  rw [← Category.assoc, ← ht] at hl₀
  let Θ : T ⟶ P := Over.homMk (timesPoint T.left ≫ (T.left ◁ t) ≫ mapOver.ev _ _) (by
    change (timesPoint T.left ≫ (T.left ◁ t) ≫ mapOver.ev p.left q.left) ≫ q.left ≫ V.hom = _
    simp only [Category.assoc]
    rw [reassoc_of% mapOver.ev_comp p.left q.left, whiskerLeft_fst_assoc, lift_fst_assoc,
      Category.id_comp, Over.w p])
  have hΘ : Θ.left ≫ pP = p.left := by
    change (timesPoint T.left ≫ (T.left ◁ t) ≫ mapOver.ev p.left q.left) ≫ q.left = _
    simp only [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc, lift_fst_assoc,
      Category.id_comp]
  have hεΘ : (pairsMap Θ.left (Over.w Θ) N.hom ≫ εP) ≫ W.hom =
      pullback.snd T.hom N.hom ≫ N.hom := by rw [Category.assoc, hεP, pairsMap_hom]
  have hcΘ : pairsEnd j T ≫ pairsMap Θ.left (Over.w Θ) N.hom ≫ εP =
      pairsMap p.left (Over.w p) D.hom ≫ familyEval σ := by
    have e : pairsEnd j T ≫ pairsMap Θ.left (Over.w Θ) N.hom =
        pairsMap Θ.left (Over.w Θ) D.hom ≫ pairsEnd j P := by
      refine pullback.hom_ext ?_ ?_ <;>
        simp only [pairsEnd, pairsMap, Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    rw [← Category.assoc, e, Category.assoc, hcP, ← Category.assoc]
    refine congrArg (· ≫ familyEval σ) (pullback.hom_ext ?_ ?_) <;>
      simp only [pairsMap, q, Over.homMk_left, Category.assoc, pullback.lift_fst,
        pullback.lift_snd, pullback.lift_fst_assoc, hΘ]
  -- the homotopy to `φ`, relative to `D`
  let l' := l ≫ pullback.fst _ _
  let H : pullback T.hom N.hom ⊗ Δ[1] ⟶ W.left := (_ ◁ l') ≫ mapOver.ev _ _
  have hH : H ≫ W.hom = fst _ _ ≫ pullback.snd T.hom N.hom ≫ N.hom := by
    rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]
  have hHD : (pairsEnd j T ▷ Δ[1]) ≫ H =
      fst _ _ ≫ pairsMap p.left (Over.w p) D.hom ≫ familyEval σ := by
    have e : l' ≫ mapOver.precomp (pairsEnd j T) (pairsEnd_hom j T) W.hom =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ familyPoint σ p := by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ familyPoint σ p) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [← whisker_exchange_assoc, ← mapOver.whiskerLeft_precomp_ev (pairsEnd j T)
        (pairsEnd_hom j T), ← MonoidalCategory.whiskerLeft_comp_assoc, e,
      MonoidalCategory.whiskerLeft_comp_assoc, familyPoint, mapOver.whiskerLeft_curry_ev,
      whiskerLeft_fst_assoc]
  have hι : ∀ i : Fin 2, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H =
      timesPoint _ ≫ (pullback T.hom N.hom ◁
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ l')) ≫ mapOver.ev _ _ := fun i => by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← Category.assoc (timesPoint _),
      lift_whiskerLeft, SSet.comp_const]
  have h₀ : SSet.ι₀ ≫ H = pairsMap Θ.left (Over.w Θ) N.hom ≫ εP := by
    refine (hι 0).trans ?_
    rw [show SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ l' =
      (t ≫ mapOver.forgetLift q.left (Over.w q) p.left (Over.w p)) ≫
        evaluationMap εP hεP T from by
      rw [← Category.assoc, hl₀, Category.assoc, Category.assoc]
      exact congrArg (t ≫ ·) (pullback.lift_fst _ _ _)]
    refine timesPoint_comp_evaluationMap T _ εP hεP _ (Over.w Θ) ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.forgetLift,
      mapOver.whiskerLeft_curry_ev]
    simp only [Θ, Over.homMk_left]
    rw [← Category.assoc (fst _ _), fst_timesPoint, Category.id_comp]
  have h₁ : SSet.ι₁ ≫ H = φ := by
    refine (hι 1).trans ?_
    rw [show SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ l' =
      mapOver.curry _ _ (fst _ _ ≫ φ) (by rw [Category.assoc, hφ]) from by
      rw [← Category.assoc, hl₁, Category.comp_id]
      exact pullback.lift_fst _ _ _]
    rw [mapOver.whiskerLeft_curry_ev, lift_fst_assoc, Category.id_comp]
  -- it is a weak equivalence on fibres
  have hfib : ∀ s : (Δ[0] : SSet.{u}) ⟶ V.left,
      HigherCat.IsWeakEquivalence (SSet.leftFibrations.onFibre Θ.left hΘ s) := by
    intro s
    obtain ⟨x, rfl⟩ : ∃ x, s = SSet.const x :=
      ⟨SSet.yonedaEquiv s, (Equiv.symm_apply_apply _ s).symm.trans (SSet.yonedaEquiv_symm_zero _)⟩
    obtain ⟨X, ξ, tX, hX, htX, ⟨ε, hε⟩, hwe⟩ := h x
    have := hV.innerFibration
    have : SSet.Quasicategory V.left := SSet.quasicategory_of_innerFibration V.hom
    refine (SSet.isWeakEquivalence_fibre_iff_of_isInvertibleEdge hp hpP Θ.left hΘ ε hε).1 ?_
    let M := mapOver ξ.left p.left
    let ev' : pullback X.hom N.hom ⊗ M ⟶ pullback T.hom N.hom :=
      (_ ◁ mapOver.forgetLift p.left (Over.w p) ξ.left (Over.w ξ)) ≫ evaluationPair X
    let Φ : pullback X.hom N.hom ⊗ (M ⊗ Δ[1]) ⟶ W.left := (α_ _ _ _).inv ≫ (ev' ▷ Δ[1]) ≫ H
    have hΦ : Φ ≫ W.hom = fst _ _ ≫ pullback.snd X.hom N.hom ≫ N.hom := by
      simp only [Φ, ev', Category.assoc, hH, whiskerRight_fst_assoc, associator_inv_fst_fst_assoc,
        evaluationPair_snd_assoc, whiskerLeft_fst_assoc]
    let Γ : M ⊗ Δ[1] ⟶ extensions j σ ξ :=
      pullback.lift (mapOver.curry _ _ Φ hΦ) (SSet.stdSimplex.isTerminalObj₀.from _) (by
        refine mapOver.hom_ext _ _ ?_
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
          whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, MonoidalCategory.whiskerLeft_comp,
          Category.assoc, familyPoint, mapOver.whiskerLeft_curry_ev, whiskerLeft_fst_assoc]
        have e : (pairsEnd j X ▷ M) ≫ ev' = ((pullback X.hom D.hom ◁
            mapOver.forgetLift p.left (Over.w p) ξ.left (Over.w ξ)) ≫ evaluationPair X) ≫
              pairsEnd j T := by
          rw [← whisker_exchange_assoc, pairsEnd_evaluationPair, Category.assoc]
        simp only [Φ]
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, e,
          comp_whiskerRight_assoc, hHD, whiskerRight_fst_assoc, Category.assoc,
          reassoc_of% forgetLift_evaluationPair (N := D) ξ p, associator_inv_fst_fst_assoc])
    have e₀ : SSet.ι₀ ≫ Γ = mapOver.postcomp ξ.left Θ.left hΘ ≫ extensionMap ξ q εP hεP hcP := by
      refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      simp only [Γ, extensionMap, Category.assoc, pullback.lift_fst]
      have en : mapOver.postcomp ξ.left Θ.left hΘ ≫
          mapOver.forgetLift q.left (Over.w q) ξ.left (Over.w ξ) =
          mapOver.forgetLift p.left (Over.w p) ξ.left (Over.w ξ) ≫
            mapOver.postcomp X.hom Θ.left (Over.w Θ) := by
        refine mapOver.hom_ext _ _ ?_
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.forgetLift,
          mapOver.whiskerLeft_postcomp_ev, reassoc_of% mapOver.whiskerLeft_curry_ev]
        rfl
      refine Eq.trans ?_ ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _).symm).trans
        (Category.assoc _ _ _).symm)
      refine Eq.trans ?_ (((congrArg (· ≫ evaluationMap εP hεP X) en).symm).trans
        (Category.assoc _ _ _))
      rw [Category.assoc, postcomp_evaluationMap']
      refine mapOver.hom_ext _ _ ?_
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_evaluationMap_ev, ← h₀]
      simp only [Φ, ev', ← Category.assoc]
      exact congrArg (· ≫ H) rfl
    have e₁ : SSet.ι₁ ≫ Γ = extensionMap ξ p φ hφ hc := by
      refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      simp only [Γ, extensionMap, Category.assoc, pullback.lift_fst]
      refine mapOver.hom_ext _ _ ?_
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_evaluationMap_ev, ← h₁]
      simp only [Φ, ev', ← Category.assoc]
      exact congrArg (· ≫ H) rfl
    have hpost : HigherCat.IsWeakEquivalence (mapOver.postcomp ξ.left Θ.left hΘ) :=
      HigherCat.IsWeakEquivalence.of_comp_right (hPw ξ hX) (hwe.of_homotopyClass_eq
        (HigherCat.HomotopyClass.mk_eq_of_homotopy (InfinityCat.homotopyMk Γ e₀ e₁)).symm)
    have : Mono (SSet.const tX : (Δ[0] : SSet.{u}) ⟶ X.left) :=
      SSet.stdSimplex.isTerminalObj₀.mono_from _
    have hj : (SSet.const tX : (Δ[0] : SSet.{u}) ⟶ X.left) ≫ ξ.left =
        SSet.const (ξ.left.app _ tX) := SSet.const_comp _ _
    refine (mapOver.isWeakEquivalence_postcomp_const_iff _ Θ.left hΘ).1
      (HigherCat.IsWeakEquivalence.of_comp_left (hp.isWeakEquivalence_precomp _ htX hj) ?_)
    rw [← mapOver.postcomp_precomp _ hj Θ.left hΘ]
    exact hpost.comp (hpP.isWeakEquivalence_precomp _ htX hj)
  exact ⟨Θ.left.app _ t₀,
    (SSet.leftFibrations.isStronglyInitial_app_iff hp hpP Θ.left hΘ hfib t₀).2 ht₀⟩

end LanglandsSpectral.MappingFamilies
