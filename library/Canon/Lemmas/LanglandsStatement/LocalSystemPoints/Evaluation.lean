import Canon.LanglandsStatement.RanEvaluation
import Canon.Lemmas.InfinityCat.TransportRelation
import Canon.Lemmas.LanglandsTheory.SpectralFibration.Fibration
import Canon.Lemmas.LanglandsStatement.LocalSystemPoints.Curve
import Canon.Lemmas.LanglandsStatement.LocalSystemPoints.Neighbourhoods
import Canon.Lemmas.SatakeTheory.Tori.Localisation.GraphBaseChange

/-!
# Restriction of spectral points along parts of the module

A point of `LanglandsStatement.localSystemPoints` over an operation with module output is a map
`X_dR ⟶ W` with a tuple.  Moved along an operation to a Hecke colour it is the restriction of this
map to the formal neighbourhood of the points that the colour sees, as by
`LanglandsStatement.restrictToTuple`.

The homotopy between the two restricts the points of a path to the graphs of its end: these count
all along the path, at the module because all points do and at the colour by definition.

## Main definitions and results

* `LanglandsStatement.LocalSystemPoints.MovesTo`: a local system with a tuple moves to a point over
  a part; it does so by `LanglandsStatement.LocalSystemPoints.exists_movesTo`.
* `LanglandsStatement.LocalSystemPoints.MovesTo.verticallyHomotopic`: this is evaluation.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat SSet SSet.ArrowRetraction
  InfinityCat.LocalComma LanglandsStatement.HeckeActionOperad LanglandsTheory.SpectralFibration
  LanglandsTheory.ModuleLabels SatakeTheory

noncomputable section

namespace LanglandsStatement.LocalSystemPoints

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {K M : SSet.{u + 1}}

section Colour

variable {ρ : HeckeOperation.{u}} (hρ : ∀ i j, (outputSlot ρ).SameCluster i j)
  (hs : SeesGraphs (outputSlot ρ))

/-- The point of an incidence is that of its support. -/
theorem incidenceSupport_supportPoints :
    incidenceSupport X hρ hs ≫ supportPoints X =
      (incidencePoint X (OutputLabels ρ)).left ≫ curvePoints X := by
  refine Eq.trans ?_ ((SSet.Subcomplex.lift_ι_assoc _ (range_incidencePointPairs_le X _) _).trans
    (lift_fst _ _)).symm
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap (pairPointFunctor X))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap (heckeSupportProperty X).ι)
      (pullback.lift_snd _ _ _))))).trans rfl

variable (τ : K ⟶ (tuplesDeRham X (OutputLabels ρ)).points)

/-- The triples of the graphs have constant operation. -/
theorem graphTriples_arrow :
    toHomotopy (graphTriples X hρ hs τ ≫ tripleArrow _ _) ≫ (heckeTuples X).hom =
      lift (startOperations (τ ≫ outputTuples X hρ) (triplePoint τ (incidenceDeRham X _).hom))
        (toHomotopy (tripleArrow τ (incidenceDeRham X _).hom) ≫ (tuplesDeRham X _).proj) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ((Category.assoc _ _ _).trans
    ((graphTriples_operations X hρ hs τ).trans (Eq.trans ?_ (lift_fst _ _).symm))) ?_
  · refine ((congrArg (fst _ _ ≫ ·) (Eq.trans ?_ (SSet.comp_const
      (triplePoint τ (incidenceDeRham X _).hom) _))).trans (SSet.comp_const _ _)).symm
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (τ ≫ ·) (labelledTuples_operations X hρ _)).trans (SSet.comp_const _ _))))
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (lift_snd _ _).symm)
    refine (congrArg (· ≫ heckeTuples.toAlgebras X) ((congrArg toHomotopy (pushTriples_arrow
      (incidenceSupport_hom X hρ hs) τ)).trans (toHomotopy_toArrows _))).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (labelledTuples_toAlgebras X hρ _))

/-- The ends of the triples of the graphs are the points of the incidences. -/
theorem graphTriples_end :
    graphTriples X hρ hs τ ≫ tripleEnd _ _ ≫ supportPoints X = tripleEnd _ _ ≫
      (incidencePoint X (OutputLabels ρ)).left ≫ curvePoints X := by
  rw [← incidenceSupport_supportPoints X hρ hs]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ supportPoints X)
    (pushTriples_end (incidenceSupport_hom X hρ hs) τ)).trans (Category.assoc _ _ _))

include hs in
/-- **The points in the graphs of a tuple count at a Hecke colour.** -/
theorem seesPoints_outputTuples :
    SeesPoints (T := (tuplesDeRham X (OutputLabels ρ)).obj) (incidencePoint X (OutputLabels ρ))
      (τ ≫ outputTuples X hρ) τ where
  algebras := ((Category.assoc _ _ _).trans
    (congrArg (τ ≫ ·) (labelledTuples_toAlgebras X hρ _))).symm
  counts r h₀ hr m := by
    let a := graphTriples X hρ hs τ
    have e : r = a ≫ tripleArrow _ _ := tupleArrow_ext (h₀.trans (Eq.trans (congrArg (· ≫ _)
      (pushTriples_point (incidenceSupport_hom X hρ hs) τ).symm) ((Category.assoc _ _ _).trans
        ((congrArg (a ≫ ·) (triplePoint_comp _ _)).trans (Category.assoc _ _ _).symm))))
      (hr.trans (graphTriples_arrow X hρ hs τ).symm)
    let p := (pullback.snd (reducedHeckeChains (k := k)) (nerveMap ((heckeSupportProperty X).ι ⋙
      CategoryOfElements.π (heckePairFunctor X)))).app _ ((a ≫ tripleEnd _ _).app _ m)
    refine ⟨(nerveEquiv p).obj, (nerveEquiv p).property, ?_, ?_⟩
    · have h : a ≫ tripleEnd _ _ ≫ supportPairs X ≫
          nerveMap (NatTrans.mapElements (heckePairTuple X)) = (r ≫ target _) ≫ tupleChains X := by
        rw [e, supportPairs_tuple, Category.assoc a, tripleArrow_comp]
        simp only [Category.assoc]
      exact congrArg (fun f : _ ⟶ nerve (heckeTupleFunctor X).Elements => nerveEquiv (f.app _ m)) h
    · exact congrArg (fun f : _ ⟶ nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements =>
        nerveEquiv (f.app _ m)) (graphTriples_end X hρ hs τ)

variable {τ} (h : SeesPoints (T := (tuplesDeRham X (OutputLabels ρ)).obj)
  (incidencePoint X (OutputLabels ρ)) (τ ≫ outputTuples X hρ) τ) {W : Prestack k}

/-- The triples of the graphs are those of the points that count. -/
theorem graphTriples_eq : graphTriples X hρ hs τ = h.triples := by
  refine (h.eq_comp_triples (𝟙 _) ?_ ?_ ?_).trans (Category.id_comp _)
  · exact (pushTriples_point (incidenceSupport_hom X hρ hs) τ).trans (Category.id_comp _).symm
  · rw [Category.id_comp, Category.id_comp]
    exact graphTriples_arrow X hρ hs τ
  · exact (graphTriples_end X hρ hs τ).trans (Category.id_comp _).symm

/-- **Restriction to the formal neighbourhood is restriction to the graphs.** -/
theorem comp_neighbourhoodRestriction
    (f : Over.mk τ ⟶ (Over.pullback (outputTuples X hρ)).obj (localSystemPoints X W))
    (g : Over.mk (τ ≫ outputTuples X hρ) ⟶ localSystemPoints X W)
    (hg : g.left = f.left ≫ pullback.fst _ _) :
    f ≫ neighbourhoodRestriction X hρ hs W = restrictToGraphs h g :=
  hom_ext_value X W ((adjunctMap_neighbourhoodRestriction X hρ hs W τ f g hg).trans
    ((congrArg (· ≫ _) (graphTriples_eq X hρ hs h)).trans (adjunctMap_restrictToGraphs h g).symm))

end Colour

section Path

variable {X} {T : Over (animatedAlgebras k)} {N : Over T.left}
  {i : (Over.map T.hom).obj N ⟶ (schemeDeRham X).obj} {σ : K ⟶ (heckeTuples X).left}
  {τ : K ⟶ T.left} {W : Prestack k}

/-- Over the module all points of the curve count. -/
theorem seesPoints_of_module (hσ : HasModuleOutput σ)
    (h : τ ≫ T.hom = σ ≫ heckeTuples.toAlgebras X) : SeesPoints i σ τ where
  algebras := h
  counts r _ hr m := by
    have hop : (r ≫ target _) ≫ (heckeTuples X).hom ≫ fst _ _ =
        (triplePoint τ N.hom ≫ σ) ≫ (heckeTuples X).hom ≫ fst _ _ := by
      rw [comp_target, Category.assoc, reassoc_of% hr, lift_fst, ι₁_fst_assoc]
    refine exists_moduleSupport _ ?_ _ (congrArg
      (fun g : _ ⟶ nerve (CommAlgCat.{u} k) => nerveEquiv (g.app _ m)) (triplePoints_π i hr))
    rw [(operation_eq hop m).trans (operation_eq (a := triplePoint τ N.hom ≫ σ) rfl m).symm]
    exact hσ _

/-- A triple whose point comes from a family is a triple of this family. -/
theorem exists_arrowTriplesMap_eq {S Z : SSet.{u + 1}} (q : K ⟶ S) (z : Z ⟶ S) (c : M ⟶ K)
    (m : (arrowTriples q z) _⦋0⦌) (w : M _⦋0⦌) (hw : c.app _ w = (triplePoint q z).app _ m) :
    ∃ m', (arrowTriplesMap c rfl z).app _ m' = m := by
  let b : Δ[0] ⟶ arrowTriples q z := SSet.yonedaEquiv.symm m
  have hb : SSet.yonedaEquiv.symm w ≫ c = b ≫ triplePoint q z :=
    (SSet.yonedaEquiv_symm_comp w c).trans ((congrArg SSet.yonedaEquiv.symm hw).trans
      (SSet.yonedaEquiv_symm_comp m (triplePoint q z)).symm)
  let b' : Δ[0] ⟶ arrowTriples (c ≫ q) z := triplesLift (c ≫ q) z
    (SSet.yonedaEquiv.symm w) (b ≫ tripleArrow q z) (b ≫ tripleEnd q z)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hb).trans ((Category.assoc _ _ _).trans
      ((congrArg (b ≫ ·) (triplePoint_comp q z)).trans (Category.assoc _ _ _).symm))))
    ((Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (tripleArrow_comp q z)).trans
      (Category.assoc _ _ _).symm))
  have h : b' ≫ arrowTriplesMap c rfl z = b := triples_ext
    ((Category.assoc _ _ _).trans ((congrArg (b' ≫ ·) (arrowTriplesMap_point c rfl z)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c) (triplesLift_point ..)).trans hb))))
    ((Category.assoc _ _ _).trans ((congrArg (b' ≫ ·) (arrowTriplesMap_arrow c rfl z)).trans
      (triplesLift_arrow ..)))
    ((Category.assoc _ _ _).trans ((congrArg (b' ≫ ·) (arrowTriplesMap_end c rfl z)).trans
      (triplesLift_end ..)))
  exact ⟨SSet.yonedaEquiv b', (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _))⟩

/-- Whether points count can be seen on families that have all points. -/
theorem SeesPoints.of_cover (h : τ ≫ T.hom = σ ≫ heckeTuples.toAlgebras X)
    (hc : ∀ v : K _⦋0⦌, ∃ (M : SSet.{u + 1}) (c : M ⟶ K) (w : M _⦋0⦌), c.app _ w = v ∧
      SeesPoints i (c ≫ σ) (c ≫ τ)) : SeesPoints i σ τ where
  algebras := h
  counts r h₀ hr m := by
    obtain ⟨M, c, w, hw, h'⟩ := hc ((triplePoint τ N.hom).app _ m)
    obtain ⟨m, rfl⟩ := exists_arrowTriplesMap_eq τ N.hom c m w hw
    let a : arrowTriples (c ≫ τ) N.hom ⟶ arrowTriples τ N.hom := arrowTriplesMap c rfl N.hom
    have hp : a ≫ triplePoint τ N.hom = triplePoint _ _ ≫ c := arrowTriplesMap_point _ _ _
    have hp' : a ≫ triplePoint τ N.hom ≫ σ = triplePoint _ _ ≫ c ≫ σ :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) hp).trans (Category.assoc _ _ _))
    obtain ⟨e, he, he₁, he₂⟩ := h'.counts (a ≫ r) ((Category.assoc _ _ _).trans
      ((congrArg (a ≫ ·) h₀).trans hp')) (by
          refine (congrArg (· ≫ (heckeTuples X).hom) (toHomotopy_comp a r)).trans
            ((Category.assoc _ _ _).trans ((congrArg (a ▷ Δ[1] ≫ ·) hr).trans
              ((comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_))))
          · exact (whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·)
              ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hp')))
          · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T.hom)
              ((toHomotopy_comp _ _).symm.trans
                (congrArg toHomotopy (arrowTriplesMap_arrow _ _ _))))) m
    exact ⟨e, he, he₁, he₂.trans (congrArg
      (fun f => nerveEquiv ((f ≫ i.left ≫ curvePoints X).app _ m))
        (arrowTriplesMap_end (q := τ) c rfl N.hom).symm)⟩

/-- The triples of points of the curve among all triples at tuples with module output. -/
theorem alongTriples_toTriples (hσ : HasModuleOutput σ) (h : SeesPoints i σ τ) :
    mappingFibration.alongTriples T.hom i τ (σ ≫ heckeTuples.toAlgebras X) h.algebras ≫
      toTriples hσ = h.triples := by
  let a := mappingFibration.alongTriples T.hom i τ (σ ≫ heckeTuples.toAlgebras X) h.algebras
  have hp : a ≫ triplePoint _ _ = triplePoint _ _ := (pullback.lift_fst_assoc _ _ _ _).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)))
  have ha : toHomotopy (a ≫ tripleArrow _ _) = toHomotopy (tripleArrow τ N.hom) ≫ T.hom :=
    (congrArg toHomotopy ((pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _).symm)))).trans
        (toHomotopy_comp_ihom_map (tripleArrow τ N.hom) _)
  refine (h.eq_comp_triples (𝟙 _) ?_ ?_ ?_).trans (Category.id_comp _)
  · exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (toTriples_point hσ)).trans
      (hp.trans (Category.id_comp _).symm))
  · rw [Category.id_comp, Category.id_comp]
    refine (congrArg (· ≫ (heckeTuples X).hom) ((congrArg toHomotopy (Category.assoc _ _ _)).trans
      (toHomotopy_comp a _))).trans ((Category.assoc _ _ _).trans ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (lift_fst _ _).symm)
      refine (congrArg (a ▷ Δ[1] ≫ ·)
        ((Category.assoc _ _ _).trans (toTriples_operations hσ))).trans ?_
      exact (whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ) hp)))))
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (lift_snd _ _).symm)
      exact (congrArg (a ▷ Δ[1] ≫ ·) ((Category.assoc _ _ _).trans (toTriples_algebras hσ))).trans
        ((toHomotopy_comp a _).symm.trans ha)
  · refine (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (toTriples_end hσ)).trans
      (Eq.trans ?_ (Category.id_comp _).symm))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ curvePoints X)
      (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _))

/-- **Over the module a spectral point and its local system have the same restrictions.** -/
theorem comp_comap (hσ : HasModuleOutput σ) (h : SeesPoints i σ τ)
    (f : Over.mk σ ⟶ localSystemPoints X W)
    (y : Over.mk τ ⟶ (Over.pullback T.hom).obj (localSystems X W).obj)
    (hy : (restrictToCurve hσ f).left = y.left ≫ pullback.fst _ _) :
    y ≫ mappingFibration.comap T.hom i W.obj = restrictToGraphs h f := by
  have key : ∀ {ρ : K ⟶ animatedAlgebras k} (e : τ ≫ T.hom = ρ)
      (g : Over.mk ρ ⟶ (localSystems X W).obj), g.left = y.left ≫ pullback.fst _ _ →
      mappingFibration.oldAdjunct T.hom i y =
        mappingFibration.alongTriples T.hom i τ ρ e ≫ mappingFibration.adjunctMap g := by
    rintro _ rfl g hg
    obtain rfl : g = mappingFibration.overOld T.hom y := Over.OverMorphism.ext hg
    rfl
  refine hom_ext_adjunctMap_fst (Eq.trans ?_ (adjunctMap_restrictToGraphs h f).symm)
  refine (congrArg (· ≫ pullback.fst _ _) (mappingFibration.adjunctMap_comap T.hom i y)).trans
    ((pullback.lift_fst _ _ _).trans ((key h.algebras _ hy).trans ?_))
  rw [adjunctMap_restrictToCurve, ← Category.assoc, alongTriples_toTriples]

/-- Restrictions to graphs depend on the points and their tuples alone. -/
theorem restrictToGraphs_left_congr {σ' : K ⟶ (heckeTuples X).left} {τ' : K ⟶ T.left} (e : σ = σ')
    (e' : τ = τ') (h : SeesPoints i σ τ) (h' : SeesPoints i σ' τ')
    (f : Over.mk σ ⟶ localSystemPoints X W) (f' : Over.mk σ' ⟶ localSystemPoints X W)
    (hf : f.left = f'.left) : (restrictToGraphs h f).left = (restrictToGraphs h' f').left := by
  subst e e'
  rw [Over.OverMorphism.ext hf]

end Path

section Evaluation

variable {ρ ρ' : HeckeOperation.{u}} (o : ρ ⟶ ρ')
  (hρ : ∀ i j, (outputSlot ρ).SameCluster i j) (hρ' : ∀ i j, (outputSlot ρ').SameCluster i j)
  {W : Prestack k}

/-- The labels that a part sees, among those of the whole. -/
abbrev partLabel : OutputLabels ρ' → OutputLabels ρ :=
  fun i => ⟨outputSlotLabel o i.down⟩

/-- A map of operations, as a path with constant algebras. -/
abbrev partPath (o : ρ ⟶ ρ') (a : K ⟶ animatedAlgebras k) :
    K ⊗ Δ[1] ⟶ nerve HeckeOperation.{u} ⊗ animatedAlgebras k :=
  lift (snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk o).edge) (fst _ _ ≫ a)

/-- The path starts at the whole. -/
theorem ι₀_partPath (a : K ⟶ animatedAlgebras k) : ι₀ ≫ partPath o a = a ≫ atOperation k ρ := by
  refine (comp_lift _ _ _).trans (Eq.trans (congrArg₂ lift ?_ ((ι₀_fst_assoc _ _).trans
    (Category.comp_id _).symm)) (comp_lift _ _ _).symm)
  rw [ι₀_snd_assoc, SSet.const_comp, yonedaEquiv_symm_app_zero, (nerve.edgeMk o).src_eq]
  exact (SSet.comp_const _ _).symm

/-- The tuples of the whole, restricted to the labels of a part. -/
abbrev partTuples : (tuplesDeRham X (OutputLabels ρ)).points ⟶
    (tuplesDeRham X (OutputLabels ρ')).points :=
  Prestack.Hom.points (tuplesDiagonal X (partLabel o))

variable {o hρ} in
/-- Along such a path a tuple is restricted to the labels of the part. -/
theorem partPath_end (τ : K ⟶ (tuplesDeRham X (OutputLabels ρ)).points)
    (H : K ⊗ Δ[1] ⟶ (localSystemPoints X W).left)
    (h₀ : ι₀ ≫ H ≫ (localSystemPoints X W).hom = τ ≫ outputTuples X hρ)
    (hH : H ≫ (localSystemPoints X W).hom ≫ (heckeTuples X).hom =
      partPath o (τ ≫ (tuplesDeRham X (OutputLabels ρ)).proj)) :
    ι₁ ≫ H ≫ (localSystemPoints X W).hom = (τ ≫ partTuples X o) ≫ outputTuples X hρ' :=
  (labelledTuples_transport X hρ Equiv.ulift.symm hρ' o τ
    (H ≫ (localSystemPoints X W).hom) h₀ ((Category.assoc _ _ _).trans hH)).trans
      ((congrArg (τ ≫ ·) (tuplesDiagonal_labelledTuples X hρ' Equiv.ulift.symm
        (partLabel o)).symm).trans (Category.assoc _ _ _).symm)

/-- A family of spectral points moves to a family over a part: a path joins them, over the map of
operations and constant algebras. -/
def MovesTo (x : K ⟶ pullback (localSystemPoints X W).hom (outputTuples X hρ))
    (y : K ⟶ pullback (localSystemPoints X W).hom (outputTuples X hρ')) : Prop :=
  ∃ H : K ⊗ Δ[1] ⟶ (localSystemPoints X W).left, ι₀ ≫ H = x ≫ pullback.fst _ _ ∧
    ι₁ ≫ H = y ≫ pullback.fst _ _ ∧ H ≫ (localSystemPoints X W).hom ≫ (heckeTuples X).hom =
      partPath o ((x ≫ pullback.snd _ _) ≫ (tuplesDeRham X (OutputLabels ρ)).proj)

/-- **Spectral points move to parts.** -/
theorem exists_movesTo (x : K ⟶ pullback (localSystemPoints X W).hom (outputTuples X hρ)) :
    ∃ y, MovesTo X o hρ hρ' x y := by
  let τ := x ≫ pullback.snd _ _
  have hx : (x ≫ pullback.fst _ _) ≫ (localSystemPoints X W).hom = τ ≫ outputTuples X hρ :=
    (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) pullback.condition).trans
      (Category.assoc _ _ _).symm)
  have e : lift (localSystemPoints.toOperation X W) (localSystemPoints.toAlgebras X W) =
      (localSystemPoints X W).hom ≫ (heckeTuples X).hom :=
    CartesianMonoidalCategory.hom_ext _ _ ((lift_fst _ _).trans (Category.assoc _ _ _).symm)
      ((lift_snd _ _).trans (Category.assoc _ _ _).symm)
  obtain ⟨H, h₀, hH⟩ := (leftFibrations_localSystemPoints X W).exists_lift_from_zero
    (partPath o (τ ≫ (tuplesDeRham X (OutputLabels ρ)).proj)) (x ≫ pullback.fst _ _)
    ((congrArg (_ ≫ ·) e).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (heckeTuples X).hom) hx).trans ((Category.assoc _ _ _).trans
        ((congrArg (τ ≫ ·) (isPullback_labelledTuples X hρ _).w).trans
          ((Category.assoc _ _ _).symm.trans (ι₀_partPath o _).symm))))))
  rw [e] at hH
  exact ⟨pullback.lift _ _ ((Category.assoc _ _ _).trans (partPath_end X hρ' τ H
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (localSystemPoints X W).hom) h₀).trans hx))
      hH)), H, h₀, (pullback.lift_fst _ _ _).symm, hH⟩

variable (hs' : SeesGraphs (outputSlot ρ'))
  {x : K ⟶ pullback (localSystemPoints X W).hom (outputTuples X hρ)}
  {y : K ⟶ pullback (localSystemPoints X W).hom (outputTuples X hρ')}

variable {X o hρ hρ'} in
/-- **A moved point is the restriction**: on the formal neighbourhood of the points that a Hecke
colour sees the new point is the restriction of the old one, if these points count there, up to a
homotopy over the tuples. -/
theorem MovesTo.verticallyHomotopic (h : MovesTo X o hρ hρ' x y)
    (hx : SeesPoints (T := (tuplesDeRham X (OutputLabels ρ')).obj)
      (incidencePoint X (OutputLabels ρ')) ((x ≫ pullback.snd _ _) ≫ outputTuples X hρ)
      ((x ≫ pullback.snd _ _) ≫ partTuples X o))
    (f : Over.mk ((x ≫ pullback.snd _ _) ≫ outputTuples X hρ) ⟶ localSystemPoints X W)
    (hf : f.left = x ≫ pullback.fst _ _) :
    VerticallyHomotopic (Prestack.Hom.points (spreadProj X W (OutputLabels ρ')))
      (y ≫ pullback.snd _ _) (restrictToGraphs hx f).left
      (y ≫ (neighbourhoodRestriction X hρ' hs' W).left) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have := mono_labelledTuples X hρ' Equiv.ulift.symm
  let σ : K ⊗ Δ[1] ⟶ (heckeTuples X).left := H ≫ (localSystemPoints X W).hom
  let τ : K ⟶ (tuplesDeRham X (OutputLabels ρ')).points := (x ≫ pullback.snd _ _) ≫ partTuples X o
  have hσ₀ : ι₀ ≫ σ = (x ≫ pullback.snd _ _) ≫ outputTuples X hρ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (localSystemPoints X W).hom) h₀).trans
      ((Category.assoc _ _ _).trans ((congrArg (x ≫ ·) pullback.condition).trans
        (Category.assoc _ _ _).symm)))
  have hσ₁ : ι₁ ≫ σ = τ ≫ outputTuples X hρ' := partPath_end X hρ' _ H hσ₀ hH
  have hτ : y ≫ pullback.snd _ _ = τ := (cancel_mono (outputTuples X hρ')).1 <|
    (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) pullback.condition.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (localSystemPoints X W).hom) h₁.symm).trans
        ((Category.assoc _ _ _).trans hσ₁))))
  have halg : (fst _ _ ≫ τ) ≫ (tuplesDeRham X (OutputLabels ρ')).proj =
      σ ≫ heckeTuples.toAlgebras X :=
    (Category.assoc _ _ _).trans ((congrArg (fst _ _ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Prestack.Hom.points_proj _)))).trans ((lift_snd _ _).symm.trans
        ((congrArg (· ≫ snd _ _) hH.symm).trans ((Category.assoc _ _ _).trans
          ((congrArg (H ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm)))))
  have h' := seesPoints_outputTuples X hρ' hs' τ
  have hc : SeesPoints (T := (tuplesDeRham X (OutputLabels ρ')).obj)
      (incidencePoint X (OutputLabels ρ')) σ (fst _ _ ≫ τ) := by
    refine SeesPoints.of_cover halg fun v => ?_
    obtain ⟨j, hj⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v.2
    fin_cases j
    · refine ⟨K, ι₀, v.1, Prod.ext rfl hj, ?_⟩
      rw [hσ₀, ι₀_fst_assoc]
      exact hx
    · refine ⟨K, ι₁, v.1, Prod.ext rfl hj, ?_⟩
      rw [hσ₁, ι₁_fst_assoc]
      exact h'
  let g : Over.mk σ ⟶ localSystemPoints X W := Over.homMk H rfl
  refine ⟨(restrictToGraphs hc g).left, ?_, ?_, ?_⟩
  · exact (congrArg CommaMorphism.left (restrictToGraphs_natural hc ι₀ g)).symm.trans
      (restrictToGraphs_left_congr hσ₀ (ι₀_fst_assoc _ _) (hc.comp ι₀) hx _ f (h₀.trans hf.symm))
  · let g' : Over.mk (τ ≫ outputTuples X hρ') ⟶ localSystemPoints X W := Over.homMk (ι₁ ≫ H)
      ((Category.assoc _ _ _).trans hσ₁)
    let y' : Over.mk τ ⟶ (Over.pullback (outputTuples X hρ')).obj (localSystemPoints X W) :=
      Over.homMk y hτ
    refine (congrArg CommaMorphism.left (restrictToGraphs_natural hc ι₁ g)).symm.trans
      ((restrictToGraphs_left_congr hσ₁ (ι₁_fst_assoc _ _) (hc.comp ι₁) h' _ g' rfl).trans ?_)
    exact (congrArg CommaMorphism.left
      (comp_neighbourhoodRestriction X hρ' hs' h' y' g' h₁)).symm
  · exact (Over.w (restrictToGraphs hc g)).trans (congrArg (fst _ _ ≫ ·) hτ.symm)

/-- The first component of a family, over its tuples. -/
abbrev familyPoints (x : K ⟶ pullback (localSystemPoints X W).hom (outputTuples X hρ)) :
    Over.mk ((x ≫ pullback.snd _ _) ≫ outputTuples X hρ) ⟶ localSystemPoints X W :=
  Over.homMk (x ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans
    ((congrArg (x ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm))

variable {X o hρ'} in
/-- **Restriction along a part of the module is evaluation.**  A local system with a tuple, moved
along an operation to a Hecke colour and restricted to the formal neighbourhood there, is the
restriction of the local system to the formal neighbourhood of the points that the colour sees, up
to a homotopy over the tuples. -/
theorem MovesTo.verticallyHomotopic_module (hm : outputSlot ρ = .module)
    {x : K ⟶ pullback (localSystemPoints X W).hom (curveTuples X hm)}
    (h : MovesTo X o (sameCluster_of_module hm) hρ' x y) :
    VerticallyHomotopic (Prestack.Hom.points (spreadProj X W (OutputLabels ρ')))
      (y ≫ pullback.snd _ _)
      ((x ≫ (curveRestriction X hm W).left) ≫ Prestack.Hom.points
        (tupleChange X W (partLabel o) ≫ restrictToTuple X W (OutputLabels ρ')))
      (y ≫ (neighbourhoodRestriction X hρ' hs' W).left) := by
  let τ₀ := x ≫ pullback.snd _ _
  have hm₀ : HasModuleOutput (τ₀ ≫ curveTuples X hm) := hasModuleOutput_curveTuples X hm _
  have halg : (τ₀ ≫ partTuples X o) ≫ (tuplesDeRham X (OutputLabels ρ')).proj =
      (τ₀ ≫ curveTuples X hm) ≫ heckeTuples.toAlgebras X :=
    (Category.assoc _ _ _).trans ((congrArg (τ₀ ≫ ·) ((Prestack.Hom.points_proj _).trans
      (labelledTuples_toAlgebras X _ _).symm)).trans (Category.assoc _ _ _).symm)
  have hx : SeesPoints (T := (tuplesDeRham X (OutputLabels ρ')).obj)
      (incidencePoint X (OutputLabels ρ')) (τ₀ ≫ curveTuples X hm) (τ₀ ≫ partTuples X o) :=
    seesPoints_of_module hm₀ halg
  let f := familyPoints X (sameCluster_of_module hm) x
  let y₀ : Over.mk (τ₀ ≫ partTuples X o) ⟶
      (Over.pullback (tuplesDeRham X (OutputLabels ρ')).proj).obj (localSystems X W).obj :=
    Over.homMk ((x ≫ (curveRestriction X hm W).left) ≫
      Prestack.Hom.points (tupleChange X W (partLabel o))) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ partTuples X o) ((Category.assoc _ _ _).trans
            (congrArg (x ≫ ·) (Over.w (curveRestriction X hm W))))))))
  have hy₀ : (restrictToCurve hm₀ f).left = y₀.left ≫ pullback.fst _ _ :=
    (curveRestriction_fst X hm W x hm₀ (Category.assoc _ _ _).symm f rfl).symm.trans
      ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm.trans (Category.assoc _ _ _))
  have e := (congrArg CommaMorphism.left (comp_comap hm₀ hx f y₀ hy₀)).symm.trans
    (Category.assoc _ _ _)
  exact e ▸ h.verticallyHomotopic hs' hx f rfl

variable {X o hρ hρ'} in
/-- **Restriction along a part of a Hecke colour is restriction to its neighbourhood.**  A point
over a Hecke colour, moved to a part, is its restriction to the formal neighbourhood of the points
that the part sees, up to a homotopy over the tuples. -/
theorem MovesTo.verticallyHomotopic_colour (h : MovesTo X o hρ hρ' x y)
    (hs : SeesGraphs (outputSlot ρ)) :
    VerticallyHomotopic (Prestack.Hom.points (spreadProj X W (OutputLabels ρ')))
      (y ≫ pullback.snd _ _)
      ((x ≫ (neighbourhoodRestriction X hρ hs W).left) ≫
        Prestack.Hom.points (spreadDiagonal X W (partLabel o)))
      (y ≫ (neighbourhoodRestriction X hρ' hs' W).left) := by
  let τ₀ := x ≫ pullback.snd _ _
  have hx₀ := seesPoints_outputTuples X hρ hs τ₀
  have hT := Prestack.Hom.points_proj (tuplesDiagonal X (partLabel o))
  have hx : SeesPoints (T := (tuplesDeRham X (OutputLabels ρ')).obj)
      (incidencePoint X (OutputLabels ρ')) (τ₀ ≫ outputTuples X hρ) (τ₀ ≫ partTuples X o) :=
    hx₀.pushBase (isDiscreteLeftFibration_tuplesDiagonal X (partLabel o))
      (incidenceRestrict X (partLabel o)) hT
      (incidenceRestrict_incidencePoint X (partLabel o))
  let f := familyPoints X hρ x
  let x' : Over.mk τ₀ ⟶ (Over.pullback (outputTuples X hρ)).obj (localSystemPoints X W) :=
    Over.homMk x rfl
  have e₁ : x ≫ (neighbourhoodRestriction X hρ hs W).left = (restrictToGraphs hx₀ f).left :=
    congrArg CommaMorphism.left (comp_neighbourhoodRestriction X hρ hs hx₀ x' f rfl)
  have e₂ := congrArg CommaMorphism.left (restrictToGraphs_pushBase
    (isDiscreteLeftFibration_tuplesDiagonal X (partLabel o)) (incidenceRestrict X (partLabel o)) hT
    (incidenceRestrict_incidencePoint X (partLabel o)) hx₀ hx f
    (targetRestrict X W (partLabel o)) (pullback.lift_fst _ _ _))
  have e : (x ≫ (neighbourhoodRestriction X hρ hs W).left) ≫
      Prestack.Hom.points (spreadDiagonal X W (partLabel o)) = (restrictToGraphs hx f).left :=
    (congrArg (· ≫ _) e₁).trans e₂
  exact e ▸ h.verticallyHomotopic hs' hx f rfl

end Evaluation

end LanglandsStatement.LocalSystemPoints

end
