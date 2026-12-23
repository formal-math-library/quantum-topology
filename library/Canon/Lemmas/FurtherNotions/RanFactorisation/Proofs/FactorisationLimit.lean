import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.FurtherNotions.RanFactorisation.Proofs.ClusterLink
import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.DisjointSections

/-!
# Sheaves with factorisation are the limit of the family of representations

The quasi-coherent sheaves on the prestack `W_Ran` have a factorisation structure: over families of
pairwise disjoint finite subsets of the curve they have exterior products, and they restrict along
unions.  These are the coCartesian edges of the family `FurtherNotions.disjointFamily` over the
operators on clusters, whose value at one cluster is the category of sheaves on `W_Ran` itself.

With this structure the sheaves are the limit of the family of representations over the Hecke
colours: the map of families `FurtherNotions.LabelledOperad.toRepresentations` keeps coCartesian edges,
and over given clusters it makes the sheaves the coCartesian sections of the representations over
all sets of labels with these clusters.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*,
4.1.2 and 4.2.

## Main definitions and results

* `FurtherNotions.disjointFamily.toSections`: the sections of the sheaves over one set of clusters, by
  the map of families.
* `FurtherNotions.disjointFamily.isEquivalence_toSections`: every section is one of a unique sheaf.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SatakeTheory

noncomputable section

namespace FurtherNotions.disjointFamily

/-- Sections given by points depend on the points alone. -/
private theorem reading_eq {D O : Type u} [Category.{0} D] [Category.{0} O] {π : O ⥤ FinPtd.{u}}
    {g : D ⥤ O} {B E V K : SSet.{u}} (ω : V ⟶ nerve (Operation π)) (β : V ⟶ B)
    (p : E ⟶ B ⊗ NFin.{u}) {a : K ⟶ B} (h : HasOnePosition (g ⋙ π)) {ζ ζ' : imagePoints g ω ⟶ K}
    (e : ζ = ζ') (hζ : ζ ≫ a = pullback.snd _ _ ≫ β) (hζ' : ζ' ≫ a = pullback.snd _ _ ≫ β) :
    reading ω β p a h ζ hζ = reading ω β p a h ζ' hζ' := by
  subst e
  rfl

variable {k : Type u} [Field k] (m : ℕ) (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The sheaves over one set of clusters. -/
abbrev clusterFibre : SSet.{u + 1} :=
  fibre (proj X W) (nerveEquiv.symm (ClusterOperad.single.{u} m))

private theorem constantValues_condition :
    (snd (clusterFibre m X W) _ ≫ nerveMap (LabelledOperad.atCluster m)) ≫
      nerveMap LabelledOperad.toClusters = (fst _ _ ≫ (fibre _ _).ι) ≫ proj X W := by
  refine (Category.assoc _ _ _).trans ((congrArg (snd _ _ ≫ ·) (congrArg nerveMap
    (LabelledOperad.atCluster_toClusters m))).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
  refine Eq.trans ?_ (congrArg (fst (clusterFibre m X W) (nerve (ClusterSet.{u} m)) ≫ ·)
    (fibre_ι_comp (proj X W) (nerveEquiv.symm (ClusterOperad.single.{u} m)))).symm
  exact (show _ = (SSet.const (nerveEquiv.symm (ClusterOperad.single.{u} m)) :
    _ ⟶ nerve ClusterOperad.{u}) from rfl).trans (SSet.comp_const _ _).symm

/-- Their values at the sets of labels over the clusters, as objects of the family of sheaves. -/
def constantValues : clusterFibre m X W ⊗ nerve (ClusterSet.{u} m) ⟶
    pullback (nerveMap LabelledOperad.toClusters.{u}) (proj X W) :=
  pullback.lift _ _ (constantValues_condition m X W)

/-- **The representations of the sheaves over one set of clusters.** -/
def clusterValues : clusterFibre m X W ⊗ nerve (ClusterSet.{u} m) ⟶ representationFamily X W :=
  constantValues m X W ≫ LabelledOperad.toRepresentations X W

/-- They lie over the colours. -/
theorem clusterValues_proj : clusterValues m X W ≫ representationFamily.proj X W =
    snd _ _ ≫ nerveMap ClusterSet.toColour := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (LabelledOperad.toRepresentations_proj X W)).trans ((Category.assoc _ _ _).symm.trans ?_))
  exact (congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _)

variable [CharZero k]

/-- The values of sheaves are those at the points of representations. -/
theorem fromSheaves_clusterValues :
    fromSheaves X W m ▷ nerve (ClusterSet.{u} m) ≫ clusterValues m X W =
      ClusterSet.clusterReading m X W := by
  have h₁ : HasOnePosition ((LabelledOperad.atCluster.{u} m ⋙ LabelledOperad.toClusters) ⋙
      ClusterOperad.toFinPtd) := ⟨fun _ => rfl, fun _ _ => rfl⟩
  have hj := valueFamily.value_base ClusterOperad.output (disjointSpreads.algebra X W)
    (Operation.identity (ClusterOperad.single.{u} m) (0 : Fin 1))
  have h := reading_span (p := moduleFamilyProj k) (g := LabelledOperad.atCluster.{u} m)
    LabelledOperad.positions (LabelledOperad.toValueFamily X W)
    (LabelledOperad.toValueFamily_index X W) (LabelledOperad.toValueFamily_base X W) h₁
    (ClusterSet.hasOnePosition m) (constantPoints_base (LabelledOperad.atCluster_toClusters m)
      (ClusterOperad.eq_zero m) _ _ _ hj)
  rw [ClusterSet.clusterReading]
  refine Eq.trans ?_ (h.trans ?_)
  · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.hom_ext ?_ ?_))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (Eq.trans ?_ (pullback.lift_fst _ _ _).symm))
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (whiskerRight_snd _ _))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (Eq.trans ?_ (pullback.lift_snd _ _ _).symm))
      refine Eq.trans ?_ (reading_constant _ _ _ _ _ _ h₁ hj).symm
      exact (whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) (fromSheaves_ι X W m))
  · exact reading_eq _ _ _ _ ((Category.assoc _ _ _).symm.trans
      (LabelledOperad.imagePointsSpan_atCluster m X W)) _ _

/-- The values are coCartesian sections. -/
private theorem exists_toSections :
    ∃ R : clusterFibre m X W ⟶ MarkedPair.sectionsOver (representationFamily.proj X W)
      (nerveMap (ClusterSet.toColour.{u} (m := m))),
        nerve (ClusterSet.{u} m) ◁ R ≫ MarkedPair.familyOver _ _ =
          (β_ _ _).hom ≫ clusterValues m X W := by
  refine MarkedPair.exists_hom_sectionsAt _ ?_ fun e y => ?_
  · rw [MarkedPair.baseAt_fst, Category.assoc, clusterValues_proj]
    rfl
  · refine LabelledOperad.isCoCartesianEdge_toRepresentations X W (IsCoCartesianEdge.of_isPullback
      (IsPullback.of_hasPullback (nerveMap LabelledOperad.toClusters.{u}) (proj X W)).flip ?_)
    refine Eq.mp (congrArg (IsCoCartesianEdge (proj X W)) ?_)
      (isCoCartesianEdge_σ_zero (isCoCartesianFibration_proj X W).1 y.1)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_snd _ _ (constantValues_condition m X W)) (op ⦋1⦌))
        ((SimplicialObject.σ (clusterFibre m X W) 0 y, e) :
          (clusterFibre m X W ⊗ nerve (ClusterSet.{u} m) : SSet.{u + 1}) _⦋1⦌)).symm

/-- **The sections of the family of representations of the sheaves over one set of clusters.** -/
def toSections : clusterFibre m X W ⟶ MarkedPair.sectionsOver (representationFamily.proj X W)
    (nerveMap (ClusterSet.toColour.{u} (m := m))) :=
  (exists_toSections m X W).choose

/-- Their values. -/
theorem toSections_family : nerve (ClusterSet.{u} m) ◁ toSections m X W ≫
    MarkedPair.familyOver _ _ = (β_ _ _).hom ≫ clusterValues m X W :=
  (exists_toSections m X W).choose_spec

/-- The sections of a sheaf on `W_Ran` over disjoint subsets. -/
theorem fromSheaves_toSections :
    fromSheaves X W m ≫ toSections m X W = ClusterSet.sections m X W := by
  refine MarkedPair.sectionsAt_hom_ext (Eq.trans ?_ (ClusterSet.sections_family m X W).symm)
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, toSections_family,
    BraidedCategory.braiding_naturality_right_assoc, fromSheaves_clusterValues]

/-- **Sheaves with factorisation are the limit of the family of representations**: by the map of
families, which keeps exterior products and restrictions along unions. -/
theorem isEquivalence_toSections : IsEquivalence (toSections m X W) :=
  (isEquivalence_fromSheaves X W m).of_comp_left
    (fromSheaves_toSections m X W ▸ ClusterSet.isEquivalence_sections m X W)

end FurtherNotions.disjointFamily

end
