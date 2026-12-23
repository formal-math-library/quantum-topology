import Canon.Lemmas.LanglandsStatement.Hecke.DiscBaseChange
import Canon.Lemmas.LanglandsStatement.Hecke.DiscGlue

/-!
# The functions on the disc and on the punctured disc

For a tuple of `R`-points of a curve the functions on the disc form an algebra over `R` and those
on the punctured disc an algebra over these.  The spectra of both map to the product and to the
complement of the graphs, and give gluing charts.

## Main definitions

* `ClassicalLanglands.discι`, `ClassicalLanglands.puncturedToComplement`: the maps.

## Main results

* `ClassicalLanglands.isPullback_puncturedToComplement`
* `ClassicalLanglands.hasGlueCharts_discι`
* `ClassicalLanglands.isBandIdeal_discKer`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian (HasGlueCharts IsBandIdeal isPullback_of_preimage)

namespace ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  (x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X))

/-- The inclusion of the disc of a tuple of points of a curve. -/
def discInclusion : Spec (discRing x) ⟶
    pullback X.hom ((Spec (.of R)).asOver (Spec (.of k))).hom :=
  haveI : IsAffine ((Spec (.of R)).asOver (Spec (.of k))).left :=
    inferInstanceAs (IsAffine (Spec (.of R)))
  (exists_isDiscInclusion_of_curve x).choose

theorem isDiscInclusion_discInclusion : IsDiscInclusion x (discInclusion x) :=
  haveI : IsAffine ((Spec (.of R)).asOver (Spec (.of k))).left :=
    inferInstanceAs (IsAffine (Spec (.of R)))
  (exists_isDiscInclusion_of_curve x).choose_spec

/-- The functions on the disc as an algebra over the parameters. -/
instance discRingAlgebra : Algebra R (discRing x) :=
  (discParamMap (discInclusion x)).toAlgebra

/-- The functions on the disc as an algebra over the ground field. -/
instance discRingGroundAlgebra : Algebra k (discRing x) :=
  ((algebraMap R (discRing x)).comp (algebraMap k R)).toAlgebra

instance : IsScalarTower k R (discRing x) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The functions on the punctured disc. -/
abbrev puncturedRing : Type u :=
  Γ(Spec (discRing x), show (Spec (discRing x)).Opens from puncturedDisc x)

/-- The functions on the punctured disc as an algebra over the ground field. -/
instance puncturedRingGroundAlgebra : Algebra k (puncturedRing x) :=
  ((algebraMap (discRing x) (puncturedRing x)).comp (algebraMap k (discRing x))).toAlgebra

instance : IsScalarTower k (discRing x) (puncturedRing x) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The map of the spectrum of the functions on the disc to the product. -/
def discι : (Spec (.of (discRing x))).asOver (Spec (.of k)) ⟶
    X ⊗ (Spec (.of R)).asOver (Spec (.of k)) :=
  Over.homMk (discInclusion x) (by
    show discInclusion x ≫ pullback.fst X.hom _ ≫ X.hom =
      Spec.map (CommRingCat.ofHom
        ((discParamMap (discInclusion x)).comp (algebraMap k R)))
    rw [CommRingCat.ofHom_comp, pullback.condition]
    refine Eq.trans ?_ (Spec.map_comp _ _).symm
    rw [SpecMap_discParamMap]
    exact (Category.assoc _ _ _).symm)

@[simp]
theorem discι_left : (discι x).left = discInclusion x :=
  rfl

/-- The inclusion of the punctured disc, on spectra. -/
abbrev puncturedι : (Spec (.of (puncturedRing x))).asOver (Spec (.of k)) ⟶
    (Spec (.of (discRing x))).asOver (Spec (.of k)) :=
  algHomEquivSpec (IsScalarTower.toAlgHom k (discRing x) (puncturedRing x))

theorem puncturedι_left :
    (puncturedι x).left =
      (isDiscInclusion_discInclusion x).isAffineOpen_puncturedDisc.fromSpec :=
  (IsAffineOpen.fromSpec_eq_SpecMap_algebraMap _).symm

instance : IsOpenImmersion (puncturedι x).left :=
  (puncturedι_left x).symm ▸ IsAffineOpen.isOpenImmersion_fromSpec _

theorem range_puncturedι :
    Set.range (puncturedι x).left =
      SetLike.coe (show (Spec (discRing x)).Opens from puncturedDisc x) := by
  rw [puncturedι_left]
  exact (isDiscInclusion_discInclusion x).isAffineOpen_puncturedDisc.range_fromSpec

/-- The map of the punctured disc to the complement of the graphs. -/
def puncturedToComplement :
    (Spec (.of (puncturedRing x))).asOver (Spec (.of k)) ⟶ graphsComplement x :=
  Over.homMk (IsOpenImmersion.lift (graphsComplementι x).left (puncturedι x ≫ discι x).left (by
      rintro _ ⟨p, rfl⟩
      refine (Set.ext_iff.1 (Scheme.Opens.range_ι (graphsComplementOpens x)) _).2 ?_
      show (puncturedι x).left p ∈ discInclusion x ⁻¹ᵁ (graphsIdeal x).support.compl
      rw [(isDiscInclusion_discInclusion x).preimage_compl_support]
      exact (range_puncturedι x).subset ⟨p, rfl⟩))
    ((IsOpenImmersion.lift_fac_assoc _ _ _ _).trans (Over.w (puncturedι x ≫ discι x)))

@[reassoc]
theorem puncturedToComplement_ι :
    puncturedToComplement x ≫ graphsComplementι x = puncturedι x ≫ discι x :=
  Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

/-- The punctured disc is the part of the disc off the graphs. -/
theorem isPullback_puncturedToComplement :
    IsPullback (puncturedToComplement x) (puncturedι x) (graphsComplementι x) (discι x) := by
  refine (isPullback_of_preimage (puncturedToComplement_ι x).symm fun z y hy => ?_).flip
  refine (range_puncturedι x).ge ?_
  have hz : z ∈ discInclusion x ⁻¹ᵁ (graphsIdeal x).support.compl := by
    show discInclusion x z ∈ (graphsIdeal x).support.compl
    rw [← show (graphsComplementι x).left y = discInclusion x z from hy]
    exact y.2
  rwa [(isDiscInclusion_discInclusion x).preimage_compl_support] at hz

/-- The complement of the graphs and the spectrum of the functions on the disc have gluing
charts. -/
theorem hasGlueCharts_discι : HasGlueCharts (graphsComplementι x) (discι x) := by
  have : IsAffine ((Spec (.of R)).asOver (Spec (.of k))).left :=
    inferInstanceAs (IsAffine (Spec (.of R)))
  have : IsOpenImmersion
      (𝟙 (X ⊗ (Spec (.of R)).asOver (Spec (.of k))) : X ⊗ _ ⟶ X ⊗ _).left := by
    rw [Over.id_left]
    infer_instance
  let e : (Spec (.of (discRing x))).asOver (Spec (.of k)) ⟶ discTupleOver (discInclusion x) :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w (discι x)))
  have : IsIso e.left := inferInstanceAs (IsIso (𝟙 (Spec (discRing x))))
  have : IsIso e := by
    have : IsIso ((Over.forget _).map e) := this
    exact isIso_of_reflects_iso e (Over.forget _)
  refine ((isDiscInclusion_discInclusion x).hasGlueCharts (exists_regular_equation x)).of_isPullback
    (c₀ := 𝟙 _) (pU := 𝟙 _) (pD := e) (IsPullback.of_horiz_isIso ⟨by simp⟩)
    (IsPullback.of_horiz_isIso ⟨?_⟩)
  exact Over.OverMorphism.ext ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The ideal of the graphs is a band ideal. -/
theorem isBandIdeal_discKer : IsBandIdeal R (puncturedRing x) (discKer x 0) :=
  (isDiscInclusion_discInclusion x).isBandIdeal

end ClassicalLanglands
