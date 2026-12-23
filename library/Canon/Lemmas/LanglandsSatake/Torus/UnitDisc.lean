import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.SectionValues
import Canon.Lemmas.ClassicalLanglands.FormalDiscAtPoint.Laurent
import Canon.Lemmas.LanglandsStatement.SatakeTorus.TorusDivisorOrder

/-!
# The trivial torsor on the punctured discs of a curve

The punctured disc at a rational point of a smooth curve misses every rational point.  So it lies in
the complement of a tuple of rational points, where the trivial torsor has its unit section, which
extends to the disc.

## Main results

* `LanglandsSatake.puncturedDisc_ne`: the punctured disc misses the rational points.
* `LanglandsSatake.exists_disc_trivial`: the unit section on the disc and on the punctured disc.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.BeilinsonDrinfeld LanglandsSatake.Torus LanglandsStatement
open scoped MonObj

namespace LanglandsSatake

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]

/-- The punctured disc at a rational point misses every rational point of a separated scheme. -/
theorem puncturedDisc_ne {p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage p)} (ht : IsUniformizerAt p t)
    (p' : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (q : Spec (CommRingCat.of (LaurentSeries k))) :
    (puncturedDiscInclusion k k ≫ discMap ht).left q ≠ ratPointImage p' := by
  intro hq
  let φ : X.left.presheaf.stalk (ratPointImage p) ⟶ CommRingCat.of (LaurentSeries k) :=
    CommRingCat.ofHom ((LaurentSeries.ofPowerSeriesAlgHom k k).toRingHom.comp ht.expansion)
  have hcomp : (puncturedDiscInclusion k k ≫ discMap ht).left =
      Spec.map φ ≫ X.left.fromSpecStalk (ratPointImage p) := by
    simp only [Over.comp_left, discMap, puncturedDiscInclusion, Over.homMk_left]
    rw [← Spec.map_comp_assoc]
    rfl
  rw [hcomp] at hq
  have hs : X.left.fromSpecStalk (ratPointImage p) (Spec.map φ q) ⤳ ratPointImage p := by
    have := (IsLocalRing.specializes_closedPoint (Spec.map φ q)).map
      (X.left.fromSpecStalk (ratPointImage p)).continuous
    rwa [Scheme.fromSpecStalk_closedPoint] at this
  have hpp : ratPointImage p' = ratPointImage p := by
    have h := hs.mem_closed (isClosed_singleton_ratPointImage p') hq
    exact (Set.mem_singleton_iff.1 h).symm
  have hp : Spec.map φ q = IsLocalRing.closedPoint _ :=
    (X.left.fromSpecStalk _).isEmbedding.injective
      ((hq.trans hpp).trans Scheme.fromSpecStalk_closedPoint.symm)
  have hmem : φ.hom t ∈ q.asIdeal := by
    have h : t ∈ (IsLocalRing.closedPoint (X.left.presheaf.stalk (ratPointImage p))).asIdeal :=
      show t ∈ IsLocalRing.maximalIdeal _ from ht.span_eq ▸ Ideal.mem_span_singleton_self t
    rw [← hp] at h
    exact h
  refine q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem ?_)
  refine IsUnit.of_mul_eq_one (HahnSeries.single (-1 : ℤ) (1 : k)) ?_
  change HahnSeries.ofPowerSeries ℤ k (ht.expansion t) * _ = 1
  rw [ht.expansion_self, HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
  simp

/-- At each rational point of a smooth curve the trivial torsor, with its unit section away from a
tuple of points, has a section on the disc that is the unit section on the punctured disc. -/
theorem exists_disc_trivial [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom]
    [ConnectedSpace X.left] {I : Type u} [Finite I] (G : Over (Spec (CommRingCat.of k))) [GrpObj G]
    [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I)
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    let U := (lift (𝟙 X) (toUnit X ≫ z)).left ⁻¹ᵁ offGraphs (𝟙 (power X I))
    let a := TrivialisedTorsor.trivial G (openInclusion U)
    ∃ (t : X.left.presheaf.stalk (ratPointImage p)) (ht : IsUniformizerAt p t)
      (e : discOver k k ⟶ a.torsor.tot) (q : puncturedDiscOver k k ⟶ Over.mk (U.ι ≫ X.hom)),
      e ≫ a.torsor.proj = discMap ht ∧
        q ≫ openInclusion U = puncturedDiscInclusion k k ≫ discMap ht ∧
        puncturedDiscInclusion k k ≫ e = lift (q ≫ a.triv) 1 ≫ a.torsor.act := by
  intro U a
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage p)) :=
    isDiscreteValuationRing_point p
  obtain ⟨t, ht⟩ := exists_isUniformizerAt p
  have hmem : ∀ q, (puncturedDiscInclusion k k ≫ discMap ht).left q ∈ U := fun q => by
    rw [mem_preimage_slice_offGraphs_iff _ (IsLocalRing.closedPoint k)]
    exact fun i => puncturedDisc_ne ht _ q
  let q : puncturedDiscOver k k ⟶ Over.mk (U.ι ≫ X.hom) :=
    Over.homMk (IsOpenImmersion.lift U.ι (puncturedDiscInclusion k k ≫ discMap ht).left
      (Set.range_subset_iff.2 fun q => by simpa using hmem q)) (by
        change IsOpenImmersion.lift _ _ _ ≫ U.ι ≫ X.hom = _
        erw [IsOpenImmersion.lift_fac_assoc]
        exact Over.w _)
  have hq : q ≫ openInclusion U = puncturedDiscInclusion k k ≫ discMap ht :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  refine ⟨t, ht, lift (discMap ht) 1, q, lift_fst _ _, hq, ?_⟩
  rw [GrpObj.RightAction.act_one_point]
  apply CartesianMonoidalCategory.hom_ext
  · erw [Category.assoc, Category.assoc, lift_fst, lift_fst]
    exact hq.symm
  · erw [Category.assoc, Category.assoc, lift_snd, lift_snd, MonObj.comp_one, MonObj.comp_one]

end LanglandsSatake

end
