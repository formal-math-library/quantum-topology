import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.PointComparison
import Canon.Lemmas.LanglandsSatake.Convolution.GraphSmooth
import Canon.Lemmas.LanglandsSatake.Exact.PairSquares
import Canon.Lemmas.LanglandsSatake.Exact.SectionGeometry
import Canon.Lemmas.LanglandsSatake.Graph.JetTorsorClosed
import Canon.Lemmas.LanglandsSatake.Graph.LocusBase
import Canon.Lemmas.LanglandsSatake.Graph.LocusClosed
import Canon.Lemmas.LanglandsSatake.Graph.LoopClasses
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInclusion
import Canon.Lemmas.LanglandsStatement.Satake.LoopPointCharts

/-!
# The loop graphs are a torsor of the jets over their lattices

The shear `(Γ, η) ↦ (Γ, Γ η)` is a closed immersion into the pairs of graphs over one lattice, and
its image contains every pair of graphs of bounded loops: two such loops differ by an arc.

## Main results

* `LanglandsSatake.exists_jetTorsor`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands ClassicalLanglands.ProperComparison
  LanglandsStatement
open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {a N : ℕ}

include hG P in
/-- Two graphs of bounded loops over one lattice differ by an arc: the closed points of the
locus. -/
theorem exists_jetPoint_of_graphLattice_eq {x y : (graphAmbient ρ a (a + N)).left}
    (hx : x ∈ closedPoints (graphAmbient ρ a (a + N)).left) (hx' : x ∈ loopGraphLocus ρ a N)
    (hy : y ∈ closedPoints (graphAmbient ρ a (a + N)).left) (hy' : y ∈ loopGraphLocus ρ a N)
    (h : (graphLattice ρ a (a + N)).left x = (graphLattice ρ a (a + N)).left y) :
    ∃ w : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶
        graphAmbient ρ a (a + N) ⨯ affineJetScheme k H (2 * a),
      (w ≫ prod.fst).left (IsLocalRing.closedPoint k) = x ∧
        (w ≫ rightJetAction ρ a (a + N)).left (IsLocalRing.closedPoint k) = y := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := (loopGraphLocus_inter_closedPoints ρ hG P).le ⟨hx', hx⟩
  obtain ⟨⟨g', hg'⟩, rfl⟩ := (loopGraphLocus_inter_closedPoints ρ hG P).le ⟨hy', hy⟩
  rw [graphLattice_graphPoint_closedPoint ρ hg, graphLattice_graphPoint_closedPoint ρ hg',
    ρ.loopClosedPoint_eq_iff_window_eq] at h
  obtain ⟨η, hη⟩ := (window_eq_iff ρ (hg.mono (Nat.le_add_left N a))
    (hg'.mono (Nat.le_add_left N a))).1 h
  obtain rfl : g' = g * ArcGroup.toLoopGroup k H k η := by rw [hη, mul_inv_cancel_left]
  refine ⟨prod.lift (graphPoint ρ a N g hg) (arcJetPoint η (2 * a)), ?_, ?_⟩
  · rw [prod.lift_fst]
  · rw [graphPoint_rightJetAction hg η hg']

/-- The lattice of the graphs as a map of varieties. -/
def latticeHom (hZ : smoothSeparated k (graphAmbient ρ a (a + N)))
    (hB : smoothSeparated k (ρ.latticeAmbient (a + N) k)) :
    (⟨_, hZ⟩ : SmoothVariety k) ⟶ ⟨_, hB⟩ :=
  ObjectProperty.homMk (graphLattice ρ a (a + N))

instance (hZ : smoothSeparated k (graphAmbient ρ a (a + N)))
    (hB : smoothSeparated k (ρ.latticeAmbient (a + N) k)) :
    Smooth (toSchemeHom (latticeHom ρ hZ hB)) :=
  smooth_graphLattice ρ a (a + N)

include hG P in
/-- **The torsor.** The shear is a closed immersion into the graphs over one lattice, and every
pair of points of the locus over one lattice is in its image. -/
theorem exists_jetTorsor (hZ : smoothSeparated k (graphAmbient ρ a (a + N)))
    (hB : smoothSeparated k (ρ.latticeAmbient (a + N) k))
    (hW : smoothSeparated k (graphAmbient ρ a (a + N) ⨯ affineJetScheme k H (2 * a)))
    (f g : (⟨_, hW⟩ : SmoothVariety k) ⟶ ⟨_, hZ⟩) (hf : f.hom = prod.fst)
    (hg : g.hom = rightJetAction ρ a (a + N)) :
    ∃ γ : (⟨_, hW⟩ : SmoothVariety k) ⟶
        pullbackVariety (latticeHom ρ hZ hB) (latticeHom ρ hZ hB),
      γ ≫ pullbackSnd _ _ = f ∧ γ ≫ pullbackFst _ _ = g ∧ IsClosedImmersion (toSchemeHom γ) ∧
      ∀ p, toSchemeHom (pullbackSnd (latticeHom ρ hZ hB) (latticeHom ρ hZ hB)) p ∈
          loopGraphLocus ρ a N →
        toSchemeHom (pullbackFst (latticeHom ρ hZ hB) (latticeHom ρ hZ hB)) p ∈
          loopGraphLocus ρ a N →
          p ∈ Set.range (toSchemeHom γ) := by
  set q := latticeHom ρ hZ hB
  have hq : q.hom = graphLattice ρ a (a + N) := rfl
  obtain ⟨γ, hγg, hγf⟩ := exists_lift q q g f (ObjectProperty.hom_ext _ (by
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom, hf, hg,
      hq]
    exact rightJetAction_graphLattice (ρ := ρ) (a := a) (a + N)))
  have := isClosedImmersion_lift_fst_rightJetAction (ρ := ρ) (a := a) (b := a + N)
  have hfac : toSchemeHom γ ≫ (prod.lift (pullbackSnd q q).hom (pullbackFst q q).hom).left =
      (prod.lift (prod.fst : _ ⟶ graphAmbient ρ a (a + N))
        (rightJetAction ρ a (a + N))).left := by
    show (γ.hom ≫ prod.lift _ _).left = _
    rw [prod.comp_lift]
    refine congrArg Over.Hom.left ?_
    congr 1
    · rw [← hf, ← hγf]; rfl
    · rw [← hg, ← hγg]; rfl
  have hsep : IsSeparated (graphAmbient ρ a (a + N) ⨯ graphAmbient ρ a (a + N)).hom :=
    (smoothSeparated_prod hZ hZ).2.1
  have : IsSeparated (prod.lift (pullbackSnd q q).hom (pullbackFst q q).hom).left := by
    have : IsSeparated ((prod.lift (pullbackSnd q q).hom (pullbackFst q q).hom).left ≫
        (graphAmbient ρ a (a + N) ⨯ graphAmbient ρ a (a + N)).hom) := by
      rw [Over.w]
      exact (pullbackVariety q q).property.2.1
    exact IsSeparated.of_comp _ (graphAmbient ρ a (a + N) ⨯ graphAmbient ρ a (a + N)).hom
  have hclosed : IsClosedImmersion (toSchemeHom γ) := by
    have : IsClosedImmersion (toSchemeHom γ ≫
        (prod.lift (pullbackSnd q q).hom (pullbackFst q q).hom).left) := by
      rw [hfac]
      infer_instance
    exact IsClosedImmersion.of_comp _ (prod.lift (pullbackSnd q q).hom (pullbackFst q q).hom).left
  refine ⟨γ, hγf, hγg, hclosed, fun p h₁ h₂ => ?_⟩
  by_contra hp
  let T := pullbackVariety q q
  have : LocallyOfFiniteType T.obj.hom :=
    haveI := T.property.1
    inferInstance
  have := LocallyOfFiniteType.jacobsonSpace T.obj.hom
  let bad : Set T.obj.left :=
    ((toSchemeHom (pullbackSnd q q)).base ⁻¹' loopGraphLocus ρ a N ∩
      (toSchemeHom (pullbackFst q q)).base ⁻¹' loopGraphLocus ρ a N) ∩
        (Set.range (toSchemeHom γ))ᶜ
  have hbad : IsLocallyClosed bad := by
    refine IsLocallyClosed.inter ?_
      (toSchemeHom γ).isClosedEmbedding.isClosed_range.isOpen_compl.isLocallyClosed
    exact (((isClosed_loopGraphLocus ρ a N).preimage (toSchemeHom _).continuous).inter
      ((isClosed_loopGraphLocus ρ a N).preimage (toSchemeHom _).continuous)).isLocallyClosed
  have hne : bad.Nonempty := ⟨p, ⟨h₁, h₂⟩, hp⟩
  obtain ⟨t, ⟨⟨hs, hf'⟩, hr⟩, ht⟩ := nonempty_inter_closedPoints hne hbad
  let z := pointOfClosedPoint T.obj.hom t ht
  have hz : z ≫ T.obj.hom = 𝟙 _ := pointOfClosedPoint_comp _ _ ht
  let z' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ T.obj := Over.homMk z (by
    rw [hz, Algebra.algebraMap_self]
    exact (Spec.map_id _).symm)
  have hzt : z'.left (IsLocalRing.closedPoint k) = t :=
    pointOfClosedPoint_apply T.obj.hom t ht _
  have := hZ.1
  have himage : ∀ v : T.obj ⟶ graphAmbient ρ a (a + N),
      v.left t ∈ closedPoints (graphAmbient ρ a (a + N)).left := fun v => by
    rw [← hzt]
    exact closedPoint_mem_closedPoints (z' ≫ v)
  obtain ⟨w, hw₁, hw₂⟩ := exists_jetPoint_of_graphLattice_eq hG P ρ
    (himage (pullbackSnd q q).hom) hs (himage (pullbackFst q q).hom) hf' (by
      have h := congrArg (fun v => v.hom.left t) (pullback_condition q q)
      simp only [ObjectProperty.FullSubcategory.comp_hom, hq, Over.comp_left,
        Scheme.Hom.comp_apply] at h
      exact h.symm)
  refine hr ⟨w.left (IsLocalRing.closedPoint k), ?_⟩
  have key : ∀ v : T.obj ⟶ graphAmbient ρ a (a + N),
      (w ≫ γ.hom ≫ v).left (IsLocalRing.closedPoint k) = v.left t →
        z ≫ v.left = (w.left ≫ toSchemeHom γ) ≫ v.left := fun v hv => by
    have hid : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _ := by
      rw [Algebra.algebraMap_self]
      exact Spec.map_id _
    refine ext_of_apply_closedPoint_eq (graphAmbient ρ a (a + N)).hom ?_ ?_ ?_
    · exact (Over.w (z' ≫ v)).trans hid
    · exact ((congrArg (· ≫ _) (Category.assoc _ _ _)).trans (Over.w (w ≫ γ.hom ≫ v))).trans hid
    · rw [Category.assoc]
      exact (congrArg v.left hzt).trans hv.symm
  have e : z = w.left ≫ toSchemeHom γ := by
    refine pullback.hom_ext (key (pullbackFst q q).hom ?_) (key (pullbackSnd q q).hom ?_)
    · rw [show γ.hom ≫ (pullbackFst q q).hom = _ from (congrArg (·.hom) hγg).trans hg]
      exact hw₂
    · rw [show γ.hom ≫ (pullbackSnd q q).hom = _ from (congrArg (·.hom) hγf).trans hf]
      exact hw₁
  exact (Scheme.Hom.comp_apply _ _ _).symm.trans
    ((congrArg (fun v => v (IsLocalRing.closedPoint k)) e.symm).trans hzt)

end LanglandsSatake

end
