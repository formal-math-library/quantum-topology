/-
The locus of loop graphs in the charts of local sections.
-/
import Canon.Lemmas.LanglandsSatake.Graph.LocusClosed

/-!
# The local product structure of the locus

Over the chart of a local section the locus of loop graphs is the image, under the slice of the
jets of order `2M`, of the jets over the closed set of bounded loops; and these charts cover it.

## Main results

* `LanglandsSatake.exists_torsorChart_image`: the locus over a chart.
* `LanglandsSatake.exists_loopClosedPoint_of_mem_closure`: the charts cover the locus.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement
open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)
open scoped TensorProduct

namespace LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {M N : ℕ}

/-- A slice closed in an open of the graph ambient is of finite type. -/
theorem SliceData.locallyOfFiniteType_jetPointMap {R : Type u} [CommRing R] [Algebra k R]
    (D : SliceData ρ M (M + N) R) {V : (graphAmbient ρ M (M + N)).left.Opens}
    (h : Set.range D.jetPointMap ⊆ Set.range V.ι)
    (hc : IsClosedImmersion (IsOpenImmersion.lift V.ι D.jetPointMap h)) :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (algebraMap k (R ⊗[k] JetAlgebra k H (2 * M))))) := by
  have := smooth_graphAmbient ρ M (M + N)
  have h' : LocallyOfFiniteType (IsOpenImmersion.lift V.ι D.jetPointMap h ≫ V.ι ≫
      (graphAmbient ρ M (M + N)).hom) := inferInstance
  rwa [IsOpenImmersion.lift_fac_assoc, SliceData.jetPointMap, SliceData.point_hom] at h'

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ)
include hG P

/-- **The locus over a chart**: a chart `u` round the point of a loop of level `N` over whose open
the locus is the image of the jets over the points of the loops of level `N`. -/
theorem exists_torsorChart_image {g : LoopGroup k H k} (hg : ρ.IsBounded N g) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (D : SliceData ρ M (M + N) R)
      (u : Spec (CommRingCat.of R) ⟶ (ρ.latticeAmbient (M + N) k).left) (_ : IsOpenImmersion u),
      ρ.loopClosedPoint (M + N) g ∈ Set.range u ∧
      u ≫ (ρ.latticeAmbient (M + N) k).hom =
        Spec.map (CommRingCat.ofHom (algebraMap k R)) ∧
      (∃ h : D.jetPointMap ≫ (graphLattice ρ M (M + N)).left =
          Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ≫ u,
        IsClosedImmersion (IsOpenImmersion.lift
          ((graphLattice ρ M (M + N)).left ⁻¹ᵁ u.opensRange).ι D.jetPointMap
          (D.range_point_subset_preimage _ _ (graphLattice ρ M (M + N)) u h))) ∧
      loopGraphLocus ρ M N ∩ (graphLattice ρ M (M + N)).left ⁻¹' Set.range u =
        D.jetPointMap '' (Spec.map (CommRingCat.ofHom
          (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ⁻¹'
            (u ⁻¹' closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))) := by
  have := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨R, _, _, D, u, hu, hgu, huhom, ⟨hpq, hclosed⟩, hin, hout⟩ :=
    exists_torsorChart ρ (M := M) hμ hg
  refine ⟨R, inferInstance, inferInstance, D, u, hu, hgu, huhom, ⟨hpq, hclosed⟩, ?_⟩
  set V := (graphLattice ρ M (M + N)).left ⁻¹ᵁ u.opensRange
  have hrange := D.range_point_subset_preimage _ _ (graphLattice ρ M (M + N)) u hpq
  set κ := IsOpenImmersion.lift V.ι D.jetPointMap hrange
  have hκ : κ ≫ V.ι = D.jetPointMap := IsOpenImmersion.lift_fac _ _ _
  refine subset_antisymm (fun x hxx => ?_) ?_
  · obtain ⟨hx, hxV⟩ := hxx
    have hxκ : (⟨x, hxV⟩ : V.toScheme) ∈ Set.range κ := by
      refine (κ.isClosedEmbedding.isClosed_range.closure_subset_iff.2 ?_)
        (V.ι.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage hx :
          (⟨x, hxV⟩ : V.toScheme) ∈ closure (V.ι ⁻¹' (Set.range fun g : {g : LoopGroup k H k //
            ρ.IsBounded N g} => (graphPoint ρ M N g.1 g.2).left.base (IsLocalRing.closedPoint k))))
      rintro z ⟨γ, hγ⟩
      have hzu : ρ.loopClosedPoint (M + N) γ.1 ∈ Set.range u := by
        rw [← graphLattice_graphPoint_closedPoint ρ γ.2]
        change (graphLattice ρ M (M + N)).left.base _ ∈ u.opensRange
        have h := z.2
        change (graphLattice ρ M (M + N)).left.base (V.ι z) ∈ u.opensRange at h
        rwa [← hγ] at h
      obtain ⟨w, hw⟩ := hin γ.1 γ.2 hzu
      refine ⟨w, V.ι.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, hκ, hw]
      exact hγ
    obtain ⟨w, hw⟩ := hxκ
    have hwx : D.jetPointMap w = x := by
      rw [← hκ, Scheme.Hom.comp_apply, hw]
      rfl
    refine ⟨w, ?_, hwx⟩
    change u (Spec.map (CommRingCat.ofHom
      (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) w) ∈
        closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g})
    rw [← Scheme.Hom.comp_apply, ← hpq, Scheme.Hom.comp_apply, hwx]
    exact graphLattice_mem_closure ρ M N hx
  · have hft := D.locallyOfFiniteType_jetPointMap hrange hclosed
    have : LocallyOfFiniteType (Over.mk (Spec.map (CommRingCat.ofHom
        (algebraMap k (R ⊗[k] JetAlgebra k H (2 * M)))))).hom := hft
    have hsub := subset_of_forall_point (X := Over.mk (Spec.map (CommRingCat.ofHom
        (algebraMap k (R ⊗[k] JetAlgebra k H (2 * M))))))
      (S := Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ⁻¹'
        (u ⁻¹' closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g})))
      (T := D.jetPointMap ⁻¹' loopGraphLocus ρ M N)
      ((isClosed_closure.preimage u.continuous).preimage (Scheme.Hom.continuous _))
      ((isClosed_loopGraphLocus ρ M N).preimage D.jetPointMap.continuous) fun z hz => ?_
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨hsub hw, ?_⟩
      change (graphLattice ρ M (M + N)).left (D.jetPointMap w) ∈ Set.range u
      rw [← Scheme.Hom.comp_apply, hpq]
      exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
    obtain ⟨f, hf⟩ := Spec.map_surjective z.left
    have hc := Over.w z
    change z.left ≫ Spec.map _ = Spec.map _ at hc
    rw [← hf, ← Spec.map_comp] at hc
    let φ : R ⊗[k] JetAlgebra k H (2 * M) →ₐ[k] k :=
      { f.hom with
        commutes' := fun c => RingHom.congr_fun (congrArg CommRingCat.Hom.hom
          (Spec.map_injective hc)) c }
    have hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) = z.left := hf
    have hl : algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)) =
        (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] JetAlgebra k H (2 * M)).toRingHom :=
      RingHom.ext fun r => Algebra.TensorProduct.algebraMap_apply r
    let p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶
        ρ.latticeAmbient (M + N) k :=
      Over.homMk (Spec.map (CommRingCat.ofHom
        (φ.comp Algebra.TensorProduct.includeLeft).toRingHom) ≫ u) (by
          rw [Category.assoc, huhom, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
            show (φ.comp Algebra.TensorProduct.includeLeft).toRingHom.comp (algebraMap k R) =
              algebraMap k k from (φ.comp Algebra.TensorProduct.includeLeft).comp_algebraMap]
          rfl)
    have hp : Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M))))
        (z.left (IsLocalRing.closedPoint k)) =
      Spec.map (CommRingCat.ofHom (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
        (IsLocalRing.closedPoint k) := by
      rw [← hφ, hl]
      rfl
    have := LanglandsStatement.MatrixRealisation.smooth_latticeAmbient ρ (M + N) k
    have hmem : p.left.base (IsLocalRing.closedPoint k) ∈
        closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}) ∩
          closedPoints (ρ.latticeAmbient (M + N) k).left :=
      ⟨(congrArg (fun q => u q ∈ closure
          (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g})) hp).mp hz,
        closedPoint_mem_closedPoints p⟩
    rw [closure_boundedPoints_inter_closedPoints hG P ρ (L := M + N) (by omega)] at hmem
    obtain ⟨γ, hγ, hγp⟩ := hmem
    obtain ⟨y, hy, hval⟩ := hout φ γ hγ hγp.symm
    refine subset_closure ⟨⟨y, hy⟩, ?_⟩
    rw [hφ] at hval
    exact (congrArg (fun f : Spec (CommRingCat.of k) ⟶ (graphAmbient ρ M (M + N)).left =>
      f (IsLocalRing.closedPoint k)) hval).symm

/-- **The charts cover**: an open that holds every point of a loop of level `N` holds all the
lattices of the locus. -/
theorem exists_loopClosedPoint_of_mem_closure
    {x : (ρ.latticeAmbient (M + N) k).left}
    (hx : x ∈ closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g})) :
    ∃ g, ρ.IsBounded N g ∧ ∀ U : (ρ.latticeAmbient (M + N) k).left.Opens,
      ρ.loopClosedPoint (M + N) g ∈ U → x ∈ U := by
  have := jacobsonSpace_latticeAmbient ρ (N := M + N)
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints (Z := closure {x}) ⟨x, subset_closure rfl⟩
    isClosed_closure.isLocallyClosed
  obtain ⟨g, hg, rfl⟩ := (closure_boundedPoints_inter_closedPoints hG P ρ (L := M + N)
    (by omega)).subset ⟨closure_minimal (Set.singleton_subset_iff.2 hx) isClosed_closure hy, hyc⟩
  refine ⟨g, hg, fun U hgU => ?_⟩
  obtain ⟨z, hz, rfl⟩ := mem_closure_iff.1 hy U U.isOpen hgU
  exact hz

end LanglandsSatake

end
