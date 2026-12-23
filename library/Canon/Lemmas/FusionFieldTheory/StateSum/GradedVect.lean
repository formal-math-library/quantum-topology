/-
The state sum invariant of graded vector spaces counts principal bundles.
-/
import Canon.FiniteGauge.PartitionFunction
import Canon.Lemmas.FiniteGauge.PartitionFunction
import Canon.Lemmas.FusionFieldTheory.StateSum.FlatColouringCount
import Canon.Lemmas.SimplicialComplex.PLHomeomorphic
import Canon.Lemmas.StateSum.DijkgraafWitten
import Canon.Lemmas.StateSum.FamilyInvariance
import Canon.StateSum.ManifoldInvariant

/-!
# The state sum of `Vec_G` counts principal `G`-bundles

For a finite group `G`, commutative or not, and a field `k` in which the order of `G` is not zero,
the state sum of Barrett and Westbury of the category of `G`-graded vector spaces with trivial
associator is the number of flat colourings divided by `|G| ^ v`; in characteristic zero this is
the groupoid cardinality of the principal `G`-bundles.

* `FusionFieldTheory.labelModel_one_combSum`: the weighted sum over the labellings.
* `FusionFieldTheory.eq_of_isSingularManifoldInvariant_vecG_one`: the value on a triangulation.
* `FusionFieldTheory.eq_partitionFunction_of_isManifoldInvariant_vecG_one`: the value on a
  manifold.
-/

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex TensorCat

universe u w

namespace FusionFieldTheory

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G]

/-- The objects `δ_g` have the dimension `|G|` in sum of squares, also over a `ULift` of `G`. -/
theorem categoryDim_single_uLift :
    PivotalCategoryB.categoryDim k
        (fun g : ULift.{1} G => VecG.single k (1 : groupCohomology.mulCocycles₃ G kˣ) g.down) =
      (Nat.card G : k) :=
  (finsum_comp_equiv Equiv.ulift (f := fun g : G => PivotalCategoryB.scalarDim k
    (VecG.single k (1 : groupCohomology.mulCocycles₃ G kˣ) g) ^ 2)).trans
    (VecG.categoryDim_single k _)

section Triangulation

variable {X : Type u} [TopologicalSpace X] {T : TriangulationB X}

open Classical in
/-- For the trivial cocycle the weight of an ordered tetrahedron is `1` when the inverses of the
labels multiply along its four triangles and `0` otherwise: the category multiplies the labels
in the opposite order to the colourings. -/
theorem tetScalar_labelModel_one (o : T.Orientation 3) (g : T.Simplex 1 → G)
    (s : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → Unit)
    (σ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    StateSum.tetScalar (VecG.labelModel k (1 : groupCohomology.mulCocycles₃ G kˣ)).gp
        (VecG.labelModel k (1 : groupCohomology.mulCocycles₃ G kˣ)).gn o.positiveOrderings
        (fun e => (g (T.ordEdgeEquiv e))⁻¹) s σ =
      if (T.ordTetrahedronEquiv σ).IsFlat g then 1 else 0 := by
  classical
  have e01 := T.edge_ordTetrahedronEquiv σ 0 1 (by decide) σ.face3.edge2 rfl
  have e02 := T.edge_ordTetrahedronEquiv σ 0 2 (by decide) σ.face3.edge1 rfl
  have e12 := T.edge_ordTetrahedronEquiv σ 1 2 (by decide) σ.face3.edge0 rfl
  have e23 := T.edge_ordTetrahedronEquiv σ 2 3 (by decide) σ.face0.edge0 rfl
  have e13 := T.edge_ordTetrahedronEquiv σ 1 3 (by decide) σ.face0.edge1 rfl
  have e03 := T.edge_ordTetrahedronEquiv σ 0 3 (by decide) σ.face1.edge1 rfl
  have h1 : ∀ a b c : G, (1 : groupCohomology.mulCocycles₃ G kˣ).1 a b c = 1 := fun _ _ _ => rfl
  unfold StateSum.tetScalar
  simp only []
  rw [← e01, ← e02, ← e12, ← e23, ← e13, ← e03]
  by_cases hp : σ.toFun ∈ o.positiveOrderings
  · rw [if_pos hp, VecG.labelModel_gp]
    simp only [h1, inv_one, Units.val_one, ← mul_inv_rev, inv_inj]
    exact if_congr (by unfold TriangulationB.Simplex.IsFlat; tauto) rfl rfl
  · rw [if_neg hp, VecG.labelModel_gn]
    simp only [h1, Units.val_one, ← mul_inv_rev, inv_inj]
    exact if_congr (by unfold TriangulationB.Simplex.IsFlat; tauto) rfl rfl

/-- The weighted sum over the labellings for `Vec_G` is the number of flat colourings. -/
theorem labelModel_one_combSum
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) (o : T.Orientation 3) :
    (VecG.labelModel k (1 : groupCohomology.mulCocycles₃ G kˣ)).combSum
        T.complex.toPreAbstractSimplicialComplex o.positiveOrderings =
      (Nat.card (T.FlatColouring G) : k) := by
  classical
  unfold StateSum.LabelModel.combSum StateSum.combSum
  rw [← finsum_comp_equiv (T.ordEdgeEquiv.arrowCongr (Equiv.inv G)).symm]
  have hterm : ∀ g : T.Simplex 1 → G,
      (∑ᶠ s : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → Unit,
          ∏ᶠ σ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
            StateSum.tetScalar (VecG.labelModel k (1 : groupCohomology.mulCocycles₃ G kˣ)).gp
              (VecG.labelModel k (1 : groupCohomology.mulCocycles₃ G kˣ)).gn o.positiveOrderings
              (fun e => (g (T.ordEdgeEquiv e))⁻¹) s σ) *
        ∏ᶠ e : T.complex.toPreAbstractSimplicialComplex.OrdEdge,
          (VecG.labelModel k (1 : groupCohomology.mulCocycles₃ G kˣ)).d (g (T.ordEdgeEquiv e))⁻¹ =
      if ∀ s : T.Simplex 2, g (s.edge 0 1 (by decide)) * g (s.edge 1 2 (by decide)) =
          g (s.edge 0 2 (by decide)) then 1 else 0 := by
    intro g
    rw [finprod_eq_one_of_forall_eq_one (fun e => TensorCat.VecG.labelModel_d k
      (1 : groupCohomology.mulCocycles₃ G kˣ) (g (T.ordEdgeEquiv e))⁻¹), mul_one, finsum_unique]
    rw [finprod_congr fun σ => tetScalar_labelModel_one o g default σ,
      finprod_comp_equiv T.ordTetrahedronEquiv (f := fun t : T.Simplex 3 =>
        if t.IsFlat g then (1 : k) else 0),
      finprod_eq_prod_of_fintype]
    by_cases h : ∀ t : T.Simplex 3, t.IsFlat g
    · rw [if_pos ((TriangulationB.forall_isFlat_iff hK g).1 h)]
      exact Finset.prod_eq_one fun t _ => if_pos (h t)
    · rw [if_neg (mt (TriangulationB.forall_isFlat_iff hK g).2 h)]
      obtain ⟨t, ht⟩ := not_forall.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)
  refine (finsum_congr fun g => hterm g).trans ?_
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (T.Simplex 1)
  rw [finsum_eq_sum_of_fintype, Finset.sum_boole]
  congr 1
  exact (Fintype.card_subtype _).symm.trans Nat.card_eq_fintype_card.symm

/-- The state sum invariant of an oriented triangulation for `Vec_G` is the number of flat
colourings by `G` divided by `|G| ^ v`. -/
theorem eq_of_isSingularManifoldInvariant_vecG_one (o : T.Orientation 3) {z : k}
    (h : StateSum.IsSingularManifoldInvariant k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
      T.complex.toPreAbstractSimplicialComplex o.positiveOrderings z) :
    z = (Nat.card G : k)⁻¹ ^ T.numVertices * (Nat.card (T.FlatColouring G) : k) := by
  classical
  obtain ⟨_, hC, hdim, hK, hP, J, hJ, rfl⟩ := h
  have hfin : ∀ X Y : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ), Module.Finite k (X ⟶ Y) :=
    VecG.finite_hom
  have hS : ∀ j : J, IsSimpleObject k
      ((j : {Y : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ) // IsSimpleObject k Y}).1) :=
    fun j => j.1.2
  have hSinj : ∀ i j : J, Nonempty (i.1.1 ≅ j.1.1) → i = j := by
    intro i j hij
    obtain ⟨a, -, ha⟩ := hJ _ i.1.2
    exact Subtype.ext ((ha i.1 ⟨i.2, ⟨Iso.refl _⟩⟩).trans (ha j.1 ⟨j.2, hij⟩).symm)
  have hSall : ∀ X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ), IsSimpleObject k X →
      ∃ j : J, Nonempty (X ≅ j.1.1) := fun X hX => by
    obtain ⟨a, ⟨ha, e⟩, -⟩ := hJ X hX
    exact ⟨⟨a, ha⟩, e⟩
  rw [IsAdditiveSpherical.categoryDim_eq_of_existsUnique J hJ] at hdim
  rw [StateSum.invariant_eq_familyInvariant k J hJ hK hP,
    StateSum.familyInvariant_eq_of_orientedPLHomeomorphic (J' := ULift.{1} G) hC
      (fun j : J => j.1.1)
      (fun g => VecG.single k (1 : groupCohomology.mulCocycles₃ G kˣ) g.down) hS hSinj hSall
      (fun g => VecG.isSimpleObject_single g.down)
      (fun i j hij => ULift.ext _ _ (VecG.single_iso_iff.1 hij))
      (fun X hX => by
        obtain ⟨g, e, -⟩ := VecG.existsUnique_iso_single hX
        exact ⟨⟨g⟩, e⟩)
      hdim _ _ _ _ hK hP hK hP
      (IsPLInvariant.OrientedPLHomeomorphic.refl hP hK.finite_vertices.countable),
    StateSum.familyInvariant_eq_combSum k
      (fun g : ULift.{1} G => VecG.single k (1 : groupCohomology.mulCocycles₃ G kˣ) g.down)
      (fun a b c _ => VecG.splitHom a.down b.down c.down)
      (fun a b c _ => VecG.fuseHom a.down b.down c.down)
      (fun a b c => VecG.isDualPair_splitHom_fuseHom a.down b.down c.down) VecG.unit_end hK hP,
    categoryDim_single_uLift, TriangulationB.ncard_vertices_complex,
    ← labelModel_one_combSum hK o]
  congr 1
  unfold StateSum.LabelModel.combSum StateSum.combSum
  rw [← finsum_comp_equiv
    ((Equiv.refl T.complex.toPreAbstractSimplicialComplex.OrdEdge).arrowCongr
      (Equiv.ulift.{1} : ULift.{1} G ≃ G)).symm]
  refine finsum_congr fun ℓ => congrArg₂ _ (finsum_congr fun s => finprod_congr fun σ => ?_) rfl
  unfold StateSum.tetScalar
  by_cases hp : σ.toFun ∈ o.positiveOrderings
  · rw [if_pos hp, if_pos hp]
    rfl
  · rw [if_neg hp, if_neg hp]
    rfl

end Triangulation

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- In characteristic zero a state sum invariant of a manifold for `Vec_G` is the groupoid
cardinality of its principal `G`-bundles, the manifold being connected or not. -/
theorem eq_partitionFunction_of_isManifoldInvariant_vecG_one [CharZero k]
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {o : Manifold.Orientation I M} {z : k}
    (h : StateSum.IsManifoldInvariant k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) M o z) :
    z = (FiniteGauge.partitionFunction G M : k) := by
  obtain ⟨T, oT, -, hT⟩ := (h z).2 rfl
  rw [partitionFunction_eq_card_flatColouring_div T,
    eq_of_isSingularManifoldInvariant_vecG_one oT hT]
  push_cast
  rw [inv_pow, div_eq_inv_mul]

/-- On a connected manifold a state sum invariant for `Vec_G` is the number of homomorphisms from
the fundamental group to `G`, divided by the order of `G`. -/
theorem eq_card_monoidHom_div_of_isManifoldInvariant_vecG_one [CharZero k]
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [PathConnectedSpace M] [LocallyPathConnectedSpace M] (hM : SemilocallySimplyConnected M)
    (x : M) {o : Manifold.Orientation I M} {z : k}
    (h : StateSum.IsManifoldInvariant k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) M o z) :
    z = (Nat.card (FundamentalGroup M x →* G) : k) / (Nat.card G : k) := by
  rw [eq_partitionFunction_of_isManifoldInvariant_vecG_one h,
    FiniteGauge.partitionFunction_eq_card_div_card hM x]
  push_cast
  rfl

end Manifold

end FusionFieldTheory
