/-
Manifolds with a torus in the boundary whose group has finite index.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.CommonCompletion
import Canon.Lemmas.FurtherProofs.UniversalPairing.Recognition.Proofs.Rigidity
import Canon.Lemmas.FurtherProofs.UniversalPairing.VirtuallyAbelian.Completion
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.IBundle.Structure
import Canon.Manifold3.TorusDecomposition.Proofs.Slope

/-!
# Recognition of interval bundles over the torus and the Klein bottle

Let `A` be a connected irreducible three-manifold with incompressible boundary `S`, and let the
fundamental group of a torus of `S` have finite index in that of `A`.  Then `A` is a thickened torus
or the twisted interval bundle over the Klein bottle, every component of `S` is a torus of this
kind, and the flat bundles with finite groups determine `A` relative to `S`.

## Main results

* `UniversalPairing.exists_mulEquiv_of_boundaryMass_eq`: the isomorphism of fundamental groups.
* `UniversalPairing.classMk_eq_of_finiteIndex`: the classes are equal.
-/

open Function Set BordismB FiniteGauge Metric Topology FieldTheoryResults.UniversalPairing
open LowDimensionalTopology.IBundle (boundaryIncl)
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

/-- **Manifolds with commutative peripheral subgroups of finite index are determined by their flat
bundles**, up to isomorphisms of fundamental groups that respect the peripheral homomorphisms. -/
theorem exists_mulEquiv_of_boundaryMass_eq {m : ℕ} {S : ClosedOrientedManifold m}
    [Nonempty S.carrier] {A B : SigmaManifold S}
    [ConnectedSpace A.carrier] [ConnectedSpace B.carrier]
    (h : ∀ (G : Type) [Group G] [Finite G], boundaryMass G A = boundaryMass G B) {a : A.carrier}
    {b : B.carrier} [Group.ResiduallyFinite (FundamentalGroup A.carrier a)]
    [Group.ResiduallyFinite (FundamentalGroup B.carrier b)]
    (g : ∀ c : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out c)))
    (d : ∀ c : ConnectedComponents S.carrier, Path b (boundaryInclusion B (Quotient.out c)))
    (hfin : ∀ c, (peripheral (boundaryInclusion A) (g c)).range.FiniteIndex)
    (hcomm : ∀ c, IsMulCommutative (peripheral (boundaryInclusion A) (g c)).range)
    (o : ConnectedComponents S.carrier)
    (ho : IsMulTorsionFree (peripheral (boundaryInclusion A) (g o)).range) :
    ∃ (d' : ∀ c : ConnectedComponents S.carrier, Path b (boundaryInclusion B (Quotient.out c)))
      (e : FundamentalGroup A.carrier a ≃* FundamentalGroup B.carrier b),
      ∀ c l, e (peripheral (boundaryInclusion A) (g c) l) =
        peripheral (boundaryInclusion B) (d' c) l := by
  have := fg_fundamentalGroup A a
  have := fg_fundamentalGroup B b
  obtain ⟨j, q, hj, hjq⟩ := exists_isCompletionMap_of_boundaryMass_eq h g d
  obtain ⟨e, r, he⟩ := hj.exists_mulEquiv hjq hfin hcomm o ho
  choose d' hd' using fun c => exists_peripheral_eq_conj (boundaryInclusion B) (d c) (r c)
  exact ⟨d', e, fun c l => (he c l).trans (hd' c l).symm⟩

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}

/-- An isomorphism after a homomorphism keeps the index of the image. -/
theorem index_range_equiv_comp {G H K : Type*} [Group G] [Group H] [Group K] (f : H →* G)
    (e : G ≃* K) : (e.toMonoidHom.comp f).range.index = f.range.index := by
  rw [MonoidHom.range_comp]
  exact Subgroup.index_map_equiv _ e

/-- The peripheral subgroup of an arc has the index of the image of the fundamental group. -/
theorem index_range_peripheral {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] (f : C(X, M))
    {a : M} {s : X} (g : Path a (f s)) :
    (peripheral f g).range.index = (FundamentalGroup.map f s).range.index :=
  index_range_equiv_comp (FundamentalGroup.map f s) _

/-- The image of the fundamental group of the surface is that of the boundary. -/
theorem range_map_boundaryInclusion (x : S.carrier) :
    (FundamentalGroup.map (boundaryInclusion A) x).range =
      (FundamentalGroup.map (boundaryIncl A.carrier) (boundaryHomeomorph A x)).range := by
  refine SetLike.ext fun y => Iff.symm
    ((FundamentalGroup.map_homeomorph_bijective (boundaryHomeomorph A) x).2.exists.trans
      (exists_congr fun c => Eq.congr_left ?_))
  induction c using Path.Homotopic.Quotient.ind with | mk l => rfl

/-- The index of the image of the fundamental group of the surface is that for the boundary. -/
theorem index_range_map_boundaryInclusion (x : S.carrier) :
    (FundamentalGroup.map (boundaryInclusion A) x).range.index =
      (FundamentalGroup.map (boundaryIncl A.carrier) (boundaryHomeomorph A x)).range.index :=
  congrArg Subgroup.index (range_map_boundaryInclusion x)

/-- The surface carries the whole fundamental group if the boundary does. -/
theorem surjective_map_boundaryInclusion {x : S.carrier}
    (h : Surjective (FundamentalGroup.map (boundaryIncl A.carrier) (boundaryHomeomorph A x))) :
    Surjective (FundamentalGroup.map (boundaryInclusion A) x) :=
  MonoidHom.range_eq_top.1 ((range_map_boundaryInclusion x).trans (MonoidHom.range_eq_top.2 h))

/-- The fundamental group of a torus component of a space. -/
theorem nonempty_mulEquiv_of_torus {X : Type} [TopologicalSpace X] {x : X}
    (e : connectedComponent x ≃ₜ Circle × Circle) {y : X} (hy : y ∈ connectedComponent x) :
    Nonempty (FundamentalGroup X y ≃* Multiplicative (ℤ × ℤ)) := by
  obtain ⟨f⟩ := NormalSurfaces.TorusUniqueness.nonempty_mulEquiv_torus (e ⟨y, hy⟩)
  exact ⟨((MulEquiv.ofBijective _ (Canon.bijective_map_val_of_connectedComponent_subset hy
    (connectedComponent_eq hy).ge)).symm.trans (MulEquiv.ofBijective _
      (FundamentalGroup.map_homeomorph_bijective e ⟨y, hy⟩))).trans f⟩

/-- An injective image of a free abelian group of rank two has no torsion. -/
theorem isMulTorsionFree_range {G H : Type*} [Group G] [Group H] {f : H →* G} (hf : Injective f)
    (e : H ≃* Multiplicative (ℤ × ℤ)) : IsMulTorsionFree f.range :=
  Function.Injective.isMulTorsionFree ((MonoidHom.ofInjective hf).symm.trans e).toMonoidHom
    ((MonoidHom.ofInjective hf).symm.trans e).injective

/-- **Recognition by flat bundles**, if a torus of the boundary has a fundamental group of finite
index: two connected irreducible manifolds with the same incompressible boundary and the same flat
bundles with finite groups have the same class. -/
theorem classMk_eq_of_finiteIndex [ConnectedSpace A.carrier] [ConnectedSpace B.carrier]
    (hA : Manifold3.IsIrreducible A.carrier) (hB : Manifold3.IsIrreducible B.carrier)
    (hS : ∀ x : S.carrier,
      IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hinj : ∀ x, Injective (FundamentalGroup.map (boundaryInclusion A) x))
    (h : ∀ (G : Type) [Group G] [Finite G], boundaryMass G A = boundaryMass G B) {a : A.carrier}
    {b : B.carrier} [Group.ResiduallyFinite (FundamentalGroup A.carrier a)]
    [Group.ResiduallyFinite (FundamentalGroup B.carrier b)] {x : S.carrier}
    (hx : Nonempty (connectedComponent x ≃ₜ Circle × Circle))
    (hfin : (FundamentalGroup.map (boundaryInclusion A) x).range.FiniteIndex) :
    SigmaManifold.Class.mk A = SigmaManifold.Class.mk B := by
  obtain ⟨e⟩ := hx
  have : Nonempty S.carrier := ⟨x⟩
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) S.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) A.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) B.carrier
  have : PathConnectedSpace A.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace B.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hx₀ : ∀ y ∈ connectedComponent x, ∀ u v : FundamentalGroup S.carrier y, u * v = v * u :=
    fun y hy u v => by
      obtain ⟨f⟩ := nonempty_mulEquiv_of_torus e hy
      exact f.injective (by rw [map_mul, map_mul, mul_comm])
  have hns (z : Canon.manifoldBoundary 3 A.carrier) :
      IsEmpty (connectedComponent z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    obtain ⟨x, rfl⟩ := (boundaryHomeomorph A).surjective z
    exact ⟨fun f => (hS x).false (((boundaryHomeomorph A).subtype fun y =>
      (apply_mem_connectedComponent_iff (boundaryHomeomorph A)).symm).trans f)⟩
  -- all boundary components have commutative groups of finite index
  have key : ∀ y, (FundamentalGroup.map (boundaryInclusion A) y).range.FiniteIndex ∧
      ∀ u v : FundamentalGroup S.carrier y, u * v = v * u := fun y => by
    have hfin' : (FundamentalGroup.map (boundaryIncl A.carrier)
        (boundaryHomeomorph A x)).range.FiniteIndex :=
      ⟨by rw [← index_range_map_boundaryInclusion]; exact hfin.index_ne_zero⟩
    by_cases hy : y ∈ connectedComponent x
    · refine ⟨⟨?_⟩, hx₀ y hy⟩
      rw [← pathComponent_eq_connectedComponent] at hy
      obtain ⟨p⟩ := hy
      rw [index_range_map_boundaryInclusion,
        LowDimensionalTopology.IBundle.index_range_eq_of_path (p.map (boundaryHomeomorph A).continuous)]
      exact hfin'.index_ne_zero
    · obtain ⟨h1, h2, -⟩ := LowDimensionalTopology.IBundle.bijective_of_disconnected
        isOrientableManifold_carrier (hA.toOther (.ofOther isOrientableManifold_carrier.1))
        (isPi1Injective_boundary (s := id) (fun x => ⟨x, mem_connectedComponent⟩) hinj) hns hfin'
        (c := boundaryHomeomorph A y)
        (fun h => hy ((apply_mem_connectedComponent_iff (boundaryHomeomorph A)).1 h))
      have h3 := surjective_map_boundaryInclusion h1.2
      refine ⟨⟨?_⟩, fun u v => hinj y ?_⟩
      · rw [MonoidHom.range_eq_top.2 (surjective_map_boundaryInclusion h2.2), Subgroup.index_top]
        exact one_ne_zero
      let Φ := FundamentalGroup.fundamentalGroupMulEquivOfPath
        (PathConnectedSpace.somePath (boundaryInclusion A y) (boundaryInclusion A x))
      refine Φ.injective ?_
      obtain ⟨u', hu⟩ := h3 (Φ (FundamentalGroup.map (boundaryInclusion A) y u))
      obtain ⟨v', hv⟩ := h3 (Φ (FundamentalGroup.map (boundaryInclusion A) y v))
      rw [map_mul, map_mul, map_mul, map_mul, ← hu, ← hv, ← map_mul, ← map_mul,
        hx₀ x mem_connectedComponent]
  let g : ∀ c : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out c)) :=
    fun c => PathConnectedSpace.somePath _ _
  let d : ∀ c : ConnectedComponents S.carrier, Path b (boundaryInclusion B (Quotient.out c)) :=
    fun c => PathConnectedSpace.somePath _ _
  have hmem : Quotient.out (ConnectedComponents.mk x) ∈ connectedComponent x :=
    ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq _)
  obtain ⟨d', φ, hφ⟩ := exists_mulEquiv_of_boundaryMass_eq h g d (fun c => ⟨by
      rw [index_range_peripheral]
      exact (key _).1.index_ne_zero⟩)
    (fun c => ⟨⟨fun ⟨_, u, hu⟩ ⟨_, v, hv⟩ => Subtype.ext (by
      subst hu hv
      change peripheral _ _ u * peripheral _ _ v = peripheral _ _ v * peripheral _ _ u
      rw [← map_mul, (key _).2, map_mul])⟩⟩) (.mk x) (by
      obtain ⟨f⟩ := nonempty_mulEquiv_of_torus e hmem
      exact isMulTorsionFree_range ((peripheral_injective_iff (boundaryInclusion A)
        (g (.mk x))).2 (hinj _)) f)
  exact classMk_eq_of_peripheral hA hB hS
    (fun y => ⟨.mk y, ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq _).symm⟩)
    (fun c => hinj _) g d' φ hφ

end UniversalPairing
