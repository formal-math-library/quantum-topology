/-
Manifolds bounded by a surface are determined by their groups with the peripheral homomorphisms.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.FurtherProofs.UniversalPairing.Peripheral
import Canon.Lemmas.FurtherProofs.UniversalPairing.Recognition.Proofs.SmoothRel
import Canon.Lemmas.FurtherProofs.UniversalPairing.Recognition.Proofs.SurfaceIsotopy
import Canon.Lemmas.FieldTheoryResults.UniversalPairing.FiniteGroupCount
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.BoundaryExtension

/-!
# Rigidity relative to the surface

Let `A` and `B` be connected irreducible three-manifolds bounded by the same surface `S`, no
component of which is a sphere, and let `S` be incompressible in them.  If an isomorphism of the
fundamental groups carries the peripheral homomorphism of every component of `S` in `A` to that in
`B`, along some arcs, then a homeomorphism from `A` to `B` is the identity on `S`, so `A` and `B`
have the same class.

By Waldhausen's theorem the isomorphism is induced by a homeomorphism which on each component of
`S` acts as an inner automorphism.  Such a map of the surface is isotopic to the identity, and the
isotopy is undone in a collar.

## Main results

* `UniversalPairing.exists_homeomorph_of_peripheral`: the homeomorphism.
* `UniversalPairing.classMk_eq_of_peripheral`: the classes are equal.
-/

open Function Set Topology Manifold BordismB Metric FieldTheoryResults.UniversalPairing
open FundamentalGroup (fundamentalGroupMulEquivOfPath)

open scoped ContDiff

noncomputable section

namespace UniversalPairing

variable {S : ClosedOrientedManifold 2} (A B : SigmaManifold S)

/-- The surface is the boundary in the sense of topological manifolds. -/
theorem range_boundaryMap : range A.boundaryMap = Canon.manifoldBoundary 3 A.carrier := by
  rw [A.isBoundary_boundaryMap.2.2.1, ← TopManifold.boundary_eq_other_of_chartedSpace,
    TopManifold.boundary_eq_modelBoundary]

/-- The surface as the boundary of the manifold. -/
def boundaryHomeomorph : S.carrier ≃ₜ Canon.manifoldBoundary 3 A.carrier :=
  (A.isBoundary_boundaryMap.2.1.toHomeomorph).trans (Homeomorph.setCongr (range_boundaryMap A))

variable {A B}

/-- The change of base point along the reversed path is the inverse one. -/
theorem mulEquivOfPath_symm {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y)
    (c : FundamentalGroup X y) : fundamentalGroupMulEquivOfPath p.symm c =
      (fundamentalGroupMulEquivOfPath p).symm c := by
  obtain ⟨c, rfl⟩ := (fundamentalGroupMulEquivOfPath p).surjective c
  rw [MulEquiv.symm_apply_apply, FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]

/-- The subgroup carried by the boundary along an arc is the range of the peripheral
homomorphism. -/
theorem peripheralSubgroupB_eq_range {a : A.carrier} {s : S.carrier}
    (g : Path a (boundaryInclusion A s)) :
    FundamentalGroup.peripheralSubgroupB (Canon.manifoldBoundary 3 A.carrier)
      (boundaryHomeomorph A s) g.symm = (peripheral (boundaryInclusion A) g).range := by
  ext y
  refine LowDimensionalTopology.mem_peripheralSubgroupB_iff.trans
    ((FundamentalGroup.map_homeomorph_bijective (boundaryHomeomorph A) s).2.exists.trans
    (exists_congr fun c => Eq.congr_left ?_))
  refine (mulEquivOfPath_symm _ _).trans ?_
  refine congrArg (fundamentalGroupMulEquivOfPath g).symm ?_
  induction c using Path.Homotopic.Quotient.ind with | mk l => rfl

/-- Injectivity on fundamental groups spreads along paths. -/
theorem injective_map_of_path {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x y : X} (p : Path x y) (h : Injective (FundamentalGroup.map f x)) :
    Injective (FundamentalGroup.map f y) := by
  refine Injective.of_comp_right ?_ (fundamentalGroupMulEquivOfPath p).surjective
  rw [show FundamentalGroup.map f y ∘ fundamentalGroupMulEquivOfPath p =
    fundamentalGroupMulEquivOfPath (p.map f.continuous) ∘ FundamentalGroup.map f x from
    funext (FundamentalGroup.map_fundamentalGroupMulEquivOfPath f p)]
  exact (fundamentalGroupMulEquivOfPath _).injective.comp h

/-- The boundary is injective on fundamental groups if the surface is so at a point of each
component. -/
theorem isPi1Injective_boundary {ι : Type*} {s : ι → S.carrier}
    (hs : ∀ x, ∃ k, x ∈ connectedComponent (s k))
    (hinj : ∀ k, Injective (FundamentalGroup.map (boundaryInclusion A) (s k))) :
    Canon.IsPi1Injective (Canon.manifoldBoundary 3 A.carrier) := by
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  intro z
  obtain ⟨x, rfl⟩ := (boundaryHomeomorph A).surjective z
  obtain ⟨k, hk⟩ := hs x
  rw [← pathComponent_eq_connectedComponent] at hk
  obtain ⟨p⟩ := hk
  refine Injective.of_comp_right ?_
    (FundamentalGroup.map_homeomorph_bijective (boundaryHomeomorph A) x).2
  intro c c' h
  refine injective_map_of_path (boundaryInclusion A) p (hinj k) ?_
  induction c using Path.Homotopic.Quotient.ind with | mk l => ?_
  induction c' using Path.Homotopic.Quotient.ind with | mk l' => ?_
  exact h

/-- The manifold is orientable in the topological sense. -/
theorem isOrientableManifold_carrier : Canon.IsOrientableManifold 3 A.carrier := by
  have := (𝓡∂ 3).secondCountableTopology
  have : SecondCountableTopology A.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) A.carrier
  have : IsManifold (𝓡∂ 3) 1 A.carrier := IsManifold.of_le (n := ∞) (by simp)
  exact Bridge.isOrientableManifold_of_isOrientableB_halfSpace ⟨A.orientation⟩

/-- **The action on the source of two maps.**  Let `H` carry the map `i` to `i'` after the self-map
`η` of their source.  If the image of the arc `g` differs from the arc `d` by the image of a path
`q`, then `η`, read along `q`, does in `i'` what `H` does with `i`. -/
theorem peripheral_mulEquivOfPath_map {X M N : Type} [TopologicalSpace X] [TopologicalSpace M]
    [TopologicalSpace N] {i : C(X, M)} {i' : C(X, N)} {H : C(M, N)} {η : C(X, X)}
    (h : i'.comp η = H.comp i) {x : X} {a : M} {b : N} (g : Path a (i x)) (d : Path b (i' x))
    (P : Path (H a) b) (q : Path (η x) x)
    (hq : ((q.map i'.continuous).trans d.symm).Homotopic
      (((g.symm.map H.continuous).trans P).cast (DFunLike.congr_fun h x) rfl))
    (c : FundamentalGroup X x) :
    peripheral i' d (fundamentalGroupMulEquivOfPath q (FundamentalGroup.map η x c)) =
      fundamentalGroupMulEquivOfPath P (FundamentalGroup.map H a (peripheral i g c)) := by
  have h₁ : peripheral i' d (fundamentalGroupMulEquivOfPath q (FundamentalGroup.map η x c)) =
      fundamentalGroupMulEquivOfPath ((q.map i'.continuous).trans d.symm)
        (FundamentalGroup.map (i'.comp η) x c) := by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, mulEquivOfPath_symm,
      FundamentalGroup.map_comp_apply]
    exact congrArg (fundamentalGroupMulEquivOfPath d).symm
      (FundamentalGroup.map_fundamentalGroupMulEquivOfPath i' q _)
  have h₂ : fundamentalGroupMulEquivOfPath P (FundamentalGroup.map H a (peripheral i g c)) =
      fundamentalGroupMulEquivOfPath ((g.symm.map H.continuous).trans P)
        (FundamentalGroup.map (H.comp i) x c) := by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, FundamentalGroup.map_comp_apply,
      ← FundamentalGroup.map_fundamentalGroupMulEquivOfPath, mulEquivOfPath_symm]
    rfl
  rw [h₁, h₂, FundamentalGroup.fundamentalGroupMulEquivOfPath_congr hq]
  exact LowDimensionalTopology.equivOfPath_cast_map h _ c

/-- **Rigidity relative to the surface.**  An isomorphism of the fundamental groups of two
connected irreducible manifolds with the same incompressible boundary, which carries the
peripheral homomorphisms of a point of each component to each other, comes with a homeomorphism of
the manifolds which is the identity on the surface. -/
theorem exists_homeomorph_of_peripheral [Nonempty S.carrier] [ConnectedSpace A.carrier]
    [ConnectedSpace B.carrier] (hA : Manifold3.IsIrreducible A.carrier)
    (hB : Manifold3.IsIrreducible B.carrier)
    (hS : ∀ x : S.carrier,
      IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {a₀ : A.carrier} {b₀ : B.carrier} {ι : Type*} {s : ι → S.carrier}
    (hs : ∀ x, ∃ k, x ∈ connectedComponent (s k))
    (hinj : ∀ k, Injective (FundamentalGroup.map (boundaryInclusion A) (s k)))
    (g : ∀ k, Path a₀ (boundaryInclusion A (s k))) (d : ∀ k, Path b₀ (boundaryInclusion B (s k)))
    (φ : FundamentalGroup A.carrier a₀ ≃* FundamentalGroup B.carrier b₀)
    (hφ : ∀ k c, φ (peripheral (boundaryInclusion A) (g k) c) =
      peripheral (boundaryInclusion B) (d k) c) :
    ∃ ψ : A.carrier ≃ₜ B.carrier, ∀ p, ψ (A.boundaryMap p) = B.boundaryMap p := by
  have hinj' : ∀ k, Injective (FundamentalGroup.map (boundaryInclusion B) (s k)) := fun k => by
    rw [← peripheral_injective_iff _ (d k), ← show φ ∘ peripheral (boundaryInclusion A) (g k) =
      peripheral (boundaryInclusion B) (d k) from funext (hφ k)]
    exact φ.injective.comp ((peripheral_injective_iff _ _).2 (hinj k))
  -- one point for each component
  choose k hk using fun c : ConnectedComponents S.carrier => hs (Quotient.out c)
  have hmk : ∀ c, ConnectedComponents.mk (s (k c)) = c := fun c =>
    (ConnectedComponents.coe_eq_coe'.2 (hk c)).symm.trans (Quotient.out_eq c)
  have hbij : ∀ C : SigmaManifold S, Bijective fun c =>
      ConnectedComponents.mk (boundaryHomeomorph C (s (k c))) := fun C => by
    refine ⟨fun c c' h => ?_, fun z => ?_⟩
    · rw [← hmk c, ← hmk c', ConnectedComponents.coe_eq_coe',
        ← apply_mem_connectedComponent_iff (boundaryHomeomorph C)]
      exact ConnectedComponents.coe_eq_coe'.1 h
    · obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe z
      obtain ⟨x, rfl⟩ := (boundaryHomeomorph C).surjective w
      exact ⟨.mk x, ConnectedComponents.coe_eq_coe'.2 ((apply_mem_connectedComponent_iff _).2
        (ConnectedComponents.coe_eq_coe'.1 (hmk _)))⟩
  have hns (z : Canon.manifoldBoundary 3 A.carrier) :
      IsEmpty (connectedComponent z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    obtain ⟨x, rfl⟩ := (boundaryHomeomorph A).surjective z
    exact ⟨fun f => (hS x).false (((boundaryHomeomorph A).subtype fun y =>
      (apply_mem_connectedComponent_iff (boundaryHomeomorph A)).symm).trans f)⟩
  obtain ⟨H, e, he, P, hP, hδ⟩ := LowDimensionalTopology.exists_homeomorph_of_boundary_pairing
    (hA.toOther (.ofOther isOrientableManifold_carrier.1))
    (hB.toOther (.ofOther isOrientableManifold_carrier.1)) isOrientableManifold_carrier
    isOrientableManifold_carrier (isPi1Injective_boundary hs hinj)
    (isPi1Injective_boundary hs hinj') hns φ
    (fun c => boundaryHomeomorph A (s (k c))) (fun c => (g (k c)).symm)
    (fun c => boundaryHomeomorph B (s (k c))) (fun c => (d (k c)).symm) (hbij A) (hbij B)
    fun c => by
      rw [peripheralSubgroupB_eq_range, peripheralSubgroupB_eq_range, MonoidHom.map_range]
      exact congrArg MonoidHom.range (MonoidHom.ext (hφ (k c)))
  -- the homeomorphism of the surface
  let η : S.carrier ≃ₜ S.carrier :=
    (boundaryHomeomorph A).trans (e.trans (boundaryHomeomorph B).symm)
  have hη : ∀ p, B.boundaryMap (η p) = H (A.boundaryMap p) := fun p =>
    (congrArg Subtype.val ((boundaryHomeomorph B).apply_symm_apply _)).trans (he _).symm
  have hinner : ∀ c, ∃ q : Path (η (s (k c))) (s (k c)), ∀ l, fundamentalGroupMulEquivOfPath q
      (FundamentalGroup.map (η : C(S.carrier, S.carrier)) (s (k c)) l) = l := fun c => by
    obtain ⟨δ, hδ⟩ := hδ c
    let q : Path (η (s (k c))) (s (k c)) := (δ.map (boundaryHomeomorph B).symm.continuous).cast rfl
      ((boundaryHomeomorph B).symm_apply_apply _).symm
    refine ⟨q, fun l => (peripheral_injective_iff _ (d (k c))).2 (hinj' (k c)) ?_⟩
    refine (peripheral_mulEquivOfPath_map (i := boundaryInclusion A) (i' := boundaryInclusion B)
      (H := (H : C(A.carrier, B.carrier))) (η := (η : C(S.carrier, S.carrier)))
      (ContinuousMap.ext hη) (g (k c)) (d (k c)) P q ?_
      l).trans ((hP _).symm.trans (hφ (k c) l))
    refine Path.Homotopic.trans (Eq.subst (motive := fun p => Path.Homotopic
      ((q.map (boundaryInclusion B).continuous).trans (d (k c)).symm) p)
      (Path.ext (funext fun t => ?_)) (.refl _)) (hδ.pathCast (hη _) rfl).symm
    refine (Path.trans_apply _ _ t).trans (Eq.trans ?_
      (Path.trans_apply (δ.map continuous_subtype_val) (d (k c)).symm t).symm)
    split_ifs
    · exact congrArg Subtype.val ((boundaryHomeomorph B).apply_symm_apply _)
    · rfl
  obtain ⟨F, h0, h1, hF⟩ := exists_isotopy_of_inner η hS fun y =>
    ⟨s (k (.mk y)), ConnectedComponents.coe_eq_coe'.1 (hmk _).symm, hinner _⟩
  obtain ⟨K, hK⟩ := exists_homeomorph_boundaryMap B F h1 hF
  exact ⟨H.trans K.symm, fun p => K.symm_apply_eq.2
    ((hη p).symm.trans ((congrArg B.boundaryMap (h0 p)).symm.trans (hK p).symm))⟩

/-- **Recognition by the fundamental group**: under the same hypotheses the two manifolds have the
same class. -/
theorem classMk_eq_of_peripheral [Nonempty S.carrier] [ConnectedSpace A.carrier]
    [ConnectedSpace B.carrier] (hA : Manifold3.IsIrreducible A.carrier)
    (hB : Manifold3.IsIrreducible B.carrier)
    (hS : ∀ x : S.carrier,
      IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {a₀ : A.carrier} {b₀ : B.carrier} {ι : Type*} {s : ι → S.carrier}
    (hs : ∀ x, ∃ k, x ∈ connectedComponent (s k))
    (hinj : ∀ k, Injective (FundamentalGroup.map (boundaryInclusion A) (s k)))
    (g : ∀ k, Path a₀ (boundaryInclusion A (s k))) (d : ∀ k, Path b₀ (boundaryInclusion B (s k)))
    (φ : FundamentalGroup A.carrier a₀ ≃* FundamentalGroup B.carrier b₀)
    (hφ : ∀ k c, φ (peripheral (boundaryInclusion A) (g k) c) =
      peripheral (boundaryInclusion B) (d k) c) :
    SigmaManifold.Class.mk A = SigmaManifold.Class.mk B := by
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_of_peripheral hA hB hS hs hinj g d φ hφ
  exact classMk_eq_of_homeomorph (fun x => ⟨Classical.arbitrary _, by
    rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _⟩) ψ hψ

end UniversalPairing
