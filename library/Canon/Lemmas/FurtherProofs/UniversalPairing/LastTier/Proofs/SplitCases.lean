/-
Blocks without tori, and blocks in whose groups a torus has finite index.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.Complexity
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.NotSolvable
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.ExistsSide
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.VertexAssembly
import Canon.Lemmas.FurtherProofs.UniversalPairing.VirtuallyAbelian.Proofs.Recognition

/-!
# Blocks without tori

Two connected irreducible three-manifolds with the same incompressible boundary are not told apart
by flat bundles with finite groups.  If one of them has no essential torus and no torus in its
boundary, then the other one has none either, and both manifolds are outer pieces.  So they are
equivalent.  They are also equivalent if a torus of the boundary has finite index in the fundamental
group of one of them.  In all other cases the fundamental groups of the two manifolds are not
commutative, and those of their unions are not solvable.

## Main results

* `UniversalPairing.IsTorusSide.equiv_of_forall_not_adj`: manifolds without tori.
* `UniversalPairing.exists_not_commute_of_not_finiteIndex`: the groups of the manifolds.
* `UniversalPairing.equiv_or_exists_torus`: the cases for two manifolds with the same bundles.
-/

open Set Function Metric Topology MulAction BordismB FieldTheoryResults.UniversalPairing
open scoped Manifold
open Canon (Piece TwoSidedCut)
open NormalSurfaces NormalSurfaces.TorusUniqueness
open LowDimensionalTopology.Chambers

noncomputable section

namespace UniversalPairing

variable {S : BordismB.ClosedOrientedManifold 2} [Nonempty S.carrier] {A B : SigmaManifold S}
  [ConnectedSpace A.carrier] [ConnectedSpace B.carrier]

/-- The vertices of a connected graph without edges are equal. -/
theorem eq_of_forall_not_adj {V : Type*} {T : SimpleGraph V} (hT : T.Connected)
    (h : ∀ v w, ¬ T.Adj v w) (v w : V) : v = w := by
  obtain ⟨W⟩ := hT.preconnected v w
  cases W with
  | nil => rfl
  | cons hvw _ => exact (h _ _ hvw).elim

section Side

variable {C : TwoSidedCut A.carrier} {D : TwoSidedCut B.carrier} {a : A.carrier} {b : B.carrier}
  {g : ∀ k : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out k))}
  {d : ∀ k : ConnectedComponents S.carrier, Path b (boundaryInclusion B (Quotient.out k))}

/-- **Manifolds without tori are determined by their flat bundles** with finite groups, relative to
the boundary. -/
theorem IsTorusSide.equiv_of_forall_not_adj (hA : IsTorusSide C g) (hB : IsTorusSide D d)
    (h0 : ∀ v w, ¬ hA.tree.Adj v w) (h : SameBundles (.mk A) (.mk B)) : A.Equiv B := by
  obtain ⟨s₀⟩ := ‹Nonempty S.carrier›
  have : Nonempty S.carrier := ⟨s₀⟩
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) A.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) B.carrier
  have : PathConnectedSpace A.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace B.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := residuallyFinite_of_isIrreducible_carrier hA.isIrreducible a
  have := residuallyFinite_of_isIrreducible_carrier hB.isIrreducible b
  obtain ⟨j, q, hj, hq⟩ := exists_isCompletionMap_of_boundaryMass_eq (sameBundles_mk.1 h) g d
  have hi := (isCompletionMap_toPermLimit (X := FundamentalGroup A.carrier a)).injective
  have hsm := hA.exists_smul_vertex_iff hB hj hq
  have hA1 := eq_of_forall_not_adj hA.isTorusTree.isTree.connected h0
  let o : ConnectedComponents S.carrier := .mk s₀
  -- the second manifold has no tori either
  have hB1 : ∀ v w : Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier), v = w := by
    refine eq_of_forall_not_adj hB.isTorusTree.isTree.connected fun v w hvw => ?_
    obtain ⟨u, hu⟩ : ∃ u, hB.tree.Adj (hB.vertex o) u := by
      by_contra! hno
      have key : ∀ u, hB.vertex o = u := fun u => by
        obtain ⟨W⟩ := hB.isTorusTree.isTree.connected.preconnected (hB.vertex o) u
        cases W with
        | nil => rfl
        | cons hvw _ => exact (hno _ hvw).elim
      exact hvw.ne ((key v).symm.trans (key w))
    have hcar : CarriesStabilizer (toPermLimit _) j (hA.vertex o) (hB.vertex o) (q o) :=
      ⟨fun {x} hx => (hsm o o _).1 ⟨x, hx, rfl⟩, fun {y} hy => by
        obtain ⟨x, hx, hxy⟩ := (hsm o o ((q o)⁻¹ * j y * q o)).2 ⟨y, hy, by group⟩
        exact ⟨x, hx, by rw [hxy]; group⟩⟩
    obtain ⟨φ, -⟩ := hcar.exists_mulEquiv hi hj.injective
    obtain ⟨e⟩ := (hB.isCuspVertex ⟨o, 1, one_smul _ _⟩).edge hu
    obtain ⟨c, hc, -⟩ := (hA.isCuspVertex ⟨o, 1, one_smul _ _⟩).exists_edge _
      ⟨(φ.symm.subgroupMap _).symm.trans e⟩
    exact h0 _ _ hc
  have key (i k : ConnectedComponents S.carrier) (p : permLimit (FundamentalGroup A.carrier a)) :
      p ∈ range (toPermLimit (FundamentalGroup A.carrier a)) ↔ q k * p * (q i)⁻¹ ∈ range j := by
    have h1 := hsm i k p
    simp only [hA1 (_ • _) (hA.vertex k), hB1 (_ • _) (hB.vertex k), true_and] at h1
    exact h1
  let i := (MulAut.conj (q o)).toMonoidHom.comp (toPermLimit (FundamentalGroup A.carrier a))
  have hrange : i.range = j.range := Subgroup.ext fun p => by
    constructor
    · rintro ⟨x, rfl⟩
      exact (key o o _).1 ⟨x, rfl⟩
    · intro hp
      obtain ⟨x, hx⟩ := (key o o ((q o)⁻¹ * p * q o)).2 (by
        rwa [show q o * ((q o)⁻¹ * p * q o) * (q o)⁻¹ = p by group])
      refine ⟨x, ?_⟩
      change q o * toPermLimit _ x * (q o)⁻¹ = p
      rw [hx]
      group
  have hmem (k) : q k * (q o)⁻¹ ∈ j.range := by
    have h1 := (key o k 1).1 ⟨1, map_one _⟩
    rwa [mul_one] at h1
  obtain ⟨d', φ, hφ⟩ := exists_mulEquiv_peripheral (boundaryInclusion A) (boundaryInclusion B) g d
    i j ((MulAut.conj (q o)).injective.comp hi) hj.injective hrange (fun k => q k * (q o)⁻¹) hmem
    fun k c => by
      rw [hq]
      change _ = q k * (q o)⁻¹ * (q o * toPermLimit _ _ * (q o)⁻¹) * (q k * (q o)⁻¹)⁻¹
      group
  exact Quotient.exact (classMk_eq_of_peripheral hA.isIrreducible hB.isIrreducible hA.isEmpty_sphere
    (fun y => ⟨.mk y, ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq _).symm⟩)
    (fun c => hA.injective c) g d' φ hφ)

omit [Nonempty S.carrier] in
/-- The tree of a manifold without incompressible tori has no edges. -/
theorem IsTorusSide.not_adj (hA : IsTorusSide C g) (hF : ∀ F : Set A.carrier, ¬ IsInnerTorus F)
    (hS : ∀ x : S.carrier, IsEmpty (connectedComponent x ≃ₜ Circle × Circle)) (v w) :
    ¬ hA.tree.Adj v w := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) A.carrier
  have : PathConnectedSpace A.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨𝒯, h, -, hC⟩ := hA.isLeastCut
  obtain ⟨F, hcut, -⟩ := exists_topBandFamily_of_collar h hC hA.range_subset_interior
  have h0 (e : Piece a C.surface) : False := by
    obtain ⟨y, hy, -⟩ := e.exists_of
    have h1 : y ∉ F.cut := hcut ▸ not_not.2 ⟨(⟨y, hy⟩, 0), by simp, C.collar_zero _⟩
    obtain ⟨i, -⟩ := mem_iUnion.1 (not_not.1 h1)
    exact hF _ ⟨⟨F.band i, F.isOpenEmbedding i, F.range_subset_interior i, rfl⟩,
      F.isPi1Injective i⟩
  have h1 (b : Piece a (torusBoundary A.carrier)) : False := by
    obtain ⟨y, hy, -⟩ := b.exists_of
    obtain ⟨x, rfl⟩ := (range_boundaryMap A).superset hy.1
    exact not_isEmpty_iff.2 (boundaryInclusion_mem_torusBoundary_iff.1 hy) (hS x)
  rcases v with v | b
  · rcases w with w | b
    · exact fun hvw => ((C.graph_adj_iff exists_nhds_loops_null).1 hvw).elim
        (fun h => h0 h.choose) fun h => h0 h.choose
    · exact (h1 b).elim
  · exact (h1 b).elim

end Side

section Block

omit [Nonempty S.carrier] [ConnectedSpace A.carrier] in
/-- The components of the boundary are those of the surface. -/
theorem nonempty_homeomorph_component (x : S.carrier) :
    Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 A.carrier) (boundaryInclusion A x) ≃ₜ
      connectedComponent x) :=
  ⟨((Homeomorph.setCongr (connectedComponentIn_eq_image (boundaryHomeomorph A x).2)).trans
    (IsEmbedding.subtypeVal.homeomorphImage _).symm).trans
      ((boundaryHomeomorph A).subtype fun _ =>
        (apply_mem_connectedComponent_iff (boundaryHomeomorph A)).symm).symm⟩

variable (hA : Manifold3.IsIrreducible A.carrier)
  (hS : ∀ x : S.carrier, IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  (hAi : ∀ x, Injective (FundamentalGroup.map (boundaryInclusion A) x))
include hS

/-- The groups of blocks are infinite. -/
theorem infinite_fundamentalGroup_block (a : A.carrier) :
    Infinite (FundamentalGroup A.carrier a) :=
  Haken.infinite_fundamentalGroup_of_boundary isOrientableManifold_carrier
    IsTorusSide.nonempty_boundary (fun z hz => by
      obtain ⟨x, rfl⟩ := (range_boundaryMap A).superset hz
      obtain ⟨e⟩ := nonempty_homeomorph_component (A := A) x
      exact ⟨fun f => (hS x).false (e.symm.trans f)⟩) a

include hA hAi

/-- **The group of a block is not commutative**, unless a torus of the boundary has finite index in
it. -/
theorem exists_not_commute_of_not_finiteIndex
    (hfin : ∀ x : S.carrier, Nonempty (connectedComponent x ≃ₜ Circle × Circle) →
      ¬ (FundamentalGroup.map (boundaryInclusion A) x).range.FiniteIndex) (a : A.carrier) :
    ∃ x y : FundamentalGroup A.carrier a, ¬ Commute x y := by
  have := secondCountableTopology_carrier A
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) A.carrier
  have : PathConnectedSpace A.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  by_contra! hc
  have hcomm : ∀ y (u v : FundamentalGroup A.carrier y), Commute u v := fun y u v => by
    let φ := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath a y)
    simpa only [MulEquiv.apply_symm_apply] using (hc (φ.symm u) (φ.symm v)).map φ
  have hor : Canon.IsOrientableManifold 3 A.carrier := isOrientableManifold_carrier
  have hirr := hA.toOther (.ofOther hor.1)
  have hinj := isPi1Injective_boundary (s := id) (fun x => ⟨x, mem_connectedComponent⟩) hAi
  have hne : (Canon.manifoldBoundary 3 A.carrier).Nonempty := IsTorusSide.nonempty_boundary
  have := infinite_fundamentalGroup_block hS a
  -- all components of the boundary are tori
  have htor (z) (hz : z ∈ Canon.manifoldBoundary 3 A.carrier) : z ∈ torusBoundary A.carrier := by
    by_contra hzt
    obtain ⟨u, v, huv⟩ := exists_not_commute_sq_boundary (x₀ := a) hor hirr ⟨z, hz⟩ hzt
    refine huv (hinj ⟨z, hz⟩ ?_)
    simpa only [map_mul] using (hcomm _ _ _).eq
  obtain ⟨C, hC⟩ := exists_isLeastCut ⟨A.orientation⟩ hA hne
  obtain ⟨x⟩ := ‹Nonempty S.carrier›
  have hx := hC.boundaryInclusion_mem x
  have hP := hC.isTorusPiece ⟨A.orientation⟩ hA hinj hne hx
  have hint := hC.range_subset_interior
  obtain ⟨𝒯, h, hleast, hCT⟩ := hC
  rcases 𝒯.eq_empty_or_nonempty with rfl | hT
  · -- the piece is the manifold
    have huniv : piece C (boundaryInclusion A x) = univ := by
      have hcut : cutSet C.collar = univ := eq_univ_of_forall fun y ⟨p, _⟩ =>
        notMem_empty _ ((hCT.trans sUnion_empty).subset p.1.2)
      rw [piece, hcut, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    let e := (Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ A.carrier)
    obtain ⟨z, hz⟩ := isVirtuallyBoundary_of_commute ⟨inferInstance, inferInstance, hor, hirr, hne,
      fun z hz => (htor z hz).2, hinj⟩ (hP.seifertFibration_or_isAtoroidal.imp
        (fun ⟨F⟩ => ⟨F.map e⟩) (TorusFamily.isAtoroidal_congr e)) (hcomm a)
    obtain ⟨y, rfl⟩ := (boundaryHomeomorph A).surjective z
    refine hfin y (boundaryInclusion_mem_torusBoundary_iff.1 (htor _ (boundaryHomeomorph A y).2)) ?_
    rw [range_map_boundaryInclusion]
    exact hz
  · have hX := (hP.isToralPiece_of_boundary h hCT hint hx fun z hz => htor z hz.2).1
    have hPc : ∀ u v : FundamentalGroup ↥(piece C (boundaryInclusion A x)) (pieceBase hx),
        Commute u v := fun u v => hP.isPi1Injective _ (by
      simpa only [map_mul] using (hcomm _ _ _).eq)
    obtain ⟨e⟩ := nonempty_homeomorph_torus_prod_of_commute hX
      (isVirtuallyBoundary_of_commute hX hP.seifertFibration_or_isAtoroidal hPc) hPc
    rw [Canon.manifoldBoundary_eq_boundary] at hne
    exact (isEmpty_homeomorph_product h hCT hint hleast hT hne hx).false e

omit hS hA [Nonempty S.carrier] in
/-- **The group of a component of the boundary that is no torus** has infinite index in a group with
a free abelian subgroup of rank two. -/
theorem not_finiteIndex_of_injective {a : A.carrier}
    {φ : Multiplicative (ℤ × ℤ) →* FundamentalGroup A.carrier a} (hφ : Injective φ) {x : S.carrier}
    (hx : IsEmpty (connectedComponent x ≃ₜ Circle × Circle)) :
    ¬ (FundamentalGroup.map (boundaryInclusion A) x).range.FiniteIndex := by
  intro hfin
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) A.carrier
  have : PathConnectedSpace A.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let p := FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath a (boundaryInclusion A x))
  replace hφ : Injective (p.toMonoidHom.comp φ) := p.injective.comp hφ
  generalize p.toMonoidHom.comp φ = φ at hφ
  -- powers of the two generators lie in the group of the component
  obtain ⟨m, hm0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hfin.index_ne_zero
    (φ (.ofAdd (1, 0)))
  obtain ⟨n, hn0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hfin.index_ne_zero
    (φ (.ofAdd (0, 1)))
  let ψ : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ) := AddMonoidHom.toMultiplicative
    ((AddMonoidHom.mulLeft (m : ℤ)).prodMap (AddMonoidHom.mulLeft (n : ℤ)))
  have hψ : Injective ψ := fun u v h => by
    have h1 : (m : ℤ) * u.toAdd.1 = m * v.toAdd.1 := congrArg (fun z => z.toAdd.1) h
    have h2 : (n : ℤ) * u.toAdd.2 = n * v.toAdd.2 := congrArg (fun z => z.toAdd.2) h
    exact Multiplicative.toAdd.injective (Prod.ext (mul_left_cancel₀ (by omega) h1)
      (mul_left_cancel₀ (by omega) h2))
  have hmem : ∀ z, φ (ψ z) ∈ (FundamentalGroup.map (boundaryInclusion A) x).range := fun z => by
    have hz : ψ z = (.ofAdd ((1 : ℤ), (0 : ℤ)) ^ m) ^ z.toAdd.1 *
        (.ofAdd ((0 : ℤ), (1 : ℤ)) ^ n) ^ z.toAdd.2 :=
      Multiplicative.toAdd.injective (Prod.ext (by simp [ψ, mul_comm]) (by simp [ψ, mul_comm]))
    rw [hz, map_mul, map_zpow, map_zpow, map_pow, map_pow]
    exact mul_mem (zpow_mem hm _) (zpow_mem hn _)
  have hinj : Injective ((φ.comp ψ).codRestrict _ hmem) := fun u v h =>
    hψ (hφ (congrArg Subtype.val h))
  let e' := (MonoidHom.ofInjective (hAi x)).symm
  let θ : Multiplicative (ℤ × ℤ) →*
      FundamentalGroup (Canon.manifoldBoundary 3 A.carrier) (boundaryHomeomorph A x) :=
    (FundamentalGroup.map (boundaryHomeomorph A : C(S.carrier, Canon.manifoldBoundary 3 A.carrier))
      x).comp (e'.toMonoidHom.comp ((φ.comp ψ).codRestrict _ hmem))
  have hθ : Injective θ :=
    (FundamentalGroup.map_homeomorph_bijective (boundaryHomeomorph A) x).1.comp
      (e'.injective.comp hinj)
  have h1 := mem_torusBoundary_of_injective isOrientableManifold_carrier _ hθ
  exact not_isEmpty_iff.2 (boundaryInclusion_mem_torusBoundary_iff.1 h1) hx

end Block

omit [Nonempty S.carrier] [ConnectedSpace A.carrier] in
/-- The group of a manifold with an incompressible torus, or with a torus of the boundary whose
group injects, has a free abelian subgroup of rank two. -/
theorem exists_injective_of_torus
    (hAi : ∀ x, Injective (FundamentalGroup.map (boundaryInclusion A) x))
    (h : (∃ p : S.carrier, Nonempty (connectedComponent p ≃ₜ Circle × Circle)) ∨
      ∃ F : Set A.carrier, IsInnerTorus F) :
    ∃ (a : A.carrier) (φ : Multiplicative (ℤ × ℤ) →* FundamentalGroup A.carrier a),
      Injective φ := by
  rcases h with ⟨p, ⟨e⟩⟩ | ⟨F, ⟨c, hc, -, rfl⟩, hinj⟩
  · have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
    obtain ⟨f⟩ := nonempty_mulEquiv_torus (e (componentPoint p))
    let g := (MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e _)).trans f
    exact ⟨_, (FundamentalGroup.map (boundaryInclusion A) p).comp
      (g.symm.trans (componentEquiv p)).toMonoidHom, (hAi p).comp (MulEquiv.injective _)⟩
  · let f : C(Circle × Circle, A.carrier) := ⟨fun p => c (p, 0), hc.continuous.comp (by fun_prop)⟩
    obtain ⟨e⟩ := nonempty_mulEquiv_torus (1, 1)
    exact ⟨f (1, 1), (FundamentalGroup.map f (1, 1)).comp e.symm.toMonoidHom,
      (injective_map_of_isPi1Injective_range (f := f)
        (hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)) hinj (1, 1)).comp e.symm.injective⟩

/-- **The cases for blocks.**  Two blocks with the same flat bundles are equivalent, or all their
closed unions contain incompressible tori.  In the second case the groups of the blocks are not
commutative, and those of the components of the surface have infinite index in them. -/
theorem equiv_or_exists_torus {A : Bool → SigmaManifold S} [∀ x, ConnectedSpace (A x).carrier]
    (hirr : ∀ x, Manifold3.IsIrreducible (A x).carrier)
    (hS : ∀ x : S.carrier,
      IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hinj : ∀ x p, Injective (FundamentalGroup.map (boundaryInclusion (A x)) p))
    (h : SameBundles (.mk (A false)) (.mk (A true))) :
    (A false).Equiv (A true) ∨
      ((∃ p : S.carrier, Nonempty (connectedComponent p ≃ₜ Circle × Circle)) ∨
        ∀ x, ∃ F : Set (A x).carrier, IsInnerTorus F) ∧
      (∀ x s, ¬ (FundamentalGroup.map (boundaryInclusion (A x)) s).range.FiniteIndex) ∧
      ∀ x (a : (A x).carrier), ∃ u v : FundamentalGroup (A x).carrier a, ¬ Commute u v := by
  refine or_iff_not_imp_left.2 fun hne => ?_
  have key : ∀ x, SameBundles (.mk (A x)) (.mk (A !x)) ∧ ¬ (A x).Equiv (A !x) := by
    refine Bool.forall_bool.2 ⟨⟨h, hne⟩, fun G _ _ => (h G).symm, fun e => hne ?_⟩
    exact SigmaManifold.Class.mk_eq_mk.1 (SigmaManifold.Class.mk_eq_mk.2 e).symm
  have hres : ∀ x (a : (A x).carrier), Group.ResiduallyFinite (FundamentalGroup (A x).carrier a) :=
    fun x a => residuallyFinite_of_isIrreducible_carrier (hirr x) a
  have hfin : ∀ x (s : S.carrier), Nonempty (connectedComponent s ≃ₜ Circle × Circle) →
      ¬ (FundamentalGroup.map (boundaryInclusion (A x)) s).range.FiniteIndex := fun x s hs hx => by
    obtain ⟨a⟩ := (inferInstance : Nonempty (A x).carrier)
    obtain ⟨b⟩ := (inferInstance : Nonempty (A !x).carrier)
    have := hres x a
    have := hres (!x) b
    exact (key x).2 (SigmaManifold.Class.mk_eq_mk.1 (classMk_eq_of_finiteIndex (a := a) (b := b)
      (hirr x) (hirr _) hS (hinj x) (sameBundles_mk.1 (key x).1) hs hx))
  have hcomm := fun x => exists_not_commute_of_not_finiteIndex (hirr x) hS (hinj x) (hfin x)
  suffices htorus : (∃ p : S.carrier, Nonempty (connectedComponent p ≃ₜ Circle × Circle)) ∨
      ∀ x, ∃ F : Set (A x).carrier, IsInnerTorus F from ⟨htorus, fun x s => by
    by_cases hs : Nonempty (connectedComponent s ≃ₜ Circle × Circle)
    · exact hfin x s hs
    · obtain ⟨a, φ, hφ⟩ := exists_injective_of_torus (hinj x) (htorus.imp_right fun h => h x)
      exact not_finiteIndex_of_injective (hinj x) hφ (not_nonempty_iff.1 hs), hcomm⟩
  refine or_iff_not_imp_left.2 fun ht x => ?_
  have ht' : ∀ p : S.carrier, IsEmpty (connectedComponent p ≃ₜ Circle × Circle) := fun p =>
    not_nonempty_iff.1 fun hp => ht ⟨p, hp⟩
  by_contra! hF
  have hside (y) : ∃ (C : TwoSidedCut (A y).carrier) (a : (A y).carrier) (g : ∀ k :
      ConnectedComponents S.carrier, Path a (boundaryInclusion (A y) (Quotient.out k))),
      IsTorusSide C g := by
    obtain ⟨a⟩ := (inferInstance : Nonempty (A y).carrier)
    have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) (A y).carrier
    have : PathConnectedSpace (A y).carrier :=
      pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨C, hC⟩ := exists_isTorusSide (hirr y) (hinj y) (hcomm y a) fun k =>
      PathConnectedSpace.somePath _ _
    exact ⟨C, a, _, hC⟩
  obtain ⟨C, a, g, hA⟩ := hside x
  obtain ⟨D, b, d, hB⟩ := hside !x
  exact (key x).2 (hA.equiv_of_forall_not_adj hB (hA.not_adj hF ht') (key x).1)

end UniversalPairing
