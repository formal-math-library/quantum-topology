/-
Fundamental chains of homology cylinders and of their closures.
-/
import Canon.HomologyCylinder.Closure
import Canon.Lemmas.AlgebraicTopology.CapClass
import Canon.Lemmas.AlgebraicTopology.CapPush
import Canon.Lemmas.AlgebraicTopology.RelChainClass
import Canon.Lemmas.AlgebraicTopology.RelativeExtend
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.HomologyCylinder.ClosureClass
import Canon.Lemmas.SingularHomology.Pair
import Canon.Lemmas.SingularHomology.PairBoundary

/-!
# Fundamental chains of a homology cylinder and of its closure

The fundamental class of a homology cylinder is the class of a chain whose
boundary is exactly `i₊ μ - i₋ μ`, for a given fundamental chain `μ` of the surface.  Its image in
the closure is then a cycle, and it represents every class of the closure
that restricts to the fundamental class.  Hence, for a cocycle `α` of degree two on the closure
with a primitive `c` on the cylinder, the cap product of `α` with that class is minus the image
of `ξ ∩ μ`, with `ξ` the difference of the restrictions of `c` to the two ends.

## Main results

* `HomologyCylinder.exists_chain_boundary_eq`: the chain of the cylinder.
* `HomologyCylinder.cycleClass_eq_of_isClosureClass`: its image in the closure.
* `HomologyCylinder.eq_neg_closurePlus_of_isCapProduct`: the cap product.
-/

open CategoryTheory AlgebraicTopology TopManifold Set Opposite Simplicial

noncomputable section

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g} (M : HomologyCylinder S)

/-- The push-forward of chains agrees with the chain map in Mathlib's complex. -/
private theorem push_symm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (n : ℕ) (c : singularChain X n) :
    ((singularChainMap ℤ f).f n).hom ((singularChainLinearEquivFinsupp ℤ X n).symm c) =
      (singularChainLinearEquivFinsupp ℤ Y n).symm (singularChainPush n f c) :=
  singularChainMap_symm_apply f c

/-- **The fundamental chain of a homology cylinder.**  If `μ` is a fundamental chain of the
surface, the fundamental class of the cylinder
is the class of a chain with boundary `i₊ μ - i₋ μ`. -/
theorem exists_chain_boundary_eq
    {μ : singularChain S.carrier 2}
    (hμ : singularChainBoundary S.carrier 2 μ ∈ singularChainsIn S.carrier S.boundary 1)
    (hμc : relChainClass S.boundary 2 μ = S.fundamentalClass) :
    ∃ z : singularChain M.carrier 3,
      singularChainBoundary M.carrier 3 z =
          singularChainPush 2 M.plus μ - singularChainPush 2 M.minus μ ∧
        relChainClass (manifoldBoundary 3 M.carrier) 3 z = M.fundamentalClass := by
  let W : Set M.carrier := manifoldBoundary 3 M.carrier
  let val : C(W, M.carrier) := (ContinuousMap.id M.carrier).restrict W
  have hvinj : Function.Injective val := fun a b h => Subtype.ext h
  obtain ⟨z, hz, hzc⟩ := exists_relChainClass_eq W 2 M.fundamentalClass
  obtain ⟨d, hd⟩ := hz
  have hd' : singularChainPush 2 val d = singularChainBoundary M.carrier 3 z := hd
  let hB : range M.minus ⊆ W := subset_right_of_union_eq M.range_union_range
  let hp : MapsTo M.plus univ W :=
    mapsTo_univ_of_range_subset S (subset_left_of_union_eq M.range_union_range)
  let hpB : MapsTo M.plus S.boundary (range M.minus) := mapsTo_range_of_eqOn S M.eq_on_boundary
  let pW : C(S.carrier, W) := (restrictPair M.plus hp).comp (toUniv S.carrier)
  let incl : C(range M.minus, W) :=
    restrictPair (ContinuousMap.id M.carrier)
      (fun _ h => hB h : MapsTo (ContinuousMap.id M.carrier) (range M.minus) W)
  let R := toRelativeChainComplex ℤ W (range M.minus) hB
  -- the boundary class
  have hdcyc : singularChainBoundary W 2 d = 0 := by
    apply singularChainPush_injective (2 - 1) hvinj
    rw [← singularChainBoundary_singularChainPush, hd', map_zero]
    exact singularChainBoundary_singularChainBoundary 1 z
  have hbd : boundaryPartClass M.fundamentalClass (range M.minus) hB =
      cycleClass ℤ (relativeChainComplex ℤ W (range M.minus) hB) 2
        ((R.f 2).hom ((singularChainLinearEquivFinsupp ℤ W 2).symm d)) := by
    have h1 : ((inclusionChainMap ℤ univ W (subset_univ W)).f 2).hom
        ((singularChainLinearEquivFinsupp ℤ W 2).symm d) =
      ((singularChainComplexB ℤ (univ : Set M.carrier)).d 3 2).hom
        (((singularChainMap ℤ (toUniv M.carrier)).f 3).hom
          ((singularChainLinearEquivFinsupp ℤ M.carrier 3).symm z)) := by
      rw [push_symm, ← singularChainLinearEquivFinsupp_symm_singularChainBoundary,
        singularChainBoundary_singularChainPush, ← hd', ← singularChainPush_comp]
      exact push_symm _ 2 d
    have h2 := relativeHomology.boundary_cycleClass ℤ univ W (subset_univ W) 2
      (((singularChainMap ℤ (toUniv M.carrier)).f 3).hom
        ((singularChainLinearEquivFinsupp ℤ M.carrier 3).symm z))
      ((singularChainLinearEquivFinsupp ℤ W 2).symm d) h1
    change (relativeHomology.fromAbsolute ℤ W (range M.minus) hB 2).hom
      ((relativeHomology.boundary ℤ univ W (subset_univ W) 2).hom M.fundamentalClass) = _
    rw [← hzc, show (relativeHomology.boundary ℤ univ W (subset_univ W) 2).hom
      (relChainClass W 3 z) = _ from h2]
    exact relativeHomology.fromAbsolute_cycleClass ℤ W (range M.minus) hB 2 _
      (isCycle_singularChainLinearEquivFinsupp_symm d hdcyc)
  -- the class of the top
  have hemb : embeddedClass S M.plus (range M.minus) hB hp hpB =
      cycleClass ℤ (relativeChainComplex ℤ W (range M.minus) hB) 2
        ((R.f 2).hom ((singularChainLinearEquivFinsupp ℤ W 2).symm (singularChainPush 2 pW μ))) :=
    by
    have h1 := relativeHomology.map_cycleClass ℤ (subset_univ S.boundary) 2 M.plus hB hp hpB
      (((singularChainMap ℤ (toUniv S.carrier)).f 2).hom
        ((singularChainLinearEquivFinsupp ℤ S.carrier 2).symm μ)) (isCycle_toRelativeChain hμ)
    change (relativeHomology.map ℤ M.plus (subset_univ S.boundary) hB hp hpB 2).hom
      S.fundamentalClass = _
    rw [← hμc]
    refine h1.trans ?_
    rw [push_symm, push_symm, ← singularChainPush_comp]
  have hpcyc : IsCycle ℤ (relativeChainComplex ℤ W (range M.minus) hB) 2
      ((R.f 2).hom ((singularChainLinearEquivFinsupp ℤ W 2).symm (singularChainPush 2 pW μ))) := by
    rw [isCycle_succ_iff]
    obtain ⟨ν, hν⟩ := hμ
    have hν' : singularChainPush 1 ((ContinuousMap.id S.carrier).restrict S.boundary) ν =
        singularChainBoundary S.carrier 2 μ := hν
    have h2 := congrArg (fun F => F.hom ((singularChainLinearEquivFinsupp ℤ W 2).symm
      (singularChainPush 2 pW μ))) (R.comm 2 1)
    refine h2.trans ?_
    change (R.f 1).hom (((singularChainComplexB ℤ W).d 2 1).hom _) = 0
    rw [← singularChainLinearEquivFinsupp_symm_singularChainBoundary,
      singularChainBoundary_singularChainPush, ← hν', ← singularChainPush_comp]
    have hfac : pW.comp ((ContinuousMap.id S.carrier).restrict S.boundary) =
        incl.comp (restrictPair M.plus hpB) := rfl
    rw [hfac, singularChainPush_comp, ← push_symm]
    exact toRelativeChainComplex_inclusionChainMap_apply ℤ W (range M.minus) hB 1 _
  -- compare
  have hcls := M.orientation_plus
  rw [hbd, hemb] at hcls
  obtain ⟨w, hw⟩ := (cycleClass_eq_cycleClass_iff ℤ 2 _ _
    (isCycle_map ℤ R 2 _ (isCycle_singularChainLinearEquivFinsupp_symm d hdcyc)) hpcyc).1 hcls
  have hπ : Function.Surjective (R.f 3).hom := by
    have h := ((pairShortComplex_shortExact ℤ W (range M.minus) hB).map_of_exact
      (HomologicalComplex.eval _ _ 3)).epi_g
    exact (ModuleCat.epi_iff_surjective _).1 h
  obtain ⟨w', rfl⟩ := hπ w
  obtain ⟨w, rfl⟩ : ∃ v, (singularChainLinearEquivFinsupp ℤ W 3).symm v = w' :=
    ⟨_, LinearEquiv.symm_apply_apply _ _⟩
  have hker : d - singularChainPush 2 pW μ - singularChainBoundary W 3 w ∈
      LinearMap.range (singularChainPush 2 incl) := by
    have h0 : (R.f 2).hom ((singularChainLinearEquivFinsupp ℤ W 2).symm
        (d - singularChainPush 2 pW μ - singularChainBoundary W 3 w)) = 0 := by
      rw [map_sub, map_sub, map_sub, map_sub,
        singularChainLinearEquivFinsupp_symm_singularChainBoundary, sub_eq_zero, ← hw]
      exact congrArg (fun F => F.hom ((singularChainLinearEquivFinsupp ℤ W 3).symm w))
        (R.comm 3 2)
    obtain ⟨y, hy⟩ := (range_inclusionChainMap_f ℤ W (range M.minus) hB 2).ge h0
    obtain ⟨m, rfl⟩ : ∃ m, (singularChainLinearEquivFinsupp ℤ (range M.minus) 2).symm m = y :=
      ⟨_, LinearEquiv.symm_apply_apply _ _⟩
    exact ⟨m, (singularChainLinearEquivFinsupp ℤ W 2).symm.injective
      ((push_symm incl 2 m).symm.trans hy)⟩
  obtain ⟨m, hm⟩ := hker
  -- move the chain
  obtain ⟨ν, hν⟩ := exists_singularChainPush_eq_of_isEmbedding M.isEmbedding_minus
    (c := singularChainPush 2 ((ContinuousMap.id M.carrier).restrict (range M.minus)) m) ⟨m, rfl⟩
  let z₁ := z - singularChainPush 3 val w
  have hz₁ : singularChainBoundary M.carrier 3 z₁ =
      singularChainPush 2 M.plus μ + singularChainPush 2 M.minus ν := by
    have h1 := congrArg (singularChainPush 2 val) hm
    rw [← singularChainPush_comp, map_sub, map_sub, hd', ← singularChainPush_comp] at h1
    rw [map_sub, singularChainBoundary_singularChainPush, hν]
    change _ - singularChainPush 2 val _ = singularChainPush 2 M.plus μ + _
    rw [show singularChainPush 2 ((ContinuousMap.id M.carrier).restrict (range M.minus)) m =
      singularChainPush 2 (val.comp incl) m from rfl, h1,
      show singularChainPush 2 (val.comp pW) μ = singularChainPush 2 M.plus μ from rfl]
    abel
  have hνcyc : singularChainBoundary S.carrier 2 (μ + ν) = 0 := by
    apply singularChainPush_injective (2 - 1) M.isEmbedding_minus.injective
    rw [map_add, map_zero, map_add]
    obtain ⟨o, ho⟩ := hμ
    have ho' : singularChainPush 1 ((ContinuousMap.id S.carrier).restrict S.boundary) o =
        singularChainBoundary S.carrier 2 μ := ho
    have h0 := singularChainBoundary_singularChainBoundary (X := M.carrier) 1 z₁
    rw [hz₁, map_add, singularChainBoundary_singularChainPush,
      singularChainBoundary_singularChainPush] at h0
    have hpm : M.minus.comp ((ContinuousMap.id S.carrier).restrict S.boundary) =
        M.plus.comp ((ContinuousMap.id S.carrier).restrict S.boundary) :=
      ContinuousMap.ext fun x => (M.eq_on_boundary x x.2).symm
    have e : singularChainPush 1 M.minus (singularChainBoundary S.carrier 2 μ) =
        singularChainPush 1 M.plus (singularChainBoundary S.carrier 2 μ) := by
      rw [← ho', ← singularChainPush_comp, hpm, singularChainPush_comp]
    change singularChainPush 1 M.minus _ + singularChainPush 1 M.minus _ = 0
    rw [e]
    exact h0
  obtain ⟨e, he⟩ := exists_boundary_eq_of_subsingleton_homology 1 S.subsingleton_homology_two hνcyc
  refine ⟨z₁ - singularChainPush 3 M.minus e, ?_, ?_⟩
  · rw [map_sub, hz₁, singularChainBoundary_singularChainPush,
      show singularChainBoundary S.carrier 3 e = μ + ν from he, map_add]
    abel
  · rw [← hzc]
    refine (relChainClass_eq_of_homologousRel (z := z) ⟨d, hd⟩
      ⟨0, -(singularChainPush 3 val w + singularChainPush 3 M.minus e), ?_, ?_⟩).symm
    · refine Submodule.neg_mem _ (Submodule.add_mem _ ⟨w, rfl⟩ ?_)
      rw [mem_singularChainsIn_iff]
      intro σ hσ t
      classical
      obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
      rw [toMap_singularSimplexMap]
      exact hB ⟨_, rfl⟩
    · rw [map_zero]
      simp only [z₁]
      abel

/-- The map `Σ → M̂` is an embedding. -/
theorem isEmbedding_toClosure_comp_plus : Topology.IsEmbedding (M.toClosure.comp M.plus) :=
  have := M.t2Space_closure
  ((M.toClosure.comp M.plus).continuous.isClosedEmbedding
    M.injective_toClosure_comp_plus).isEmbedding

/-- The two embeddings have the same composite with `M → M̂`. -/
theorem toClosure_comp_minus : M.toClosure.comp M.minus = M.toClosure.comp M.plus :=
  ContinuousMap.ext fun x => (Quot.sound ⟨x, rfl, rfl⟩).symm

/-- **The fundamental cycle of the closure.**  The image of a chain of the cylinder as in
`exists_chain_boundary_eq` is a cycle and represents every fundamental class of the closure. -/
theorem cycleClass_eq_of_isClosureClass
    {μ : singularChain S.carrier 2} {z : singularChain M.carrier 3}
    (hz : singularChainBoundary M.carrier 3 z =
      singularChainPush 2 M.plus μ - singularChainPush 2 M.minus μ)
    (hzc : relChainClass (manifoldBoundary 3 M.carrier) 3 z = M.fundamentalClass)
    {w : (singularHomologyB ℤ 3).obj (TopCat.of M.Closure)} (hw : M.IsClosureClass w) :
    singularChainBoundary M.Closure 3 (singularChainPush 3 M.toClosure z) = 0 ∧
      w = cycleClass ℤ (singularChainComplexB ℤ M.Closure) 3
        ((singularChainLinearEquivFinsupp ℤ M.Closure 3).symm
          (singularChainPush 3 M.toClosure z)) := by
  have hzM : singularChainBoundary M.carrier 3 z ∈
      singularChainsIn M.carrier (manifoldBoundary 3 M.carrier) 2 := by
    classical
    rw [hz]
    refine Submodule.sub_mem _ ?_ ?_ <;>
      rw [mem_singularChainsIn_iff] <;> intro σ hσ t <;>
      obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ) <;>
      rw [toMap_singularSimplexMap]
    · exact M.plus_mem_boundary _
    · exact M.minus_mem_boundary _
  have hqz : singularChainBoundary M.Closure 3 (singularChainPush 3 M.toClosure z) = 0 := by
    rw [singularChainBoundary_singularChainPush, hz, map_sub, ← singularChainPush_comp,
      ← singularChainPush_comp, M.toClosure_comp_minus, sub_self]
  refine ⟨hqz, ?_⟩
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ 3 w
  obtain ⟨W₀, rfl⟩ : ∃ v, (singularChainLinearEquivFinsupp ℤ M.Closure 3).symm v = x :=
    ⟨_, LinearEquiv.symm_apply_apply _ _⟩
  have hW₀ : singularChainBoundary M.Closure 3 W₀ = 0 := by
    rw [isCycle_succ_iff, ← singularChainLinearEquivFinsupp_symm_singularChainBoundary] at hx
    exact (LinearEquiv.map_eq_zero_iff _).1 hx
  let T : Set M.Closure := M.toClosure '' manifoldBoundary 3 M.carrier
  -- both classes in the relative homology of the closure
  have e1 : (relativeHomology.fromAbsolute ℤ univ T (subset_univ T) 3).hom
      ((HomologicalComplex.homologyMap (singularChainMap ℤ (toUniv M.Closure)) 3).hom
        (cycleClass ℤ (singularChainComplexB ℤ M.Closure) 3
          ((singularChainLinearEquivFinsupp ℤ M.Closure 3).symm W₀))) = relChainClass T 3 W₀ := by
    rw [homologyMap_cycleClass ℤ _ 3 _ hx,
      relativeHomology.fromAbsolute_cycleClass ℤ _ _ _ 3 _ (isCycle_map ℤ _ 3 _ hx)]
    rfl
  have e2 : (relativeHomology.map ℤ M.toClosure (subset_univ (manifoldBoundary 3 M.carrier))
      (subset_univ T) (mapsTo_univ _ _) (mapsTo_image _ _) 3).hom M.fundamentalClass =
        relChainClass T 3 (singularChainPush 3 M.toClosure z) := by
    rw [← hzc]
    refine (relativeHomology.map_cycleClass ℤ
      (subset_univ (manifoldBoundary 3 M.carrier)) 3 M.toClosure (subset_univ T) (mapsTo_univ _ _)
      (mapsTo_image _ _) _ (isCycle_toRelativeChain hzM)).trans ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, push_symm, push_symm,
      ← singularChainPush_comp, relChainClass, toRelativeChain_apply, push_symm,
      ← singularChainPush_comp]
    rfl
  have hrel : relChainClass T 3 W₀ = relChainClass T 3 (singularChainPush 3 M.toClosure z) :=
    e1.symm.trans (hw.trans e2)
  obtain ⟨u, hu⟩ := (cycleClass_eq_cycleClass_iff ℤ 3 _ _
    (isCycle_toRelativeChain (S := T) (z := W₀) (by rw [hW₀]; exact Submodule.zero_mem _))
    (isCycle_toRelativeChain (S := T) (z := singularChainPush 3 M.toClosure z)
      (by rw [hqz]; exact Submodule.zero_mem _))).1 hrel
  obtain ⟨e, rfl⟩ := toRelativeChain_surjective T 4 u
  rw [← toRelativeChain_singularChainBoundary, ← map_sub] at hu
  have hs : W₀ - singularChainPush 3 M.toClosure z - singularChainBoundary M.Closure 4 e ∈
      singularChainsIn M.Closure T 3 := by
    rw [← toRelativeChain_eq_zero_iff, map_sub, hu, sub_self]
  have hT : T ⊆ range (M.toClosure.comp M.plus) := by
    rintro _ ⟨a, ha, rfl⟩
    rw [← M.range_union_range] at ha
    rcases ha with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨x, rfl⟩
    · exact ⟨x, Quot.sound ⟨x, rfl, rfl⟩⟩
  obtain ⟨s₀, hs₀⟩ := exists_singularChainPush_eq_of_isEmbedding
    M.isEmbedding_toClosure_comp_plus (singularChainsIn_mono hT 3 hs)
  have hs₀c : singularChainBoundary S.carrier 3 s₀ = 0 := by
    apply singularChainPush_injective (3 - 1) M.isEmbedding_toClosure_comp_plus.injective
    rw [← singularChainBoundary_singularChainPush, hs₀, map_sub, map_sub, hW₀, hqz,
      singularChainBoundary_singularChainBoundary 2 e, map_zero]
    abel
  obtain ⟨f, hf⟩ :=
    exists_boundary_eq_of_subsingleton_homology 2 S.subsingleton_homology_three hs₀c
  refine (cycleClass_symm_eq_iff _ _ hW₀ hqz).2
    ⟨e + singularChainPush 4 (M.toClosure.comp M.plus) f, ?_⟩
  rw [map_add, singularChainBoundary_singularChainPush,
    show singularChainBoundary S.carrier 4 f = s₀ from hf]
  change _ + singularChainPush 3 _ s₀ = _
  rw [hs₀]
  abel

/-- The difference of the restrictions to the two ends of a cochain of the cylinder. -/
def endDifference (c : singularCochain M.carrier ℤ 1) : singularCochain S.carrier ℤ 1 :=
  singularCochainMap ℤ ℤ 1 M.plus c - singularCochainMap ℤ ℤ 1 M.minus c

/-- The difference of the ends of a primitive of a cocycle of the closure is a cocycle. -/
theorem singularCoboundary_endDifference {α : singularCochain M.Closure ℤ 2}
    {c : singularCochain M.carrier ℤ 1}
    (hc : singularCoboundary ℤ M.carrier ℤ 1 c = singularCochainMap ℤ ℤ 2 M.toClosure α) :
    singularCoboundary ℤ S.carrier ℤ 1 (M.endDifference c) = 0 := by
  rw [endDifference, map_sub, ← singularCochainMap_singularCoboundary,
    ← singularCochainMap_singularCoboundary, hc, sub_eq_zero]
  funext σ
  change α _ = α _
  rw [← toSSet_map_comp_apply, ← toSSet_map_comp_apply, M.toClosure_comp_minus]

/-- The difference of the ends vanishes on the simplices of the boundary circle. -/
theorem endDifference_restrict_boundary (c : singularCochain M.carrier ℤ 1) :
    singularCochainMap ℤ ℤ 1 ((ContinuousMap.id S.carrier).restrict S.boundary)
      (M.endDifference c) = 0 := by
  funext σ
  change c _ - c _ = 0
  rw [← toSSet_map_comp_apply, ← toSSet_map_comp_apply, sub_eq_zero]
  have hpm : M.minus.comp ((ContinuousMap.id S.carrier).restrict S.boundary) =
      M.plus.comp ((ContinuousMap.id S.carrier).restrict S.boundary) :=
    ContinuousMap.ext fun x => (M.eq_on_boundary x x.2).symm
  rw [hpm]

/-- **The Poincaré dual on the closure.**  If `c` is a primitive on the cylinder of a cocycle `α`
of degree two of the closure, the cap product of the class of `α` with the fundamental class of
the closure is minus the image of the class of `ξ ∩ μ`, for the difference `ξ` of the ends. -/
theorem eq_neg_closurePlus_of_isCapProduct
    {μ : singularChain S.carrier 2}
    (hμ : singularChainBoundary S.carrier 2 μ ∈ singularChainsIn S.carrier S.boundary 1)
    (hμc : relChainClass S.boundary 2 μ = S.fundamentalClass)
    (α : singularCocyclesB ℤ M.Closure ℤ 2) {c : singularCochain M.carrier ℤ 1}
    (hc : singularCoboundary ℤ M.carrier ℤ 1 c =
      singularCochainMap ℤ ℤ 2 M.toClosure (α : singularCochain M.Closure ℤ 2))
    {w : (singularHomologyB ℤ (1 + 2)).obj (TopCat.of M.Closure)} (hw : M.IsClosureClass w)
    {y : (singularHomologyB ℤ 1).obj (TopCat.of M.Closure)}
    (hy : IsCapProduct (p := 1) (q := 2) (Submodule.Quotient.mk α) w y) :
    singularChainBoundary S.carrier 1 (capChain 1 1 2 (M.endDifference c) μ) = 0 ∧
      y = -M.closurePlus (cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
        ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm
          (capChain 1 1 2 (M.endDifference c) μ))) := by
  let ξ := M.endDifference c
  have hξc : singularChainBoundary S.carrier 1 (capChain 1 1 2 ξ μ) = 0 := by
    have hb : singularChainBoundary S.carrier 1 (capChain 1 1 2 ξ μ) =
        capChain 0 1 1 ξ (singularChainBoundary S.carrier 2 μ) +
          (-1 : ℤ) ^ 1 • capChain 0 2 2 (singularCoboundary ℤ S.carrier ℤ 1 ξ) μ :=
      singularChainBoundary_capChain 0 1 2 rfl ξ μ
    rw [hb, capChain_eq_zero_of_mem_singularChainsIn 0 1 1 ξ
      (M.endDifference_restrict_boundary c) hμ, M.singularCoboundary_endDifference hc,
      capChain_zero_left]
    simp
  refine ⟨hξc, ?_⟩
  obtain ⟨z, hz, hzc⟩ := M.exists_chain_boundary_eq hμ hμc
  obtain ⟨hqz, hwz⟩ := M.cycleClass_eq_of_isClosureClass hz hzc hw
  obtain ⟨α', c', hα', hc', rfl⟩ := hy
  let q' : singularChain M.Closure 3 := singularChainLinearEquivFinsupp ℤ M.Closure 3
    (((singularChainComplexB ℤ M.Closure).iCycles 3).hom c')
  have hq' : singularChainBoundary M.Closure 3 q' = 0 := by
    have h := LinearMap.congr_fun
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := M.Closure) 2)
      (((singularChainComplexB ℤ M.Closure).iCycles 3).hom c')
    refine h.trans ?_
    change singularChainLinearEquivFinsupp ℤ M.Closure 2
      (((singularChainComplexB ℤ M.Closure).d 3 2).hom _) = 0
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.iCycles_d]
    simp
  have hcls : cycleClass ℤ (singularChainComplexB ℤ M.Closure) 3
      ((singularChainLinearEquivFinsupp ℤ M.Closure 3).symm q') = w := by
    obtain ⟨c'', h1, h2⟩ := exists_cycles_iCycles_eq_symm q' hq'
    have : c'' = c' := (ModuleCat.mono_iff_injective
      ((singularChainComplexB ℤ M.Closure).iCycles 3)).1 inferInstance
        (h1.trans (LinearEquiv.symm_apply_apply _ _))
    rw [← h2, this]
    exact hc'
  refine (cycleClass_capChain_eq (p := 1) (q := 2) (mem_singularCocycles_iff.1 α'.2)
    (mem_singularCocycles_iff.1 α.2) (singularCohomologyB.mk_eq_mk_iff.1 hα') hq' hqz
    ((cycleClass_symm_eq_iff _ _ hq' hqz).1 (hcls.trans hwz))).trans ?_
  -- Leibniz
  let j := M.toClosure.comp M.plus
  have hcap : capChain 1 2 3 (α : singularCochain M.Closure ℤ 2)
        (singularChainPush 3 M.toClosure z) =
      singularChainBoundary M.Closure 2
          (singularChainPush 2 M.toClosure (capChain 2 1 3 c z)) +
        -singularChainPush 1 j (capChain 1 1 2 ξ μ) := by
    have hb : singularChainBoundary M.carrier 2 (capChain 2 1 3 c z) =
        capChain 1 1 2 c (singularChainBoundary M.carrier 3 z) +
          (-1 : ℤ) ^ 2 • capChain 1 2 3 (singularCoboundary ℤ M.carrier ℤ 1 c) z :=
      singularChainBoundary_capChain 1 1 3 rfl c z
    rw [capChain_singularChainPush, singularChainBoundary_singularChainPush]
    change _ = singularChainPush 1 M.toClosure _ + _
    rw [hb, hz, hc, show ((-1 : ℤ) ^ 2) = 1 from by norm_num, one_zsmul, map_sub, map_add,
      capChain_singularChainPush, capChain_singularChainPush, map_sub, ← singularChainPush_comp,
      ← singularChainPush_comp, M.toClosure_comp_minus]
    simp only [ξ, j, endDifference, capChain_sub_left, map_sub]
    abel
  have hjc : singularChainBoundary M.Closure 1 (singularChainPush 1 j (capChain 1 1 2 ξ μ)) = 0 :=
      by
    rw [singularChainBoundary_singularChainPush, hξc, map_zero]
  have hcl : M.closurePlus (cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
      ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm (capChain 1 1 2 ξ μ))) =
      cycleClass ℤ (singularChainComplexB ℤ M.Closure) 1
        ((singularChainLinearEquivFinsupp ℤ M.Closure 1).symm
          (singularChainPush 1 j (capChain 1 1 2 ξ μ))) :=
    homologyMap_cycleClass_symm j _ hξc
  rw [hcl]
  refine ((cycleClass_symm_eq_iff _ _ (singularChainBoundary_capChain_eq_zero 1 2 3 rfl _
    (mem_singularCocycles_iff.1 α.2) _ hqz) (by rw [map_neg, hjc, neg_zero])).2
    ⟨singularChainPush 2 M.toClosure (capChain 2 1 3 c z), ?_⟩).trans
      ((congrArg _ (map_neg _ _)).trans
        (cycleClass_neg ℤ 1 _ (isCycle_singularChainLinearEquivFinsupp_symm _ hjc)))
  rw [hcap]
  abel

end HomologyCylinder
