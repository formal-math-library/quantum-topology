import Canon.Bridge.Proofs.CGP.Torsion.EulerOrientation.Capped
import Canon.Bridge.Proofs.CGP.Torsion.EulerOrientation.Fundamental
import Canon.Bridge.Proofs.CGP.Torsion.EulerOrientation.Graded
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CapOneDuality

/-!
# Components of a 3-manifold and Poincaré duality

The classes in `Canon.IsCanonicalHomologyOrientation` form a graded basis of the total real homology
whose bases in degrees three and two are Poincaré dual to those in degrees zero and one, for closed
3-manifolds with any number of components.

## Main results

* `Published2.Links.HomologyOrientation.isCapClass_chainPart`: the part of a fundamental cycle in a
  component is the cap product with the indicator of the component.
* `Published2.Links.HomologyOrientation.exists_isSelfDualBasis`: the graded basis.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicTopology Module Set
open scoped Manifold ContDiff

namespace Published2.Links.HomologyOrientation

variable {N : Type} [TopologicalSpace N] {M : Type u} [TopologicalSpace M]

open scoped Classical in
/-- The integral cochain of degree zero with the value one on the points of a set and zero on the
others. -/
def indicatorCochain (U : Set N) : Canon.SingularSimplex N 0 → ℤ :=
  fun τ => if τ (Canon.simplexVertex (Fin.last 0)) ∈ U then 1 else 0

/-- The indicator of a clopen set is a cocycle. -/
theorem evalChain_indicatorCochain_boundary {U : Set N} (hU : IsClopen U)
    (w : Canon.singularChains N 1) :
    Canon.evalChain (indicatorCochain U) (Canon.singularBoundary N 0 w) = 0 := by
  classical
  refine DFunLike.congr_fun (Canon.singularChains_addHom_ext
    (f := (Canon.evalChain (indicatorCochain U)).comp (Canon.singularBoundary N 0)) (g := 0)
    fun σ => ?_) w
  have hmem : ∀ i : Fin 2, σ.face i (Canon.simplexVertex (Fin.last 0)) ∈ U ↔
      σ (Canon.simplexVertex (Fin.last 1)) ∈ U := fun i => by
    have hr : σ.face i (Canon.simplexVertex (Fin.last 0)) ∈ range σ := ⟨_, rfl⟩
    rcases Canon.range_subset_or_of_isClopen hU σ with h | h
    · exact iff_of_true (h hr) (h ⟨_, rfl⟩)
    · exact iff_of_false (h hr) (h ⟨_, rfl⟩)
  simp only [AddMonoidHom.comp_apply, Canon.singularBoundary_toChain, map_sum, map_zsmul,
    Canon.evalChain_toChain, indicatorCochain, hmem]
  split_ifs <;> simp [Fin.sum_univ_succ]

/-- The part in a clopen set of an integral chain of degree three is its cap product with the
indicator of the set. -/
theorem isCapClass_chainPart (e : N ≃ₜ M) {U : Set N} (hU : IsClopen U)
    {c : Canon.singularChains N 3} {z : (Canon.singularChainsOver ℝ N).cycles 3}
    (hz : ((Canon.singularChainsOver ℝ N).iCycles 3).hom z =
      Canon.coeffChain ℝ 3 (Canon.chainPart U 3 c)) :
    Manifold.IsCanonicalHomologyOrientation.IsCapClass (p := 3) (q := 0)
      (singularChainMapHomeomorph e 3 ((otherChainEquiv N 3).symm c))
      (⟨copyCochain e (indicatorCochain U), copyCochain_mem_singularCocycles e
        (evalChain_indicatorCochain_boundary hU)⟩ : singularCocyclesB ℝ M ℝ 0)
      (homologyCopy ℝ e 3 (((Canon.singularChainsOver ℝ N).homologyπ 3).hom z)) := by
  classical
  refine ⟨((singularChainComplexB ℝ M).sc 3).moduleCatCyclesIso.inv.hom
    ⟨_, isCycle_intPush ⟨e, e.continuous⟩ hz⟩, ?_, fun φ => ?_⟩
  · rw [homologyCopy_homologyπ_coeffChain e hz, cycleClass_of_isCycle]
  · rw [iCycles_moduleCatCyclesIso_inv, singularChainEval_intPush, Canon.evalChain_chainPart]
    refine Eq.trans ?_ (linearCombination_mapHomeomorph e _ c).symm
    refine congrArg (fun g => Canon.evalChain g c) (funext fun σ => ?_)
    rw [cochainCup_apply, LinearMap.mul_apply']
    have h0 : copyCochain e (indicatorCochain U)
        ((TopCat.toSSet.obj (TopCat.of M)).map (backFace 0 (3 + 0)).op
          (SingularSimplex.ofMap ((⟨e, e.continuous⟩ : C(N, M)).comp σ))) =
        if σ (Canon.simplexVertex (Fin.last 3)) ∈ U then 1 else 0 := by
      have hv : ((⟨e.symm, e.symm.continuous⟩ : C(M, N)).comp (SingularSimplex.toMap
          ((TopCat.toSSet.obj (TopCat.of M)).map (backFace 0 (3 + 0)).op
            (SingularSimplex.ofMap ((⟨e, e.continuous⟩ : C(N, M)).comp σ)))))
          (Canon.simplexVertex (Fin.last 0)) = σ (Canon.simplexVertex (Fin.last 3)) := by
        show e.symm (SingularSimplex.toMap _ _) = _
        rw [SingularSimplex.toMap_map_op_apply, SingularSimplex.toMap_ofMap]
        show e.symm (e (σ _)) = _
        rw [e.symm_apply_apply, Canon.simplexVertex, stdSimplex.map_vertex]
        rfl
      rw [copyCochain, indicatorCochain, hv]
      split_ifs <;> simp
    have h3 : φ ((TopCat.toSSet.obj (TopCat.of M)).map (frontFace 3 (3 + 0)).op
          (SingularSimplex.ofMap ((⟨e, e.continuous⟩ : C(N, M)).comp σ))) =
        φ (SingularSimplex.ofMap ((⟨e, e.continuous⟩ : C(N, M)).comp σ)) := by
      refine congrArg φ (SingularSimplex.ext_toMap fun t => ?_)
      have hid : ⇑(SimplexCategory.Hom.toOrderHom (frontFace 3 (3 + 0))) = id := by
        funext i
        fin_cases i <;> rfl
      rw [SingularSimplex.toMap_map_op_apply, hid, stdSimplex.map_id_apply]
    refine Eq.trans ?_ (congrArg₂ (· * ·) h3 h0).symm
    split_ifs <;> simp

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- A basis of the total real homology whose vectors are the classes of points in the components,
of cycles, of their dual surfaces and of the components is listed by increasing degree, and in the
graded basis that it forms the halves are Poincaré dual. -/
theorem exists_isSelfDualBasis {oN : Canon.ManifoldOrientation (𝓡 3) N}
    {o : Manifold.Orientation (𝓡 3) M} (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (he : Canon.IsOrientationPreserving oN o.toOther e) {m b : ℕ} {p : Fin m → N}
    {c : Canon.singularChains N 3} {h : Fin b → Canon.singularChains N 1}
    {f : Fin b → Canon.SingularSimplex N 1 → ℤ}
    (hN : m + b + b + m = finrank ℝ (Canon.TotalRealHomology N))
    {B : Basis (Fin (finrank ℝ (Canon.TotalRealHomology N))) ℝ (Canon.TotalRealHomology N)}
    (hp : Function.Bijective fun k => ConnectedComponents.mk (p k))
    (hc : Canon.IsFundamentalCycle oN c) (hf : Canon.IsDualCocycles h f)
    (hB : ∀ i, Canon.IsRealClassOf (Canon.dualCycleList p c h f i) (B (finCongr hN i))) :
    ∃ (k : ℕ → ℕ) (g : ∀ i, Basis (Fin (k i)) ℝ ((Canon.singularChainsOver ℝ N).homology i))
      (ε : (Σ i, Fin (k i)) ≃ Fin (finrank ℝ (Canon.TotalRealHomology N))),
      (∀ i, 3 < i → k i = 0) ∧
      (∀ i j, (ε ⟨i, j⟩ : ℕ) = ∑ l ∈ Finset.range i, k l + j) ∧
      (∀ i j, B (ε ⟨i, j⟩) =
        DirectSum.of (fun n => ((Canon.singularChainsOver ℝ N).homology n : Type)) i (g i j)) ∧
      Manifold.IsCanonicalHomologyOrientation.IsSelfDualBasis o
        fun i => (g i).map (homologyCopy ℝ e.toHomeomorph i) := by
  classical
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  let k : ℕ → ℕ := fun i =>
    if i = 0 then m else if i = 1 then b else if i = 2 then b else if i = 3 then m else 0
  have hk : ∀ i, 3 < i → k i = 0 := fun i hi => by
    simp [k, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega]
  have hsum : ∑ i : Fin (3 + 1), k i = finrank ℝ (Canon.TotalRealHomology N) := by
    rw [Fin.sum_univ_eq_sum_range k (3 + 1)]
    simp [k, Finset.sum_range_succ]
    omega
  obtain ⟨ε, hε, -⟩ := Canon.exists_degreeListing hk hsum
  -- the cycles behind the listed vectors
  have key : ∀ (i : ℕ) (w : Canon.singularChains N i) (a : Fin (finrank ℝ
      (Canon.TotalRealHomology N))), Canon.IsRealClassOf ⟨i, w⟩ (B a) →
      ∃ z : (Canon.singularChainsOver ℝ N).cycles i,
        ((Canon.singularChainsOver ℝ N).iCycles i).hom z = Canon.coeffChain ℝ i w ∧
        B a = DirectSum.of (fun n => ((Canon.singularChainsOver ℝ N).homology n : Type)) i
          (((Canon.singularChainsOver ℝ N).homologyπ i).hom z) := fun i w a ha => ha
  have hpos : ∀ (a : Fin (m + b + b + m)) (i : ℕ) (j : Fin (k i)),
      (a : ℕ) = ∑ l ∈ Finset.range i, k l + j → finCongr hN a = ε ⟨i, j⟩ := fun a i j ha =>
    Fin.ext (by rw [hε, finCongr_apply, Fin.val_cast, ha])
  have h0 : ∀ j : Fin (k 0), Canon.IsRealClassOf ⟨0, Canon.Hurewicz.pointChain (p j)⟩
      (B (ε ⟨0, j⟩)) := fun j => by
    have h' := hB (Fin.castAdd m (Fin.castAdd b (Fin.castAdd b (j : Fin m))))
    rw [hpos _ 0 j (by simp)] at h'
    simpa [Canon.dualCycleList] using h'
  have h1 : ∀ j : Fin (k 1), Canon.IsRealClassOf ⟨1, h j⟩ (B (ε ⟨1, j⟩)) := fun j => by
    have h' := hB (Fin.castAdd m (Fin.castAdd b (Fin.natAdd m (j : Fin b))))
    rw [hpos _ 1 j (by simp [k])] at h'
    simpa [Canon.dualCycleList] using h'
  have h2 : ∀ j : Fin (k 2), Canon.IsRealClassOf ⟨2, Canon.capOne (f j) 2 c⟩ (B (ε ⟨2, j⟩)) :=
    fun j => by
    have h' := hB (Fin.castAdd m (Fin.natAdd (m + b) (j : Fin b)))
    rw [hpos _ 2 j (by simp [k, Finset.sum_range_succ])] at h'
    simpa [Canon.dualCycleList] using h'
  have h3 : ∀ j : Fin (k 3), Canon.IsRealClassOf
      ⟨3, Canon.chainPart (connectedComponent (p j)) 3 c⟩ (B (ε ⟨3, j⟩)) := fun j => by
    have h' := hB (Fin.natAdd (m + b + b) (j : Fin m))
    rw [hpos _ 3 j (by simp [k, Finset.sum_range_succ])] at h'
    simpa [Canon.dualCycleList] using h'
  choose z0 hz0 hv0 using fun j => key 0 _ _ (h0 j)
  choose z1 hz1 hv1 using fun j => key 1 _ _ (h1 j)
  choose z2 hz2 hv2 using fun j => key 2 _ _ (h2 j)
  choose z3 hz3 hv3 using fun j => key 3 _ _ (h3 j)
  let v : ∀ i, Fin (k i) → ((Canon.singularChainsOver ℝ N).homology i : Type)
    | 0, j => ((Canon.singularChainsOver ℝ N).homologyπ 0).hom (z0 j)
    | 1, j => ((Canon.singularChainsOver ℝ N).homologyπ 1).hom (z1 j)
    | 2, j => ((Canon.singularChainsOver ℝ N).homologyπ 2).hom (z2 j)
    | 3, j => ((Canon.singularChainsOver ℝ N).homologyπ 3).hom (z3 j)
    | i + 4, j => (Fin.cast (hk (i + 4) (by omega)) j).elim0
  have hv : ∀ i j, B (ε ⟨i, j⟩) =
      DirectSum.of (fun n => ((Canon.singularChainsOver ℝ N).homology n : Type)) i (v i j)
    | 0, j => hv0 j
    | 1, j => hv1 j
    | 2, j => hv2 j
    | 3, j => hv3 j
    | i + 4, j => (Fin.cast (hk (i + 4) (by omega)) j).elim0
  obtain ⟨g, hg⟩ := Canon.exists_gradedBasis B ε v hv
  have hgM : ∀ i j, (g i).map (homologyCopy ℝ e.toHomeomorph i) j =
      homologyCopy ℝ e.toHomeomorph i (v i j) := fun i j =>
    congrArg (homologyCopy ℝ e.toHomeomorph i) (hg i j)
  refine ⟨k, g, ε, hk, hε, fun i j => (hv i j).trans (congrArg _ (hg i j).symm), ?_⟩
  -- duality of the carried halves
  have hμ := Manifold.IsFundamentalCycle.of_copy e he hc
  have hμ0 : singularChainBoundary M 3 (singularChainMapHomeomorph e.toHomeomorph 3
      ((otherChainEquiv N 3).symm c)) = 0 := by
    have hc0 : Canon.singularBoundary N 2 c = 0 := hc.isSingularCycle
    rw [singularChainBoundary_mapHomeomorph]
    show singularChainMapHomeomorph e.toHomeomorph 2
      (singularChainBoundary N (2 + 1) ((otherChainEquiv N 3).symm c)) = 0
    rw [← otherChainEquiv_symm_boundary, hc0, map_zero, map_zero]
  refine ⟨rfl, rfl, ⟨_, fun j => ⟨copyCochain e.toHomeomorph
      (indicatorCochain (connectedComponent (p j))), copyCochain_mem_singularCocycles _
        (evalChain_indicatorCochain_boundary isClopen_connectedComponent)⟩, hμ, fun j => ?_,
      fun i j => ?_⟩,
    ⟨_, fun j => ⟨copyCochain e.toHomeomorph (f j),
      copyCochain_mem_singularCocycles e.toHomeomorph (hf.1 j)⟩, hμ, fun j => ?_, fun i j => ?_⟩⟩
  · exact (congrArg (Manifold.IsCanonicalHomologyOrientation.IsCapClass _ _) (hgM 3 _)).mpr
      (isCapClass_chainPart _ isClopen_connectedComponent (hz3 _))
  · refine (congrArg _ (hgM 0 i)).trans ((kronecker_homologyCopy _ (hz0 i) _).trans ?_)
    simp only [copyCochain_ofMap]
    rw [Canon.evalChain_intCast]
    have hij : indicatorCochain (connectedComponent (p j)) (ContinuousMap.const _ (p i)) =
        if i = j then 1 else 0 := by
      rw [indicatorCochain]
      refine if_congr ⟨fun hi => ?_, fun hi => ?_⟩ rfl rfl
      · exact hp.1 (ConnectedComponents.coe_eq_coe'.2 hi)
      · exact hi ▸ mem_connectedComponent
    refine (congrArg (Int.cast : ℤ → ℝ) ((Canon.evalChain_toChain _ _).trans hij)).trans ?_
    split_ifs <;> simp
  · exact (congrArg (Manifold.IsCanonicalHomologyOrientation.IsCapClass _ _) (hgM 2 _)).mpr
      (isCapClass_homologyCopy_capOne _ _ hμ0 (hz2 _))
  · refine (congrArg _ (hgM 1 i)).trans ((kronecker_homologyCopy _ (hz1 i) _).trans ?_)
    simp only [copyCochain_ofMap]
    rw [Canon.evalChain_intCast, hf.2]
    split_ifs <;> simp

end Published2.Links.HomologyOrientation
