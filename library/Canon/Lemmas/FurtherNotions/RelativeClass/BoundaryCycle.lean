/-
The boundary circles of a compact oriented surface bound a fundamental cycle.
-/
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.CassonGordon.Bordism.Transfer
import Canon.Lemmas.FiniteGauge.CircleLoop
import Canon.Lemmas.Manifold.OrientationAtlas
import Canon.Lemmas.Surface.StandardGenerators.BoundaryLoopsUnique

/-!
# Fundamental cycles bounded by the boundary circles

The boundary circles of a compact oriented surface, each run through once in the direction of the
boundary orientation, are together the boundary of a fundamental cycle of the surface.

## Main results

* `FurtherNotions.isBoundary_of_boundaryCircles`: copies of the circle as the oriented boundary.
* `FurtherNotions.exists_isFundamentalCycle_boundary_eq_sum`: the fundamental cycle.
-/

open Set Function Module AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

open Surface Manifold Manifold.FlatTorus

variable {S : Type} [TopologicalSpace S]

/-- A curve of period one as a map of the circle `ℝ / ℤ`. -/
def curveOnCircle (γ : ℝ → S) (q : FlatTorus 1) : S :=
  γ (lift q 0)

omit [TopologicalSpace S] in
/-- The map of the circle on the class of a point of the line. -/
theorem curveOnCircle_proj {γ : ℝ → S} (h : Periodic γ 1) (z : EuclideanSpace ℝ (Fin 1)) :
    curveOnCircle γ (proj z) = γ (z 0) := by
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 (proj_lift (proj z)) 0
  rw [curveOnCircle, show z 0 = lift (proj z) 0 + n * 1 by linarith]
  exact (h.int_mul n (lift (proj z) 0)).symm

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {γ : ℝ → S}

/-- A boundary circle is a smooth map of the circle. -/
theorem contMDiff_curveOnCircle (h : IsPositiveBoundaryCircle o γ) :
    ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (curveOnCircle γ) := fun q => by
  obtain ⟨z, rfl⟩ := proj_surjective q
  refine (isLocalDiffeomorph_proj ∞ z).contMDiffAt_comp_iff.1 ?_
  rw [show curveOnCircle γ ∘ proj = fun z : EuclideanSpace ℝ (Fin 1) => γ (z 0) from
    funext fun z => curveOnCircle_proj h.2.1 z]
  exact h.1.contMDiffAt.comp z
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contMDiff.contMDiffAt

/-- The differential of the map of the circle is the velocity of the curve. -/
theorem mfderiv_curveOnCircle (h : IsPositiveBoundaryCircle o γ) (z v : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡 1) (𝓡∂ 2) (curveOnCircle γ) (proj z) v =
      v 0 • mfderiv 𝓘(ℝ) (𝓡∂ 2) γ (z 0) (1 : ℝ) := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have h1 := mfderiv_comp z ((contMDiff_curveOnCircle h (proj z)).mdifferentiableAt (by simp))
    ((contMDiff_proj ∞ z).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp (I := 𝓡 1) (I' := 𝓘(ℝ)) (I'' := 𝓡∂ 2) z (g := γ) (f := p)
    ((h.1 _).mdifferentiableAt (by simp)) p.differentiableAt.mdifferentiableAt
  rw [mfderiv_proj, show curveOnCircle γ ∘ proj = γ ∘ p from
    funext fun z => curveOnCircle_proj h.2.1 z, h2] at h1
  have h3 := (DFunLike.congr_fun h1 v).symm
  have h4 : mfderiv (𝓡 1) 𝓘(ℝ) p z = p := p.mfderiv_eq
  refine h3.trans ((congrArg (mfderiv 𝓘(ℝ) (𝓡∂ 2) γ (p z)) (show mfderiv (𝓡 1) 𝓘(ℝ) p z v =
    v 0 • (1 : ℝ) from (DFunLike.congr_fun h4 v).trans (mul_one (v 0)).symm)).trans ?_)
  exact map_smul (mfderiv 𝓘(ℝ) (𝓡∂ 2) γ (p z)) (v 0) (1 : ℝ)

/-- A positive basis of the line has a positive coordinate. -/
theorem coordinate_pos {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ
    (EuclideanSpace ℝ (Fin 1))} {q : FlatTorus 1} (hb : b.orientation = (orientation 1).toFun q)
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) : 0 < b i 0 := by
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))
  have h : ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex e.symm).orientation =
      b.orientation := (Basis.orientation_reindex _ _).trans hb.symm
  have h1 : (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation =
      (b.reindex e).orientation := by
    rw [Basis.orientation_reindex, ← h, ← Basis.orientation_reindex]
    congr 1
    ext i
    simp
  rw [Basis.orientation_eq_iff_det_pos, Basis.det_apply, Matrix.det_fin_one] at h1
  have hi : e.symm 0 = i := e.injective (Subsingleton.elim _ _)
  simpa [Basis.toMatrix_apply, hi] using h1

/-- **Copies of the circle are the oriented boundary**, each by the parametrisation of its
boundary circle. -/
theorem isBoundary_of_boundaryCircles [T2Space S] {r : ℕ} {γ : Fin r → ℝ → S}
    (hγ : ∀ j, IsPositiveBoundaryCircle o (γ j))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hU : (⋃ j, range (γ j)) = (𝓡∂ 2).boundary S)
    {P : BordismB.ClosedOrientedManifold 1} {ι : Fin r → C(FlatTorus 1, P.carrier)}
    (hι : ∀ i i' x x', ι i x = ι i' x' → i = i' ∧ x = x') (hιs : ∀ y, ∃ i x, ι i x = y)
    (hιd : ∀ i x, IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ (ι i) x)
    (hιo : ∀ i, (orientation 1).Preserves P.orientation (ι i)) :
    ∃ j : P.carrier → S, ContMDiff (𝓡 1) (𝓡∂ 2) ∞ j ∧ P.orientation.IsBoundary j o ∧
      ∀ i x, j (ι i x) = curveOnCircle (γ i) x := by
  choose ix xx hix using hιs
  let j : P.carrier → S := fun y => curveOnCircle (γ (ix y)) (xx y)
  have hj : ∀ i x, j (ι i x) = curveOnCircle (γ i) x := fun i x => by
    obtain ⟨h1, h2⟩ := hι _ _ _ _ (hix (ι i x))
    show curveOnCircle (γ (ix (ι i x))) (xx (ι i x)) = _
    rw [h1, h2]
  have hjs : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ j := fun y => by
    rw [← hix y]
    refine (hιd (ix y) (xx y)).contMDiffAt_comp_iff.1 ?_
    rw [show j ∘ ι (ix y) = curveOnCircle (γ (ix y)) from funext fun x => hj _ x]
    exact contMDiff_curveOnCircle (hγ _) _
  have hrange : ∀ i, range (curveOnCircle (γ i)) = range (γ i) := fun i => by
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨proj (EuclideanSpace.single 0 t), by rw [curveOnCircle_proj (hγ i).2.1]; simp⟩
  have hinj : Injective j := fun y y' h => by
    have hmem : ∀ y, j y ∈ range (γ (ix y)) := fun y => hrange (ix y) ▸ mem_range_self (xx y)
    have h1 : ix y = ix y' := by
      by_contra hne
      exact (hd hne).ne_of_mem (hmem y) (hmem y') h
    have h2 : xx y = xx y' := by
      have h3 : γ (ix y) (lift (xx y) 0) = γ (ix y) (lift (xx y') 0) := by
        have h4 : curveOnCircle (γ (ix y)) (xx y) = curveOnCircle (γ (ix y')) (xx y') := h
        rwa [← h1] at h4
      obtain ⟨n, hn⟩ := (hγ (ix y)).exists_int_of_eq h3.symm
      rw [← proj_lift (xx y), ← proj_lift (xx y'), proj_eq_proj_iff]
      intro i
      rw [Subsingleton.elim i 0]
      exact ⟨n, hn⟩
    rw [← hix y, ← hix y', h1, h2]
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin 1)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    simp
  refine ⟨j, hjs, Manifold.Orientation.IsBoundary.of_forall_exists_basis (hjs.of_le (by simp))
    (hjs.continuous.isClosedEmbedding hinj).isEmbedding ?_ hfr (fun y b hb => ?_)
    fun h0 => absurd h0 (by simp), hj⟩
  · rw [← hU]
    ext w
    simp only [mem_iUnion, ← hrange]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨ix y, mem_range_self _⟩
    · rintro ⟨i, x, rfl⟩
      exact ⟨ι i x, hj i x⟩
  obtain ⟨i, x, rfl⟩ : ∃ i x, ι i x = y := ⟨_, _, hix y⟩
  obtain ⟨z, rfl⟩ := proj_surjective x
  obtain ⟨A, hA, hAo⟩ := hιo i (proj z)
  let A' : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) := A
  let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) := b
  let b' := b₀.map A'.symm
  have hb' : b'.orientation = (orientation 1).toFun (proj z) := by
    refine (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) A').injective ?_
    rw [← Basis.orientation_map, show b'.map A' = b₀ from by ext i; simp [b']]
    exact hb.trans (hAo.symm.trans (Manifold.Orientation.reindex_finCongr_self _ _))
  have hbj : ∀ k, mfderiv (𝓡 1) (𝓡∂ 2) j (ι i (proj z)) (b k) =
      b' k 0 • mfderiv 𝓘(ℝ) (𝓡∂ 2) (γ i) (z 0) (1 : ℝ) := fun k => by
    have h1 := mfderiv_comp (proj z) ((hjs _).mdifferentiableAt (by simp))
      ((hιd i (proj z)).contMDiffAt.mdifferentiableAt (by simp))
    rw [show j ∘ ι i = curveOnCircle (γ i) from funext fun x => hj i x] at h1
    refine Eq.trans ?_ ((DFunLike.congr_fun h1 (b' k)).symm.trans
      (mfderiv_curveOnCircle (hγ i) z (b' k)))
    refine congrArg (mfderiv (𝓡 1) (𝓡∂ 2) j (ι i (proj z))) ?_
    refine Eq.trans ?_ (hA (b' k))
    exact (A'.apply_symm_apply (b₀ k)).symm
  have key : ∀ p : S, γ i (z 0) = p → ∃ c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (TangentSpace (𝓡∂ 2) p), c.orientation = o.toFun p ∧
        IsOutwardPointing (𝓡∂ 2) p (c (Fin.cast hfr 0)) ∧ ∀ k, c (Fin.cast hfr k.succ) =
          b' k 0 • @id (EuclideanSpace ℝ (Fin 2)) (mfderiv 𝓘(ℝ) (𝓡∂ 2) (γ i) (z 0) (1 : ℝ)) := by
    rintro _ rfl
    obtain ⟨e, he0, he1, heo⟩ := (hγ i).2.2.2.2.2 (z 0)
    let k₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))) := ⟨0, by simp⟩
    let u : ℝˣ := Units.mk0 (b' k₀ 0) (coordinate_pos hb' k₀).ne'
    let i₁ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨1, by simp⟩
    refine ⟨e.unitsSMul (update 1 i₁ u), ?_, ?_, fun k => ?_⟩
    · rw [← heo, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_unitsSMul_self]
      refine Finset.prod_pos fun k _ => ?_
      rcases eq_or_ne k i₁ with rfl | hk
      · rw [update_self]
        exact coordinate_pos hb' k₀
      · rw [update_of_ne hk]
        exact one_pos
    · rw [Basis.unitsSMul_apply, update_of_ne (by simp [i₁, Fin.ext_iff]), Pi.one_apply, one_smul]
      exact he0
    · have hk : k = k₀ := Fin.ext (by have := k.2; simp at this; simp [k₀, this])
      subst hk
      rw [show Fin.cast hfr k₀.succ = i₁ from rfl, Basis.unitsSMul_apply, update_self, he1]
      rfl
  obtain ⟨c, hc, hc0, hck⟩ := key (j (ι i (proj z))) (by rw [hj, curveOnCircle_proj (hγ i).2.1])
  exact ⟨c, hc, hc0, fun k => (hck k).trans (hbj k).symm⟩

/-- **The boundary circles bound a fundamental cycle**, each run through once. -/
theorem exists_isFundamentalCycle_boundary_eq_sum [T2Space S] [CompactSpace S] {r : ℕ}
    {γ : Fin r → ℝ → S} (hγ : ∀ j, IsPositiveBoundaryCircle o (γ j))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hU : (⋃ j, range (γ j)) = (𝓡∂ 2).boundary S) (l : ∀ j, Path (γ j 0) (γ j 0))
    (hl : ∀ j (t : unitInterval), l j t = γ j t) :
    ∃ w : singularChain S 2, IsFundamentalCycle o w ∧
      singularChainBoundary S 2 w = ∑ j, Finsupp.single (Hurewicz.pathSimplex (l j)) 1 := by
  obtain ⟨P, ι, -, hzs, hιi, hιs, hιd, hιo, -⟩ :=
    Knot.CassonGordon.exists_copies ⟨FlatTorus 1, orientation 1⟩ r
  obtain ⟨j, hjs, hbd, hj⟩ := isBoundary_of_boundaryCircles hγ hd hU hιi hιs hιd hιo
  obtain ⟨zP, hzP⟩ := P.exists_isFundamentalCycle
  obtain ⟨w, hw, hdw⟩ := (hbd.exists_bordism_fundamentalCycle hjs).1 zP hzP
  obtain ⟨zs, hzs', rfl⟩ := hzs zP hzP
  choose v hv using fun i => IsFundamentalCycle.exists_boundary_eq_sub (hzs' i)
    (isFundamentalCycle_cubeCycle 0)
  let g : Fin r → C(FlatTorus 1, S) := fun i => (⟨j, hjs.continuous⟩ : C(P.carrier, S)).comp (ι i)
  refine ⟨w + ∑ i, singularChainPush 2 (g i) (v i), hw.add_of_mem_boundary ?_, ?_⟩
  · refine Submodule.sum_mem _ fun i _ =>
      singularChainPush_mem_singularChainsIn_of_forall _ _ (fun x => ?_) _
    exact hbd.2.2.1 ▸ mem_range_self (ι i x)
  · rw [map_add, hdw, map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [singularChainBoundary_singularChainPush, hv, map_sub, ← singularChainPush_comp,
      show (⟨j, hjs.continuous⟩ : C(P.carrier, S)).comp (ι i) = g i from rfl, add_sub_cancel]
    refine (congrArg _ cubeCycle_one_eq_single).trans ((singularChainPush_single_ofMap _ _ _).trans
      (congrArg (Finsupp.single · 1) (congrArg _ (ContinuousMap.ext fun t => ?_))))
    have ht : ofCircle ((t.1 1 : ℝ) : UnitAddCircle) = proj (EuclideanSpace.single 0 (t.1 1)) := by
      funext k
      rw [Subsingleton.elim k 0]
      exact congrArg ((↑) : ℝ → UnitAddCircle)
        (show t.1 1 = EuclideanSpace.single (0 : Fin 1) (t.1 1) 0 by simp)
    show j (ι i (ofCircle ((t.1 1 : ℝ) : UnitAddCircle))) = l i (stdSimplexHomeomorphUnitInterval t)
    rw [hj, ht, curveOnCircle_proj (hγ i).2.1, hl]
    simp

end FurtherNotions
