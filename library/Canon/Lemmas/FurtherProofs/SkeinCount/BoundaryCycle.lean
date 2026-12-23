/-
The boundary of the fundamental cycle of a Riemann surface with boundary.
-/
import Canon.Lemmas.FurtherTheory.Lasagna.BoundaryClass
import Canon.Lemmas.Knot.CurveLoop
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLoop
import Canon.Lemmas.FurtherProofs.SkeinCount.CurveClass

/-!
# The boundary of a fundamental cycle

Let curves run once along the boundary circles of a compact Riemann surface, with the surface on
their left.  Then some fundamental cycle of the surface has the sum of these curves for boundary,
and the boundary of the class of a map of the surface is the sum of their images.

## Main results

* `SkeinCount.exists_boundary_eq_sum_loopChain`: the boundary of a fundamental cycle.
* `SkeinCount.HasClass.boundary_eq_sum`: the boundary of the class of a curve.
-/

open AlgebraicTopology Function Module Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- A curve in the boundary with the surface on its left has the boundary orientation. -/
theorem preservesAt_of_speed_pos {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
    {o : Manifold.Orientation (𝓡 1) N} {b : N → S}
    (hb : o.IsBoundary b (BorderedRiemannSurface.orientation S)) {γ : EuclideanSpace ℝ (Fin 1) → N}
    {x : EuclideanSpace ℝ (Fin 1)} {a : ℝ} (ha : 0 < a)
    (hv : mfderiv (𝓡 1) (𝓡∂ 2) b (γ x) (mfderiv (𝓡 1) (𝓡 1) γ x
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) =
        a • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :
    (Manifold.Orientation.euclidean 1).PreservesAt o γ x := by
  obtain ⟨-, -, hrange, -, hfin, hor⟩ := hb
  have hbd : (𝓡∂ 2).IsBoundaryPoint (b (γ x)) :=
    show b (γ x) ∈ (𝓡∂ 2).boundary S from hrange ▸ mem_range_self (γ x)
  have hu : ∀ i : Fin 2, IsUnit (![-1, a] i) := fun i => by
    fin_cases i
    exacts [isUnit_neg_one, ha.ne'.isUnit]
  let c := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.isUnitSMul hu
  have hc0 : c 0 = -EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
    (Basis.isUnitSMul_apply hu 0).trans (by simp)
  have hc1 : c 1 = a • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    (Basis.isUnitSMul_apply hu 1).trans (by simp)
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (Equiv.swap 0 1)
  have hB : planeBasis = B.reindex (finCongr finrank_euclideanSpace_fin.symm) :=
    Basis.eq_of_apply_eq fun i => by simp [planeBasis, B]
  have hc : (c.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      planeBasis.orientation := by
    rw [hB, Basis.orientation_reindex, Basis.orientation_reindex,
      (Basis.orientation_eq_iff_det_pos B c).2 ?_]
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply, hc0, hc1, B, ha]
  -- the tangent vector of the curve as a basis
  have f1 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have : Unique (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) := (finCongr f1).unique
  let v : EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡 1) (𝓡 1) γ x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hv0 : v ≠ 0 := fun h => c.ne_zero 1 (hc1.trans (hv.symm.trans ((congrArg _ h).trans
    (map_zero _))))
  let bN₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    basisOfLinearIndependentOfCardEqFinrank (b := fun _ => v) (linearIndependent_unique_iff.2 hv0)
      (Fintype.card_fin _)
  let bN : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡 1) (γ x)) := bN₀
  have hbN : ⇑bN = fun _ => v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have h0 : c.reindex (finCongr finrank_euclideanSpace_fin.symm) (Fin.cast hfin 0) =
      -EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    rw [Basis.reindex_apply, ← hc0]
    exact congrArg c (Fin.ext rfl)
  have h1 : ∀ k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))),
      c.reindex (finCongr finrank_euclideanSpace_fin.symm) (Fin.cast hfin k.succ) =
        a • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := fun k => by
    rw [Basis.reindex_apply, ← hc1]
    exact congrArg c (Fin.ext (by simp [Unique.eq_default k]))
  have hout : Manifold.IsOutwardPointing (𝓡∂ 2) (b (γ x))
      (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
    (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hbd, by simp⟩
  have hiff := hor (γ x) bN (c.reindex (finCongr finrank_euclideanSpace_fin.symm)) (h0 ▸ hout)
    fun k => (h1 k).trans (hv.symm.trans (congrArg _ (congrFun hbN k).symm))
  let bE : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex (finCongr f1.symm)
  refine Manifold.Orientation.preservesAt_of_basis rfl
    (bE : Basis _ ℝ (TangentSpace (𝓡 1) x)) (Basis.orientation_reindex _ _) bN (hiff.2 hc)
    fun k => ?_
  rw [hbN]
  have hk : bE k = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    simp only [bE, Basis.reindex_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rw [Subsingleton.elim ((finCongr f1.symm).symm k) 0]
  exact congrArg (mfderiv (𝓡 1) (𝓡 1) γ x) hk

/-- **The boundary of a fundamental cycle.**  If the curves `γ` run once along the boundary circles
with the surface on their left, then some fundamental cycle has their sum for boundary. -/
theorem exists_boundary_eq_sum_loopChain [CompactSpace S] {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) ∧ Periodic (γ j) 1)
    (hb : ∀ j t, γ j t ∈ (𝓡∂ 2).boundary S ∧ 0 < BorderedRiemannSurface.boundarySpeed (γ j) univ t)
    (hu : ∀ p ∈ (𝓡∂ 2).boundary S, ∃! q : Fin n × ℝ, q.2 ∈ Ico 0 1 ∧ γ q.1 q.2 = p) :
    ∃ c : Fin n → C(Circle, (𝓡∂ 2).boundary S),
      (∀ j t, (c j (Circle.exp (2 * Real.pi * t)) : S) = γ j t) ∧
      ∃ z, Manifold.IsFundamentalCycle (BorderedRiemannSurface.orientation S) z ∧
        singularChainBoundary S 2 z =
          singularChainPush 1 ⟨Subtype.val, continuous_subtype_val⟩ (∑ j, loopChain (c j)) := by
  -- the oriented boundary
  have : IsManifold (𝓡∂ 2) ∞ S := inferInstance
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 S
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S) := Manifold.BoundaryChart.isManifold_boundary 2 S
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 2 S
  obtain ⟨oY, hoY⟩ := Manifold.Orientation.exists_isBoundary_subtypeVal (m := 1) hcs
    (BorderedRiemannSurface.orientation S)
  have : CompactSpace ((𝓡∂ 2).boundary S) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S) (n := ∞) (by simp)).isCompact
  have hval : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (Subtype.val : (𝓡∂ 2).boundary S → S) :=
    Manifold.BoundaryChart.contMDiff_subtypeVal (n := 2) _ hcs
  -- the curves
  have hp : ∀ j, Periodic (fun t => (⟨γ j (t / (2 * Real.pi)), (hb j _).1⟩ : (𝓡∂ 2).boundary S))
      (2 * Real.pi) := fun j t => Subtype.ext (by
    show γ j ((t + 2 * Real.pi) / (2 * Real.pi)) = γ j (t / (2 * Real.pi))
    rw [add_div, div_self Real.two_pi_pos.ne']
    exact (hγ j).2 _)
  let c : Fin n → C(Circle, (𝓡∂ 2).boundary S) := fun j => Knot.curveLoop _
    (((hγ j).1.continuous.comp (continuous_id.div_const _)).subtype_mk _) (hp j)
  have hc : ∀ j t, (c j (Circle.exp (2 * Real.pi * t)) : S) = γ j t := fun j t =>
    (congrArg Subtype.val (Knot.curveLoop_exp _ _ _ _)).trans
      (congrArg (γ j) (mul_div_cancel_left₀ _ Real.two_pi_pos.ne'))
  let κ : Fin n → C(Manifold.FlatTorus 1, (𝓡∂ 2).boundary S) := fun j =>
    (c j).comp Manifold.FlatTorus.toUnitCircle
  have hκ : ∀ j x, (κ j (Manifold.FlatTorus.proj x) : S) = γ j (x 0) := fun j x => by
    rw [← hc, ← Manifold.FlatTorus.toUnitCircle_proj]
    rfl
  let ℓ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hκp : ∀ j, (Subtype.val ∘ κ j) ∘ Manifold.FlatTorus.proj = γ j ∘ ℓ := fun j => funext (hκ j)
  have hκs : ∀ j, ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (Subtype.val ∘ κ j) := fun j =>
    Manifold.FlatTorus.contMDiff_of_comp_proj (hκp j ▸ (hγ j).1.comp ℓ.contDiff.contMDiff)
  have hκm : ∀ j q, MDifferentiableAt (𝓡 1) (𝓡 1) (κ j) q := fun j q =>
    (Manifold.mdifferentiableAt_of_comp_eventuallyEq (Φ := κ j)
      (j' := (Subtype.val : (𝓡∂ 2).boundary S → S)) (κ j).continuous.continuousAt
      ((hval _).mdifferentiableAt (by simp)) ((hκs j q).mdifferentiableAt (by simp))
      (hoY.2.2.2.1 _) (Filter.Eventually.of_forall fun _ => rfl)).1
  have hκd : ∀ j q, MDifferentiableAt (𝓡 1) (𝓡 1) (κ j) q ∧
      (Manifold.FlatTorus.orientation 1).PreservesAt oY (κ j) q := fun j q => by
    refine ⟨hκm j q, ?_⟩
    obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective q
    have hpr : MDifferentiableAt (𝓡 1) (𝓡 1)
        (Manifold.FlatTorus.proj : EuclideanSpace ℝ (Fin 1) → Manifold.FlatTorus 1) x :=
      (Manifold.FlatTorus.isLocalDiffeomorph_proj ∞ x).mdifferentiableAt (by simp)
    refine (Manifold.FlatTorus.preserves_proj 1 x).of_comp_right
      (preservesAt_of_speed_pos hoY (hb j (ℓ x)).2 ?_) (hκm j _) hpr
    have h1 : MDifferentiableAt (𝓡 1) (𝓡 1) (κ j ∘ Manifold.FlatTorus.proj) x :=
      (hκm j _).comp x hpr
    have h2 := congrArg (fun T => T (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
      (mfderiv_comp (g := (Subtype.val : (𝓡∂ 2).boundary S → S)) x
        ((hval _).mdifferentiableAt (by simp)) h1)
    have h3 := congrArg (fun T => T (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
      (mfderiv_comp (I := 𝓡 1) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓡∂ 2) (g := γ j) (f := ℓ) x
        (((hγ j).1 _).mdifferentiableAt (by simp)) ℓ.mdifferentiableAt)
    have h4 : (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) ℓ x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) : ℝ) = 1 := by
      rw [ℓ.mfderiv_eq]
      show (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1
      rw [PiLp.single_apply, if_pos rfl]
    refine h2.symm.trans ((congrArg (fun f : EuclideanSpace ℝ (Fin 1) → S =>
      (mfderiv (𝓡 1) (𝓡∂ 2) f x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :
        EuclideanSpace ℝ (Fin 2))) (hκp j)).trans (h3.trans ?_))
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) (ℓ x)) h4).trans
      (mfderiv_eq_boundarySpeed_smul (((hγ j).1 _).mdifferentiableAt (by simp)) (hb j _).1)
  have hκi : ∀ i j s t, κ i s = κ j t → i = j ∧ s = t := fun i j s t h => by
    obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective s
    obtain ⟨y, rfl⟩ := Manifold.FlatTorus.proj_surjective t
    have hf : ∀ (k : Fin n) (r : ℝ), γ k (Int.fract r) = γ k r := fun k r => by
      have := (hγ k).2.int_mul ⌊r⌋ (Int.fract r)
      rwa [mul_one, Int.fract_add_floor, eq_comm] at this
    have h1 := congrArg Subtype.val h
    rw [hκ, hκ] at h1
    have h2 := (hu _ (hb i (x 0)).1).unique (y₁ := (i, Int.fract (x 0)))
      (y₂ := (j, Int.fract (y 0))) ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hf _ _⟩
      ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (hf _ _).trans h1.symm⟩
    obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 (congrArg Prod.snd h2)
    refine ⟨congrArg Prod.fst h2, Manifold.FlatTorus.injective_toUnitCircle ?_⟩
    rw [Manifold.FlatTorus.toUnitCircle_proj, Manifold.FlatTorus.toUnitCircle_proj,
      Circle.exp_eq_exp]
    exact ⟨m, by linear_combination 2 * Real.pi * hm⟩
  have hκr : ⋃ i, range (κ i) = univ := eq_univ_of_forall fun y => by
    obtain ⟨⟨j, t⟩, ⟨-, ht⟩, -⟩ := hu y y.2
    refine mem_iUnion.2 ⟨j, Manifold.FlatTorus.proj (EuclideanSpace.single (0 : Fin 1) t),
      Subtype.ext ?_⟩
    rw [hκ, PiLp.single_apply, if_pos rfl]
    exact ht
  -- a fundamental cycle of the boundary bounds one of the surface
  obtain ⟨u, hu⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace oY (n := 1)
    finrank_euclideanSpace_fin
  obtain ⟨w, hw, hbw⟩ := (hoY.exists_bordism_fundamentalCycle hval).1 u hu
  obtain ⟨e, -, hbe⟩ := Manifold.IsFundamentalCycle.exists_boundary_eq_sum_push_sub isClosed_univ
    isClosed_empty (disjoint_empty _) (union_empty _)
    (Manifold.FlatTorus.isFundamentalCycle_cubeCycle 0) hκd hκi hκr (a := u) (b := 0)
    (by simp [mem_singularChainsIn_iff]) (Submodule.zero_mem _) (by rwa [add_zero])
  refine ⟨c, hc, w + singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ e, ?_, ?_⟩
  · refine hw.add_of_mem_boundary (singularChainPush_mem_singularChainsIn (S := univ) _
      (⟨Subtype.val, continuous_subtype_val⟩ : C((𝓡∂ 2).boundary S, S)) (fun y _ => y.2) ?_)
    simp [mem_singularChainsIn_iff]
  · rw [map_add, singularChainBoundary_singularChainPush, hbw, ← map_add]
    refine congrArg _ ((congrArg (u + ·) hbe).trans ((add_sub_cancel _ _).trans
      (Finset.sum_congr rfl fun i _ => Manifold.FlatTorus.push_cubeCycle_one _)))

/-- **The boundary of the class of a curve** is the sum of the classes of its boundary curves. -/
theorem HasClass.boundary_eq_sum [CompactSpace S] {X : Type} [TopologicalSpace X] {L : Set X}
    {f : S → X} {A : relativeHomology ℤ (univ : Set X) L (subset_univ L) 2} (h : HasClass L f A)
    {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) ∧ Periodic (γ j) 1)
    (hb : ∀ j t, γ j t ∈ (𝓡∂ 2).boundary S ∧ 0 < BorderedRiemannSurface.boundarySpeed (γ j) univ t)
    (hu : ∀ p ∈ (𝓡∂ 2).boundary S, ∃! q : Fin n × ℝ, q.2 ∈ Ico 0 1 ∧ γ q.1 q.2 = p) :
    ∃ c : Fin n → C(Circle, L),
      (∀ j t, (c j (Circle.exp (2 * Real.pi * t)) : X) = f (γ j t)) ∧
      (relativeHomology.boundary ℤ univ L (subset_univ L) 1).hom A =
        ∑ j, cycleClass ℤ (singularChainComplexB ℤ L) 1
          ((singularChainLinearEquivFinsupp ℤ L 1).symm (loopChain (c j))) := by
  obtain ⟨hf, hL, -⟩ := hasClass_iff.1 h
  obtain ⟨c, hc, z, hz, hbz⟩ := exists_boundary_eq_sum_loopChain hγ hb hu
  obtain rfl : A = relChainClass L 2 (singularChainPush 2 ⟨f, hf⟩ z) :=
    (existsUnique_hasClass hf hL).unique h (hasClass_iff.2 ⟨hf, hL, z, hz, rfl⟩)
  let v : C((𝓡∂ 2).boundary S, L) := ⟨fun p => ⟨f p, hL p.2⟩, by fun_prop⟩
  have hb' : singularChainBoundary X 2 (singularChainPush 2 ⟨f, hf⟩ z) =
      singularChainPush 1 ⟨Subtype.val, continuous_subtype_val⟩
        (∑ j, loopChain (v.comp (c j))) := by
    rw [singularChainBoundary_singularChainPush, hbz, ← singularChainPush_comp, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (lmapDomain_loopChain _ _).trans (lmapDomain_loopChain
      (⟨Subtype.val, continuous_subtype_val⟩ : C(L, X)) (v.comp (c j))).symm
  refine ⟨fun j => v.comp (c j), fun j t => congrArg f (hc j t), ?_⟩
  rw [boundary_relChainClass hb', map_sum]
  exact cycleClass_sum ℤ 1 _ _ fun j _ =>
    isCycle_singularChainLinearEquivFinsupp_symm _ (singularChainBoundary_loopChain _)

end SkeinCount
