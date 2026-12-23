import Canon.Knot.Peripheral
import Canon.Lemmas.CassonGordon.ZeroSurgery.Homology
import Canon.Lemmas.CassonGordon.ZeroSurgery.ParallelClass

/-!
# The curve beside the core of a zero-framed tube

A zero-framed tube around the lift of a knot to a cyclic branched cover has curves
`u ↦ ν (u, c)` beside its core, at the heights `c` between zero and one.  They represent the
official longitude `Knot.IsTube.longitude` of the closed tube of radius `c`.

## Main results

* `isTube_closedTube`: the part of the tube up to the height `c` is a tube of the lift.
* `longitude_eq_sideLoop`: its longitude is the class of the curve at the height `c`.
-/

open AlgebraicTopology Set Metric Topology SingularHomology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.CassonGordon

open Knot Knot.IsZeroSurgeryOfLift

variable {n : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞}

/-- The part of a tube up to the height `c`, parametrised by the closed solid torus. -/
def closedTube (ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞)
    (c : Ioo (0 : ℝ) 1) (q : Circle × closedBall (0 : ℂ) 1) : M :=
  ν (q.1, (c : ℝ) • (q.2 : ℂ))

/-- The part of a zero-framed tube up to the height `c` is a tube of the lift of the knot. -/
theorem isTube_closedTube (h : IsSmoothCyclicBranchedCover n K o p) (hν : IsZeroFramedTube K o p ν)
    (c : Ioo (0 : ℝ) 1) : IsTube (p ⁻¹' K.carrier) (closedTube ν c) := by
  have hc : (c : ℝ) ≠ 0 := c.2.1.ne'
  have hmem : ∀ q : Circle × closedBall (0 : ℂ) 1, (q.1, (c : ℝ) • (q.2 : ℂ)) ∈ ν.source :=
    fun q => hν.1.symm.subset ⟨mem_univ _, by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg c.2.1.le]
      have := mem_closedBall_zero_iff.1 q.2.2
      nlinarith [c.2.1, c.2.2, norm_nonneg (q.2 : ℂ)]⟩
  have hcore : closedTube ν c '' {q | (q.2 : ℂ) = 0} = p ⁻¹' K.carrier := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨⟨z, w⟩, hw, rfl⟩
      have hw' : (w : ℂ) = 0 := hw
      rw [closedTube, hw', smul_zero, ← Circle.exp_arg z, mem_preimage, hν.2.1, K.carrier_fin_one]
      exact mem_range_self _
    · obtain ⟨⟨z, w⟩, rfl⟩ := hν.mem_range_openTube h x (not_not.2 hx)
      have hw : w = 0 := by
        by_contra hw
        exact (hν.openTube_mem_iff (z, w)).2 hw hx
      refine ⟨(z, ⟨0, mem_closedBall_self zero_le_one⟩), rfl, ?_⟩
      subst hw
      refine congrArg (fun w => ν (z, w)) ((smul_zero _).trans ?_)
      exact OpenPartialHomeomorph.univUnitBall_apply_zero.symm
  refine ⟨?_, hcore, mem_nhdsSet_iff_exists.2 ⟨ν '' (univ ×ˢ ball (0 : ℂ) c), ?_, ?_, ?_⟩⟩
  · exact ν.toOpenPartialHomeomorph.isOpenEmbedding_restrict.isEmbedding.comp
      ((IsEmbedding.id.prodMap ((Homeomorph.smulOfNeZero (c : ℝ) hc).isEmbedding.comp
        IsEmbedding.subtypeVal)).codRestrict ν.source hmem)
  · exact ν.toOpenPartialHomeomorph.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_ball)
      (hν.1.symm.subset.trans' (prod_mono subset_rfl (ball_subset_ball c.2.2.le)))
  · rw [← hcore]
    rintro _ ⟨⟨z, w⟩, hw, rfl⟩
    refine ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩
    have hw' : (w : ℂ) = 0 := hw
    simp [hw', c.2.1]
  · rintro _ ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    refine ⟨(z, ⟨(c : ℝ)⁻¹ • w, ?_⟩), ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg c.2.1.le,
        inv_mul_le_iff₀ c.2.1, mul_one]
      exact (mem_ball_zero_iff.1 hw).le
    · exact congrArg (fun w => ν (z, w)) (smul_inv_smul₀ hc w)

/-- A closed curve carries the class of the circle to the class of each loop that runs once along
the curve. -/
theorem mapOfEq_circleClass {X : Type} [TopologicalSpace X] (γ : C(Circle, X)) {x : X}
    (hx : γ 1 = x) (ℓ : Path x x) (hℓ : ∀ t, ℓ t = γ (Circle.exp (2 * Real.pi * t))) :
    FundamentalGroup.mapOfEq γ hx (FundamentalGroup.circleClass (ContinuousMap.id Circle)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) := by
  subst hx
  rw [show ℓ = FundamentalGroup.circleLoop γ from Path.ext (funext hℓ)]
  exact (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)

/-- The curve beside the core at the height `c`, as a loop on the boundary torus of the part of the
tube up to this height. -/
def sideLoop (h : IsSmoothCyclicBranchedCover n K o p) (hν : IsZeroFramedTube K o p ν)
    (c : Ioo (0 : ℝ) 1) : Path ((isTube_closedTube h hν c).boundaryTorus 1)
      ((isTube_closedTube h hν c).boundaryTorus 1) where
  toFun t := hν.sideCurve c (Circle.exp (2 * Real.pi * t))
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by
    simp [IsZeroFramedTube.sideCurve, IsTube.boundaryTorus, closedTube, torusInclusion])
  target' := Subtype.ext (by
    simp [IsZeroFramedTube.sideCurve, IsTube.boundaryTorus, closedTube, torusInclusion])

/-- The first homology class of a loop that runs once along a closed curve. -/
theorem loopClass_fromPath {X : Type} [TopologicalSpace X] (γ : C(Circle, X)) {x : X}
    (ℓ : Path x x) (hℓ : ∀ t, ℓ t = γ (Circle.exp (2 * Real.pi * t))) :
    Hurewicz.loopClass (coeffEquiv.{0} ℤ) x
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ))) =
      integralH1.map γ integralH1.circleGenerator := by
  have hx : γ 1 = x := by simpa using (hℓ 0).symm
  rw [← mapOfEq_circleClass γ hx ℓ hℓ]
  exact _root_.CassonGordon.loopClass_mapOfEq γ hx _

/-- The curve beside the core of a zero-framed tube at the height `c` represents the official
longitude of the part of the tube up to this height. -/
theorem longitude_eq_sideLoop (h : IsSmoothCyclicBranchedCover n K o p)
    (hν : IsZeroFramedTube K o p ν) (c : Ioo (0 : ℝ) 1) :
    (isTube_closedTube h hν c).longitude 1 =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (sideLoop h hν c)) := by
  have := h.pathConnectedSpace_preimage_compl
  set hT := isTube_closedTube h hν c
  have hpar : hT.parallel 1 =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (sideLoop h hν c)) := by
    refine congrArg (fun ℓ => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ))
      (Path.ext (funext fun t => Subtype.ext ?_) :
        (torusParallelLoop 1).map hT.boundaryTorus.continuous = sideLoop h hν c)
    change ν (1 * Circle.exp (2 * Real.pi * t), (c : ℝ) • ((1 : Circle) : ℂ)) =
      ν (Circle.exp (2 * Real.pi * t), ((c : ℝ) : ℂ))
    simp
  have hzero : Hurewicz.loopClass (coeffEquiv.{0} ℤ) _ (Additive.ofMul (hT.parallel 1)) = 0 := by
    rw [hpar, loopClass_fromPath (hν.sideCurve c) _ fun _ => rfl, ← hν.chainClass_parallel_eq_zero,
      hν.parallelCurve_eq, integralH1.map_eq_of_homotopic (hν.homotopic_sideCurve _ _)]
  obtain ⟨δ, hδ, -⟩ := h.exists_degree (_root_.CassonGordon.isOpenEmbedding_squeezedTube _ hν.1)
    hν.openTube_mem_iff hν.chainClass_parallel_eq_zero
  have hmer : δ (Hurewicz.loopClass (coeffEquiv.{0} ℤ) _ (Additive.ofMul (hT.meridian 1))) = 1 := by
    refine Eq.trans (congrArg δ ?_) hδ
    rw [hν.meridianCurve_eq, ← integralH1.map_eq_of_homotopic (hν.homotopic_roundCurve c _)]
    refine loopClass_fromPath (hν.roundCurve c)
      ((torusMeridianLoop 1).map hT.boundaryTorus.continuous) fun t => Subtype.ext ?_
    change ν (1, (c : ℝ) • ((1 * Circle.exp (2 * Real.pi * t) : Circle) : ℂ)) =
      ν (1, (c : ℝ) • (Circle.exp (2 * Real.pi * t) : ℂ))
    simp
  have hof : ∀ m : ℤ, Abelianization.of (hT.parallel 1 * hT.meridian 1 ^ m) = 1 ↔ m = 0 := by
    intro m
    have hm : Hurewicz.loopClass (coeffEquiv.{0} ℤ) _
        (Additive.ofMul (hT.parallel 1 * hT.meridian 1 ^ m)) =
        m • Hurewicz.loopClass (coeffEquiv.{0} ℤ) _ (Additive.ofMul (hT.meridian 1)) := by
      rw [ofMul_mul, ofMul_zpow, map_add, map_zsmul, hzero, zero_add]
    rw [← MonoidHom.mem_ker, Abelianization.ker_of,
      ← Hurewicz.loopClass_eq_zero_iff (coeffEquiv.{0} ℤ), hm]
    refine ⟨fun h0 => ?_, fun h0 => by rw [h0, zero_smul]⟩
    have := congrArg δ h0
    rwa [map_zsmul, hmer, map_zero, smul_eq_mul, mul_one] at this
  have hex : ∃! m : ℤ, Abelianization.of (hT.parallel 1 * hT.meridian 1 ^ m) = 1 :=
    ⟨0, (hof 0).2 rfl, fun m hm => (hof m).1 hm⟩
  rw [IsTube.longitude, dif_pos hex, (hof _).1 (Classical.choose_spec hex.exists), zpow_zero,
    mul_one, hpar]

end Published2.Links.CassonGordon
