/-
Homeomorphic frontiers of two outward domains correspond smoothly along the flows.
-/
import Canon.Lemmas.HandleCalculus.Flow.Domain
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.RegularLevelTube.LevelSet
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Matching the frontiers of outward domains

The frontier of an outward domain in a 4-manifold is the zero set of the time of exit, a smooth
3-manifold onto which the crossed orbits project smoothly.  As homeomorphic 3-manifolds are
diffeomorphic, homeomorphic frontiers of two domains are matched by maps that are smooth on the
crossed orbits, constant along them, and inverse to each other on the frontiers.

## Main results

* `HandleCalculus.IsOutwardDomain.mem_exitReach_of_mem_frontier`.
* `HandleCalculus.exists_frontierMatching`: the matching maps.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

namespace IsOutwardDomain

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {φ : ℝ → M → M} {D : Set M} {x : M}
  (hc : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => φ p.1 p.2)
  (h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
  (hD : IsOutwardDomain I φ D)

include hc h0 hadd hD in
/-- The orbit of a point of the frontier crosses the domain, and leaves it at the time zero. -/
theorem mem_exitReach_of_mem_frontier (hx : x ∈ frontier D) :
    x ∈ exitReach φ D ∧ exitTime φ D x = 0 := by
  have hxD : x ∈ D := hD.isClosed.frontier_subset hx
  obtain ⟨t, ht⟩ := ((hD.eventually_cross hc h0 hxD).2 hx).exists
  have hR : x ∈ exitReach φ D := ⟨⟨0, by rwa [h0]⟩, t, ht⟩
  obtain ⟨h1, h2⟩ := hD.mem_iff_nonneg hc h0 hadd hR
  exact ⟨hR, le_antisymm (not_lt.1 fun h => hx.2 (h2.2 h)) (h1.1 hxD)⟩

include hc h0 hadd hD in
/-- At the time of exit an orbit is on the frontier. -/
theorem flow_exitTime_mem_frontier (hx : x ∈ exitReach φ D) :
    φ (exitTime φ D x) x ∈ frontier D :=
  ⟨subset_closure ((hD.mem_iff hc h0 hadd hx).1.2 le_rfl),
    fun h => lt_irrefl _ ((hD.mem_iff hc h0 hadd hx).2.1 h)⟩

end IsOutwardDomain

/-- A map into an open subset is smooth as soon as it is smooth into the manifold. -/
private theorem contMDiff_opens_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H' P] {U : TopologicalSpace.Opens M} {f : P → U}
    (h : ContMDiff J I ∞ fun z => (f z : M)) : ContMDiff J I ∞ f := by
  have hf : Continuous f := h.continuous.subtype_mk fun z => (f z).2
  intro z
  have hi := Manifold.isLocalDiffeomorph_subtype_val (I := I) (n := ∞) U (f z)
  refine (ContMDiffAt.comp z hi.localInverse_contMDiffAt (h z)).congr_of_eventuallyEq ?_
  exact (hi.localInverse_eventuallyEq_left.comp_tendsto hf.continuousAt).mono fun w hw => hw.symm

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {φ : ℝ → M → M} {W : Set M}

/-- The time of exit cuts the frontier out of the crossed orbits as a regular zero set. -/
private theorem isRegularZeroSet_exitTime
    (hc : ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ fun p : ℝ × M => φ p.1 p.2)
    (h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (hW : IsOutwardDomain (𝓡 4) φ W) {R : TopologicalSpace.Opens M}
    (hR : (R : Set M) = exitReach φ W) :
    Manifold.IsRegularZeroSet (𝓡 4) 3 fun (_ : Fin 1) (x : R) => exitTime φ W x := by
  refine ⟨fun _ x => contMDiffAt_subtype_iff.2
    (hW.contMDiffAt_exitTime hc h0 hadd (hR ▸ x.2 : (x : M) ∈ exitReach φ W)),
    fun x _ => BoundarylessManifold.isInteriorPoint (I := 𝓡 4), by simp, fun x _ w => ?_⟩
  have hxR : (x : M) ∈ exitReach φ W := hR ▸ x.2
  let γ : ℝ → R := fun t => ⟨φ t x, by
    rw [← SetLike.mem_coe, hR]
    exact IsOutwardDomain.flow_mem_exitReach hadd hxR t⟩
  have hγ : ContMDiff 𝓘(ℝ) (𝓡 4) ∞ γ :=
    contMDiff_opens_mk (hc.comp (contMDiff_id.prodMk contMDiff_const))
  have he : (fun y : R => exitTime φ W y) ∘ γ = fun t => exitTime φ W x - t :=
    funext fun t => hW.exitTime_flow hc h0 hadd hxR t
  have hfs : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun y : R => exitTime φ W y := fun y =>
    contMDiffAt_subtype_iff.2
      (hW.contMDiffAt_exitTime hc h0 hadd (hR ▸ y.2 : (y : M) ∈ exitReach φ W))
  have hd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) ((fun y : R => exitTime φ W y) ∘ γ) 0
      (-ContinuousLinearMap.id ℝ ℝ) := by
    rw [he]
    exact ((hasFDerivAt_id (0 : ℝ)).const_sub _).hasMFDerivAt
  have hcomp := mfderiv_comp (0 : ℝ) (hfs.mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp))
  rw [hd.mfderiv] at hcomp
  have key : ∃ v : TangentSpace (𝓡 4) (γ 0),
      ∀ _l : Fin 1, mfderiv (𝓡 4) 𝓘(ℝ) (fun y : R => exitTime φ W y) (γ 0) v = w 0 := by
    refine ⟨mfderiv 𝓘(ℝ) (𝓡 4) γ 0 (-(w 0)), fun _ => ?_⟩
    exact (DFunLike.congr_fun hcomp (-(w 0))).symm.trans (neg_neg (w 0))
  rw [show γ 0 = x from Subtype.ext (h0 x)] at key
  obtain ⟨v, hv⟩ := key
  exact ⟨v, fun l => (hv l).trans (congrArg w (Subsingleton.elim _ _))⟩

variable {M' : Type} [TopologicalSpace M'] [ChartedSpace E4 M'] [IsManifold (𝓡 4) ∞ M']
  {φ' : ℝ → M' → M'} {W' : Set M'}

/-- **Matching the frontiers.**  If the frontiers of two outward domains in 4-manifolds are
homeomorphic, two maps that are smooth on the crossed orbits and constant along them carry each
frontier onto the other, inverse to each other there. -/
theorem exists_frontierMatching [T2Space M] [SecondCountableTopology M] [T2Space M']
    [SecondCountableTopology M'] [Nonempty M] [Nonempty M']
    (hc : ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ fun p : ℝ × M => φ p.1 p.2)
    (h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (hW : IsOutwardDomain (𝓡 4) φ W)
    (hc' : ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ fun p : ℝ × M' => φ' p.1 p.2)
    (h0' : ∀ x, φ' 0 x = x) (hadd' : ∀ s t x, φ' (s + t) x = φ' s (φ' t x))
    (hW' : IsOutwardDomain (𝓡 4) φ' W') (h : ↥(frontier W) ≃ₜ ↥(frontier W')) :
    ∃ (g : M → M') (g' : M' → M),
      (∀ x ∈ exitReach φ W, g x ∈ frontier W' ∧ ContMDiffAt (𝓡 4) (𝓡 4) ∞ g x ∧
        (∀ t, g (φ t x) = g x) ∧ g' (g x) = φ (exitTime φ W x) x) ∧
      ∀ y ∈ exitReach φ' W', g' y ∈ frontier W ∧ ContMDiffAt (𝓡 4) (𝓡 4) ∞ g' y ∧
        (∀ t, g' (φ' t y) = g' y) ∧ g (g' y) = φ' (exitTime φ' W' y) y := by
  classical
  let R : TopologicalSpace.Opens M := ⟨exitReach φ W, hW.isOpen_exitReach hc h0 hadd⟩
  let R' : TopologicalSpace.Opens M' := ⟨exitReach φ' W', hW'.isOpen_exitReach hc' h0' hadd'⟩
  have hS := isRegularZeroSet_exitTime hc h0 hadd hW (R := R) rfl
  have hS' := isRegularZeroSet_exitTime hc' h0' hadd' hW' (R := R') rfl
  let _ := hS.chartedSpace
  let _ := hS'.chartedSpace
  have := hS.isManifold
  have := hS'.isManifold
  -- the level sets are the frontiers
  let S := Manifold.zeroSet fun (_ : Fin 1) (x : R) => exitTime φ W x
  let S' := Manifold.zeroSet fun (_ : Fin 1) (x : R') => exitTime φ' W' x
  have hval : ∀ z : S, ((z : R) : M) ∈ frontier W := fun z => by
    have := hW.flow_exitTime_mem_frontier hc h0 hadd (z : R).2
    rwa [show exitTime φ W (z : R) = 0 from z.2 0, h0] at this
  have hval' : ∀ z : S', ((z : R') : M') ∈ frontier W' := fun z => by
    have := hW'.flow_exitTime_mem_frontier hc' h0' hadd' (z : R').2
    rwa [show exitTime φ' W' (z : R') = 0 from z.2 0, h0'] at this
  let q : ↥S ≃ₜ ↥(frontier W) :=
    { toFun := fun z => ⟨_, hval z⟩
      invFun := fun p => ⟨⟨p, (hW.mem_exitReach_of_mem_frontier hc h0 hadd p.2).1⟩,
        fun _ => (hW.mem_exitReach_of_mem_frontier hc h0 hadd p.2).2⟩
      left_inv := fun z => rfl
      right_inv := fun p => rfl }
  let q' : ↥S' ≃ₜ ↥(frontier W') :=
    { toFun := fun z => ⟨_, hval' z⟩
      invFun := fun p => ⟨⟨p, (hW'.mem_exitReach_of_mem_frontier hc' h0' hadd' p.2).1⟩,
        fun _ => (hW'.mem_exitReach_of_mem_frontier hc' h0' hadd' p.2).2⟩
      left_inv := fun z => rfl
      right_inv := fun p => rfl }
  obtain ⟨Φ⟩ :=
    Manifold3.munkresWhitehead_nonempty_diffeomorph_proved ((q.trans h).trans q'.symm)
  -- the projections along the orbits
  let π : R → S := fun x =>
    ⟨⟨φ (exitTime φ W x) x, IsOutwardDomain.flow_mem_exitReach hadd x.2 _⟩,
      fun _ => (hW.exitTime_flow hc h0 hadd x.2 _).trans (sub_self _)⟩
  let π' : R' → S' := fun x =>
    ⟨⟨φ' (exitTime φ' W' x) x, IsOutwardDomain.flow_mem_exitReach hadd' x.2 _⟩,
      fun _ => (hW'.exitTime_flow hc' h0' hadd' x.2 _).trans (sub_self _)⟩
  have hπ : ContMDiff (𝓡 4) (𝓡 3) ∞ π :=
    contMDiffOn_univ.1 (hS.contMDiffOn_of_comp_val (contMDiffOn_univ.2
      (contMDiff_opens_mk (show ContMDiff (𝓡 4) (𝓡 4) ∞ ((fun p : ℝ × _ => φ p.1 p.2) ∘
          fun x : R => (exitTime φ W x, (x : _))) from fun x =>
        ContMDiffAt.comp x hc.contMDiffAt
        ((contMDiffAt_subtype_iff.2 (hW.contMDiffAt_exitTime hc h0 hadd x.2)).prodMk
          (contMDiff_subtype_val x))))))
  have hπ' : ContMDiff (𝓡 4) (𝓡 3) ∞ π' :=
    contMDiffOn_univ.1 (hS'.contMDiffOn_of_comp_val (contMDiffOn_univ.2
      (contMDiff_opens_mk (show ContMDiff (𝓡 4) (𝓡 4) ∞ ((fun p : ℝ × _ => φ' p.1 p.2) ∘
          fun x : R' => (exitTime φ' W' x, (x : _))) from fun x =>
        ContMDiffAt.comp x hc'.contMDiffAt
        ((contMDiffAt_subtype_iff.2 (hW'.contMDiffAt_exitTime hc' h0' hadd' x.2)).prodMk
          (contMDiff_subtype_val x))))))
  have hπflow : ∀ (x : R) (t : ℝ) (hxt : φ t x ∈ exitReach φ W), π ⟨φ t x, hxt⟩ = π x :=
    fun x t hxt => Subtype.ext (Subtype.ext (by
      show φ (exitTime φ W (φ t x)) (φ t x) = φ (exitTime φ W x) x
      rw [hW.exitTime_flow hc h0 hadd x.2, ← hadd, sub_add_cancel]))
  have hπflow' : ∀ (x : R') (t : ℝ) (hxt : φ' t x ∈ exitReach φ' W'),
      π' ⟨φ' t x, hxt⟩ = π' x :=
    fun x t hxt => Subtype.ext (Subtype.ext (by
      show φ' (exitTime φ' W' (φ' t x)) (φ' t x) = φ' (exitTime φ' W' x) x
      rw [hW'.exitTime_flow hc' h0' hadd' x.2, ← hadd', sub_add_cancel]))
  have hπid : ∀ z : S, π z = z := fun z => Subtype.ext (Subtype.ext (by
    show φ (exitTime φ W (z : R)) (z : R) = (z : R)
    rw [show exitTime φ W (z : R) = 0 from z.2 0, h0]))
  have hπid' : ∀ z : S', π' z = z := fun z => Subtype.ext (Subtype.ext (by
    show φ' (exitTime φ' W' (z : R')) (z : R') = (z : R')
    rw [show exitTime φ' W' (z : R') = 0 from z.2 0, h0']))
  let g : M → M' := fun x =>
    if hx : x ∈ exitReach φ W then ((Φ (π ⟨x, hx⟩) : R') : M') else Classical.arbitrary M'
  let g' : M' → M := fun y =>
    if hy : y ∈ exitReach φ' W' then ((Φ.symm (π' ⟨y, hy⟩) : R) : M) else Classical.arbitrary M
  have hg : ∀ (x : M) (hx : x ∈ exitReach φ W), g x = ((Φ (π ⟨x, hx⟩) : R') : M') :=
    fun x hx => dif_pos hx
  have hg' : ∀ (y : M') (hy : y ∈ exitReach φ' W'), g' y = ((Φ.symm (π' ⟨y, hy⟩) : R) : M) :=
    fun y hy => dif_pos hy
  refine ⟨g, g', fun x hx => ⟨?_, ?_, fun t => ?_, ?_⟩, fun y hy => ⟨?_, ?_, fun t => ?_, ?_⟩⟩
  · rw [hg x hx]
    exact hval' _
  · refine (contMDiffAt_subtype_iff (U := R) (x := ⟨x, hx⟩)).1 ?_
    refine ((contMDiff_subtype_val.comp (hS'.contMDiff_val.comp (Φ.contMDiff.comp hπ))) _
      ).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    exact hg z z.2
  · rw [hg x hx, hg _ (IsOutwardDomain.flow_mem_exitReach hadd hx t)]
    exact congrArg (fun z => ((Φ z : R') : M')) (hπflow ⟨x, hx⟩ t _)
  · rw [hg x hx, hg' _ (Φ (π ⟨x, hx⟩) : R').2]
    show ((Φ.symm (π' (Φ (π ⟨x, hx⟩) : R')) : R) : M) = _
    rw [hπid', Φ.symm_apply_apply]
  · rw [hg' y hy]
    exact hval _
  · refine (contMDiffAt_subtype_iff (U := R') (x := ⟨y, hy⟩)).1 ?_
    refine ((contMDiff_subtype_val.comp (hS.contMDiff_val.comp (Φ.symm.contMDiff.comp hπ'))) _
      ).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    exact hg' z z.2
  · rw [hg' y hy, hg' _ (IsOutwardDomain.flow_mem_exitReach hadd' hy t)]
    exact congrArg (fun z => ((Φ.symm z : R) : M)) (hπflow' ⟨y, hy⟩ t _)
  · rw [hg' y hy, hg _ (Φ.symm (π' ⟨y, hy⟩) : R).2]
    show ((Φ (π (Φ.symm (π' ⟨y, hy⟩) : R)) : R') : M') = _
    rw [hπid, Φ.apply_symm_apply]

end HandleCalculus

end
