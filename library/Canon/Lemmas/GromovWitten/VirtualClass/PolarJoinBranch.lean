/-
The branch points of a polar map that is a function joined with spheres.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.PolynomialOrder
import Canon.Lemmas.GromovWitten.VirtualClass.FibreBranch
import Canon.Lemmas.GromovWitten.VirtualClass.GluedBranch
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoinIso

/-!
# The branch points of a polar map

A polar map that is a function on a stable curve joined with spheres has, apart from its poles, the
branch points of the function with its polar parts.

## Main results

* `GromovWitten.ramification_eval`: the critical points of a polynomial.
* `GromovWitten.IsPolarJoin.branchPoints_eq`
-/

open Function Set Filter Topology OnePoint StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

open FixedMaps

/-- A multiset in terms of the multiplicities of its elements. -/
theorem map_eq_finsum_replicate {α β : Type*} [DecidableEq α] (s : Multiset α) (g : α → β) :
    s.map g = ∑ᶠ a, Multiset.replicate (s.count a) (g a) := by
  rw [finsum_eq_sum_of_support_subset (s := s.toFinset) _ fun a ha => ?_]
  · simp only [← Multiset.nsmul_singleton]
    rw [← Finset.sum_multiset_map_count s fun a => ({g a} : Multiset β),
      ← Multiset.sum_map_singleton (s.map g), Multiset.map_map]
    rfl
  · rw [Finset.mem_coe, Multiset.mem_toFinset, ← Multiset.count_ne_zero]
    exact fun h0 => ha (by simp only [h0, Multiset.replicate_zero])

/-- How often a point is a critical point of a polynomial. -/
theorem ramification_eval {Q : Polynomial ℂ} (hQ : 0 < Q.natDegree) (c w : ℂ) :
    ramification (fun z => Q.eval z + c) w = Q.derivative.rootMultiplicity w := by
  have h0 : Q - .C (Q.eval w) ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h, Polynomial.natDegree_C] at hQ
    exact hQ.false
  have h1 : RiemannSurface.order (fun z => Q.eval z + c - (Q.eval w + c)) w =
      ((Q - .C (Q.eval w)).rootMultiplicity w : ℤ) := by
    have h2 := (AnalyticOnNhd.eval_polynomial (Q - .C (Q.eval w)) w (mem_univ w)
      ).meromorphicOrderAt_eq
    rw [FloerAnalysis.analyticOrderAt_eval h0 w] at h2
    refine Eq.trans ?_ h2
    rw [RiemannSurface.order]
    congr 1
    funext z
    simp [chartAt_self_eq]
  have h2 := Polynomial.derivative_rootMultiplicity_of_root (p := Q - .C (Q.eval w)) (t := w)
    (by simp)
  rw [ramification, h1, WithTop.untop₀_coe]
  rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero] at h2
  omega

namespace PolarMap

variable {n : ℕ} {μ : Fin n → ℕ} (P : PolarMap μ) {y : P.curve.carrier}

/-- The polar map is not constant on a component with a pole. -/
theorem not_const (hy : P.toFun y = ∞) : ¬ ∀ z ∈ connectedComponent y, P.toFun z = P.toFun y :=
  not_const_of_finite ((finite_range P.curve.mark).subset fun z hz =>
    (P.toFun_eq_infty_iff z).1 hz) hy

variable {P} in
/-- A component on which a stable polar map is constant has no poles, and enough branches of
nodes. -/
theorem IsStable.two_lt {g : ℕ} (hP : P.IsStable g)
    (hy : ∀ z ∈ connectedComponent y, P.toFun z = P.toFun y) :
    2 < 2 * Surface.genus (connectedComponent y) +
      (P.curve.branchSet ∩ connectedComponent y).ncard := by
  refine (hP.stable y hy).trans_le (Nat.add_le_add_left (ncard_le_ncard ?_
    ((finite_range P.curve.branch).inter_of_left _)) _)
  rintro z ⟨h | ⟨k, rfl⟩, hz⟩
  · exact ⟨h, hz⟩
  · refine absurd (fun w hw => ?_) (P.not_const ((P.toFun_eq_infty_iff _).2 ⟨k, rfl⟩))
    rw [← connectedComponent_eq hz] at hw
    exact (hy w hw).trans (hy _ hz).symm

open scoped Classical in
/-- The part of a component on which the map is not constant, without the poles. -/
theorem filter_componentBranchPoints (hy : ¬ ∀ z ∈ connectedComponent y, P.toFun z = P.toFun y) :
    (componentBranchPoints P.curve P.toFun y).filter (· ≠ ∞) = ∑ᶠ z ∈ connectedComponent y,
      (Multiset.replicate (mapRamification P.toFun z + if z ∈ P.curve.branchSet then 1 else 0)
        (P.toFun z)).filter (· ≠ ∞) := by
  let φ : Multiset (OnePoint ℂ) →+ Multiset (OnePoint ℂ) :=
    ⟨⟨Multiset.filter (· ≠ ∞), Multiset.filter_zero _⟩, Multiset.filter_add _⟩
  rw [componentBranchPoints, if_neg hy]
  refine φ.map_finsum_mem' ?_
  refine ((finite_mapRamification P.mdifferentiable).union (finite_range P.curve.branch)).subset
    fun z hz => or_iff_not_imp_left.2 fun h0 => by_contra fun hb => hz.2 ?_
  beta_reduce
  rw [not_not.1 h0, if_neg (show z ∉ P.curve.branchSet from hb), Multiset.replicate_zero]

end PolarMap

namespace IsPolarJoin

variable {g n : ℕ} {μ : Fin n → ℕ} {C : StableNodalCurve g n}
  {x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} {f : C.carrier → ℂ} {P : PolarMap μ} {t : Fin n → ℂ}
  {i : C.carrier → P.curve.carrier} {j : Fin n → OnePoint ℂ → P.curve.carrier}

/-- The branches of nodes on the curve. -/
theorem curve_mem_branchSet_iff (h : IsPolarJoin C x f P t i j) {y : C.carrier} :
    i y ∈ P.curve.branchSet ↔ y ∈ finiteSpecial C fun k => (x k).1 := by
  rw [P.curve.mem_branchSet_iff_exists_pair]
  constructor
  · rintro ⟨z, hz, hy⟩
    rcases (h.mem_nodePairs z).1 hz with ⟨w, hw, rfl⟩ | ⟨k, hk, rfl⟩
    · obtain ⟨y', hy', e⟩ := Sym2.mem_map.1 hy
      exact .inl (mem_branchSet_iff.2 ⟨w, hw, h.curve.2.injective e ▸ hy'⟩)
    · rcases Sym2.mem_iff.1 hy with e | e
      · exact .inr ⟨k, hk, (h.curve.2.injective e).symm⟩
      · exact absurd e.symm (h.sphere_ne_curve hk _ _)
  · rintro (hy | ⟨k, hk, rfl⟩)
    · obtain ⟨z, hz, hy⟩ := mem_branchSet_iff.1 hy
      exact ⟨_, (h.mem_nodePairs _).2 (.inl ⟨z, hz, rfl⟩), Sym2.mem_map.2 ⟨y, hy, rfl⟩⟩
    · exact ⟨_, (h.mem_nodePairs _).2 (.inr ⟨k, hk, rfl⟩), Sym2.mem_mk_left _ _⟩

/-- The branch of a node on a sphere is its point `0`. -/
theorem sphere_mem_branchSet_iff (h : IsPolarJoin C x f P t i j) {k : Fin n} (hk : (x k).1 = 0)
    {w : OnePoint ℂ} : j k w ∈ P.curve.branchSet ↔ w = (0 : ℂ) := by
  rw [P.curve.mem_branchSet_iff_exists_pair]
  constructor
  · rintro ⟨z, hz, hy⟩
    rcases (h.mem_nodePairs z).1 hz with ⟨z, -, rfl⟩ | ⟨l, hl, rfl⟩
    · obtain ⟨y', -, e⟩ := Sym2.mem_map.1 hy
      exact absurd e.symm (h.sphere_ne_curve hk _ _)
    · rcases Sym2.mem_iff.1 hy with e | e
      · exact absurd e (h.sphere_ne_curve hk _ _)
      · obtain rfl := h.eq_of_sphere_eq hk hl e
        exact (h.sphere k hk).2.injective e
  · rintro rfl
    exact ⟨_, (h.mem_nodePairs _).2 (.inr ⟨k, hk, rfl⟩), Sym2.mem_mk_right _ _⟩

/-- The values on the curve at the poles. -/
theorem toFun_curve_eq_infty (h : IsPolarJoin C x f P t i j) {y : C.carrier}
    (hy : y ∈ HasMarkPoles.poles C fun k => (x k).1) : P.toFun (i y) = ∞ := by
  obtain ⟨k, hk, rfl⟩ := HasMarkPoles.mem_poles.1 hy
  exact (P.toFun_eq_infty_iff _).2 ⟨k, h.mark_curve k hk⟩

/-- The values on the curve off the poles. -/
theorem toFun_curve (h : IsPolarJoin C x f P t i j) {y : C.carrier}
    (hy : y ∉ HasMarkPoles.poles C fun k => (x k).1) : P.toFun (i y) = f y :=
  h.apply_curve y fun k hk e => hy (HasMarkPoles.mem_poles.2 ⟨k, hk, e⟩)

/-- Near a point of the curve that is no pole the function is the coordinate of the polar map. -/
theorem coordinate_toFun_eventuallyEq (h : IsPolarJoin C x f P t i j) {y : C.carrier}
    (hy : y ∉ HasMarkPoles.poles C fun k => (x k).1) :
    (fun z => coordinate (P.toFun z)) ∘ i =ᶠ[𝓝 y] f := by
  filter_upwards [(Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds hy] with z hz
  rw [comp_apply, h.toFun_curve hz, coordinate_coe]

open scoped Classical in
/-- The contribution of a point of the curve to the branch divisor. -/
theorem filter_replicate_curve (h : IsPolarJoin C x f P t i j)
    (hf : HasMarkPoles C μ (fun k => (x k).1) f) (y : C.carrier) :
    (Multiset.replicate (mapRamification P.toFun (i y) + if i y ∈ P.curve.branchSet then 1 else 0)
      (P.toFun (i y))).filter (· ≠ ∞) =
        (Multiset.replicate (branchWeight C (fun k => (x k).1) f y) (f y)).map (↑) := by
  by_cases hy : y ∈ HasMarkPoles.poles C fun k => (x k).1
  · rw [h.toFun_curve_eq_infty hy, branchWeight, ramification_eq_zero (hf.order_neg y hy), if_neg
      fun hs => disjoint_left.1 HasMarkPoles.disjoint_finiteSpecial_poles hs hy]
    exact Multiset.filter_eq_nil.2 fun q hq => not_not.2 (Multiset.eq_of_mem_replicate hq)
  · have h0 : P.toFun (i y) ≠ ∞ := by
      rw [h.toFun_curve hy]
      exact coe_ne_infty _
    have h2 := mapRamification_eq_of_eventuallyEq (isLocalDiffeomorphAt_of_injOn isOpen_univ
      h.curve.1.mdifferentiableOn h.curve.2.injective.injOn (mem_univ y))
        (h.coordinate_toFun_eventuallyEq hy)
    have h1 : mapRamification P.toFun (i y) = ramification f y := by
      rw [mapRamification_eq (P.mdifferentiable _).continuousAt h0]
      exact h2
    rw [h.toFun_curve hy, h1, if_congr h.curve_mem_branchSet_iff rfl rfl, Multiset.map_replicate]
    exact Multiset.filter_eq_self.2 fun q hq =>
      (Multiset.eq_of_mem_replicate hq).trans_ne (coe_ne_infty _)

open scoped Classical in
/-- The contribution of a point of a sphere to the branch divisor. -/
theorem filter_replicate_sphere (h : IsPolarJoin C x f P t i j)
    (hf : HasMarkPoles C μ (fun k => (x k).1) f) {k : Fin n} (hk : (x k).1 = 0) (w : ℂ) :
    (Multiset.replicate (mapRamification P.toFun (j k w) +
      if j k w ∈ P.curve.branchSet then 1 else 0) (P.toFun (j k w))).filter (· ≠ ∞) =
        Multiset.replicate ((0 ::ₘ (polarPolynomial (μ k) (x k).2).derivative.roots).count w)
          (((polarPolynomial (μ k) (x k).2).eval w + f (C.mark k) : ℂ) : OnePoint ℂ) := by
  set Q := polarPolynomial (μ k) (x k).2
  have h0 : P.toFun (j k w) ≠ ∞ := by
    rw [h.apply_sphere k hk]
    exact coe_ne_infty _
  have h2 := mapRamification_eq_of_eventuallyEq (f' := fun z => coordinate (P.toFun z))
    (f := fun w : ℂ => Q.eval w + f (C.mark k)) (j := fun w : ℂ => j k w)
    (isLocalDiffeomorphAt_of_injOn isOpen_univ
      ((h.sphere k hk).1.comp CFT.mdifferentiable_coe_onePoint).mdifferentiableOn
      ((h.sphere k hk).2.injective.comp OnePoint.coe_injective).injOn (mem_univ w))
    (Eventually.of_forall fun w => by rw [comp_apply, h.apply_sphere k hk, coordinate_coe])
  have h1 : mapRamification P.toFun (j k w) = Q.derivative.rootMultiplicity w := by
    rw [mapRamification_eq (P.mdifferentiable _).continuousAt h0,
      ← ramification_eval (c := f (C.mark k))
        ((hf.pos k).trans_eq (natDegree_polarPolynomial _).symm)]
    exact h2
  rw [h1, h.sphere_mem_branchSet_iff hk, h.apply_sphere k hk, Multiset.count_cons,
    Polynomial.count_roots, if_congr OnePoint.coe_eq_coe rfl rfl]
  exact Multiset.filter_eq_self.2 fun q hq =>
    (Multiset.eq_of_mem_replicate hq).trans_ne (coe_ne_infty _)

open scoped Classical in
/-- The part of a component of the curve. -/
theorem filter_componentBranchPoints_curve (h : IsPolarJoin C x f P t i j)
    (hf : HasMarkPoles C μ (fun k => (x k).1) f) (y : C.carrier) :
    (componentBranchPoints P.curve P.toFun (i y)).filter (· ≠ ∞) =
      (componentBranch C (fun k => (x k).1) f y).map ((↑) : ℂ → OnePoint ℂ) := by
  have := C.compactSpace
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  have hcc : i '' connectedComponent y = connectedComponent (i y) :=
    image_connectedComponent_eq h.curve.2 (isCompact_range h.curve.2.continuous).isClosed y
  by_cases ht : RiemannSurface.order (fun z => f z - f y) y = ⊤
  · have hc (z) (hz : z ∈ connectedComponent y) := apply_eq_of_order_eq_top
      hf.mdifferentiableAt_of_notMem hf.order_neg ht hz
    have hval : ∀ z ∈ connectedComponent y, P.toFun (i z) = f y := fun z hz => by
      rw [h.toFun_curve (hc z hz).1, (hc z hz).2.1]
    have hconst : ∀ z ∈ connectedComponent (i y), P.toFun z = P.toFun (i y) := by
      rw [← hcc]
      exact forall_mem_image.2 fun z hz => (hval z hz).trans (hval y mem_connectedComponent).symm
    have hg : Surface.genus (connectedComponent (i y)) = Surface.genus (connectedComponent y) := by
      rw [← hcc]
      exact genus_eq_of_homeomorph (h.curve.2.isEmbedding.homeomorphImage _).symm
    have hb : (P.curve.branchSet ∩ connectedComponent (i y)).ncard =
        ((range C.mark ∪ C.branchSet) ∩ connectedComponent y).ncard := by
      rw [← hcc, ← ncard_image_of_injective _ h.curve.2.injective]
      congr 1
      ext z
      constructor
      · rintro ⟨hz, z, hzc, rfl⟩
        refine ⟨z, ⟨?_, hzc⟩, rfl⟩
        rw [← HasMarkPoles.finiteSpecial_union_poles (u := fun k => (x k).1)]
        exact .inl (h.curve_mem_branchSet_iff.1 hz)
      · rintro ⟨z, ⟨hz, hzc⟩, rfl⟩
        rw [← HasMarkPoles.finiteSpecial_union_poles (u := fun k => (x k).1)] at hz
        exact ⟨h.curve_mem_branchSet_iff.2 (hz.resolve_right (hc z hzc).1), z, hzc, rfl⟩
    rw [componentBranchPoints, if_pos hconst, componentBranch, if_pos ht, Multiset.map_replicate,
      hval y mem_connectedComponent, hg, hb]
    exact Multiset.filter_eq_self.2 fun q hq =>
      (Multiset.eq_of_mem_replicate hq).trans_ne (coe_ne_infty _)
  · have hconst : ¬ ∀ z ∈ connectedComponent (i y), P.toFun z = P.toFun (i y) := fun hc => ht <| by
      have hy : y ∉ HasMarkPoles.poles C fun k => (x k).1 := fun hy =>
        P.not_const (h.toFun_curve_eq_infty hy) hc
      refine meromorphicOrderAt_eq_top_iff.2 (nhdsWithin_le_nhds ?_)
      have hs := (chartAt ℂ y).continuousAt_symm (mem_chart_target ℂ y)
      rw [ContinuousAt, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)] at hs
      filter_upwards [hs ((h.coordinate_toFun_eventuallyEq hy).and
        (isOpen_connectedComponent.mem_nhds mem_connectedComponent))] with w ⟨hw, hwc⟩
      rw [comp_apply, ← hw, comp_apply, hc _ (hcc ▸ mem_image_of_mem i hwc), h.toFun_curve hy,
        coordinate_coe, sub_self]
    rw [P.filter_componentBranchPoints hconst, ← hcc, finsum_mem_image h.curve.2.injective.injOn,
      componentBranch, if_neg ht, map_finsum_multiset]
    refine finsum_congr fun z => ?_
    rw [map_finsum_multiset]
    exact finsum_congr fun _ => h.filter_replicate_curve hf z

open scoped Classical in
/-- The part of a sphere. -/
theorem filter_componentBranchPoints_sphere (h : IsPolarJoin C x f P t i j)
    (hf : HasMarkPoles C μ (fun k => (x k).1) f) {k : Fin n} (hk : (x k).1 = 0) :
    (componentBranchPoints P.curve P.toFun (j k ∞)).filter (· ≠ ∞) =
      (f (C.mark k) ::ₘ (polarPolynomial (μ k) (x k).2).derivative.roots.map fun w =>
        f (C.mark k) + (polarPolynomial (μ k) (x k).2).eval w).map ((↑) : ℂ → OnePoint ℂ) := by
  set Q := polarPolynomial (μ k) (x k).2
  have h1 := P.not_const ((P.toFun_eq_infty_iff _).2 ⟨k, h.mark_sphere k hk⟩)
  have h2 : (f (C.mark k) ::ₘ Q.derivative.roots.map fun w => f (C.mark k) + Q.eval w).map
      ((↑) : ℂ → OnePoint ℂ) =
        (0 ::ₘ Q.derivative.roots).map fun w => ((Q.eval w + f (C.mark k) : ℂ) : OnePoint ℂ) := by
    simp [Q, eval_zero_polarPolynomial (hf.pos k), add_comm]
  rw [h2, map_eq_finsum_replicate, P.filter_componentBranchPoints h1,
    h.connectedComponent_sphere hk, finsum_mem_range (h.sphere k hk).2.injective,
    ← finsum_mem_univ, finsum_mem_inter_support_eq' _ univ (range ((↑) : ℂ → OnePoint ℂ))
      fun w hw => iff_of_true trivial ?_, finsum_mem_range OnePoint.coe_injective]
  · exact finsum_congr fun w => h.filter_replicate_sphere hf hk w
  · refine OnePoint.ne_infty_iff_exists.1 ?_
    rintro rfl
    refine hw (Multiset.filter_eq_nil.2 fun q hq => not_not.2 ?_)
    rw [Multiset.eq_of_mem_replicate hq, P.toFun_eq_infty_iff]
    exact ⟨k, h.mark_sphere k hk⟩

open scoped Classical in
/-- **The branch points of the polar map**, apart from its poles, are those of the function with its
polar parts. -/
theorem branchPoints_eq (h : IsPolarJoin C x f P t i j)
    (hf : HasMarkPoles C μ (fun k => (x k).1) f) :
    (branchPoints P.curve P.toFun).filter (· ≠ ∞) =
      (polarBranch C x f).map ((↑) : ℂ → OnePoint ℂ) := by
  have := C.compactSpace
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  have := ChartedSpace.locallyConnectedSpace ℂ P.curve.carrier
  let := Fintype.ofFinite (ConnectedComponents C.carrier)
  let := Fintype.ofFinite (ConnectedComponents P.curve.carrier)
  let φ : Multiset (OnePoint ℂ) →+ Multiset (OnePoint ℂ) :=
    ⟨⟨Multiset.filter (· ≠ ∞), Multiset.filter_zero _⟩, Multiset.filter_add _⟩
  have hcc (y) : i '' connectedComponent y = connectedComponent (i y) :=
    image_connectedComponent_eq h.curve.2 (isCompact_range h.curve.2.continuous).isClosed y
  have hmk {X : Type} [TopologicalSpace X] (y : X) :
      y ∈ connectedComponent (componentPoint (ConnectedComponents.mk y)) := by
    rw [← ConnectedComponents.coe_eq_coe']
    exact (surjInv_eq ConnectedComponents.surjective_coe _).symm
  let e : ConnectedComponents C.carrier ⊕ {k // (x k).1 = 0} →
      ConnectedComponents P.curve.carrier :=
    Sum.elim (fun K => .mk (i (componentPoint K))) fun k => .mk (j k ∞)
  have hj {k} (hk : (x k).1 = 0) {y : P.curve.carrier} :
      ConnectedComponents.mk y = .mk (j k ∞) ↔ y ∈ range (j k) := by
    rw [ConnectedComponents.coe_eq_coe', h.connectedComponent_sphere hk]
  have hi {y : C.carrier} {K : ConnectedComponents C.carrier} :
      ConnectedComponents.mk (i y) = .mk (i (componentPoint K)) ↔ .mk y = K := by
    rw [ConnectedComponents.coe_eq_coe', ← hcc, h.curve.2.injective.mem_set_image,
      ← ConnectedComponents.coe_eq_coe', HasMarkPoles.mk_componentPoint]
  have he : Bijective e := by
    constructor
    · rintro (K | k) (L | l) hKL
      · exact congrArg _ ((HasMarkPoles.mk_componentPoint K).symm.trans (hi.1 hKL))
      · obtain ⟨w, hw⟩ := (hj l.2).1 hKL
        exact absurd hw (h.sphere_ne_curve l.2 _ _)
      · obtain ⟨w, hw⟩ := (hj k.2).1 hKL.symm
        exact absurd hw (h.sphere_ne_curve k.2 _ _)
      · obtain ⟨w, hw⟩ := (hj l.2).1 hKL
        exact congrArg _ (Subtype.ext (h.eq_of_sphere_eq l.2 k.2 hw).symm)
    · intro K
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe K
      obtain ⟨y | ⟨k, w⟩, rfl⟩ := h.bijective.2 y
      exacts [⟨.inl (.mk y), (hi.2 rfl).symm⟩, ⟨.inr k, ((hj k.2).2 (mem_range_self w)).symm⟩]
  have hpart (y) : componentBranchPoints P.curve P.toFun (componentPoint (.mk y)) =
      componentBranchPoints P.curve P.toFun y :=
    (componentBranchPoints_eq (hmk y)).symm
  have hsum : φ (branchPoints P.curve P.toFun) = ∑ a, φ (componentBranchPoints P.curve P.toFun
      (componentPoint (e a))) := by
    rw [branchPoints, finsum_eq_sum_of_fintype, map_sum]
    exact (he.sum_comp fun K => φ (componentBranchPoints P.curve P.toFun (componentPoint K))).symm
  refine hsum.trans ?_
  rw [Fintype.sum_sum_type, polarBranch, branchDivisor, Multiset.map_add, map_finsum_multiset,
    finsum_eq_sum_of_fintype]
  congr 1
  · exact Finset.sum_congr rfl fun K _ => (congrArg φ (hpart _)).trans
      (h.filter_componentBranchPoints_curve hf _)
  · rw [← Multiset.coe_mapAddMonoidHom, map_sum,
      Finset.sum_subtype (p := fun k => (x k).1 = 0) _ fun k => Finset.mem_filter_univ k]
    exact Finset.sum_congr rfl fun k _ => (congrArg φ (hpart _)).trans
      (h.filter_componentBranchPoints_sphere hf k.2)

end IsPolarJoin

end GromovWitten
