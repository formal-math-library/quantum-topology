/-
The branch points of the polar maps at the vertices without a stable curve.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.NodeVertex
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoinBranch
import Canon.Lemmas.GromovWitten.VirtualClass.PolarSum
import Canon.Lemmas.GromovWitten.VirtualClass.SphereVertexMap

/-!
# The branch points of polar maps on spheres

If every component of a polar map has a pole, the branch points that are no poles are the values at
the critical points and at the branches of nodes.  For a polynomial on the sphere these are the
critical values, and there is a similar formula for a sum of polynomials on a curve `z w = b`.

## Main results

* `GromovWitten.PolarMap.filter_branchPoints_eq`
* `GromovWitten.IsPointMap.branchPoints_eq`
* `GromovWitten.IsNodeMap.branchPoints_eq`
* `GromovWitten.PolarMap.branchPoints_sum`, `GromovWitten.PolarMap.filter_branchPoints_sum`: the
  branch points of a disjoint union.
-/

open Function Set Filter Topology OnePoint StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

open FixedMaps

/-- How often a value occurs. -/
theorem count_map_eq_finsum_mem {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Multiset α)
    (g : α → β) (b : β) : (s.map g).count b = ∑ᶠ a ∈ {a | g a = b}, s.count a := by
  rw [Multiset.count_map, ← Multiset.toFinset_sum_count_eq,
    finsum_mem_eq_sum_of_inter_support_eq _ (t := (s.filter fun a => b = g a).toFinset)]
  · refine Finset.sum_congr rfl fun a ha => Multiset.count_filter_of_pos ?_
    exact (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 ha)).2
  · ext a
    simp +contextual [eq_comm]

/-- The critical points of an analytic function. -/
theorem ramification_eq_analyticOrderAt {φ : ℂ → ℂ} {z : ℂ} (hφ : AnalyticAt ℂ φ z) :
    ramification φ z = (analyticOrderAt (deriv φ) z).toNat := by
  have h1 : RiemannSurface.order (fun w => φ w - φ z) z =
      (analyticOrderAt (deriv φ) z + 1).map (↑) := by
    rw [hφ.analyticOrderAt_deriv_add_one]
    refine Eq.trans ?_ (hφ.sub analyticAt_const).meromorphicOrderAt_eq
    rw [RiemannSurface.order]
    congr 1
  rw [ramification, h1]
  generalize analyticOrderAt (deriv φ) z = k
  cases k with
  | top => rfl
  | coe k => exact congrArg Int.toNat (add_sub_cancel_right (k : ℤ) 1)

namespace PolarMap

variable {n : ℕ} {μ : Fin n → ℕ} (P : PolarMap μ)

open scoped Classical in
/-- If every component has a pole, the branch points that are no poles are the values at the
critical points and at the branches of nodes. -/
theorem filter_branchPoints_eq (h : ∀ y, ∃ i, P.curve.mark i ∈ connectedComponent y)
    {s : Multiset P.curve.carrier} (hs : ∀ y ∈ s, P.toFun y ≠ ∞)
    (hs' : ∀ y, P.toFun y ≠ ∞ → s.count y =
      mapRamification P.toFun y + if y ∈ P.curve.branchSet then 1 else 0) :
    (branchPoints P.curve P.toFun).filter (· ≠ ∞) = s.map P.toFun := by
  have hconst : ∀ y, ¬ ∀ z ∈ connectedComponent y, P.toFun z = P.toFun y := fun y hy => by
    obtain ⟨i, hi⟩ := h y
    refine P.not_const ((P.toFun_eq_infty_iff _).2 ⟨i, rfl⟩) fun z hz => ?_
    rw [← connectedComponent_eq hi] at hz
    exact (hy z hz).trans (hy _ hi).symm
  ext q
  rw [Multiset.count_filter]
  split_ifs with hq
  swap
  · refine (Multiset.count_eq_zero_of_notMem fun h => ?_).symm
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 h
    exact hq (hs y hy)
  · rw [count_branchPoints P.mdifferentiable, count_map_eq_finsum_mem,
      finsum_mem_eq_zero_of_forall_eq_zero, zero_add]
    · refine finsum_mem_congr (Set.ext fun y => and_iff_left (hconst y)) fun y hy => ?_
      exact (hs' y (ne_of_eq_of_ne hy hq)).symm
    · rintro _ ⟨y, hy, rfl⟩
      exact absurd (fun z hz => (hy z hz).trans (hy y mem_connectedComponent).symm) (hconst y)

/-- The critical points in a coordinate of the source. -/
theorem mapRamification_apply {j : OnePoint ℂ → P.curve.carrier} (hj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j)
    (hinj : Injective j) {φ : ℂ → ℂ} {z : ℂ} (h : ∀ᶠ w : ℂ in 𝓝 z, P.toFun (j w) = φ w) :
    mapRamification P.toFun (j z) = ramification φ z := by
  rw [mapRamification_eq (P.mdifferentiable _).continuousAt
    (h.self_of_nhds.trans_ne (coe_ne_infty _))]
  refine mapRamification_eq_of_eventuallyEq (f' := fun y => coordinate (P.toFun y))
    (j := fun w : ℂ => j w) (isLocalDiffeomorphAt_of_injOn isOpen_univ
      (hj.comp CFT.mdifferentiable_coe_onePoint).mdifferentiableOn
      (hinj.comp OnePoint.coe_injective).injOn (mem_univ z)) ?_
  filter_upwards [h] with w hw
  rw [comp_apply, hw, coordinate_coe]

end PolarMap

open scoped Classical in
/-- **The branch points of a polynomial** are its critical values. -/
theorem IsPointMap.branchPoints_eq {μ : Fin 1 → ℕ} {Q : Polynomial ℂ} {P : PolarMap μ}
    {t : Fin 1 → ℂ} {j : OnePoint ℂ → P.curve.carrier} (h : IsPointMap Q P t j)
    (hQ : 0 < Q.natDegree) : (branchPoints P.curve P.toFun).filter (· ≠ ∞) =
      (criticalValues Q).map ((↑) : ℂ → OnePoint ℂ) := by
  have hinj : Injective fun z : ℂ => j z := h.bijective.injective.comp OnePoint.coe_injective
  have hb : ∀ y, y ∉ P.curve.branchSet := fun y ⟨k, _⟩ => (h.nodes ▸ k.1).elim0
  rw [P.filter_branchPoints_eq (s := Q.derivative.roots.map fun z : ℂ => j z),
    criticalValues, Multiset.map_map, Multiset.map_map]
  · exact Multiset.map_congr rfl fun z _ => h.toFun_apply z
  · refine h.bijective.surjective.forall.2 fun z => ⟨0, ?_⟩
    rw [h.mark]
    exact (isPreconnected_range h.mdifferentiable.continuous).subset_connectedComponent
      (mem_range_self z) (mem_range_self _)
  · intro y hy
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy
    exact (h.toFun_apply z).trans_ne (coe_ne_infty _)
  · intro y hy
    obtain ⟨z, rfl⟩ := h.bijective.surjective y
    induction z using OnePoint.rec with
    | infty => exact absurd ((P.toFun_eq_infty_iff _).2 ⟨0, h.mark⟩) hy
    | coe z =>
      rw [if_neg (hb _), add_zero, P.mapRamification_apply h.mdifferentiable h.bijective.injective
        (φ := fun z => Q.eval z + 0) (.of_forall fun w => by rw [h.toFun_apply, add_zero]),
        ramification_eval hQ, ← Polynomial.count_roots]
      exact Multiset.count_map_eq_count' _ _ hinj z

variable {μ : Fin 2 → ℕ} {p q : Polynomial ℂ} {b c : ℂ} {P : PolarMap μ} {t : Fin 2 → ℂ}
  {j : Fin 2 → OnePoint ℂ → P.curve.carrier}

/-- The critical points of a sum of polynomials on the curve `z w = b`. -/
theorem ramification_eval_add_eval_div (hp : p.Monic) (hp0 : 0 < p.natDegree) {z : ℂ} (hz : z ≠ 0) :
    ramification (fun z => p.eval z + q.eval (b / z) + c) z =
      (nodePolynomial p q b).rootMultiplicity z := by
  have h0 : nodePolynomial p q b ≠ 0 := fun h => by
    have := natDegree_nodePolynomial (b := b) (Q := q) hp hp0
    rw [h, Polynomial.natDegree_zero] at this
    omega
  have hdiv : AnalyticAt ℂ (fun z : ℂ => b / z) z := analyticAt_const.div analyticAt_id hz
  have han (r : Polynomial ℂ) (w : ℂ) : AnalyticAt ℂ (fun z => r.eval z) w :=
    AnalyticOnNhd.eval_polynomial r w (mem_univ w)
  have hφ : AnalyticAt ℂ (fun z => p.eval z + q.eval (b / z) + c) z :=
    ((han p z).add ((han q (b / z)).comp hdiv)).add analyticAt_const
  have hd : (fun w => (nodePolynomial p q b).eval w) =ᶠ[𝓝 z] (fun w => w ^ (q.natDegree + 1)) *
      deriv fun z => p.eval z + q.eval (b / z) + c := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    have h1 : HasDerivAt (fun z => p.eval z + q.eval (b / z) + c)
        (p.derivative.eval w + q.derivative.eval (b / w) * (b * -(w ^ 2)⁻¹)) w :=
      ((p.hasDerivAt w).add ((q.hasDerivAt (b / w)).comp w ((hasDerivAt_inv hw).const_mul b)
        )).add_const c
    rw [eval_nodePolynomial hw, Pi.mul_apply, h1.deriv]
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    field_simp
    ring
  have hw : AnalyticAt ℂ (fun w : ℂ => w ^ (q.natDegree + 1)) z := analyticAt_id.pow _
  rw [ramification_eq_analyticOrderAt hφ, ← ENat.toNat_natCast (Polynomial.rootMultiplicity _ _),
    ← FloerAnalysis.analyticOrderAt_eval h0, analyticOrderAt_congr hd,
    analyticOrderAt_mul hw hφ.deriv, hw.analyticOrderAt_eq_zero.2 (pow_ne_zero _ hz), zero_add]

open scoped Classical in
/-- **The branch points of a sum of polynomials** on the curve `z w = b`. -/
theorem IsNodeMap.branchPoints_eq (h : IsNodeMap p q b c P t j) (hp : p.Monic)
    (hp0 : 0 < p.natDegree) (hq : q.Monic) (hq0 : 0 < q.natDegree) :
    (branchPoints P.curve P.toFun).filter (· ≠ ∞) =
      (nodeBranch p q b c).map ((↑) : ℂ → OnePoint ℂ) := by
  have hinj k : Injective fun z : ℂ => j k z := (h.injective k).comp OnePoint.coe_injective
  have hpole k : P.toFun (j k ∞) = ∞ := (P.toFun_eq_infty_iff _).2 ⟨k, h.mark k⟩
  have hcomp (y) : ∃ k, P.curve.mark k ∈ connectedComponent y := by
    obtain ⟨k, x, rfl⟩ := h.exists_apply_eq y
    refine ⟨k, ?_⟩
    rw [h.mark]
    exact (isPreconnected_range (h.mdifferentiable k).continuous).subset_connectedComponent
      (mem_range_self x) (mem_range_self _)
  rcases eq_or_ne b 0 with rfl | hb
  · let f : Fin 2 → Polynomial ℂ := ![p, q]
    let d : Fin 2 → ℂ := ![q.eval 0 + c, p.eval 0 + c]
    have hf (k) : 0 < (f k).natDegree := by fin_cases k <;> assumption
    have hval (k) (z : ℂ) : P.toFun (j k z) = ((f k).eval z + d k : ℂ) := by
      fin_cases k
      · exact (h.toFun_left z fun h => absurd rfl h).trans (by simp [f, d, add_assoc])
      · exact (h.toFun_right z fun h => absurd rfl h).trans (by simp [f, d]; ring)
    have hne {k l x y} (e : j k x = j l y) : k = l := by
      fin_cases k <;> fin_cases l
      exacts [rfl, absurd rfl ((h.apply_eq_iff _ _).1 e).1,
        absurd rfl ((h.apply_eq_iff _ _).1 e.symm).1, rfl]
    have hnode (k) (z : ℂ) : j k z ∈ P.curve.branchSet ↔ z = 0 := by
      have h0 (l) : j k z = j l (0 : ℂ) ↔ k = l ∧ z = 0 :=
        ⟨fun e => by obtain rfl := hne e; exact ⟨rfl, hinj k e⟩, fun ⟨hk, hz⟩ => by rw [hk, hz]⟩
      rw [P.curve.mem_branchSet_iff_exists_pair]
      simp only [h.mem_nodePairs, true_and, exists_eq_left, Sym2.mem_iff, h0, ← or_and_right]
      exact and_iff_right (by fin_cases k <;> simp)
    rw [P.filter_branchPoints_eq hcomp
      (s := ∑ k, (0 ::ₘ (f k).derivative.roots).map fun z : ℂ => j k z)]
    · simp only [nodeBranch, nodeCritical, if_pos, Fin.sum_univ_two, Multiset.map_add,
        Multiset.map_map, Multiset.map_cons, comp_def, hval]
      simp [f, d, add_assoc, add_left_comm, add_comm]
    · intro y hy
      obtain ⟨k, -, hy⟩ := Multiset.mem_sum.1 hy
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy
      exact (hval k z).trans_ne (coe_ne_infty _)
    · intro y hy
      obtain ⟨k, z, rfl⟩ := h.exists_apply_eq y
      induction z using OnePoint.rec with
      | infty => exact absurd (hpole k) hy
      | coe z =>
        rw [Multiset.count_sum', Finset.sum_eq_single k, P.mapRamification_apply
          (h.mdifferentiable k) (h.injective k) (.of_forall (hval k)), ramification_eval (hf k),
          ← Polynomial.count_roots, hnode]
        · exact (Multiset.count_map_eq_count' _ _ (hinj k) z).trans (Multiset.count_cons _ _ _)
        · intro l _ hl
          refine Multiset.count_eq_zero_of_notMem fun hz => ?_
          obtain ⟨w, -, e⟩ := Multiset.mem_map.1 hz
          exact hl (hne e)
        · exact fun h => absurd (Finset.mem_univ k) h
  · have hb' (y) : y ∉ P.curve.branchSet := fun hy => by
      obtain ⟨z, hz, -⟩ := P.curve.mem_branchSet_iff_exists_pair.1 hy
      exact hb ((h.mem_nodePairs z).1 hz).1
    have hsurj : Surjective (j 0) := fun y => by
      obtain ⟨k, x, rfl⟩ := h.exists_apply_eq y
      fin_cases k
      exacts [⟨x, rfl⟩, ⟨_, (h.apply_eq_iff _ x).2 ⟨hb, rfl⟩⟩]
    have hzero : P.toFun (j 0 (0 : ℂ)) = ∞ := by
      rw [← hpole 1]
      exact congrArg _ ((h.apply_eq_iff _ _).2 ⟨hb, by simp⟩)
    have hval {z : ℂ} (hz : z ≠ 0) : P.toFun (j 0 z) = (p.eval z + q.eval (b / z) + c : ℂ) :=
      h.toFun_left z fun _ => hz
    rw [P.filter_branchPoints_eq (s := (nodePolynomial p q b).roots.map fun z : ℂ => j 0 z) hcomp,
      nodeBranch, nodeCritical, if_neg hb, Multiset.map_map, Multiset.map_map, Multiset.map_map]
    · exact Multiset.map_congr rfl fun z hz => hval (ne_zero_of_mem_roots hq hq0 hb hz)
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
      exact (hval (ne_zero_of_mem_roots hq hq0 hb hz)).trans_ne (coe_ne_infty _)
    · intro y hy
      obtain ⟨z, rfl⟩ := hsurj y
      induction z using OnePoint.rec with
      | infty => exact absurd (hpole 0) hy
      | coe z =>
        have hz : z ≠ 0 := by
          rintro rfl
          exact hy hzero
        rw [if_neg (hb' _), add_zero, P.mapRamification_apply (h.mdifferentiable 0) (h.injective 0)
          (φ := fun z => p.eval z + q.eval (b / z) + c)
          (Filter.mem_of_superset (isOpen_ne.mem_nhds hz) fun w hw => hval hw),
          ramification_eval_add_eval_div hp hp0 hz, ← Polynomial.count_roots]
        exact Multiset.count_map_eq_count' _ _ (hinj 0) z

/-! ### Disjoint unions -/

section Sum

attribute [local instance] sigmaChartedSpace riemannSurface_sigma

variable {a N : ℕ} {n : Fin a → ℕ} {μ : ∀ v, Fin (n v) → ℕ} {ν : Fin N → ℕ}
  (P : ∀ v, PolarMap (μ v)) (σ : (Σ v, Fin (n v)) ≃ Fin N)

/-- The branches of the nodes of a disjoint union are those of its parts. -/
theorem PolarMap.inSum_mem_branchSet_iff {v : Fin a} {x : (P v).curve.carrier} :
    inSum P σ v x ∈ (sumCurve P σ).branchSet ↔ x ∈ (P v).curve.branchSet := by
  simp only [NodalCurve.mem_branchSet_iff_exists_pair, nodePairs_sumCurve, mem_iUnion]
  constructor
  · rintro ⟨_, ⟨w, z, hz, rfl⟩, hx⟩
    obtain ⟨y, hy, e⟩ := Sym2.mem_map.1 hx
    obtain rfl : w = v := congrArg Sigma.fst e
    exact ⟨z, hz, injective_inSum P σ w e ▸ hy⟩
  · rintro ⟨z, hz, hx⟩
    exact ⟨_, ⟨v, z, hz, rfl⟩, Sym2.mem_map.2 ⟨x, hx, rfl⟩⟩

open scoped Classical in
/-- The part of a component of a disjoint union. -/
theorem PolarMap.componentBranchPoints_inSum (f : (sumCurve P σ).carrier → OnePoint ℂ) (v : Fin a)
    (x : (P v).curve.carrier) : componentBranchPoints (sumCurve P σ) f (inSum P σ v x) =
      componentBranchPoints (P v).curve (fun x => f (inSum P σ v x)) x := by
  have hemb : IsOpenEmbedding (inSum P σ v) := .sigmaMk (σ := fun v => (P v).curve.carrier)
  have himage : inSum P σ v '' connectedComponent x = connectedComponent (inSum P σ v x) :=
    image_connectedComponent_eq hemb isClosedMap_sigmaMk.isClosed_range x
  have hgenus : Surface.genus (connectedComponent (inSum P σ v x)) =
      Surface.genus (connectedComponent x) := by
    rw [← himage]
    exact genus_eq_of_homeomorph (hemb.isEmbedding.homeomorphImage _).symm
  have hcard : ((sumCurve P σ).branchSet ∩ connectedComponent (inSum P σ v x)).ncard =
      ((P v).curve.branchSet ∩ connectedComponent x).ncard := by
    rw [← himage, ← ncard_image_of_injective _ hemb.injective, ← image_preimage_inter]
    congr 3
    exact Set.ext fun y => inSum_mem_branchSet_iff P σ
  have hram y : mapRamification f (inSum P σ v y) =
      mapRamification (fun x => f (inSum P σ v x)) y :=
    mapRamification_eq_of_eventuallyEq (isLocalDiffeomorphAt_inSum P σ v y) .rfl
  unfold componentBranchPoints
  by_cases h : ∀ y ∈ connectedComponent x, f (inSum P σ v y) = f (inSum P σ v x)
  · rw [if_pos h, if_pos (by rw [← himage]; exact forall_mem_image.2 h), hgenus, hcard]
  · rw [if_neg h, if_neg (by rw [← himage]; exact fun h' => h (forall_mem_image.1 h')), ← himage,
      finsum_mem_image hemb.injective.injOn]
    simp only [hram, inSum_mem_branchSet_iff]

/-- **The branch points of a disjoint union** are those of its parts. -/
theorem PolarMap.branchPoints_sum (hσ : ∀ v i, ν (σ ⟨v, i⟩) = μ v i) :
    branchPoints (sum P σ hσ).curve (sum P σ hσ).toFun =
      ∑ v, branchPoints (P v).curve (P v).toFun := by
  have {m} (C : NodalCurve m) := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  let {m} (C : NodalCurve m) := Fintype.ofFinite (ConnectedComponents C.carrier)
  let e (p : Σ v, ConnectedComponents (P v).curve.carrier) :
      ConnectedComponents (sumCurve P σ).carrier := .mk (inSum P σ p.1 (componentPoint p.2))
  have hcomp (v) (x : (P v).curve.carrier) :
      inSum P σ v '' connectedComponent x = connectedComponent (inSum P σ v x) :=
    image_connectedComponent_eq (.sigmaMk (σ := fun v => (P v).curve.carrier))
      isClosedMap_sigmaMk.isClosed_range x
  have hmk {m} {C : NodalCurve m} (K : ConnectedComponents C.carrier) :
      ConnectedComponents.mk (componentPoint K) = K :=
    surjInv_eq ConnectedComponents.surjective_coe K
  have he : Bijective e := by
    constructor
    · rintro ⟨v, K⟩ ⟨w, L⟩ h
      obtain ⟨y, hy, h1⟩ := (hcomp w _).symm.subset (ConnectedComponents.coe_eq_coe'.1 h)
      obtain rfl : w = v := congrArg Sigma.fst h1
      rw [injective_inSum P σ w h1, ← ConnectedComponents.coe_eq_coe', hmk, hmk] at hy
      exact congrArg _ hy
    · intro K
      obtain ⟨⟨v, x⟩, rfl⟩ := ConnectedComponents.surjective_coe K
      refine ⟨⟨v, .mk x⟩, ConnectedComponents.coe_eq_coe'.2 ?_⟩
      exact hcomp v x ▸ mem_image_of_mem _ (ConnectedComponents.coe_eq_coe'.1 (hmk _))
  rw [branchPoints, finsum_eq_sum_of_fintype, ← he.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [branchPoints, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun K _ => ?_
  refine (componentBranchPoints_eq ?_).symm.trans (componentBranchPoints_inSum P σ _ v _)
  exact ConnectedComponents.coe_eq_coe'.1 (hmk _).symm

open scoped Classical in
/-- The branch points of a disjoint union that are no poles. -/
theorem PolarMap.filter_branchPoints_sum (hσ : ∀ v i, ν (σ ⟨v, i⟩) = μ v i)
    {B : Fin a → Multiset ℂ} (hB : ∀ v, (branchPoints (P v).curve (P v).toFun).filter (· ≠ ∞) =
      (B v).map ((↑) : ℂ → OnePoint ℂ)) :
    (branchPoints (sum P σ hσ).curve (sum P σ hσ).toFun).filter (· ≠ ∞) =
      (∑ v, B v).map ((↑) : ℂ → OnePoint ℂ) := by
  let φ : Multiset (OnePoint ℂ) →+ Multiset (OnePoint ℂ) :=
    ⟨⟨Multiset.filter (· ≠ ∞), Multiset.filter_zero _⟩, Multiset.filter_add _⟩
  refine (congrArg φ (branchPoints_sum P σ hσ)).trans ((map_sum φ _ _).trans ?_)
  refine (Finset.sum_congr rfl fun v _ => hB v).trans ?_
  exact (map_sum (Multiset.mapAddMonoidHom ((↑) : ℂ → OnePoint ℂ)) _ _).symm

end Sum

end GromovWitten
