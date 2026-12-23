/-
Domains of fewer curves from functions on the regions of a pair of curve families.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.SubfamilyPolygon
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.CLS.NoJumpConstant
import Canon.Lemmas.FloerAnalysis.HAT.CodeDomains

/-!
# Domains of fewer curves from the regions of a pair

Let `Q` be a pair of some curves of a pair `P`.  A domain of `Q` has, at the crossings of `P`, the
corners of its two ends.  Conversely let a function on the regions of `P` have the corners of two
tuples that differ only on the curves of `Q`, and let it vanish near their common points and near
the crossings of two curves that are left out.  Along a curve left out its jump is then constant,
hence zero, so it is a function on the regions of `Q` with the corners of the ends.

## Main results

* `FloerTheory.BorderedUniqueness.Subfamily.dartValue_defect_eq`: the corners of a domain.
* `FloerTheory.BorderedUniqueness.Subfamily.exists_extension`: the function on the regions of `Q`.
-/

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Cells
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Subfamily

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d d' : ℕ}
  {P : CurvePair S d} {Q : CurvePair S d'} {ι : Bool → Fin d' → Fin d}
  (hι : ∀ c k, Q.curve c k = P.curve c (ι c k))
  (hsmooth : ∀ c i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => P.curve c i (Circle.exp θ))

include hι

omit [RiemannSurface S] in
/-- A point of a curve left out is off the curves that are kept of that family. -/
theorem notMem_union_of_notMem_range {c : Bool} {k : Fin d} (hk : k ∉ range (ι c)) {z : S}
    (hz : z ∈ range (P.curve c k)) : z ∉ Q.union c := fun h => by
  obtain ⟨l, hl⟩ := mem_iUnion.1 h
  rw [hι c l] at hl
  exact disjoint_left.1 ((P.isCurveFamily c).disjoint fun e => hk ⟨l, e⟩) hl hz

include hsmooth

/-- At a crossing of the smaller pair a straightening chart of the larger is one of the
smaller. -/
theorem exists_straightening {p : S} (hp : p ∈ Q.crossings) :
    ∃ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening 1 p Ψ ∧
      (∀ z ∈ Ψ.source, (z ∈ P.union false ↔ (Ψ z).im = 0) ∧ (z ∈ P.union true ↔ (Ψ z).re = 0)) ∧
      ∀ z ∈ Ψ.source, (z ∈ Q.union false ↔ (Ψ z).im = 0) ∧ (z ∈ Q.union true ↔ (Ψ z).re = 0) := by
  classical
  have hp' : p ∈ P.crossings := crossings_subset hι hp
  obtain ⟨i, θ, hθ⟩ := P.exists_path_eq (c := false) hp'.1
  obtain ⟨j, ψ, hψ⟩ := P.exists_path_eq (c := true) hp'.2
  set U : Set S := ⋂ c, (⋃ k : {k : Fin d // k ∉ range (ι c)}, range (P.curve c k))ᶜ
  have hU : U ∈ 𝓝 p := by
    refine (isOpen_iInter_of_finite fun c => (isClosed_iUnion_of_finite fun k =>
      (P.isCurveFamily c).isClosed_range _).isOpen_compl).mem_nhds (mem_iInter.2 fun c hc => ?_)
    obtain ⟨⟨k, hk⟩, hpk⟩ := mem_iUnion.1 hc
    refine notMem_union_of_notMem_range hι hk hpk ?_
    cases c
    exacts [hp.1, hp.2]
  have hs : ∀ c k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun t : ℝ => P.curve c k (Circle.exp t) :=
    fun c k => (hsmooth c k).of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨_, _, Ψ, -, -, -, -, hΨ, hsub, -, -, hax⟩ := exists_straightening_crossing (n := 1)
    one_ne_zero (P.isCurveFamily false) (P.isCurveFamily true) P.crosses (hs false) (hs true)
    (hθ.trans hψ.symm) (U := U) (by rw [show P.curve false i (Circle.exp θ) = p from hθ]; exact hU)
  rw [show P.curve false i (Circle.exp θ) = p from hθ] at hΨ
  have hiff : ∀ c, ∀ z ∈ Ψ.source, z ∈ Q.union c ↔ z ∈ P.union c := fun c z hz => by
    refine ⟨fun h => union_subset hι c h, fun h => ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    by_cases hk' : k ∈ range (ι c)
    · obtain ⟨l, rfl⟩ := hk'
      exact mem_iUnion.2 ⟨l, by rw [hι c l]; exact hk⟩
    · exact absurd (mem_iUnion.2 ⟨⟨k, hk'⟩, hk⟩) (mem_iInter.1 (hsub hz) c)
  exact ⟨Ψ, hΨ, hax, fun z hz =>
    ⟨(hiff false z hz).trans (hax z hz).1, (hiff true z hz).trans (hax z hz).2⟩⟩

omit hι hsmooth [RiemannSurface S] in
open Classical in
/-- A point of the ends is a crossing of the smaller pair. -/
theorem count_eq_zero {z : SymmetricProductSpace S d'}
    (hz : z ∈ torus (Q.circles false) ∩ torus (Q.circles true)) {p : S} (hp : p ∉ Q.crossings) :
    (SymmetricProductSpace.points z).count p = 0 :=
  Multiset.count_eq_zero.2 fun h => hp (CurvePair.mem_crossings_of_mem_points hz h)

open Classical in
/-- **The corners of a domain of the smaller pair**, in the frames of the larger. -/
theorem dartValue_defect_eq [Nonempty S] {x y : SymmetricProductSpace S d'} {f : S → ℤ}
    {φ : WhitneyClass (torus (Q.circles false)) (torus (Q.circles true)) x y}
    (hdom : IsDomain (Q.circles false) (Q.circles true) φ f)
    (hx : x ∈ torus (Q.circles false) ∩ torus (Q.circles true))
    (hy : y ∈ torus (Q.circles false) ∩ torus (Q.circles true)) (p : P.Crossing) :
    P.dartValue f (p, 1) + P.dartValue f (p, 3) - P.dartValue f (p, 0) - P.dartValue f (p, 2) =
      ((SymmetricProductSpace.points y).count (p : S) : ℤ) -
        (SymmetricProductSpace.points x).count (p : S) := by
  have hf := CurvePair.isRegionConstant_of_isDomain hdom
  by_cases hp : (p : S) ∈ Q.crossings
  · obtain ⟨Ψ, hΨ, hP, hQ⟩ := exists_straightening hι hsmooth hp
    have h1 := CodeCells.alternatingSum_eq_dartValue (isRegionConstant hι hf) p hΨ hP
    have h2 := CodeCells.alternatingSum_eq_dartValue hf ⟨(p : S), hp⟩ hΨ hQ
    have h3 := CurvePair.dartValue_defect hdom ⟨(p : S), hp⟩
    dsimp only at h2 h3
    simp only [CurvePair.dartValue] at h1 h2 h3 ⊢
    omega
  · rw [count_eq_zero hx hp, count_eq_zero hy hp]
    rcases dartValue_pairs hι hf p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

omit hsmooth in
open Classical in
/-- Along a curve left out a function with the corners of the completed ends jumps by zero, when
it vanishes near the common point. -/
theorem hasJump_zero (c : Bool) {k : Fin d} (hk : k ∉ range (ι c)) {f : S → ℤ}
    {x y : SymmetricProductSpace S d'} (hx : x ∈ torus (Q.circles c))
    (hy : y ∈ torus (Q.circles c))
    {x' y' : SymmetricProductSpace S d} (hx' : x' ∈ torus (P.circles c))
    {r : Multiset S} (hxr : SymmetricProductSpace.points x' = r + SymmetricProductSpace.points x)
    (hyr : SymmetricProductSpace.points y' = r + SymmetricProductSpace.points y)
    {O : Set S} (hO : IsOpen O) (hr : ∀ q ∈ r, q ∈ O) (hOf : ∀ q ∈ O, f q = 0)
    {s t : Fin d → ℝ}
    (hs : SymmetricProductSpace.mk (fun i => P.curve c i (Circle.exp (s i))) = x')
    (ht : SymmetricProductSpace.mk (fun i => P.curve c i (Circle.exp (t i))) = y')
    (hjump : ∀ i θ, P.curve c i (Circle.exp θ) ∉ P.union (!c) →
      HasJump f (P.curve c i) θ (crossCount θ (s i) (t i)))
    {θ : ℝ} (hθ : P.curve c k (Circle.exp θ) ∉ P.union (!c)) :
    HasJump f (P.curve c k) θ 0 := by
  -- both ends have the common point on the curve
  have hmem : ∀ (z' : SymmetricProductSpace S d) (z : SymmetricProductSpace S d') (u : Fin d → ℝ),
      z ∈ torus (Q.circles c) →
      SymmetricProductSpace.points z' = r + SymmetricProductSpace.points z →
      SymmetricProductSpace.mk (fun i => P.curve c i (Circle.exp (u i))) = z' →
      P.curve c k (Circle.exp (u k)) ∈ r := by
    intro z' z u hz hzr hu
    have : P.curve c k (Circle.exp (u k)) ∈ SymmetricProductSpace.points z' := by
      rw [← hu, SymmetricProductSpace.mem_points_mk]; exact ⟨k, rfl⟩
    rw [hzr, Multiset.mem_add] at this
    refine this.resolve_right fun hm => ?_
    obtain ⟨l, hl, hlon, -⟩ := CurvePair.exists_lift_of_mem_torus c hz
    rw [← hl, SymmetricProductSpace.mem_points_mk] at hm
    obtain ⟨a, ha⟩ := hm
    exact notMem_union_of_notMem_range hι hk (mem_range_self (Circle.exp (u k)))
      (mem_iUnion.2 ⟨a, ha ▸ hlon a⟩)
  have hsk := hmem x' x s hx hxr hs
  have htk := hmem y' y t hy hyr ht
  have heq : Circle.exp (s k) = Circle.exp (t k) := by
    obtain ⟨w, hw, hwon, -⟩ := CurvePair.exists_lift_of_mem_torus c hx'
    have key : ∀ q ∈ r, q ∈ range (P.curve c k) → q = w k := fun q hq hqk => by
      have : q ∈ SymmetricProductSpace.points x' := by
        rw [hxr, Multiset.mem_add]; exact .inl hq
      rw [← hw, SymmetricProductSpace.mem_points_mk] at this
      obtain ⟨a, ha⟩ := this
      obtain rfl : a = k := by
        by_contra hne
        exact disjoint_left.1 ((P.isCurveFamily c).disjoint hne) (ha ▸ hwon a) hqk
      exact ha.symm
    exact (P.isCurveFamily c).injective k
      ((key _ hsk (mem_range_self _)).trans (key _ htk (mem_range_self _)).symm)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 heq
  have hcount : ∀ φ, crossCount φ (s k) (t k) = -m := fun φ => by
    have h2π : (2 * π : ℝ) ≠ 0 := by positivity
    rw [crossCount, show (s k - φ) / (2 * π) = (t k - φ) / (2 * π) + m by
      rw [hm]; field_simp; ring, Int.floor_add_intCast]
    ring
  rw [show (0 : ℤ) = crossCount θ (s k) (t k) by
    rw [hcount]
    -- near the common point the jump is zero
    have hcont : Continuous fun φ : ℝ => P.curve c k (Circle.exp φ) :=
      ((P.isCurveFamily c).continuous k).comp Circle.exp.continuous
    obtain ⟨φ, hφO, hφ⟩ := (((hcont.tendsto (s k)).mono_left nhdsWithin_le_nhds).eventually
      (hO.eventually_mem (hr _ hsk)) |>.and (P.eventually_not_mem_crossings c k (s k))).exists
    have hφ' : P.curve c k (Circle.exp φ) ∉ P.union (!c) := fun e =>
      hφ (P.path_mem_crossings_iff.2 e)
    have h0 : HasJump f (P.curve c k) φ 0 := by
      have ht := tendsto_sidePoint (P.curve c k) φ
      have hn : Tendsto (fun ε : ℝ => sidePoint (P.curve c k) φ (-ε)) (𝓝 0)
          (𝓝 (P.curve c k (Circle.exp φ))) := ht.comp (by simpa using tendsto_neg (0 : ℝ))
      filter_upwards [nhdsWithin_le_nhds (ht.eventually (hO.eventually_mem hφO)),
        nhdsWithin_le_nhds (hn.eventually (hO.eventually_mem hφO))] with ε h1 h2
      rw [hOf _ h1, hOf _ h2, sub_self]
    exact (h0.unique (hjump k φ hφ')).trans (hcount φ)]
  exact hjump k θ hθ

open Classical in
/-- **Extension to the regions of the smaller pair.**  A function on the regions of the larger
pair with the corners of the completed ends, zero on an open set with the common points and the
crossings off the smaller pair, is off the larger pair a function on the regions of the smaller,
and this has the corners of the ends. -/
theorem exists_extension {f₀ : S → ℤ} (hf₀ : P.IsRegionConstant f₀)
    {x y : SymmetricProductSpace S d'}
    (hx : x ∈ torus (Q.circles false) ∩ torus (Q.circles true))
    (hy : y ∈ torus (Q.circles false) ∩ torus (Q.circles true))
    {x' y' : SymmetricProductSpace S d}
    (hx' : x' ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hy' : y' ∈ torus (P.circles false) ∩ torus (P.circles true)) {r : Multiset S}
    (hxr : SymmetricProductSpace.points x' = r + SymmetricProductSpace.points x)
    (hyr : SymmetricProductSpace.points y' = r + SymmetricProductSpace.points y)
    (hK : DomainBoundary.HasCorners (P.union false) (P.union true) f₀ x' y')
    {O : Set S} (hO : IsOpen O) (hr : ∀ q ∈ r, q ∈ O) (hOf : ∀ q ∈ O, f₀ q = 0)
    (hcr : ∀ q ∈ P.crossings, q ∈ Q.off → q ∈ O) :
    ∃ f : S → ℤ, Q.IsRegionConstant f ∧ EqOn f f₀ P.off ∧
      DomainBoundary.HasCorners (Q.union false) (Q.union true) f x y := by
  have hA := P.isCurveFamily false
  have hB := P.isCurveFamily true
  have hregA : ∀ z ∉ (⋃ k, range (P.curve false k)) ∪ ⋃ k, range (P.curve true k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (P.curve false k)) ∪
        ⋃ k, range (P.curve true k))ᶜ z, f₀ w = f₀ z := hf₀
  obtain ⟨sa, ta, sb, tb, hsa, hta, hsb, htb, hja, hjb⟩ :=
    DomainBoundary.exists_boundary hA hB P.crosses hregA hK hx' hy'
  have hloc : ∀ q ∈ P.off, ∀ᶠ z in 𝓝 q, f₀ z = f₀ q := fun q hq => by
    have := ChartedSpace.locallyConnectedSpace ℂ S
    exact eventually_of_mem (P.isOpen_off.connectedComponentIn.mem_nhds
      (mem_connectedComponentIn hq)) fun z hz => hf₀ q hq z hz
  -- one value near every point off the smaller pair
  have hnear : ∀ q ∈ Q.off, ∃ v, HasValueNear (P.curve false) (P.curve true) f₀ q v := by
    intro q hq
    by_cases hP : q ∈ P.off
    · exact ⟨f₀ q, (hloc q hP).mono fun z hz _ => hz, subset_closure hP⟩
    by_cases hc : q ∈ P.crossings
    · exact ⟨0, eventually_of_mem (hO.mem_nhds (hcr q hc hq)) fun z hz _ => hOf z hz,
        P.dense_off q⟩
    by_cases h1 : q ∈ P.union false
    · obtain ⟨k, θ, rfl⟩ := P.exists_path_eq h1
      have hoff : P.curve false k (Circle.exp θ) ∉ P.union true := fun e => hc ⟨h1, e⟩
      refine exists_hasValueNear_of_mem_lower hA hB hloc k θ
        (fun j hj => hoff (mem_iUnion.2 ⟨j, hj⟩))
        (hasJump_zero hι false (fun hk => ?_) hx.1 hy.1 hx'.1 hxr hyr hO hr hOf hsa hta hja hoff)
      obtain ⟨l, hl⟩ := hk
      exact Q.mem_off_iff.1 hq false
        (mem_iUnion.2 ⟨l, by rw [hι false l, hl]; exact mem_range_self _⟩)
    · have h2 : q ∈ P.union true := by
        by_contra h2
        exact hP (P.mem_off_iff.2 (Bool.forall_bool.2 ⟨h1, h2⟩))
      obtain ⟨k, θ, rfl⟩ := P.exists_path_eq h2
      have hjz := hasJump_zero hι true (θ := θ) (fun hk => by
          obtain ⟨l, hl⟩ := hk
          exact Q.mem_off_iff.1 hq true
            (mem_iUnion.2 ⟨l, by rw [hι true l, hl]; exact mem_range_self _⟩))
        hy.2 hx.2 hy'.2 hyr hxr hO hr hOf hsb htb hjb h1
      have hloc' : ∀ p ∈ offCurves (range ∘ P.curve true) (range ∘ P.curve false),
          ∀ᶠ z in 𝓝 p, f₀ z = f₀ p := by
        rw [offCurves_swap]; exact hloc
      obtain ⟨v, hv, hcl⟩ := exists_hasValueNear_of_mem_lower hB hA hloc' k θ
        (fun j hj => h1 (mem_iUnion.2 ⟨j, hj⟩)) hjz
      rw [offCurves_swap] at hv hcl
      exact ⟨v, hv, hcl⟩
  choose! v hv using hnear
  have heq : EqOn v f₀ P.off := fun q hq => ((hv q (off_subset hι hq)).1.self_of_nhds hq).symm
  have hvloc : ∀ q ∈ Q.off, ∀ᶠ z in 𝓝 q, v z = v q := fun q hq => by
    filter_upwards [(hv q hq).1.eventually_nhds, Q.isOpen_off.mem_nhds hq] with z hz hzQ
    obtain ⟨w, hw, hwo⟩ := mem_closure_iff_nhds.1 (hv z hzQ).2 _ (inter_mem hz (hv z hzQ).1)
    exact (hw.2 hwo).symm.trans (hw.1 hwo)
  refine ⟨v, fun q hq z hz => ?_, heq, fun p hp => ?_⟩
  · have hc : ContinuousOn v Q.off := fun a ha =>
      (tendsto_nhds_of_eventually_eq (hvloc a ha)).mono_left nhdsWithin_le_nhds
    exact isPreconnected_connectedComponentIn.constant
      (hc.mono (connectedComponentIn_subset _ _)) hz (mem_connectedComponentIn hq)
  · obtain ⟨Ψ, hΨ, hP, hQ⟩ := exists_straightening hι hsmooth hp
    obtain ⟨Ψ₀, hΨ₀, hP₀, hK₀⟩ := hK p (crossings_subset hι hp)
    refine ⟨Ψ, hΨ, hQ, ?_⟩
    have hsum := (CornerChart.alternatingSum_eq_of_isStraightening hregA one_ne_zero one_ne_zero
      hΨ hΨ₀ hP hP₀).trans hK₀
    have hc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hP
    have hq : ∀ j, v (quadrantPoint (CornerChart.onUniv Ψ) j) =
        f₀ (quadrantPoint (CornerChart.onUniv Ψ) j) := fun j =>
      heq (quadrantPoint_mem_offCurves hc j)
    rw [hxr, hyr, Multiset.count_add, Multiset.count_add] at hsum
    push_cast at hsum
    simp only [CornerChart.alternatingSum, hq] at hsum ⊢
    omega

end FloerTheory.BorderedUniqueness.Subfamily

end
