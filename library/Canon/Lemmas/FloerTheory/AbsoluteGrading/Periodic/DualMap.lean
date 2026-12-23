/-
The map to the circle dual to a cycle of paths.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.CycleClass
import Mathlib.Topology.PartitionOfUnity

/-!
# The map dual to a cycle

For a cycle with thin support on a closed surface the crossing counts of short paths off its ends
are a cocycle of integers, for a multiple of the cycle, whose averages by a partition of unity
are logarithms of one map to the circle.  The turns of this map along a path differ from the
crossing sum with the cycle by the change of one function of the ends, so along a cycle they are
equal: the crossing sum with a fixed cycle is the value of the class of the moving one.

## Main definitions

* `FloerTheory.AbsoluteGrading.chainSupport`: the points of the paths of a chain.

## Main results

* `FloerTheory.AbsoluteGrading.exists_dualMap`: the map.
-/

noncomputable section

open Set Metric Bruschlinsky FloerAnalysis FloerAnalysis.IND HeegaardFloer
open scoped Manifold ContDiff Topology Real unitInterval

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S]

/-- The points of the paths of a chain, read on the interval. -/
def chainSupport (R : Chain S) : Set S := ⋃ δ ∈ R.support, δ '' Icc 0 1

/-- The ends of the paths of a chain. -/
def chainEnds (R : Chain S) : Set S := ⋃ δ ∈ R.support, {δ 0, δ 1}

omit [TopologicalSpace S] in
/-- The ends are finitely many. -/
theorem finite_chainEnds (R : Chain S) : (chainEnds R).Finite :=
  R.support.finite_toSet.biUnion fun _ _ => toFinite _

omit [TopologicalSpace S] in
/-- The ends are points of the paths. -/
theorem chainEnds_subset (R : Chain S) : chainEnds R ⊆ chainSupport R := by
  simp only [chainEnds, chainSupport, iUnion_subset_iff]
  intro δ hδ p hp
  refine mem_iUnion₂.2 ⟨δ, hδ, ?_⟩
  rcases hp with rfl | rfl
  exacts [⟨0, left_mem_Icc.2 zero_le_one, rfl⟩, ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩]

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {R : Chain S}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A path off the ends, with its ends off the support, is apart from the chain. -/
theorem endsApart_of_avoids {a b : S} {γ : Path a b} (hγ : Disjoint (range γ) (chainEnds R))
    (ha : a ∉ chainSupport R) (hb : b ∉ chainSupport R) {δ : ℝ → S} (hδ : δ ∈ R.support) :
    EndsApart γ.extend δ 0 1 0 1 := by
  refine endsApart_iff.2 ⟨fun x _ => ?_, fun t ht => ?_⟩
  · have hx : γ.extend x ∈ range γ := γ.extend_range ▸ mem_range_self x
    exact ⟨fun e => disjoint_left.1 hγ hx (mem_iUnion₂.2 ⟨δ, hδ, Or.inl e⟩),
      fun e => disjoint_left.1 hγ hx (mem_iUnion₂.2 ⟨δ, hδ, Or.inr e⟩)⟩
  · rw [Path.extend_zero, Path.extend_one]
    exact ⟨fun e => ha (mem_iUnion₂.2 ⟨δ, hδ, t, ht, e.symm⟩),
      fun e => hb (mem_iUnion₂.2 ⟨δ, hδ, t, ht, e.symm⟩)⟩

/-- The crossing sum of a path off the ends is additive under composition. -/
theorem crossSum_trans (hR : IsCycle R) {a b c : S} {γ : Path a b} {γ' : Path b c}
    (hγ : Disjoint (range γ) (chainEnds R)) (hγ' : Disjoint (range γ') (chainEnds R))
    (ha : a ∉ chainSupport R) (hb : b ∉ chainSupport R) (hc : c ∉ chainSupport R) :
    crossSum (Finsupp.single (γ.trans γ').extend (1 : ℚ)) R =
      crossSum (Finsupp.single γ.extend 1) R + crossSum (Finsupp.single γ'.extend 1) R := by
  have hT : Disjoint (range (γ.trans γ')) (chainEnds R) := by
    rw [Path.trans_range, disjoint_union_left]; exact ⟨hγ, hγ'⟩
  refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
  rw [Rat.cast_add, add_mul,
    crossSum_single_mul (γ.trans γ').continuous_extend hR.continuous fun δ hδ =>
      endsApart_of_avoids hT ha hc hδ,
    crossSum_single_mul γ.continuous_extend hR.continuous fun δ hδ =>
      endsApart_of_avoids hγ ha hb hδ,
    crossSum_single_mul γ'.continuous_extend hR.continuous fun δ hδ =>
      endsApart_of_avoids hγ' hb hc hδ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  rw [pairIncrement_trans γ γ' (hR.continuous δ hδ) (endsApart_of_avoids hγ ha hb hδ)
    (endsApart_of_avoids hγ' hb hc hδ)]
  exact mul_add _ _ _

variable [CompactSpace S]

/-- **The dual map.**  For a cycle with thin support there are a non-zero integer `m` and a map
`u` to the circle with `m` times the crossing sum of an apart cycle with it equal to the value of
the class of that cycle on `u`. -/
theorem exists_dualMap (hR : IsCycle R) (hthin : IsThin (chainSupport R)) :
    ∃ (m : ℤ) (u : C(S, Circle)), m ≠ 0 ∧ ∀ P : Chain S, IsCycle P → AreApart P R →
      (m : ℚ) * crossSum P R = chainClass P (cls u) := by
  classical
  set T := chainSupport R with hT
  set E := chainEnds R with hE
  have hTd : Dense Tᶜ := interior_eq_empty_iff_dense_compl.1 hthin.2
  have hTo : IsOpen Tᶜ := hthin.1.isOpen_compl
  have hET : ∀ {p : S}, p ∉ T → p ∉ E := fun hp h => hp (chainEnds_subset R h)
  -- the multiple with integral coefficients
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun δ : R.support => R δ)
  set Z : (ℝ → S) → ℚ := fun γ => ((m : ℤ) : ℚ) * crossSum (Finsupp.single γ 1) R with hZ
  have hint : ∀ γ, ∃ n : ℤ, Z γ = n := fun γ => by
    choose k hk using hm
    refine ⟨∑ δ : R.support, k δ * crossCount id γ δ, ?_⟩
    simp only [hZ, crossSum]
    rw [Finsupp.linearCombination_single, one_smul]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum,
      Int.cast_sum, Int.cast_mul]
    rw [← Finset.sum_coe_sort R.support]
    refine Finset.sum_congr rfl fun δ _ => ?_
    have := hk δ
    simp only [zsmul_eq_mul] at this
    rw [show ((k δ : ℤ) : ℚ) = (algebraMap ℤ ℚ) (k δ) from rfl, this]
    ring
  have hZtrans : ∀ {a b c : S} (γ : Path a b) (γ' : Path b c), Disjoint (range γ) E →
      Disjoint (range γ') E → a ∉ T → b ∉ T → c ∉ T →
      Z (γ.trans γ').extend = Z γ.extend + Z γ'.extend := fun γ γ' h h' ha hb hc => by
    simp only [hZ]; rw [crossSum_trans hR h h' ha hb hc, mul_add]
  have hZdisc : ∀ (D : Disc S) {a b : S} (γ γ' : Path a b), range γ ⊆ D.set \ E →
      range γ' ⊆ D.set \ E → a ∉ T → b ∉ T → Z γ.extend = Z γ'.extend := fun D a b γ γ' h h' ha hb => by
    simp only [hZ]
    rw [crossSum_eq_of_disc D γ.continuous_extend γ'.continuous_extend
      (fun x => (h (γ.extend_range ▸ mem_range_self x)).1)
      (fun x => (h' (γ'.extend_range ▸ mem_range_self x)).1) (by simp) (by simp) hR
      (fun δ hδ => endsApart_of_avoids (disjoint_left.2 fun p hp => (h hp).2) ha hb hδ)
      fun δ hδ => endsApart_of_avoids (disjoint_left.2 fun p hp => (h' hp).2) ha hb hδ]
  -- the cover, its base points and the partition of unity
  choose D₀ hD₀ using fun q : S => exists_disc (U := (univ : Set S)) (Filter.univ_mem : univ ∈ 𝓝 q)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun q => (D₀ q).set)
    (fun q => (D₀ q).isOpen_set) fun q _ => mem_iUnion.2 ⟨q, (hD₀ q).1⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (s := (univ : Set S)) isClosed_univ
    (fun i : t => (D₀ i.1).set) (fun i => (D₀ i.1).isOpen_set) fun p hp => by
      obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (ht hp)
      exact mem_iUnion.2 ⟨⟨q, hq⟩, hpq⟩
  choose x hx using fun i : t => (hTd.inter_open_nonempty _ (D₀ i.1).isOpen_set ⟨i.1, (hD₀ i.1).1⟩)
  let a : t → S → ℚ := fun i w =>
    if h : w ∈ (D₀ i.1).set ∧ w ∉ T then
      Z (exists_path_in_disc_avoiding (D₀ i.1) (finite_chainEnds R) h.1 (hx i).1 (hET h.2)
        (hET (hx i).2)).choose.extend
    else 0
  let f : S → ℝ := fun w => ∑ i, ρ i w * a i w
  -- near each point: a disc, a point off the support and the averaged values
  have hnb : ∀ q : S, ∃ N : Disc S, q ∈ N.set ∧ ∀ i, q ∈ tsupport (ρ i) ∧ N.set ⊆ (D₀ i.1).set ∨
      Disjoint N.set (tsupport (ρ i)) := fun q => by
    obtain ⟨N, hqN, hN⟩ := exists_disc (q := q)
      (U := ⋂ i, if q ∈ tsupport (ρ i) then (D₀ i.1).set else (tsupport (ρ i))ᶜ) (by
        refine Filter.iInter_mem.2 fun i => ?_
        split_ifs with h
        exacts [(D₀ i.1).isOpen_set.mem_nhds (hρ i h),
          (isClosed_tsupport _).isOpen_compl.mem_nhds h])
    refine ⟨N, hqN, fun i => ?_⟩
    have hi := hN.trans (iInter_subset _ i)
    split_ifs at hi with h
    exacts [Or.inl ⟨h, hi⟩, Or.inr (disjoint_left.2 hi)]
  choose N hqN hN using hnb
  choose y hy using fun q : S => hTd.inter_open_nonempty _ (N q).isOpen_set ⟨q, hqN q⟩
  let g : S → S → ℝ := fun q w => ∑ i, ρ i w * a i (y q)
  have hg : ∀ q, Continuous (g q) := fun q =>
    continuous_finsetSum _ fun i _ => (ρ i).continuous.mul continuous_const
  -- on a small disc `f` is a crossing number plus the average
  have hfg : ∀ q w, w ∉ T → ∀ γ : Path w (y q), range γ ⊆ (N q).set \ E →
      f w = g q w + (Z γ.extend : ℝ) := by
    intro q w hw γ hγ
    have hwN : w ∈ (N q).set := (hγ ⟨0, γ.source⟩).1
    have hterm : ∀ i, ρ i w * (a i w : ℝ) = ρ i w * (a i (y q) + Z γ.extend : ℝ) := by
      intro i
      rcases hN q i with ⟨-, hi⟩ | hi
      · congr 1
        have h₁ : w ∈ (D₀ i.1).set ∧ w ∉ T := ⟨hi hwN, hw⟩
        have h₂ : y q ∈ (D₀ i.1).set ∧ y q ∉ T := ⟨hi (hy q).1, (hy q).2⟩
        simp only [a, dif_pos h₁, dif_pos h₂]
        generalize_proofs e₁ e₂
        rw [hZdisc _ e₁.choose (γ.trans e₂.choose) e₁.choose_spec
          (range_trans_subset (hγ.trans (sdiff_subset_sdiff_left hi)) e₂.choose_spec) hw (hx i).2,
          hZtrans γ e₂.choose (disjoint_left.2 fun p hp => (hγ hp).2)
            (disjoint_left.2 fun p hp => (e₂.choose_spec hp).2) hw (hy q).2 (hx i).2]
        push_cast
        exact add_comm _ _
      · rw [show ρ i w = 0 from image_eq_zero_of_notMem_tsupport fun h =>
          disjoint_left.1 hi hwN h, zero_mul, zero_mul]
    simp only [f, g, hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [show ∑ i, ρ i w = 1 by rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ w),
      one_mul]
  have hpath : ∀ q w, w ∈ (N q).set → w ∉ T →
      ∃ γ : Path w (y q), range γ ⊆ (N q).set \ E := fun q w hw hwT =>
    exists_path_in_disc_avoiding (N q) (finite_chainEnds R) hw (hy q).1 (hET hwT) (hET (hy q).2)
  -- the map
  have hexp : ∀ q w, w ∈ (N q).set →
      Circle.exp (2 * π * g q w) = Circle.exp (2 * π * g w w) := by
    intro q w hw
    have hset : IsOpen ((N q).set ∩ (N w).set) := (N q).isOpen_set.inter (N w).isOpen_set
    have heq : EqOn (fun p => Circle.exp (2 * π * g q p)) (fun p => Circle.exp (2 * π * g w p))
        ((N q).set ∩ (N w).set ∩ Tᶜ) := by
      intro p hp
      obtain ⟨γ, hγ⟩ := hpath q p hp.1.1 hp.2
      obtain ⟨γ', hγ'⟩ := hpath w p hp.1.2 hp.2
      obtain ⟨n, hn⟩ := hint γ.extend
      obtain ⟨n', hn'⟩ := hint γ'.extend
      refine Circle.exp_eq_exp.2 ⟨n' - n, ?_⟩
      have e := (hfg q p hp.2 γ hγ).symm.trans (hfg w p hp.2 γ' hγ')
      rw [hn, hn'] at e
      push_cast at e ⊢
      linear_combination 2 * π * e
    exact heq.closure (Circle.exp.continuous.comp (continuous_const.mul (hg q)))
      (Circle.exp.continuous.comp (continuous_const.mul (hg w)))
      (hTd.open_subset_closure_inter hset ⟨hw, hqN w⟩)
  let u : C(S, Circle) := ⟨fun w => Circle.exp (2 * π * g w w), continuous_iff_continuousAt.2
    fun q => ((Circle.exp.continuous.comp (continuous_const.mul (hg q))).continuousAt).congr
      (Filter.eventuallyEq_of_mem ((N q).isOpen_set.mem_nhds (hqN q)) (hexp q))⟩
  refine ⟨m, u, nonZeroDivisors.coe_ne_zero m, fun P hP hPR => ?_⟩
  -- the defect of a path off the ends
  have := locallyPathConnectedSpace_compl (finite_chainEnds R)
  let V : Set ↥Eᶜ := Subtype.val ⁻¹' Tᶜ
  have hVd : Dense V := hTd.preimage (finite_chainEnds R).isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap
  have hdef : ∀ {p p' : ↥Eᶜ} (γ : Path p p'), p ∈ V → p' ∈ V →
      turns u (γ.map continuous_subtype_val).extend =
        2 * π * Complex.I * ((Z (γ.map continuous_subtype_val).extend : ℂ) + (f p' - f p)) := by
    have havoid : ∀ {p p' : ↥Eᶜ} (γ : Path p p'),
        Disjoint (range (γ.map continuous_subtype_val)) E := fun γ =>
      disjoint_left.2 fun _ ⟨s, hs⟩ => hs ▸ (γ s).2
    refine fun {p p'} γ hp hp' => forall_path_of_cover (X := ↥Eᶜ) hVd
      (fun p p' γ => p ∈ V → p' ∈ V → turns u (γ.map continuous_subtype_val).extend =
        2 * π * Complex.I * ((Z (γ.map continuous_subtype_val).extend : ℂ) + (f p' - f p)))
      (fun p p' γ γ' h hγ hp hp' => ?_) (fun p p' p'' γ γ' hp hp' hp'' hγ hγ' _ _ => ?_)
      (fun q => ?_) γ hp hp' hp hp'
    · rw [← turns_eq_of_homotopic u (h.map ⟨_, continuous_subtype_val⟩), hγ hp hp']
      suffices e : Z (γ.map continuous_subtype_val).extend =
          Z (γ'.map continuous_subtype_val).extend by rw [e]
      simp only [hZ]
      congr 1
      refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
      rw [crossSum_single_mul (Path.continuous_extend _) hR.continuous fun δ hδ =>
          endsApart_of_avoids (havoid γ) hp hp' hδ,
        crossSum_single_mul (Path.continuous_extend _) hR.continuous fun δ hδ =>
          endsApart_of_avoids (havoid γ') hp hp' hδ]
      refine Finset.sum_congr rfl fun δ hδ => ?_
      congr 1
      exact pairIncrement_eq_of_homotopic h (hR.continuous δ hδ)
        (fun h => h (mem_iUnion₂.2 ⟨δ, hδ, Or.inl rfl⟩))
        (fun h => h (mem_iUnion₂.2 ⟨δ, hδ, Or.inr rfl⟩))
        (fun t ht e => hp (mem_iUnion₂.2 ⟨δ, hδ, t, ht, e.symm⟩))
        fun t ht e => hp' (mem_iUnion₂.2 ⟨δ, hδ, t, ht, e.symm⟩)
    · rw [Path.map_trans, turns_trans, hZtrans _ _ (havoid γ) (havoid γ') hp hp' hp'',
        hγ hp hp', hγ' hp' hp'']
      push_cast
      ring
    · refine ⟨Subtype.val ⁻¹' (N q).set, (N q).isOpen_set.preimage continuous_subtype_val, hqN q,
        fun p p' γ hγ _ _ hp hp' => ?_⟩
      set c := γ.map continuous_subtype_val
      have hc : range c ⊆ (N q).set \ E := range_subset_iff.2 fun s =>
        ⟨hγ (mem_range_self s), (γ s).2⟩
      obtain ⟨η, hη⟩ := hpath q p' (hc ⟨1, c.target⟩).1 hp'
      rw [turns_eq_of_lift (u := u) (γ := c.extend) (F := fun s => 2 * π * g q (c.extend s))
        (continuous_const.mul ((hg q).comp c.continuous_extend)).continuousOn fun s _ =>
          (hexp q _ (hc (c.extend_range ▸ mem_range_self s)).1).symm]
      have e1 := hfg q p hp (c.trans η) (range_trans_subset hc hη)
      rw [hZtrans c η (havoid γ) (disjoint_left.2 fun r hr => (hη hr).2) hp hp' (hy q).2] at e1
      rw [e1, hfg q p' hp' η hη]
      simp only [Path.extend_zero, Path.extend_one]
      push_cast
      ring
  -- the paths of the cycle
  have hsum : ∀ γ ∈ P.support,
      turns u γ = 2 * π * Complex.I * ((Z γ : ℂ) + (f (γ 1) - f (γ 0))) := by
    intro γ hγ
    have hγc := hP.continuous γ hγ
    have hmem : ∀ s : I, γ s ∈ Eᶜ := fun s hs => by
      obtain ⟨δ, hδ, e | e⟩ := mem_iUnion₂.1 hs
      exacts [((endsApart_iff.1 (hPR γ hγ δ hδ)).1 s s.2).1 e,
        ((endsApart_iff.1 (hPR γ hγ δ hδ)).1 s s.2).2 e]
    have hends : γ 0 ∉ T ∧ γ 1 ∉ T := by
      constructor <;> rintro h <;> obtain ⟨δ, hδ, t, ht, e⟩ := mem_iUnion₂.1 h
      exacts [((endsApart_iff.1 (hPR γ hγ δ hδ)).2 t ht).1 e.symm,
        ((endsApart_iff.1 (hPR γ hγ δ hδ)).2 t ht).2 e.symm]
    let c : Path (⟨γ 0, hmem 0⟩ : ↥Eᶜ) ⟨γ 1, hmem 1⟩ :=
      { toFun := fun s => ⟨γ s, hmem s⟩
        continuous_toFun := (hγc.comp continuous_subtype_val).subtype_mk _
        source' := rfl
        target' := rfl }
    have hext : EqOn (c.map continuous_subtype_val).extend γ (uIcc 0 1) := fun s hs => by
      rw [uIcc_of_le zero_le_one] at hs
      rw [Path.extend_apply _ hs]
      rfl
    have hap : ∀ δ ∈ R.support, EndsApart γ δ 0 1 0 1 := fun δ hδ => hPR γ hγ δ hδ
    have hap' : ∀ δ ∈ R.support, EndsApart (c.map continuous_subtype_val).extend δ 0 1 0 1 :=
      fun δ hδ => endsApart_of_avoids (disjoint_left.2 fun _ ⟨s, hs⟩ => hs ▸ hmem s) hends.1
        hends.2 hδ
    have eZ : Z (c.map continuous_subtype_val).extend = Z γ := by
      simp only [hZ]
      congr 1
      refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
      rw [crossSum_single_mul (Path.continuous_extend _) hR.continuous hap',
        crossSum_single_mul hγc hR.continuous hap]
      refine Finset.sum_congr rfl fun δ hδ => ?_
      rw [pairIncrement_congr (Path.continuous_extend _) hγc (hR.continuous δ hδ)
        (hR.continuous δ hδ) hext (eqOn_refl _ _) (hap δ hδ)]
    rw [← turns_congr u hext, hdef c hends.1 hends.2, eZ]
  refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
  rw [chainClass_mul_eq hP, Finset.sum_congr rfl fun γ hγ => by rw [hsum γ hγ]]
  have hz := sum_ends_eq_zero hP.boundary fun p => 2 * π * Complex.I * (f p : ℂ)
  have hlin : ((m : ℤ) : ℚ) * crossSum P R = ∑ γ ∈ P.support, P γ * Z γ := by
    conv_lhs => rw [← Finsupp.sum_single P, Finsupp.sum, map_sum, LinearMap.sum_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, smul_eq_mul]
    simp only [hZ]
    exact mul_left_comm _ _ _
  rw [hlin, Rat.cast_sum, Finset.sum_mul, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← neg_eq_zero,
    ← Finset.sum_neg_distrib, ← hz]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Rat.smul_def]
  push_cast
  ring

end FloerTheory.AbsoluteGrading
