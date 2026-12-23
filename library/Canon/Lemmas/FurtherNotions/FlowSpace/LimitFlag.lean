/-
The limit flags of a Borel–Anosov representation at the boundary of the group.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.FlagLines
import Canon.Lemmas.FurtherNotions.FlowSpace.GromovProjection

/-!
# Limit flags

Let the singular values of a representation of a word-hyperbolic group separate linearly in the word
length.  When the elements of the group go to a point of the boundary, that is when their Gromov
products tend to infinity, the flags of the left singular vectors of their matrices converge.  The
limits are exponentially close in the Gromov product of the directions, and the matrices carry them
to each other.

## Main definitions

* `FurtherNotions.FlowSpace.IsProjChain Q`: projections of ranks `0, …, m` whose images increase.
* `FurtherNotions.FlowSpace.chainFlag Q`: the flag of their images.
* `FurtherNotions.FlowSpace.GoTogether S l l'`: the Gromov products tend to infinity along two filters.
* `FurtherNotions.FlowSpace.limitProj ρ l p`: the projections to the members of the limit flag.

## Main results

* `FurtherNotions.FlowSpace.tendsto_topProj`
* `FurtherNotions.FlowSpace.exists_norm_limitProj_sub_le`
* `FurtherNotions.FlowSpace.chainFlag_limitProj_map_mul`
-/

open Matrix FockGoncharov Topology Filter FurtherNotions.Anosov
open SimpleGraph (mulCayley)
open scoped MatrixGroups Matrix.Norms.L2Operator

namespace FurtherNotions.FlowSpace

/-! ### Chains of projections -/

section Chain

variable {m : ℕ} {Q Q' : ℕ → Matrix (Fin m) (Fin m) ℝ}

/-- The matrices `Q 0, …, Q m` are projections of ranks `0, …, m`, their images increase and their
kernels decrease. -/
structure IsProjChain (Q : ℕ → Matrix (Fin m) (Fin m) ℝ) : Prop where
  mul_eq : ∀ p q, p ≤ q → q ≤ m → Q q * Q p = Q p ∧ Q p * Q q = Q p
  trace_eq : ∀ p ≤ m, (Q p).trace = p

theorem IsProjChain.isLineSplitting (h : IsProjChain Q) :
    IsLineSplitting fun i : Fin m => Q (i + 1) - Q i := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · have hi := i.2
    have hj := j.2
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hij' : (i : ℕ) < j := hij
      rw [if_neg hij.ne, sub_mul, mul_sub, mul_sub, (h.mul_eq (i + 1) (j + 1) (by omega) hj).2,
        (h.mul_eq (i + 1) j hij' hj.le).2, (h.mul_eq i (j + 1) (by omega) hj).2,
        (h.mul_eq i j hij'.le hj.le).2, sub_self, sub_self, sub_self]
    · rw [if_pos rfl, sub_mul, mul_sub, mul_sub, (h.mul_eq _ _ le_rfl hi).2,
        (h.mul_eq _ _ le_rfl hi.le).2, (h.mul_eq i (i + 1) (by omega) hi).1,
        (h.mul_eq i (i + 1) (by omega) hi).2, sub_self, sub_zero]
    · have hij' : (j : ℕ) < i := hij
      rw [if_neg hij.ne', sub_mul, mul_sub, mul_sub, (h.mul_eq (j + 1) (i + 1) (by omega) hi).1,
        (h.mul_eq j (i + 1) (by omega) hi).1, (h.mul_eq (j + 1) i hij' hi.le).1,
        (h.mul_eq j i hij'.le hi.le).1, sub_self]
  · rw [trace_sub, h.trace_eq _ i.2, h.trace_eq _ i.2.le]
    push_cast
    ring

/-- The flag whose members are the images of the projections. -/
noncomputable def chainFlag (Q : ℕ → Matrix (Fin m) (Fin m) ℝ) : RealFlag m :=
  lineFlag fun i => Q (i + 1) - Q i

/-- The flag depends on the images only. -/
theorem chainFlag_eq_of_mul_eq (h : IsProjChain Q) (h' : IsProjChain Q')
    (hQ : ∀ p ≤ m, Q' p * Q p = Q p) : chainFlag Q = chainFlag Q' := by
  refine (lineFlag_eq_lineFlag_iff h.isLineSplitting h'.isLineSplitting).2 fun i j hij => ?_
  have h1 : ∀ p q, p ≤ q → q ≤ m → Q' q * Q p = Q p := fun p q hpq hq => by
    rw [← hQ p (hpq.trans hq), ← mul_assoc, (h'.mul_eq p q hpq hq).1]
  have hij' : (i : ℕ) < j := hij
  rw [sub_mul, mul_sub, mul_sub, h1 _ _ (by omega) j.2, h1 _ _ (by omega) j.2, h1 _ _ hij' j.2.le,
    h1 _ _ hij'.le j.2.le, sub_self]

theorem IsProjChain.conj (h : IsProjChain Q) (A : GL (Fin m) ℝ) :
    IsProjChain fun p => A.val * Q p * A⁻¹.val := by
  have e : ∀ p q, A.val * Q p * A⁻¹.val * (A.val * Q q * A⁻¹.val) =
      A.val * (Q p * Q q) * A⁻¹.val := fun p q => by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  refine ⟨fun p q hpq hq => ⟨by rw [e, (h.mul_eq p q hpq hq).1],
    by rw [e, (h.mul_eq p q hpq hq).2]⟩, fun p hp => ?_⟩
  rw [trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul, h.trace_eq p hp]

/-- The matrices carry the flag of a chain to the flag of the conjugate one. -/
theorem IsProjChain.chainFlag_conj (h : IsProjChain Q) (A : GL (Fin m) ℝ) :
    chainFlag (fun p => A.val * Q p * A⁻¹.val) = A • chainFlag Q := by
  rw [chainFlag, chainFlag, ← lineFlag_conj h.isLineSplitting]
  simp only [mul_sub, sub_mul]

theorem IsProjChain.of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {Q : ι → ℕ → Matrix (Fin m) (Fin m) ℝ} {R : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hQ : ∀ i, IsProjChain (Q i)) (h : ∀ p, Tendsto (fun i => Q i p) l (𝓝 (R p))) :
    IsProjChain R := by
  refine ⟨fun p q hpq hq => ⟨?_, ?_⟩, fun p hp => ?_⟩
  · exact tendsto_nhds_unique (((h q).mul (h p)).congr fun i => ((hQ i).mul_eq p q hpq hq).1) (h p)
  · exact tendsto_nhds_unique (((h p).mul (h q)).congr fun i => ((hQ i).mul_eq p q hpq hq).2) (h p)
  · exact tendsto_nhds_unique (((continuous_id.matrix_trace).tendsto _).comp (h p))
      (tendsto_const_nhds.congr fun i => ((hQ i).trace_eq p hp).symm)

theorem isProjChain_topProj (A : GL (Fin m) ℝ) : IsProjChain (topProj A) :=
  ⟨fun p q hpq _ => ⟨topProj_mul_topProj A hpq, by
    have h := congrArg star (topProj_mul_topProj A hpq)
    rwa [star_mul, star_topProj, star_topProj] at h⟩, fun _ hp => trace_topProj A hp⟩

end Chain

/-! ### Limits at the boundary -/

variable {G : Type*} [Group G] {S : Set G} {m : ℕ} {ρ : G →* RealPGL m} {l l' : Filter G}

/-- The elements of two filters **go to infinity together**: their Gromov products at `1` tend to
infinity.  For a filter with itself this says that its elements go to a point of the boundary. -/
def GoTogether (S : Set G) (l l' : Filter G) : Prop :=
  ∀ N : ℕ, ∀ᶠ q in l ×ˢ l', 2 * N + (mulCayley S).dist q.1 q.2 ≤
    (mulCayley S).dist 1 q.1 + (mulCayley S).dist 1 q.2

/-- A matrix over the image of an element. -/
noncomputable def lift (ρ : G →* RealPGL m) (g : G) : GL (Fin m) ℝ :=
  (QuotientGroup.mk_surjective (ρ g)).choose

theorem coe_lift (ρ : G →* RealPGL m) (g : G) : (lift ρ g : RealPGL m) = ρ g :=
  (QuotientGroup.mk_surjective (ρ g)).choose_spec

/-- The limit of the projections to the first `p` left singular vectors along a filter. -/
noncomputable def limitProj (ρ : G →* RealPGL m) (l : Filter G) (p : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  limUnder l fun g => topProj (lift ρ g) p

theorem tendsto_exp_neg_mul {c : ℝ} (hc : 0 < c) (K : ℝ) :
    Tendsto (fun N : ℕ => K * Real.exp (-c * N)) atTop (𝓝 0) := by
  rw [← mul_zero K]
  refine (Real.tendsto_exp_atBot.comp ?_).const_mul K
  exact tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hc)

/-- The flags of the left singular vectors converge at the boundary. -/
theorem tendsto_limitProj (hG : Group.IsWordHyperbolic G) (h : IsBorelAnosov S ρ) [NeBot l]
    (hl : GoTogether S l l) (p : ℕ) :
    Tendsto (fun g => topProj (lift ρ g) p) l (𝓝 (limitProj ρ l p)) := by
  obtain ⟨c, K, hc, -, H⟩ := exists_norm_topProj_sub_le hG h
  refine tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.1 (cauchy_map_iff.2 ⟨‹_›, ?_⟩))
  refine Metric.uniformity_basis_dist.tendsto_right_iff.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := ((tendsto_exp_neg_mul hc K).eventually_lt_const hε).exists
  filter_upwards [hl N] with q hq
  show dist (topProj (lift ρ q.1) p) (topProj (lift ρ q.2) p) < ε
  rw [dist_comm, dist_eq_norm]
  exact (H q.1 q.2 N hq _ _ (coe_lift ρ _) (coe_lift ρ _) p).trans_lt hN

/-- The elements are far from `1` at the boundary. -/
theorem GoTogether.eventually_le_dist (hS : Subgroup.closure S = ⊤) [NeBot l']
    (hl : GoTogether S l l') (N : ℕ) : ∀ᶠ g in l, N ≤ (mulCayley S).dist 1 g := by
  filter_upwards [(hl N).curry] with g hg
  obtain ⟨g', hg'⟩ := hg.exists
  have h := (SimpleGraph.connected_mulCayley hS).dist_triangle (u := 1) (v := g) (w := g')
  omega

/-- All matrices over the elements have the same limit. -/
theorem tendsto_topProj (hG : Group.IsWordHyperbolic G) (h : IsBorelAnosov S ρ) [NeBot l]
    (hl : GoTogether S l l) {ι : Type*} {k : Filter ι} {g : ι → G} (hg : Tendsto g k l)
    {A : ι → GL (Fin m) ℝ} (hA : ∀ i, (A i : RealPGL m) = ρ (g i)) (p : ℕ) :
    Tendsto (fun i => topProj (A i) p) k (𝓝 (limitProj ρ l p)) := by
  obtain ⟨c, K, hc, -, H⟩ := exists_norm_topProj_sub_le hG h
  refine ((tendsto_limitProj hG h hl p).comp hg).congr_dist (Metric.tendsto_nhds.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := ((tendsto_exp_neg_mul hc K).eventually_lt_const hε).exists
  filter_upwards [hg.eventually (hl.eventually_le_dist h.2.1 N)] with i hi
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
  exact (H (g i) (g i) N (by rw [SimpleGraph.dist_self]; omega) _ _ (coe_lift ρ _) (hA i)
    p).trans_lt hN

theorem isProjChain_limitProj (hG : Group.IsWordHyperbolic G) (h : IsBorelAnosov S ρ) [NeBot l]
    (hl : GoTogether S l l) : IsProjChain (limitProj ρ l) :=
  .of_tendsto (fun g => isProjChain_topProj (lift ρ g)) (tendsto_limitProj hG h hl)

/-- **The limits in two directions are exponentially close in the Gromov product.** -/
theorem exists_norm_limitProj_sub_le (hG : Group.IsWordHyperbolic G) (h : IsBorelAnosov S ρ) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (l l' : Filter G) [NeBot l] [NeBot l'], GoTogether S l l →
      GoTogether S l' l' → ∀ N : ℕ, (∃ᶠ q in l ×ˢ l', 2 * N + (mulCayley S).dist q.1 q.2 ≤
        (mulCayley S).dist 1 q.1 + (mulCayley S).dist 1 q.2) →
          ∀ p, ‖limitProj ρ l' p - limitProj ρ l p‖ ≤ K * Real.exp (-c * N) := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_norm_topProj_sub_le hG h
  refine ⟨c, K, hc, hK, fun l l' _ _ hl hl' N hN p => ?_⟩
  have h1 := ((tendsto_limitProj hG h hl' p).comp tendsto_snd).sub
    ((tendsto_limitProj hG h hl p).comp (tendsto_fst (f := l) (g := l')))
  refine le_of_tendsto_of_frequently h1.norm (hN.mono fun q hq => ?_)
  exact H q.1 q.2 N hq _ _ (coe_lift ρ _) (coe_lift ρ _) p

/-- The projections converge along every filter that goes to infinity together with the given
one. -/
theorem GoTogether.tendsto_topProj (hG : Group.IsWordHyperbolic G) (h : IsBorelAnosov S ρ)
    [NeBot l'] (hll' : GoTogether S l l') (hl' : GoTogether S l' l') (p : ℕ) :
    Tendsto (fun g => topProj (lift ρ g) p) l (𝓝 (limitProj ρ l' p)) := by
  obtain ⟨c, K, hc, -, H⟩ := exists_norm_topProj_sub_le hG h
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := ((tendsto_exp_neg_mul hc K).eventually_lt_const (half_pos hε)).exists
  filter_upwards [(hll' N).curry] with g hg
  obtain ⟨g', h1, h2⟩ := (hg.and
    (Metric.tendsto_nhds.1 (tendsto_limitProj hG h hl' p) _ (half_pos hε))).exists
  have h3 := H g g' N h1 _ _ (coe_lift ρ _) (coe_lift ρ _) p
  rw [← dist_eq_norm, dist_comm] at h3
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- Filters that go to infinity together have one limit. -/
theorem GoTogether.limitProj_eq (hG : Group.IsWordHyperbolic G) (h : IsBorelAnosov S ρ) [NeBot l]
    [NeBot l'] (hl : GoTogether S l l) (hl' : GoTogether S l' l') (hll' : GoTogether S l l') :
    limitProj ρ l = limitProj ρ l' := by
  obtain ⟨c, K, hc, -, H⟩ := exists_norm_limitProj_sub_le hG h
  refine funext fun p => (eq_of_sub_eq_zero (norm_le_zero_iff.1 ?_)).symm
  exact ge_of_tendsto' (tendsto_exp_neg_mul hc K) fun N => H l l' hl hl' N (hll' N).frequently p

/-- The group acts on the directions. -/
theorem GoTogether.map_mul (hS : Subgroup.closure S = ⊤) (hl : GoTogether S l l') (γ : G) :
    GoTogether S (l.map (γ * ·)) (l'.map (γ * ·)) := fun N => by
  rw [prod_map_map_eq, eventually_map]
  filter_upwards [hl (N + (mulCayley S).dist 1 γ⁻¹)] with q hq
  have hc := SimpleGraph.connected_mulCayley hS
  have h1 (g : G) : (mulCayley S).dist 1 (γ * g) = (mulCayley S).dist γ⁻¹ g := by
    rw [← SimpleGraph.dist_mulCayley_mul_left hS γ⁻¹, mul_one, inv_mul_cancel_left]
  have h2 := hc.dist_triangle (u := 1) (v := γ⁻¹) (w := q.1)
  have h3 := hc.dist_triangle (u := 1) (v := γ⁻¹) (w := q.2)
  rw [SimpleGraph.dist_mulCayley_mul_left hS, h1, h1]
  omega

theorem one_sub_limitProj_mul (hG : Group.IsWordHyperbolic G) (h : IsBorelAnosov S ρ) [NeBot l]
    (hl : GoTogether S l l) {γ : G} {A : GL (Fin m) ℝ} (hA : (A : RealPGL m) = ρ γ) (p : ℕ) :
    (1 - limitProj ρ (l.map (γ * ·)) p) * (A.val * limitProj ρ l p) = 0 := by
  have h1 := tendsto_limitProj hG h hl p
  have h2 : Tendsto (fun g => topProj (A * lift ρ g) p) l
      (𝓝 (limitProj ρ (l.map (γ * ·)) p)) :=
    tendsto_topProj hG h (hl.map_mul h.2.1 γ) tendsto_map (fun g => by
      rw [QuotientGroup.mk_mul, hA, coe_lift, map_mul]) p
  have h3 := (h2.const_sub 1).mul (h1.const_mul A.val)
  refine tendsto_nhds_unique h3 ?_
  rcases p with _ | p
  · simp only [topProj_zero, mul_zero]
    exact tendsto_const_nhds
  by_cases hp : p + 1 < m
  swap
  · simp only [topProj_of_le _ (not_lt.1 hp), sub_self, zero_mul]
    exact tendsto_const_nhds
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨c, C, hc, hC, H⟩ := exists_ratio_le h
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := ((tendsto_exp_neg_mul hc (‖A.val‖ * C)).eventually_lt_const hε).exists
  filter_upwards [hl.eventually_le_dist h.2.1 N] with g hg
  have h4 := norm_one_sub_topProj_mul_mul_topProj_le A (lift ρ g) 1 (p := p) (by omega)
  rw [mul_one, inv_one, Units.val_one, norm_one, mul_one, mul_one] at h4
  rw [dist_zero_right]
  refine (h4.trans ?_).trans_lt hN
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((H g _ (coe_lift ρ g) p hp).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)) (norm_nonneg _)
  have : (N : ℝ) ≤ (mulCayley S).dist 1 g := by exact_mod_cast hg
  nlinarith

/-- **The matrices carry the limit flags to each other.** -/
theorem chainFlag_limitProj_map_mul (hG : Group.IsWordHyperbolic G) (h : IsBorelAnosov S ρ)
    [NeBot l] (hl : GoTogether S l l) {γ : G} {A : GL (Fin m) ℝ} (hA : (A : RealPGL m) = ρ γ) :
    chainFlag (limitProj ρ (l.map (γ * ·))) = A • chainFlag (limitProj ρ l) := by
  have h1 := isProjChain_limitProj hG h hl
  rw [← h1.chainFlag_conj]
  refine (chainFlag_eq_of_mul_eq (h1.conj A) (isProjChain_limitProj hG h (hl.map_mul h.2.1 γ))
    fun p _ => ?_).symm
  have h2 := one_sub_limitProj_mul hG h hl hA p
  rw [sub_mul, one_mul, sub_eq_zero] at h2
  rw [← mul_assoc, ← h2]

end FurtherNotions.FlowSpace
