/-
The number of monopoles with a clock does not change along a path of equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.CoordinateChange
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Levels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.NearForms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.OntoPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.ClockEntries
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Limits

/-!
# Moving clocks

Monopoles on a four-manifold with two ends are counted if they satisfy a condition, the clock, and
lie in a region.  Let the equations, the clock and the region move along a path on which no monopole
with this clock comes to the border of the region and none of smaller dimension satisfies the
condition there.  Then the numbers at both ends of the path are the same.  Small self-dual forms and
small values of the clock are further parameters, which make the equations regular.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.IsLeft s t m a a'`: what monopoles leave
  when they lose trajectories.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.IsConfined s t P h b`: monopoles along a
  path stay in the region.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.exists_limit_of_isLeft`: limits of
  solutions.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.clockEntries_eq_of_isConfined`: **the
  number along a path**.
-/

open scoped ContDiff Topology
open Set Filter Module Relation

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Trajectories between classes whose degrees are changed by the same number. -/
private theorem SliceDatum.reflTransGen_add {D : SliceDatum} {p q : D.CriticalClass × ℤ}
    (h : ReflTransGen D.IsLower p q) (j : ℤ) :
    ReflTransGen D.IsLower (p.1, p.2 + j) (q.1, q.2 + j) :=
  h.lift (fun p => (p.1, p.2 + j)) fun _ _ ⟨x, y, w, hx, hy, hw, h⟩ =>
    ⟨x, y, w, hx, hy, hw, h.trans (add_sub_add_right_eq_sub _ _ _).symm⟩

namespace SpincBundle.Continuation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {N N' : CountedDatum}

/-- When solutions from `s` to `t` lose trajectories at the ends, whose flows have the sum `m`, a
solution from `a` to `a'` may be left. -/
def IsLeft (s : N.CriticalClass) (t : N'.CriticalClass) (m : ℤ) (a : N.CriticalClass)
    (a' : N'.CriticalClass) : Prop :=
  ∃ k, ReflTransGen N.IsLower (s, m) (a, k) ∧ ReflTransGen N'.IsLower (a', k) (t, 0)

variable (V : S.Continuation N N') {s a : N.CriticalClass} {t a' : N'.CriticalClass}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- Solutions along the path of equations `P` for which the clock `h` shows zero in the region
`b ≤ 0` have the index one and are not on the border of the region.  Only solutions matter which
may be left of solutions of index one from `s` to `t`. -/
def IsConfined (s : N.CriticalClass) (t : N'.CriticalClass) (P : S.Family (Unit × ℝ))
    (h b : Unit × ℝ → (M → PairSpace) → ℝ) : Prop :=
  ∀ l ∈ Icc (-1 : ℝ) 1, ∀ {a a' d v}, IsLeft s t (1 - d) a a' → (((), l), v) ∈
    (P.problem h).solutions (Ends.ofDimension V (P.problem h) (limits a a') d) →
      b ((), l) v ≤ 0 → d = 1 ∧ b ((), l) v < 0

/-- For these parameters the solutions in the region `b ≤ 0` whose dimension is at most `m`, but not
much smaller, have the dimension `m` and do not lie on the border of the region. -/
private def confined (s : N.CriticalClass) (t : N'.CriticalClass) (Q : S.Family Λ)
    (C : Λ → (M → PairSpace) → Φ) (b : Λ → (M → PairSpace) → ℝ) (B : ℕ) (m : ℤ) : Set Λ :=
  {l | ∀ {a a' d v}, IsLeft s t (m - d) a a' →
    (l, v) ∈ (Q.problem C).solutions (Ends.ofDimension V (Q.problem C) (limits a a') d) →
      b l v ≤ 0 → m - B ≤ d → d ≤ m → d = m ∧ b l v < 0}

section Limit

variable {V} [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ Λ]
  [FiniteDimensional ℝ Φ] {Q : S.Family Λ} {C : Λ → (M → PairSpace) → Φ}
  {b : Λ → (M → PairSpace) → ℝ}

/-- **Limits** of solutions which may be left of others may be left of these, too. -/
theorem exists_limit_of_isLeft (hQ : Q.HasRegularEnds V C) (hb : S.theory.IsCondition b) {B B' : ℕ}
    (hB : N.IsFlowBound B) (hB' : N'.IsFlowBound B') {m d : ℤ} (ha : IsLeft s t (m - d) a a')
    {K : Set Λ} (hK : IsCompact K) {z : ℕ → Λ × (M → PairSpace)}
    (hz : ∀ n, z n ∈ (Q.problem C).solutions
      (Ends.ofDimension V (Q.problem C) (limits a a') d) ∧ (z n).1 ∈ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z' r r' d', Tendsto (fun n => (z (φ n)).1) atTop (𝓝 z'.1) ∧
      Tendsto (fun n => b (z (φ n)).1 (z (φ n)).2) atTop (𝓝 (b z'.1 z'.2)) ∧
      z' ∈ (Q.problem C).solutions (Ends.ofDimension V (Q.problem C) (limits r r') d') ∧
      IsLeft s t (m - d') r r' ∧ d - (B + B' : ℕ) ≤ d' ∧ d' ≤ d ∧
      (d' = d → r = a ∧ r' = a' ∧ S.TendsToPair (z ∘ φ) z') := by
  obtain ⟨φ, hφ, z', x, d', h1, h2, h3, h4, h5, ⟨f, hf, h6⟩, h7⟩ := hQ.exists_limit_of_reaches hK
    (B := Sum.elim (fun _ => B) fun _ => B') (Sum.rec (fun _ => hB) fun _ => hB') hz
  have hx : x = limits (x (.inl ())) (x (.inr ())) := funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  refine ⟨φ, hφ, z', x (.inl ()), x (.inr ()), d', h1, h7 hb, hx ▸ h2, ?_, ?_, h4,
    fun h => ?_⟩
  · obtain ⟨k, hk, hk'⟩ := ha
    have h8 := SliceDatum.reflTransGen_add hk (f (.inl ()) + f (.inr ()))
    have h9 : m - d + (f (.inl ()) + f (.inr ())) = m - d' := by
      rw [hf]
      simp
      ring
    simp only [h9] at h8
    have h10 : ReflTransGen N.IsLower (a, f (.inl ()) + (k + f (.inr ())))
      (x (.inl ()), k + f (.inr ())) := (h6 (.inl ()) _).1 rfl
    have h11 : ReflTransGen N'.IsLower (x (.inr ()), f (.inr ()) + k) (a', k) :=
      (h6 (.inr ()) _).2 rfl
    rw [add_left_comm] at h10
    rw [add_comm] at h11
    exact ⟨k + f (.inr ()), h8.trans h10, h11.trans hk'⟩
  · simpa using h3
  · obtain ⟨rfl, h9⟩ := h5 h
    exact ⟨rfl, rfl, h1, h9⟩

variable (hQ : Q.HasRegularEnds V C) (hb : S.theory.IsCondition b) {B B' : ℕ}
    (hB : N.IsFlowBound B) (hB' : N'.IsFlowBound B') {m : ℤ}
include hQ hb hB hB'

/-- **Solutions stay in the region** for all parameters near `l` if they do so for `l`. -/
private theorem confined_mem_nhds {l : Λ} (h : ∀ {a a' d v}, IsLeft s t (m - d) a a' →
    (l, v) ∈ (Q.problem C).solutions (Ends.ofDimension V (Q.problem C) (limits a a') d) →
      b l v ≤ 0 → d = m ∧ b l v < 0) : V.confined s t Q C b (B + B') m ∈ 𝓝 l := by
  have := N.isRegular.finite_criticalClass
  have := N'.isRegular.finite_criticalClass
  suffices h1 : ∀ a a', ∀ d ∈ Icc (m - (B + B' : ℕ)) m, ∀ᶠ l' in 𝓝 l, IsLeft s t (m - d) a a' →
      ∀ v, (l', v) ∈ (Q.problem C).solutions
        (Ends.ofDimension V (Q.problem C) (limits a a') d) → b l' v ≤ 0 → d = m ∧ b l' v < 0 by
    filter_upwards [eventually_all.2 fun a => eventually_all.2 fun a' =>
      (eventually_all_finite (finite_Icc _ _)).2 (h1 a a')] with l' hl a a' d v ha hv hb h2 h3
      using hl a a' d ⟨h2, h3⟩ ha v hv hb
  intro a a' d hd
  by_contra h1
  obtain ⟨l', hl, h1⟩ := exists_seq_forall_of_frequently (not_eventually.1 h1)
  push Not at h1
  choose ha v hv hvb hv' using h1
  obtain ⟨φ, hφ, z', r, r', d', h2, h3, h4, h5, -, h6, -⟩ := exists_limit_of_isLeft hQ hb hB hB'
    (ha 0) hl.isCompact_insert_range (z := fun n => (l' n, v n)) fun n => ⟨hv n, .inr ⟨n, rfl⟩⟩
  obtain rfl : z'.1 = l := tendsto_nhds_unique h2 (hl.comp hφ.tendsto_atTop)
  obtain ⟨rfl, h8⟩ := h h5 h4 (le_of_tendsto' h3 fun n => hvb _)
  obtain ⟨n, hn⟩ := (h3.eventually_lt_const h8).exists
  exact (hv' _ (hd.2.antisymm h6)).not_gt hn

/-- **The solutions in the region are compact.** -/
private theorem exists_tendsToPair {K : Set Λ} (hK : IsCompact K)
    (hKC : K ⊆ V.confined s t Q C b (B + B') m) {z : ℕ → Λ × (M → PairSpace)}
    (hz : ∀ n, z n ∈ (Q.problem C).solutions
      (Ends.ofDimension V (Q.problem C) (limits s t) m) ∧ (z n).1 ∈ K)
    (hzb : ∀ n, b (z n).1 (z n).2 ≤ 0) :
    ∃ z' ∈ (Q.problem C).solutions (Ends.ofDimension V (Q.problem C) (limits s t) m),
      b z'.1 z'.2 < 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ S.TendsToPair (z ∘ φ) z' := by
  obtain ⟨φ, hφ, z', r, r', d', h1, h2, h3, h4, h5, h6, h7⟩ := exists_limit_of_isLeft hQ hb hB hB'
    (m := m) (s := s) (t := t) ⟨0, by rw [sub_self], .refl⟩ hK hz
  obtain ⟨rfl, h8⟩ := hKC (hK.isClosed.mem_of_tendsto h1 (.of_forall fun n => (hz (φ n)).2))
    h4 h3 (le_of_tendsto' h2 fun n => hzb _) h5 h6
  obtain ⟨rfl, rfl, h9⟩ := h7 rfl
  exact ⟨z', h3, h8, φ, hφ, h9⟩

end Limit

variable {V} [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] {P : S.Family (Unit × ℝ)}
  {h b : Unit × ℝ → (M → PairSpace) → ℝ}

/-- **The number of monopoles with a moving clock** does not change along a path of equations, if
the monopoles stay in the region.  The equations may be changed by small self-dual forms with
support in `K`.  The set `A` contains small multiples of each such form, and with the forms in `A`
the solutions keep the allowed pairs. -/
theorem clockEntries_eq_of_isConfined (hE : finrank ℝ E = 4) (hP : P.HasNecks V)
    (hPV : P.HasRegularEnds V h) (hb : S.theory.IsCondition b) (hc : V.IsConfined s t P h b)
    {K : Set M} (hK : IsCompact K) (hKP : ∀ m, Disjoint K (P.neckTerm m).support)
    (hKU : ∀ U : Set M, IsClopen U → U.Nonempty → (U ∩ interior K).Nonempty)
    {A : Set (M → PairSpace)}
    (hA : ∀ η, S.IsForm η → tsupport η ⊆ K → ∀ᶠ c in 𝓝 (0 : ℝ), c • η ∈ A)
    (hA' : ∀ {η : M → PairSpace} (hη : S.IsForm η), tsupport η ⊆ K → η ∈ A →
      (P.addForm (b := fun _ => 1) contDiff_const hη).KeepsAllowed V)
    {F : ℤˣ → S.Family Unit} (hF : ∀ i, (F i).IsCylindrical V) {h' b' : ℤˣ → (M → PairSpace) → ℝ}
    (hPF : ∀ i : ℤˣ, ∀ᶠ l in 𝓝 ((i : ℤ) : ℝ),
      P.AgreesAt ((), l) (F i) () ∧ h ((), l) = h' i ∧ b ((), l) = b' i)
    (hr : ∀ i v, ((), v) ∈ ((F i).problem fun _ => h' i).solutions
      (Ends.ofDimension V ((F i).problem fun _ => h' i) (limits s t) 0) → b' i v < 0 →
        ((F i).problem fun _ => h' i).IsRegular ((), v)) :
    V.clockEntries (hF 1) (h' 1) (b' 1) s t = V.clockEntries (hF (-1)) (h' (-1)) (b' (-1)) s t := by
  have hC {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] :
      S.theory.IsCondition fun (_ : Λ) _ => () :=
    S.theory.isCondition_of_contDiff (f := fun _ : Λ => ()) contDiff_const
  obtain ⟨B, hB⟩ := N.isRegular.exists_isFlowBound
  obtain ⟨B', hB'⟩ := N'.isRegular.exists_isFlowBound
  obtain ⟨η, hη, β, -, hβ, hβ0, -, hβA, hr'⟩ := hP.exists_frequently_isRegularTo hK hKU hA
    hPV.isRegular (hPV.exists_lt_time 0) hKP hA' 2
  -- the value of the clock and the coefficient of the form are further parameters
  let f (p : Unit × ℝ × ℝ × ℝ) : Unit × ℝ := (p.1, p.2.1)
  have hf : ContDiff ℝ ∞ f := by fun_prop
  let Q : S.Family (Unit × ℝ × ℝ × ℝ) :=
    (P.comp hf).addForm (b := fun p => β p.2.2.2) (hβ.comp (by fun_prop)) hη
  have hQt (p : Unit × ℝ × ℝ × ℝ) (v : M → PairSpace) (x : M) :
      Q.term p v x = P.term (f p) v x + β p.2.2.2 • η x :=
    ((P.comp hf).addForm_term _ hη p v x).trans
      (congrArg (· + _) (congrFun (congrFun (P.agreesAt_comp hf p).2 v) x))
  let C (p : Unit × ℝ × ℝ × ℝ) (v : M → PairSpace) : ℝ := h (f p) v - p.2.2.1
  have hQ : Q.HasRegularEnds V C :=
    ⟨⟨((hP.comp hf).addForm _ hη).toIsCylindrical, hPV.isRegular, hPV.exists_lt_time,
      (hPV.isCondition.precomp hf).comp (f := fun y => y.2 - y.1.2.2.1) (by fun_prop)⟩,
      fun p v x hv => hβA p.2.2.2 (f p) v x ⟨hv.isField, hv.equation_eq_zero, rfl⟩⟩
  have hQP (τ : ℝ) : Q.AgreesAt ((), τ, 0) P ((), τ) :=
    ⟨rfl, funext₂ fun v x => by simp [hQt, f, hβ0]⟩
  have hU : finrank ℝ Unit = 0 := finrank_zero_of_subsingleton
  -- for small parameters the solutions stay in the region
  obtain ⟨ρ', hρ', h1⟩ : ∃ ρ' > 0, univ ×ˢ Icc (-1) 1 ×ˢ Metric.closedBall 0 ρ' ⊆
      V.confined s t Q C (fun p => b (f p)) (B + B') 3 := by
    have h1 : V.confined s t Q C (fun p => b (f p)) (B + B') 3 ∈
        𝓝ˢ (univ ×ˢ Icc (-1) 1 ×ˢ {0}) := by
      refine mem_nhdsSet_iff_forall.2 fun ⟨⟨⟩, τ, l⟩ hl => confined_mem_nhds hQ (hb.precomp hf)
        hB hB' fun {a a' d v} ha hv hvb => ?_
      obtain rfl : l = 0 := hl.2.2
      obtain ⟨h1, h2⟩ := hc τ hl.2.1 (d := d - 2) (by convert ha using 1; ring)
        (Ends.mem_solutions_of_agreesAt hQ.toHasRegularSlices hPV.toHasRegularSlices (hQP τ) hv
          (by simp [hU]; ring) (sub_zero _)) hvb
      exact ⟨by linarith, h2⟩
    obtain ⟨ρ', hρ', h2⟩ := (Metric.hasBasis_nhdsSet_cthickening
      (isCompact_univ.prod (isCompact_Icc.prod isCompact_singleton))).mem_iff.1 h1
    refine ⟨ρ', hρ', fun l hl => h2 (Metric.mem_cthickening_of_dist_le l (l.1, l.2.1, 0) ρ' _
      ⟨mem_univ _, hl.2.1, rfl⟩ ?_)⟩
    rw [dist_eq_norm]
    simpa [Prod.norm_def] using hl.2.2
  have hd : (finrank ℝ (ℝ × ℝ) : ℤ) + 1 = 3 := by simp
  refine V.signs.number_eq_of_frequently_surjective hE hQ.toHasRegularSlices
    (b := fun p => b (f p)) (hb.precomp hf) hρ' (fun z hz => ?_) ?_ (fun z hz hs hl hzb => ?_) hF
    fun i => (hPF i).mono fun τ hτ => ⟨(hQP τ).trans hτ.1,
      (funext fun v => sub_zero (h ((), τ) v)).trans hτ.2.1, hτ.2.2⟩
  · rw [hd] at hz ⊢
    exact exists_tendsToPair hQ (hb.precomp hf) hB hB'
      (isCompact_univ.prod (isCompact_Icc.prod (isCompact_closedBall _ _))) h1
      (fun n => ⟨(hz n).1, mem_univ _, (hz n).2.1, mem_closedBall_zero_iff.2 (hz n).2.2.1⟩)
      fun n => (hz n).2.2.2.le
  · refine frequently_iff.2 fun {U} hU => ?_
    obtain ⟨U₁, h₁, U₂, h₂, hU⟩ := mem_nhds_prod_iff.1 hU
    obtain ⟨c, hcr, hc⟩ := (hr'.and_eventually h₂).exists
    let P' := P.addForm (b := fun _ => β c) contDiff_const hη
    have hP' : P'.HasRegularEnds V fun _ _ => () := ⟨⟨(hP.addForm _ hη).toIsCylindrical,
      hPV.isRegular, hPV.exists_lt_time, hC⟩, hβA c⟩
    obtain ⟨G, -, hG, hGr⟩ := hP'.exists_isGδ_isRegularTo hE le_rfl hcr hPV.isCondition
    obtain ⟨y, hy, hyU⟩ := hG.inter_nhds_nonempty h₁
    refine ⟨(y, c), hU ⟨hyU, hc⟩, ?_⟩
    have h5 : (Q.problem C).comp (fun p : Unit × ℝ => (p.1, p.2, y, c)) =
        P'.problem fun l v => h l v - y := by
      have h6 : (fun p : Unit × ℝ => Q.term (p.1, p.2, y, c)) = P'.term := by
        funext p v x
        exact (hQt _ v x).trans (P.addForm_term (b := fun _ => β c) contDiff_const hη p v x).symm
      exact congrArg (fun t => (⟨P.metric, t, fun l v => h l v - y⟩ : Problem S.theory _ ℝ)) h6
    rw [h5]
    intro _ z hz _ _
    obtain ⟨L, hL, hF, hi⟩ := hz.2.2
    rw [hL.linearization_eq]
    exact Problem.IsRegularTo.of_change (P := P'.problem fun l v => h l v - y)
      (K := {z | z.2 ∈ withLimits (Ends.toEnd V) (limits s t)}) (.refl ℝ (Unit × ℝ))
      (ContinuousLinearEquiv.uniqueProd ℝ ℝ Unit).symm (hGr y hy _) z ⟨hz.1, hz.2.1⟩ L hL hF hi.le
  · obtain ⟨⟨⟨⟩, τ, l⟩, v⟩ := z
    obtain rfl : l = 0 := hl
    obtain ⟨i, rfl⟩ : ∃ i : ℤˣ, ((i : ℤ) : ℝ) = τ := by
      rcases sq_eq_one_iff.1 hs with rfl | rfl
      exacts [⟨1, by norm_num⟩, ⟨-1, by norm_num⟩]
    obtain ⟨h2, h3, h4⟩ := (hPF i).self_of_nhds
    replace h2 := (hQP _).trans h2
    have h5 : C ((), ((i : ℤ) : ℝ), 0) = h' i := (funext fun v => sub_zero _).trans h3
    have h6 : S.theory.IsCondition fun _ : Unit => h' i := h3 ▸ hPV.isCondition.precomp
      (f := fun _ : Unit => ((), ((i : ℤ) : ℝ))) contDiff_const
    have h7 := hr i v (Ends.mem_solutions_of_agreesAt hQ.toHasRegularSlices
      ⟨hF i, hPV.isRegular, hPV.exists_lt_time, h6⟩ h2 hz (by simp [hU])
        (congrFun h5 v)) ((congrFun h4 v).symm.trans_lt hzb)
    rwa [← Ends.comp_problem_of_eq (C := C) h2 h5] at h7

end SpincBundle.Continuation

end FurtherProofs.MonopoleKnot
