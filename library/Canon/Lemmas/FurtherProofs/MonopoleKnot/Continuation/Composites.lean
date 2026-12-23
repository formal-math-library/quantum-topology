/-
Composites of continuation maps of monopole Floer theory.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.LevelSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Multiple
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.CompositeSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Pairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.ChangedNumber
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.CountedZero
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.NearForms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.UnionNumber
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.ClockEntries
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.LongNecks

/-!
# Composites of continuation maps

Small self-dual forms make the monopoles on a four-manifold with a long neck regular in all
dimensions up to a given one.  The continuation map of these equations is the composition of the
continuation maps of the halves, up to a sign.  The same holds for the monopoles in a region, which
is given on the first half.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.exists_clockEntries_eq_smul_comp`: the
  monopoles in a region.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.exists_map_eq_comp`: all monopoles.
-/

open scoped ContDiff Topology
open Set Filter Module
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Continuation

open InstantonKnot

/-- Matrices which are products up to a sign. -/
private theorem mapOfMatrix_eq_smul_comp {A B C : Type*} [Finite B] [Finite C] {m : A → C → ℤ}
    {f : A → B → ℤ} {g : B → C → ℤ} {e : ℤˣ} (h : ∀ x y, m x y = e * ∑ᶠ u, f x u * g u y) :
    mapOfMatrix m = e • mapOfMatrix g ∘ₗ mapOfMatrix f := by
  have := Fintype.ofFinite B
  refine Finsupp.lhom_ext fun x c => Finsupp.ext fun y => ?_
  rw [mapOfMatrix_single_apply, h, finsum_eq_sum_of_fintype, mapOfMatrix_comp, Units.smul_def,
    LinearMap.smul_apply, Finsupp.smul_apply, mapOfMatrix_single_apply, smul_eq_mul, mul_left_comm]

/-- Manifolds with ends have the dimension of their frames. -/
private theorem finrank_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
    {S : SpincBundle T} {N N' : CountedDatum} (W : S.Continuation N N') : finrank ℝ E = 4 := by
  let x := (Ends.toEnd W (.inl ())).map (0, Classical.arbitrary N.Slice)
  exact (finrank_eq_card_basis ((T.isLocalFrameOn (T.index x)).toBasisAt
    (T.mem_source_index x))).trans (Fintype.card_fin 4)

/-- The continuation map counts the monopoles in a region that contains them all. -/
private theorem mapOfMatrix_clockEntries {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
    [SigmaCompactSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {N N' : CountedDatum}
    {V : S.Continuation N N'} {P : S.Family Unit} (hP : P.IsCylindrical V) :
    mapOfMatrix (V.clockEntries hP (fun _ => ()) fun _ => -1) = V.map hP :=
  congrArg mapOfMatrix (funext₂ fun s t => by simp [clockEntries, entries, Ends.SignSystem.number])

variable {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [I'.Boundaryless] [SigmaCompactSpace L]
  [T2Space L] [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [I''.Boundaryless] [SigmaCompactSpace R]
  [T2Space R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {S' : SpincBundle T'}
  {S'' : SpincBundle T''} {t : L → ℝ} {t' : R → ℝ} [I.Boundaryless]
  {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
  [∀ n, IsManifold I ∞ (M n)] [∀ n, MeasurableSpace (M n)] [∀ n, BorelSpace (M n)]
  [∀ n, SigmaCompactSpace (M n)] [∀ n, T2Space (M n)] {T : ∀ n, MetricFrame I (M n) 4}
  {S : ∀ n, SpincBundle (T n)} {r : ℕ → ℝ} {X : ∀ n, LongNeck T' t T'' t' (T n) (r n)}
  {N N' N'' : CountedDatum} {V' : S'.Continuation N N'} {V'' : S''.Continuation N' N''}
  {V : ∀ n, (S n).Continuation N N''} {P : ∀ n, (S n).Family (Unit × Unit)} {P' : S'.Family Unit}
  {P'' : S''.Family Unit}
  (hX : IsStretching atTop X V'.swap V'' V P P' P'' (fun _ _ _ => ((), ())) (fun _ _ => ())
    fun _ _ => ())
  (hE : finrank ℝ E = 4) (hV : V''.ExtendsGauge)
  (h' : P'.IsRegularOver V' (fun _ _ => ()) univ 0)
  (h'' : P''.IsRegularOver V'' (fun _ _ => ()) univ 0) {e : (L → PairSpace) → ℝ}
  (he : S'.theory.IsCondition fun _ : Unit => e)
  (h0 : ∀ x, ∀ z ∈ (P'.problem fun _ _ => ()).solutions
    (Ends.ofDimension V' (P'.problem fun _ _ => ()) x 0), e z.2 ≠ 0)
  {b : ∀ n, (M n → PairSpace) → ℝ} (hb : ∀ n, (S n).theory.IsCondition fun _ : Unit => b n)
  {R₀ : ℝ} (hbe : ∀ n v u, (S n).theory.IsField v → S'.theory.IsField u →
    (∀ x, t x < R₀ → v ((X n).left x) = u x) → b n v = e u) {χ : ℕ → ℤˣ}
  (hχ : AreCompositeSigns X (fun n => (hX.hasRegularEnds n).toIsCylindrical)
    h'.hasRegularEnds.toIsCylindrical h''.hasRegularEnds.toIsCylindrical χ)
include hX hE hV

include he h0 hb hbe hχ in
/-- **The numbers of monopoles in a region on long necks** are the entries of a product of matrices,
up to a sign.  No regular monopoles lie on the border of the region. -/
private theorem eventually_clockEntries_eq
    (hQV : ∀ n, ((P n).comp (f := fun _ : Unit => ((), ())) contDiff_const).IsCylindrical (V n)) :
    ∀ᶠ n in atTop, ∀ a c, ((V n).clockEntries (hQV n) (fun _ => ()) (b n) a c =
      χ n * ∑ᶠ u, V'.clockEntries h'.hasRegularEnds.toIsCylindrical (fun _ => ()) e a u *
        V''.entries h''.hasRegularEnds.toIsCylindrical univ u c) ∧
      ∀ w ∈ ((P n).problem fun _ _ => ((), ())).solutions {w | w.2 ∈ withLimits (V n).toEnd
        (limits a c)}, ((P n).problem fun _ _ => ((), ())).IsRegular w → b n w.2 ≠ 0 := by
  have : Finite N.CriticalClass := N.isRegular.finite_criticalClass
  have : Finite N''.CriticalClass := N''.isRegular.finite_criticalClass
  refine eventually_all.2 fun a => eventually_all.2 fun c => ?_
  have hf : ∀ k, V'.swap.toEnd k = V'.toEnd k.swap := by rintro (k | k) <;> rfl
  have hr : P'.IsRegularOver V'.swap (fun _ _ => ()) univ 0 :=
    h'.reorder (Equiv.sumComm _ _).bijective hf rfl
  have hs (u : Unit → N'.CriticalClass) : withLimits V'.swap.toEnd (Sum.rec u fun _ => a) =
      withLimits V'.toEnd (limits a (u ())) :=
    SpincBundle.withLimits_reorder (Equiv.sumComm _ _).bijective hf (by rintro (k | k) <;> rfl)
  have hs' (u : Unit → N'.CriticalClass) : withLimits V''.toEnd (Sum.rec u fun _ => c) =
      withLimits V''.toEnd (limits (u ()) c) :=
    congrArg _ (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
  let σ (u : Unit → N'.CriticalClass) (z : Unit × (L → PairSpace)) : ℤ :=
    (V'.signs.signs h'.hasRegularEnds.toIsCylindrical (limits a (u ()))).sgn z
      ((P'.problem fun _ _ => ()).linearization z)
  let σ' (u : Unit → N'.CriticalClass) (z : Unit × (R → PairSpace)) : ℤ :=
    (V''.signs.signs h''.hasRegularEnds.toIsCylindrical (limits (u ()) c)).sgn z
      ((P''.problem fun _ _ => ()).linearization z)
  have hσ (u : Unit → N'.CriticalClass) : (P'.problem fun _ _ => ()).IsCounted
      {z | z.2 ∈ withLimits V'.toEnd (limits a (u ())) ∧ z.1 ∈ univ} (σ u) :=
    h'.isCounted (finrank_eq V') ((V'.signs.isCoherent _).isInvariant _)
  have hp (u : Unit → N'.CriticalClass) : ∀ z ∈ (P'.problem fun _ _ => ()).solutions
      {z | z.2 ∈ withLimits V'.toEnd (limits a (u ())) ∧ z.1 ∈ univ}, ∀ w ∈
        (P'.problem fun _ _ => ()).solutions
          {z | z.2 ∈ withLimits V'.toEnd (limits a (u ())) ∧ z.1 ∈ univ}, z.1 = w.1 →
            S'.theory.IsGaugeEquivalent z.2 w.2 → e z.2 < 0 → e w.2 < 0 :=
    fun z hz w _ _ h => (he.eq_of_isGaugeEquivalent () hz.1.isField h).symm.trans_lt
  obtain ⟨m, z, s, hz, hzs, hsum⟩ := hV.exists_isPairSystem (c := fun _ => a) (c' := fun _ => c)
    hr h'' (σ := fun u z => if e z.2 < 0 then σ u z else 0) (σ' := σ')
    (fun u => by
      rw [hs]
      exact (hσ u).sep (hp u))
    (fun u => by
      rw [hs']
      exact h''.isCounted (finrank_eq V'') ((V''.signs.isCoherent _).isInvariant _))
  have h0' (j) : e (z j).1.2 ≠ 0 := h0 (limits a (s j ())) _
    ⟨(hz.isZeroPair j).left, hs _ ▸ (hzs j).1, (hz.isZeroPair j).hasDimension_left⟩
  have h1 := hX.eventually_number_eq_of_condition
    (V := fun n => withLimits (V n).toEnd (limits a c))
    (fun _ => congrArg _ (funext (Sum.rec (fun _ => rfl) fun _ => rfl))) hE hr h'' hz he h0' hb hbe
    (o := fun n => χ n • (V n).signs.signs (hX.hasRegularEnds n).toIsCylindrical (limits a c))
    (fun n g z z' hz p q L hL hi => congrArg ((χ n : ℤ) * ·)
      (((V n).signs.isCoherent _).isInvariant _ g z z' hz hL hi))
    (a := fun j => σ (s j) (z j).1 * σ' (s j) (z j).2) fun j y hy hyz => ?_
  · have h2 (u : Unit → N'.CriticalClass) := congrArg₂ (· * ·)
      ((congrArg (fun V : Set (L → PairSpace) => (P'.problem fun _ _ => ()).count
        {z | z.2 ∈ V ∧ z.1 ∈ univ} fun z => if e z.2 < 0 then σ u z else 0) (hs u)).trans
          ((Problem.count_sep (hσ u).eq_of_isGaugeEquivalent (hp u)).symm.trans
            (congrArg (fun K => (P'.problem fun _ _ => ()).count K (σ u))
              (show _ = {z | z.2 ∈ withLimits V'.toEnd (limits a (u ())) ∧ e z.2 < 0} by simp))))
      (congrArg (fun V : Set (R → PairSpace) => (P''.problem fun _ _ => ()).count
        {z | z.2 ∈ V ∧ z.1 ∈ univ} (σ' u)) (hs' u))
    have h3 := hsum fun _ => 1
    simp_rw [one_mul, ite_mul, zero_mul] at h3
    have h4 := (h3.trans (finsum_congr h2)).trans (finsum_comp_equiv
      (Equiv.funUnique Unit N'.CriticalClass) (f := fun u =>
        V'.clockEntries h'.hasRegularEnds.toIsCylindrical (fun _ => ()) e a u *
          V''.entries h''.hasRegularEnds.toIsCylindrical univ u c))
    let f := ContinuousLinearEquiv.prodUnique ℝ Unit Unit
    filter_upwards [h1, hX.eventually_condition_ne_zero
      (V := fun n => withLimits (V n).toEnd (limits a c))
      (fun _ => congrArg _ (funext (Sum.rec (fun _ => rfl) fun _ => rfl))) hE hr h'' hz he h0' hb
        hbe] with n hn hn'
    refine ⟨((V n).signs.number_change (hX.hasRegularEnds n).toIsCylindrical f.symm f (hQV n)
      (C := fun _ _ => ((), ())) (hX.hasRegularEnds n).isCondition
      (K := {w | w.2 ∈ withLimits (V n).toEnd (limits a c) ∧ b n w.2 < 0}) fun _ hw => hw.1).trans
        ?_, fun w hw => hn' w ⟨hw.1, hw.2, trivial, trivial⟩⟩
    rw [basisSign_of_subsingleton, basisSign_of_subsingleton, one_mul, one_mul, ← h4, ← hn,
      Problem.number_smul, ← mul_assoc, Int.units_coe_mul_self, one_mul]
    simp
  · have hj := hz.isZeroPair j
    filter_upwards [hχ a (s j ()) c hj.toIsMatched
      (hr.isRegular hj.left ⟨_, (hzs j).1⟩ hj.hasDimension_left trivial)
      (h''.isRegular hj.right ⟨_, (hzs j).2⟩ hj.hasDimension_right trivial) (hs _ ▸ (hzs j).1)
      (hs' _ ▸ (hzs j).2) y hy hyz] with n hn
    rw [Problem.Signs.smul_sgn, hn, ← mul_assoc, Int.units_coe_mul_self, one_mul]

variable (hP : ∀ n, (P n).HasNecks (V n)) {K : ∀ n, Set (M n)} (hK : ∀ n, IsCompact (K n))
  (hKP : ∀ n m, Disjoint (K n) ((P n).neckTerm m).support)
  (hKU : ∀ n, ∀ U : Set (M n), IsClopen U → U.Nonempty → (U ∩ interior (K n)).Nonempty)
  {A : ∀ n, Set (M n → PairSpace)}
  (hA : ∀ n η, (S n).IsForm η → tsupport η ⊆ K n → ∀ᶠ c in 𝓝 (0 : ℝ), c • η ∈ A n)
  (hA' : ∀ n, ∀ {η : M n → PairSpace} (hη : (S n).IsForm η), tsupport η ⊆ K n → η ∈ A n →
    (((P n).comp (f := fun _ : Unit => ((), ())) contDiff_const).addForm
      (b := fun _ => 1) contDiff_const hη).KeepsAllowed (V n)) (k : ℤ)
include hP hK hKP hKU hA hA'

include he h0 hb hbe hχ in
/-- **Composites of region maps.**  On long necks, small self-dual forms with support in `K n` make
the monopoles of all dimensions up to `k` regular.  With these equations, the monopoles in the
region `b n < 0` are counted by the composition of the map of the region `e < 0` of the first half
and the continuation map of the second one, up to the sign `χ n`.  The forms may be taken from any
sets `A n` that contain the small multiples of each such form, if with the forms in `A n` the
solutions keep the allowed pairs. -/
theorem exists_clockEntries_eq_smul_comp :
    ∀ᶠ n in atTop, ∃ (η : M n → PairSpace) (hη : (S n).IsForm η), tsupport η ⊆ K n ∧ η ∈ A n ∧
      let R := ((P n).comp (f := fun _ : Unit => ((), ())) contDiff_const).addForm (b := fun _ => 1)
        contDiff_const hη
      (∀ x, (R.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits (V n).toEnd x} k) ∧
        ∀ hR : R.IsCylindrical (V n), mapOfMatrix ((V n).clockEntries hR (fun _ => ()) (b n)) =
          χ n • V''.map h''.hasRegularEnds.toIsCylindrical ∘ₗ mapOfMatrix
            (V'.clockEntries h'.hasRegularEnds.toIsCylindrical (fun _ => ()) e) := by
  let Q (n : ℕ) : (S n).Family Unit := (P n).comp (f := fun _ : Unit => ((), ())) contDiff_const
  have hQ (n : ℕ) : (Q n).AgreesAt () (P n) ((), ()) := (P n).agreesAt_comp contDiff_const ()
  have hQV (n : ℕ) : (Q n).HasRegularEnds (V n) fun _ _ => () :=
    (hX.hasRegularEnds n).comp contDiff_const
      ((S n).theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const)
  choose B hB using fun j => (isRegular_slices (N := N) (N' := N'') j).exists_isFlowBound
  have hf : ∀ j, V'.swap.toEnd j = V'.toEnd j.swap := by rintro (j | j) <;> rfl
  have hr : P'.IsRegularOver V'.swap (fun _ _ => ()) univ 0 :=
    h'.reorder (Equiv.sumComm _ _).bijective hf rfl
  have : Finite N'.CriticalClass := N'.isRegular.finite_criticalClass
  have : Finite N''.CriticalClass := N''.isRegular.finite_criticalClass
  filter_upwards [eventually_clockEntries_eq hX hE hV h' h'' he h0 hb hbe hχ
    fun n => (hQV n).toIsCylindrical,
    hX.eventually_isRegular_of_agreesAt hE hr h'' hQ (-2 * ∑ j, (B j : ℤ))] with n hn h1
  obtain ⟨η, hη, hηK, hηA, hηr, hηn⟩ :=
    ((hP n).comp contDiff_const).exists_isForm_number_eq hE (hQV n) hB (hb n)
      (fun x d hd hd' z hz hzb => by
        have h2 := h1 (fun j => x (.inl j)) (fun j => x (.inr j)) d ⟨hd, hd'⟩ z
          (by convert hz using 3; exact funext (Sum.rec (fun _ => rfl) fun _ => rfl))
        obtain ⟨L, hL, -, h5⟩ := hz.2.2
        obtain ⟨L', hL', -, h6⟩ := h2.hasDimension
        rw [← hL.linearization_eq, hL'.linearization_eq, h6] at h5
        exact ⟨h5.symm, hzb.lt_of_ne ((hn (x (.inl ())) (x (.inr ()))).2 (((), ()), z.2)
          ⟨⟨hz.1.isField, hz.1.equation_eq_zero, rfl⟩, (congrArg (withLimits (V n).toEnd)
            (show x = limits (x (.inl ())) (x (.inr ())) from
              funext (Sum.rec (fun _ => rfl) fun _ => rfl))).le hz.2.1⟩
          ((Problem.isRegular_change_iff (P := (P n).problem fun _ _ => ((), ()))
            (ContinuousLinearEquiv.prodUnique ℝ Unit Unit).symm (.prodUnique ℝ Unit Unit)).1 h2)),
              h2⟩)
      (hK n) (hKP n) (hKU n) (hA n) (hA' n) k
  exact ⟨η, hη, hηK, hηA, hηr, fun hR =>
    mapOfMatrix_eq_smul_comp fun a c => (hηn hR _ _).trans (hn a c).1⟩

include hχ in
/-- **Composites of continuation maps.**  On long necks, small self-dual forms with support in `K n`
make the monopoles of all dimensions up to `k` regular.  The continuation map of these equations is
the composition of those of the halves, up to the sign `χ n`.  The forms may be taken from any sets
`A n` that contain the small multiples of each such form, if with the forms in `A n` the solutions
keep the allowed pairs. -/
theorem exists_map_eq_comp :
    ∀ᶠ n in atTop, ∃ (η : M n → PairSpace) (hη : (S n).IsForm η), tsupport η ⊆ K n ∧ η ∈ A n ∧
      let R := ((P n).comp (f := fun _ : Unit => ((), ())) contDiff_const).addForm (b := fun _ => 1)
        contDiff_const hη
      (∀ x, (R.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits (V n).toEnd x} k) ∧
        ∀ hR : R.IsCylindrical (V n), (V n).map hR =
          χ n • V''.map h''.hasRegularEnds.toIsCylindrical ∘ₗ
            V'.map h'.hasRegularEnds.toIsCylindrical := by
  have h1 := exists_clockEntries_eq_smul_comp hX hE hV h' h'' (e := fun _ => -1)
    (S'.theory.isCondition_of_contDiff (f := fun _ => (-1 : ℝ)) contDiff_const)
    (fun _ _ _ => by norm_num) (b := fun _ _ => -1)
    (fun n => (S n).theory.isCondition_of_contDiff (f := fun _ => (-1 : ℝ)) contDiff_const)
    (R₀ := 0) (fun _ _ _ _ _ _ => rfl) hχ hP hK hKP hKU hA hA' k
  filter_upwards [h1] with n ⟨η, hη, hηK, hηA, hr, hn⟩
  refine ⟨η, hη, hηK, hηA, hr, fun hR => ?_⟩
  simpa only [mapOfMatrix_clockEntries] using hn hR

end FurtherProofs.MonopoleKnot.SpincBundle.Continuation
