/-
Homotopies of maps that count monopoles in a region, along regular paths.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegionSides
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Levels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.ChainMaps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Limits

/-!
# Homotopies of region maps along regular paths

A path of equations on a four-manifold with two ends joins two families.  For both ends of the path
the monopoles in a region are the entries of a map.  If the path is regular, then the monopoles on
it which are isolated and lie in the region are the entries of a homotopy.  It joins the entries for
those classes from which no monopoles come near the border of the region.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.exists_clockEntries_sub_eq_of_isRegularTo`:
  **the homotopy of region maps** for a regular path.
-/

open scoped ContDiff Topology
open Set Filter Module
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Continuation

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {N N' : CountedDatum}
  {V : S.Continuation N N'}

/-- A function of the parameters `r` and `t`, which is `t ^ 2 - 1` near `r = 0` and positive for
`r ≥ 1`. -/
private theorem exists_boundary : ∃ φ : (Unit × ℝ) × ℝ → ℝ, ContDiff ℝ ∞ φ ∧
    IsCompact {l | φ l ≤ 1} ∧ (∀ l, φ l ≤ 0 → l.2 ∈ Icc (-1) 1 ∧ l.1.2 < 1) ∧
      ∀ l, l.1.2 = 0 → φ =ᶠ[𝓝 l] fun p => p.2 ^ 2 - 1 := by
  let f (l : (Unit × ℝ) × ℝ) : ℝ := 3 * Real.smoothTransition (4 * l.1.2 ^ 2 - 1)
  have hf : ContDiff ℝ ∞ f :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hf0 (l) : 0 ≤ f l := mul_nonneg zero_le_three (Real.smoothTransition.nonneg _)
  have hf1 (l : (Unit × ℝ) × ℝ) (h : f l + l.2 ^ 2 ≤ 2) : l.1.2 ^ 2 < 1 := by
    by_contra! h3
    have h4 : f l = 3 * 1 := congrArg _ (Real.smoothTransition.one_of_one_le (by linarith))
    linarith [sq_nonneg l.2]
  have hφ : ContDiff ℝ ∞ fun l => f l + l.2 ^ 2 - 1 := by fun_prop
  refine ⟨_, hφ, ((isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).prod
    (isCompact_Icc (a := (-2 : ℝ)) (b := 2))).of_isClosed_subset
      (isClosed_le hφ.continuous continuous_const) fun l (hl : f l + l.2 ^ 2 - 1 ≤ 1) => ?_,
        fun l hl => ?_, fun l hl => ?_⟩
  · exact ⟨⟨trivial, abs_le.1 ((sq_lt_one_iff_abs_lt_one _).1 (hf1 l (by linarith))).le⟩,
      abs_le.1 (abs_le_of_sq_le_sq (by linarith [hf0 l]) zero_le_two)⟩
  · exact ⟨abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (by linarith [hf0 l])),
      (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (hf1 l (by linarith)))).2⟩
  · have h1 : ∀ᶠ p : (Unit × ℝ) × ℝ in 𝓝 l, 4 * p.1.2 ^ 2 - 1 < 0 :=
      (Continuous.tendsto (by fun_prop) l).eventually_lt_const (by simp [hl])
    filter_upwards [h1] with p hp
    rw [show f p = 0 from mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos hp.le),
      zero_add]

/-- The number of the monopoles in a region, if the value of a condition `β` is a further
parameter. -/
private theorem number_eq_mul_clockEntries [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    {F : S.Family Unit} (hF : F.IsCylindrical V)
    (hF' : (F.comp (f := Prod.fst) (contDiff_fst (F := ℝ))).IsCylindrical V)
    {β b : (M → PairSpace) → ℝ} (hβ : S.theory.IsCondition fun _ : Unit => β) {s : N.CriticalClass}
    {t : N'.CriticalClass} {p : Unit × ℝ → Prop}
    (h : ∀ v, ((), v) ∈ (F.problem fun _ _ => ()).solutions
      (Ends.ofDimension V (F.problem fun _ _ => ()) (limits s t) 0) → (p ((), β v) ↔ b v < 0)) :
    ((F.comp (f := Prod.fst) contDiff_fst).problem fun l v => ((), β v - l.2)).number
      {z | z.2 ∈ withLimits (Ends.toEnd V) (limits s t) ∧ p z.1}
        (V.signs.signs hF' (limits s t)).sgn =
      -(lastSign Unit * lastSign Unit) * V.clockEntries hF (fun _ => ()) b s t := by
  have h1 : S.theory.IsCondition fun (_ : Unit) (_ : M → PairSpace) => () :=
    S.theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const
  have h2 := (V.signs.isCoherent hF).isInvariant (limits s t)
  refine (Family.number_withParameter (P := F) (o := V.signs.signs hF (limits s t))
    (o' := V.signs.signs hF' (limits s t)) (C := fun _ _ => ()) (b := fun _ => β)
    (K₁ := {z | z.2 ∈ withLimits (Ends.toEnd V) (limits s t) ∧ p (z.1, β z.2)})
    (fun l t v hv hv' _ _ A => V.signs.sign_eq hF' hF ⟨rfl, rfl⟩ _ hv hv' A) h2 h1 hβ
    (fun z hz => hz.1) fun z => Iff.rfl).trans (congrArg _ ?_)
  refine Problem.count_congr
    (fun z hz w hw => h2.sgn_eq h1 ⟨hz.1, hz.2.1⟩ ⟨hw.1, hw.2.1⟩)
    (fun z hz w hw => h2.sgn_eq h1 ⟨hz.1, hz.2.1⟩ ⟨hw.1, hw.2.1⟩)
    (fun z hz hr => ⟨z, ⟨hz.1, hz.2.1, (h z.2 ⟨hz.1, hz.2.1, hr.hasDimension⟩).1 hz.2.2⟩, rfl,
      S.theory.equivalence.refl _, hr, rfl⟩)
    fun z hz hr => ⟨z, ⟨hz.1, hz.2.1, (h z.2 ⟨hz.1, hz.2.1, hr.hasDimension⟩).2 hz.2.2⟩, rfl,
      S.theory.equivalence.refl _, hr⟩

section Regular

variable {R : S.Family (Unit × ℝ)} (hR : R.HasRegularEnds V fun _ _ => ())
  (hr : ∀ x, (R.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits (Ends.toEnd V) x} 1)
  {b : Unit × ℝ → (M → PairSpace) → ℝ} (hb : S.theory.IsCondition b)
include hR hr hb

/-- The last two parameters exchanged. -/
private def exchange : ((Unit × ℝ) × ℝ) ≃L[ℝ] (Unit × ℝ) × ℝ :=
  (ContinuousLinearEquiv.prodAssoc ℝ Unit ℝ ℝ).trans
    (((ContinuousLinearEquiv.refl ℝ Unit).prodCongr (.prodComm ℝ ℝ ℝ)).trans
      (ContinuousLinearEquiv.prodAssoc ℝ Unit ℝ ℝ).symm)

omit hR in
/-- The path with the value of `b` as a further parameter is regular. -/
private theorem isRegularTo_exchange (x) :
    ((R.comp (f := fun l : (Unit × ℝ) × ℝ => (l.1.1, l.2)) (by fun_prop)).problem fun l v =>
      ((), b (l.1.1, l.2) v - l.1.2)).IsRegularTo {z | z.2 ∈ withLimits (Ends.toEnd V) x} 1 :=
  ((hr x).withValue hb (K' := {z | z.2 ∈ withLimits (Ends.toEnd V) x}) fun _ hz => hz).change
    exchange (.refl ℝ (Unit × ℝ))

omit hR hr in
/-- The monopoles on the path with the value of `b` as a further parameter. -/
private theorem of_exchange {x d} {z : ((Unit × ℝ) × ℝ) × (M → PairSpace)}
    (hz : ((R.comp (f := fun l : (Unit × ℝ) × ℝ => (l.1.1, l.2)) (by fun_prop)).problem fun l v =>
      ((), b (l.1.1, l.2) v - l.1.2)).IsSolution z) (hzx : z.2 ∈ withLimits (Ends.toEnd V) x)
    (hd : ((R.comp (f := fun l : (Unit × ℝ) × ℝ => (l.1.1, l.2)) (by fun_prop)).problem fun l v =>
      ((), b (l.1.1, l.2) v - l.1.2)).HasDimension z d) :
    ((z.1.1.1, z.1.2), z.2) ∈ (R.problem fun _ _ => ()).solutions
      (Ends.ofDimension V (R.problem fun _ _ => ()) x d) ∧ b (z.1.1.1, z.1.2) z.2 = z.1.1.2 :=
  ⟨⟨⟨hz.1, hz.2, rfl⟩, hzx, (Problem.hasDimension_withValue_iff hb hz.1).1
    (Problem.HasDimension.of_change exchange (.refl ℝ (Unit × ℝ)) hd)⟩,
      sub_eq_zero.1 (congrArg Prod.snd hz.3)⟩

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- The function `b` does not come near almost all values on the monopoles of dimension zero on a
regular path. -/
private theorem exists_forall_le_abs_sub (hE : finrank ℝ E = 4) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y ε : ℝ, 0 < ε ∧ -δ < y - ε ∧ y + ε < 0 ∧ ∀ x, ∀ z ∈ (R.problem fun _ _ => ()).solutions
      (Ends.ofDimension V (R.problem fun _ _ => ()) x 0), z.1.2 ∈ Icc (-1) 1 →
        ε ≤ |b z.1 z.2 - y| := by
  have (k : Unit ⊕ Unit) : Finite (slices N N' k).CriticalClass :=
    (isRegular_slices k).finite_criticalClass
  obtain ⟨B, hB⟩ := N.isRegular.exists_isFlowBound
  obtain ⟨B', hB'⟩ := N'.isRegular.exists_isFlowBound
  obtain ⟨G, -, hG, hGr⟩ := hR.exists_isGδ_isRegularTo hE zero_le_one hr hb
  obtain ⟨y, hy, hyδ, hy0⟩ := hG.exists_between (neg_neg_of_pos hδ)
  -- the value `y` is not attained
  have h0 (x z) (hz : z ∈ (R.problem fun _ _ => ()).solutions
      (Ends.ofDimension V (R.problem fun _ _ => ()) x 0)) : b z.1 z.2 ≠ y := fun h => by
    have h1 := (hGr y hy x).nonneg (z := z) (Problem.mem_solutions_level.2 ⟨⟨hz.1, hz.2.1⟩, h⟩)
      (hz.2.2.level hz.1.isField hb y) (by norm_num)
    norm_num at h1
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x, ∀ z ∈ (R.problem fun _ _ => ()).solutions
      (Ends.ofDimension V (R.problem fun _ _ => ()) x 0), z.1.2 ∈ Icc (-1) 1 →
        ε ≤ |b z.1 z.2 - y| := by
    refine eventually_all.2 fun x => ?_
    by_contra h1
    obtain ⟨ε, hε, h1⟩ := exists_seq_forall_of_frequently (not_eventually.1 h1)
    push Not at h1
    choose z hz hz1 hzε using h1
    obtain ⟨φ, hφ, z', x', d, h2, h3, -, h4, h5, -, h6⟩ := hR.exists_limit_of_reaches
      (isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
      (B := Sum.elim (fun _ => B) fun _ => B') (Sum.rec (fun _ => hB) fun _ => hB')
      fun n => ⟨hz n, trivial, hz1 n⟩
    obtain rfl : d = 0 := h4.antisymm ((hr x').nonneg ⟨h3.1, h3.2.1⟩ h3.2.2 (by linarith))
    refine h0 x' z' h3 (tendsto_nhds_unique (h6 hb) (tendsto_sub_nhds_zero_iff.1 ?_))
    refine squeeze_zero_norm (fun n => (hzε (φ n)).le) ?_
    exact (tendsto_nhdsWithin_iff.1 hε).1.comp hφ.tendsto_atTop
  have h2 : 0 < min (y + δ) (-y) := lt_min (by linarith) (by linarith)
  obtain ⟨ε, h2, hε, h3⟩ := (h1.and (Ioo_mem_nhdsGT h2)).exists
  exact ⟨y, ε, hε, by linarith [h3.trans_le (min_le_left _ _)],
    by linarith [h3.trans_le (min_le_right _ _)], h2⟩

/-- **Homotopies of region maps** along a regular path.  The homotopy counts the monopoles of
dimension zero on the path in the region `b < 0`.  It joins the numbers for `s` and `t` at the ends,
if no monopoles from `s` to `t` come near the border of the region. -/
theorem exists_clockEntries_sub_eq_of_isRegularTo (hE : finrank ℝ E = 4) {δ : ℝ} (hδ : 0 < δ)
    {F : ℤˣ → S.Family Unit} (hF : ∀ i, (F i).IsCylindrical V) {b' : ℤˣ → (M → PairSpace) → ℝ}
    (hRF : ∀ i : ℤˣ, ∀ᶠ l in 𝓝 ((i : ℤ) : ℝ), R.AgreesAt ((), l) (F i) () ∧ b ((), l) = b' i) :
    let f (i : ℤˣ) := mapOfMatrix (V.clockEntries (hF i) (fun _ => ()) (b' i))
    ∃ h : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ),
      (∀ s t, (∀ z ∈ (R.problem fun _ _ => ()).solutions
        (Ends.ofDimension V (R.problem fun _ _ => ()) (limits s t) 1), z.1.2 ∈ Icc (-1) 1 →
          δ ≤ |b z.1 z.2|) → (f 1 - f (-1)) (.single s 1) t =
            (h ∘ₗ N.differential + N'.differential ∘ₗ h) (.single s 1) t) ∧
      ∀ a c, h (.single a 1) c ≠ 0 → ∃ z ∈ (R.problem fun _ _ => ()).solutions
        (Ends.ofDimension V (R.problem fun _ _ => ()) (limits a c) 0), z.1.2 ∈ Icc (-1) 1 ∧
          b z.1 z.2 < 0 := by
  intro f
  have := N'.isRegular.finite_criticalClass
  obtain ⟨φ, hφ, hφc, hφ1, hφ0⟩ := exists_boundary
  obtain ⟨y, ε, hε, hyδ, hy0, h0⟩ := exists_forall_le_abs_sub hR hr hb hE hδ
  -- a function which is zero in the region and one outside, for the monopoles which matter
  let χ (r : ℝ) : ℝ := Real.smoothTransition ((r - y) / (2 * ε) + 1 / 2)
  have hχ {r : ℝ} (h : ε ≤ |r - y|) : r < y ∧ χ r = 0 ∨ y < r ∧ χ r = 1 := by
    rcases le_abs.1 h with h | h
    · refine .inr ⟨by linarith, Real.smoothTransition.one_of_one_le ?_⟩
      have h1 : 1 / 2 ≤ (r - y) / (2 * ε) := (le_div_iff₀ (by positivity)).2 (by linarith)
      linarith
    · refine .inl ⟨by linarith, Real.smoothTransition.zero_of_nonpos ?_⟩
      have h1 : (r - y) / (2 * ε) ≤ -(1 / 2) := (div_le_iff₀ (by positivity)).2 (by linarith)
      linarith
  let β (l : Unit × ℝ) (v : M → PairSpace) : ℝ := χ (b l v)
  have hβ : S.theory.IsCondition β := hb.comp (f := fun y => χ y.2)
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  -- the value of this function is a further parameter
  let R' : S.Family ((Unit × ℝ) × ℝ) :=
    R.comp (f := fun l : (Unit × ℝ) × ℝ => (l.1.1, l.2)) (by fun_prop)
  let C (l : (Unit × ℝ) × ℝ) (v : M → PairSpace) : Unit × ℝ := ((), β (l.1.1, l.2) v - l.1.2)
  have hC : S.theory.IsCondition C :=
    (S.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const).prodMk
      ((hβ.precomp (f := fun l : (Unit × ℝ) × ℝ => (l.1.1, l.2)) (by fun_prop)).comp
        (f := fun y : ((Unit × ℝ) × ℝ) × ℝ => y.2 - y.1.1.2) (by fun_prop))
  have hR' : R'.HasRegularEnds V C := hR.comp _ hC
  have hreg (x) : (R'.problem C).IsRegularTo {z | z.2 ∈ withLimits (Ends.toEnd V) x} 1 :=
    isRegularTo_exchange hr hβ x
  let P (i : ℤˣ) : S.Family (Unit × ℝ) := (F i).comp (f := Prod.fst) contDiff_fst
  have hP (i : ℤˣ) : (P i).IsCylindrical V := ⟨fun l => (hF i).posDef l.1,
    ⟨(hF i).hasEnds.isAdapted.imp fun _ h k l => h k l.1, (hF i).hasEnds.isConstantFarOut⟩,
      (hF i).isPerturbation_or_disjoint⟩
  let c (i : ℤˣ) (l : Unit × ℝ) (v : M → PairSpace) : Unit × ℝ := ((), χ (b' i v) - l.2)
  have hb' (i : ℤˣ) : S.theory.IsCondition fun (_ : Unit) v => χ (b' i v) :=
    (hRF i).self_of_nhds.2 ▸ hβ.precomp (f := fun _ : Unit => ((), ((i : ℤ) : ℝ))) contDiff_const
  have hc (i : ℤˣ) : S.theory.IsCondition (c i) :=
    isCondition_withValue (S.theory.isCondition_of_contDiff contDiff_const) (hb' i)
  have hRP (i : ℤˣ) (l : Unit × ℝ) :
      (R'.problem C).AgreesNear (((P i).problem (c i)).comp Prod.fst) (l, ((i : ℤ) : ℝ)) :=
    ((continuous_snd.tendsto (l, ((i : ℤ) : ℝ))).eventually (hRF i)).mono fun m hm =>
      ⟨hm.1.1, hm.1.2, funext fun v =>
        Prod.ext rfl (congrArg (fun b : (M → PairSpace) → ℝ => χ (b v) - m.1.2) hm.2)⟩
  -- the monopoles on the border `φ = 0` which matter are over the ends of the path
  have hφz {x z d} (hz : z ∈ (R'.problem C).solutions {z | z.2 ∈ withLimits (Ends.toEnd V) x})
      (hd : (R'.problem C).HasDimension z d) (h : ∀ z ∈ (R.problem fun _ _ => ()).solutions
        (Ends.ofDimension V (R.problem fun _ _ => ()) x d), z.1.2 ∈ Icc (-1) 1 →
          ε ≤ |b z.1 z.2 - y|) (hz0 : φ z.1 ≤ 0) : z.1.1.2 = 0 ∧ b (z.1.1.1, z.1.2) z.2 < y := by
    obtain ⟨h1, h2⟩ := of_exchange hβ hz.1 hz.2 hd
    obtain ⟨h3, h4⟩ := hφ1 z.1 hz0
    obtain ⟨h5, h6⟩ := (hχ (h _ h1 h3)).resolve_right fun h5 => (h2 ▸ h4).ne h5.2
    exact ⟨h2.symm.trans h6, h5⟩
  have hφ2 (x z) (hz : z ∈ (R'.problem C).solutions (Ends.ofDimension V (R'.problem C) x 0)) :
      φ z.1 ≠ 0 := fun h => by
    have h1 := hφ0 z.1 (hφz ⟨hz.1, hz.2.1⟩ hz.2.2 (h0 x) h.le).1
    obtain ⟨⟨l, t⟩, v⟩ := z
    obtain ⟨i, rfl⟩ : ∃ i : ℤˣ, ((i : ℤ) : ℝ) = t := by
      rcases sq_eq_one_iff.1 (sub_eq_zero.1 (h1.self_of_nhds.symm.trans h)) with rfl | rfl
      exacts [⟨1, by norm_num⟩, ⟨-1, by norm_num⟩]
    have h2 := ((hRP i l).isRegularTo_iff (k := 0)).1
      ((hreg x).mono (singleton_subset_iff.2 hz.2.1))
    have h3 := h2.nonneg (z := (l, v)) ⟨(hRP i l).isSolution_iff.1 hz.1, rfl⟩
      ((hRP i l).hasDimension_iff.1 ((neg_add_cancel (1 : ℤ)).symm ▸ hz.2.2)) (by norm_num)
    norm_num at h3
  have hU : R'.IsRegularOver V C {l | φ l < 0} 1 :=
    ⟨hR', isOpen_lt hφ.continuous continuous_const, hφc.closure_of_subset
      fun l (hl : φ l < 0) => hl.le.trans zero_le_one, fun x => (hreg x).mono fun z hz => hz.1,
        fun x z hz hf => hφ2 x z hz (frontier_lt_subset_eq hφ.continuous continuous_const hf)⟩
  let o := V.signs.signs hR'.toIsCylindrical
  have ho := V.signs.isCoherent hR'.toIsCylindrical
  obtain ⟨r, hr2, hs⟩ := Family.exists_number_level_eq_of_eventuallyEq S (Unit × ℝ) (Unit × ℝ)
  let g := mapOfMatrix fun a c => (R'.problem C).number
    {z | z.2 ∈ withLimits (Ends.toEnd V) (limits a c) ∧ z.1 ∈ {l | φ l < 0}} (o (limits a c)).sgn
  refine ⟨(-r * productSign (Unit × ℝ) ℝ) • g, fun s t hst => ?_, fun a c hac => ?_⟩
  · set x : ∀ k : Unit ⊕ Unit, (slices N N' k).CriticalClass := limits s t
    have hst' (z) (hz : z ∈ (R.problem fun _ _ => ()).solutions
        (Ends.ofDimension V (R.problem fun _ _ => ()) x 1)) (hz1 : z.1.2 ∈ Icc (-1) 1) :
        ε ≤ |b z.1 z.2 - y| := by
      rcases le_abs.1 (hst z hz hz1) with h | h
      · exact le_abs.2 (.inl (by linarith))
      · exact le_abs.2 (.inr (by linarith))
    have hx {z} (hz : z ∈ ((R'.problem C).level (fun l _ => φ l) 0).solutions
        {z | z.2 ∈ withLimits (Ends.toEnd V) x}) (d : ℤ) (hd : d ≤ 1)
        (hzd : (R'.problem C).HasDimension z d) : φ =ᶠ[𝓝 z.1] fun p => p.2 ^ 2 - 1 := by
      obtain ⟨h1, h2⟩ := Problem.mem_solutions_level.1 hz
      refine hφ0 z.1 (hφz h1 hzd ?_ (le_of_eq h2)).1
      rcases hd.eq_or_lt with rfl | hd
      · exact hst'
      · obtain rfl : d = 0 := by linarith [(hreg x).nonneg h1 hzd hd.le]
        exact h0 x
    have h1 := (hreg x).level_of_eventuallyEq hRP fun z hz => hx hz
    have h2 := hR'.breaksAtMostOnce hφc (fun x => (hreg x).mono fun z hz => hz.1) x
    have h3 := Ends.number_level_add_sum_eq_zero hE hR'.toHasRegularSlices hφ one_pos h2
      (ho.isInvariant x) (fun U hU => hR'.hasSecondSlices x 1 hU) ((hreg x).mono fun z hz => hz.1)
      (fun _ _ z hz => hφ2 _ z hz) h1 (hasLoss s t hE hU)
    have h4 := hs hc hRP (V := withLimits (Ends.toEnd V) x)
      (K := {z | z.2 ∈ withLimits (Ends.toEnd V) x}) (fun z hz => hz) (o := o x)
      (o' := fun i => V.signs.signs (hP i) x) (fun i => (V.signs.isCoherent _).isInvariant x)
      (fun i l _ hv hv' _ _ L => V.signs.sign_eq hR'.toIsCylindrical (hP i)
        (l := (l, ((i : ℤ) : ℝ))) (l' := l) (hRF i).self_of_nhds.1 x hv hv' L) (φ := φ)
      (fun z hz hd => hx hz 1 le_rfl hd)
      (h2.finite_quotient_level hE hR'.toHasRegularSlices hφ one_pos
        (fun U hU => hR'.hasSecondSlices x 1 hU) (fun _ _ z hz => hφ2 _ z hz) h1)
    have h5 (i : ℤˣ) := number_eq_mul_clockEntries (hF i) (hP i) (hb' i) (b := b' i) (s := s)
      (t := t) (p := fun l => φ (l, ((i : ℤ) : ℝ)) = 0) fun v hv => by
        have h6 : (R.problem fun _ _ => ()).AgreesNear
            (((F i).problem fun _ _ => ()).comp Prod.fst) ((), ((i : ℤ) : ℝ)) :=
          ((continuous_snd.tendsto ((), ((i : ℤ) : ℝ))).eventually (hRF i)).mono fun m hm =>
            ⟨hm.1.1, hm.1.2, rfl⟩
        have h7 : (((), ((i : ℤ) : ℝ)), v) ∈ (R.problem fun _ _ => ()).solutions
            (Ends.ofDimension V (R.problem fun _ _ => ()) x 1) :=
          ⟨h6.isSolution_iff.2 hv.1, hv.2.1, h6.hasDimension_iff.2 hv.2.2⟩
        have hi : ((i : ℤ) : ℝ) ^ 2 = 1 ∧ ((i : ℤ) : ℝ) ∈ Icc (-1 : ℝ) 1 := by
          rcases Int.units_eq_one_or i with rfl | rfl <;> norm_num
        have h8 := hst _ h7 hi.2
        have h9 := hst' _ h7 hi.2
        rw [(hRF i).self_of_nhds.2] at h8 h9
        refine ⟨fun h => (((hχ h9).resolve_right fun h' => ?_).1.trans (by linarith)), fun h => ?_⟩
        · exact (hφ1 _ h.le).2.ne h'.2
        · rw [abs_of_neg h] at h8
          have h10 := (hχ h9).resolve_right fun h' => by linarith [h'.1]
          exact (hφ0 (((), χ (b' i v)), ((i : ℤ) : ℝ)) h10.2).self_of_nhds.trans
            (sub_eq_zero.2 hi.1)
    have h6 : lastSign Unit * lastSign Unit = 1 := by
      rcases lastSign_eq Unit with h | h <;> simp [h]
    have h7 : r * r = 1 := by rcases hr2 with rfl | rfl <;> norm_num
    have h8 (i : ℤˣ) : f i (.single s 1) t = V.clockEntries (hF i) (fun _ => ()) (b' i) s t :=
      (mapOfMatrix_single_apply _ _ _ _).trans (one_mul _)
    have h9 : ((R'.problem C).level (fun l _ => φ l) 0).number
        {z | z.2 ∈ withLimits (Ends.toEnd V) x} (o x).sgn =
          r * (-1 * f 1 (.single s 1) t - -1 * f (-1) (.single s 1) t) := by
      rw [h8, h8, ← h6]
      exact h4.trans (congrArg (r * ·) (congrArg₂ (· - ·) (h5 1) (h5 (-1))))
    rw [h9, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique, Sum.elim_inl,
      Sum.elim_inr] at h3
    simp only [finrank_prod, finrank_self, finrank_zero_of_subsingleton] at h3
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_comp, LinearMap.comp_smul,
      LinearMap.smul_apply, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    linear_combination (-r) * h3 - (f 1 (.single s 1) t - f (-1) (.single s 1) t) * h7
  · have h1 : (R'.problem C).number {z | z.2 ∈ withLimits (Ends.toEnd V) (limits a c) ∧
        z.1 ∈ {l | φ l < 0}} (o (limits a c)).sgn ≠ 0 := fun h => by
      have h1 : g (.single a 1) c = 0 :=
        (mapOfMatrix_single_apply _ _ _ _).trans ((one_mul _).trans h)
      rw [LinearMap.smul_apply, Finsupp.smul_apply, h1, smul_zero] at hac
      exact hac rfl
    obtain ⟨q, hq⟩ := not_forall.1 fun h => h1 (finsum_eq_zero_of_forall_eq_zero h)
    have h2 : (R'.problem C).IsRegular q.out.1 := of_not_not fun h => hq (if_neg h)
    obtain ⟨h3, h4, h5⟩ := q.out.2
    exact ⟨_, (of_exchange hβ h3 h4 h2.hasDimension).1, (hφ1 _ h5.le).1,
      (hφz ⟨h3, h4⟩ h2.hasDimension (h0 _) h5.le).2.trans (by linarith)⟩

end Regular

end FurtherProofs.MonopoleKnot.SpincBundle.Continuation
