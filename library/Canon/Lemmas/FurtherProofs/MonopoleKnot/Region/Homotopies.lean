/-
Homotopies of maps that count monopoles in a region.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Homotopies
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.MovingClock
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.RegularHomotopies

/-!
# Homotopies of region maps

Monopoles in a region of a four-manifold with two ends are the entries of a map.  Let the equations
and the region move along a path.  If no monopoles come to the border of the region, then the maps
for both ends of the path are homotopic.  Small self-dual forms make the equations along the path
regular.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.StaysIn s t P b`: monopoles along a path
  stay in the region.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.exists_clockEntries_sub_eq`: **the homotopy
  of region maps**.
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
  (V : S.Continuation N N')

/-- Solutions along the path of equations `P` do not lie on the border of the region `b ≤ 0`.  Only
solutions matter which may be left of solutions of dimension one from `s` to `t`. -/
def StaysIn (s : N.CriticalClass) (t : N'.CriticalClass) (P : S.Family (Unit × ℝ))
    (b : Unit × ℝ → (M → PairSpace) → ℝ) : Prop :=
  ∀ l ∈ Icc (-1 : ℝ) 1, ∀ {a a' d v}, IsLeft s t (1 - d) a a' → (((), l), v) ∈
    (P.problem fun _ _ => ()).solutions (Ends.ofDimension V (P.problem fun _ _ => ())
      (limits a a') d) → b ((), l) v ≤ 0 → b ((), l) v < 0

variable {V} [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

section Path

variable {P : S.Family (Unit × ℝ)} (hPV : P.HasRegularEnds V fun _ _ => ())
  {b : Unit × ℝ → (M → PairSpace) → ℝ} (hb : S.theory.IsCondition b) {B B' : ℕ}
  (hB : N.IsFlowBound B) (hB' : N'.IsFlowBound B')
include hPV hb hB hB'

/-- Solutions which stay in the region do not come near its border. -/
private theorem exists_forall_le_abs : ∃ δ > 0, ∀ {s t a a' d z}, V.StaysIn s t P b →
    IsLeft s t (1 - d) a a' → 1 - (B + B' : ℕ) ≤ d → d ≤ 1 → z ∈ (P.problem fun _ _ => ()).solutions
      (Ends.ofDimension V (P.problem fun _ _ => ()) (limits a a') d) → z.1.2 ∈ Icc (-1) 1 →
        δ ≤ |b z.1 z.2| := by
  have := N.isRegular.finite_criticalClass
  have := N'.isRegular.finite_criticalClass
  suffices h1 : ∀ s t a a', ∀ d ∈ Icc (1 - (B + B' : ℕ) : ℤ) 1, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      V.StaysIn s t P b → IsLeft s t (1 - d) a a' → ∀ z ∈ (P.problem fun _ _ => ()).solutions
        (Ends.ofDimension V (P.problem fun _ _ => ()) (limits a a') d), z.1.2 ∈ Icc (-1) 1 →
          δ ≤ |b z.1 z.2| by
    obtain ⟨δ, h2, hδ⟩ := ((eventually_all.2 fun s => eventually_all.2 fun t =>
      eventually_all.2 fun a => eventually_all.2 fun a' => (eventually_all_finite
        (finite_Icc _ _)).2 (h1 s t a a')).and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ, fun {s t a a' d _} hst ha hd hd' => h2 s t a a' d ⟨hd, hd'⟩ hst ha _⟩
  intro s t a a' d hd
  by_contra h1
  obtain ⟨δ, hδ, h1⟩ := exists_seq_forall_of_frequently (not_eventually.1 h1)
  push Not at h1
  choose hst ha z hz hz1 hzδ using h1
  obtain ⟨φ, hφ, z', r, r', d', h2, h3, h4, h5, -⟩ := exists_limit_of_isLeft hPV hb hB hB' (ha 0)
    (isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) fun n => ⟨hz n, trivial, hz1 n⟩
  have h6 : b z'.1 z'.2 = 0 := tendsto_nhds_unique h3 (squeeze_zero_norm (fun n => (hzδ (φ n)).le)
    ((tendsto_nhdsWithin_iff.1 hδ).1.comp hφ.tendsto_atTop))
  exact (hst 0 z'.1.2 (isClosed_Icc.mem_of_tendsto h2.snd_nhds (.of_forall fun n => hz1 (φ n))) h5
    h4 h6.le).ne h6

/-- Small multiples of a self-dual form do not bring solutions to the border of the region. -/
private theorem eventually_forall_le_abs (hP : P.HasNecks V) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ {s t a a' d z}, V.StaysIn s t P b → IsLeft s t (1 - d) a a' → 1 - (B + B' : ℕ) ≤ d →
      d ≤ 1 → z ∈ (P.problem fun _ _ => ()).solutions
        (Ends.ofDimension V (P.problem fun _ _ => ()) (limits a a') d) → z.1.2 ∈ Icc (-1) 1 →
          δ ≤ |b z.1 z.2|) {η : M → PairSpace} (hη : S.IsForm η) {A : Set (M → PairSpace)}
    (hηA : ∀ᶠ c in 𝓝 (0 : ℝ), c • η ∈ A)
    (hA : ∀ c : ℝ, c • η ∈ A →
      (P.addForm (b := fun _ => 1) contDiff_const (hη.const_smul c)).KeepsAllowed V) :
    ∀ᶠ c in 𝓝 (0 : ℝ), ∀ s t, V.StaysIn s t P b →
      let R := (P.addForm (b := fun _ => 1) contDiff_const (hη.const_smul c)).problem fun _ _ => ()
      ∀ z ∈ R.solutions (Ends.ofDimension V R (limits s t) 1), z.1.2 ∈ Icc (-1) 1 →
        δ / 2 ≤ |b z.1 z.2| := by
  have := N.isRegular.finite_criticalClass
  have := N'.isRegular.finite_criticalClass
  have hC {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] :
      S.theory.IsCondition fun (_ : Λ) _ => () :=
    S.theory.isCondition_of_contDiff (f := fun _ : Λ => ()) contDiff_const
  -- the coefficient of the form as a further parameter
  obtain ⟨ρ, hρ, hρA⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hηA
  let β (c : ℝ) : ℝ := ρ * Real.sin (c / ρ)
  have hβ : ContDiff ℝ ∞ β := by fun_prop
  have hβ0 : β 0 = 0 := by simp [β]
  have hβA (c : ℝ) : β c • η ∈ A := hρA (mem_closedBall_zero_iff.2 (by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (Real.abs_sin_le_one _)))
  have hβ1 : Filter.map β (𝓝 0) = 𝓝 0 := by
    have h1 : HasStrictDerivAt β (ρ * (Real.cos (0 / ρ) * (1 / ρ))) 0 :=
      (((hasStrictDerivAt_id (0 : ℝ)).div_const ρ).sin).const_mul ρ
    simpa only [hβ0] using h1.map_nhds_eq (by simp [hρ.ne'])
  let P' (c : ℝ) : S.Family (Unit × ℝ) :=
    P.addForm (b := fun _ => 1) contDiff_const (hη.const_smul (β c))
  let Q : S.Family ((Unit × ℝ) × ℝ) := (P.comp (f := Prod.fst) contDiff_fst).addForm
    (b := fun p => β p.2) (hβ.comp contDiff_snd) hη
  have hQt (p : (Unit × ℝ) × ℝ) (v : M → PairSpace) (x : M) :
      Q.term p v x = P.term p.1 v x + β p.2 • η x :=
    ((P.comp contDiff_fst).addForm_term _ hη p v x).trans
      (congrArg (· + _) (congrFun (congrFun (P.agreesAt_comp contDiff_fst p).2 v) x))
  have hPQ (l : Unit × ℝ) (c : ℝ) : (P' c).AgreesAt l Q (l, c) := ⟨rfl, funext₂ fun v x => by
    rw [hQt, Family.addForm_term, one_smul, Pi.smul_apply]⟩
  have hQ : Q.HasRegularEnds V fun _ _ => () :=
    ⟨⟨((hP.comp contDiff_fst).addForm _ hη).toIsCylindrical, hPV.isRegular, hPV.exists_lt_time, hC⟩,
      fun p v x hv => hA _ (hβA p.2) p.1 v x ⟨hv.isField, Eq.trans (funext fun x =>
        congrArg₂ (fun q t => S.theory.equation q v x + t v x) (hPQ p.1 p.2).1 (hPQ p.1 p.2).2)
          hv.equation_eq_zero, rfl⟩⟩
  have hP' (c : ℝ) : (P' c).HasRegularSlices V fun _ _ => () :=
    ⟨(hP.addForm _ _).toIsCylindrical, hPV.isRegular, hPV.exists_lt_time, hC⟩
  have hU : finrank ℝ Unit = 0 := finrank_zero_of_subsingleton
  rw [← hβ1, eventually_map]
  refine eventually_all.2 fun s => eventually_all.2 fun t => ?_
  by_contra h1
  obtain ⟨c, hc, h1⟩ := exists_seq_forall_of_frequently (not_eventually.1 h1)
  dsimp only at h1
  push Not at h1
  choose hst z hz hz1 hzδ using h1
  obtain ⟨φ, hφ, z', r, r', d', h2, h3, h4, h5, h6, h7, -⟩ := exists_limit_of_isLeft hQ
    (hb.precomp (f := Prod.fst) contDiff_fst) hB hB' (m := 2) (s := s) (t := t)
    ⟨0, by rw [sub_self], .refl⟩
    ((isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).prod hc.isCompact_insert_range)
    (z := fun n => (((z n).1, c n), (z n).2)) fun n =>
      ⟨Ends.mem_solutions_of_agreesAt (hP' _) hQ.toHasRegularSlices (hPQ _ _) (hz n) (by simp [hU]),
        ⟨trivial, hz1 n⟩, .inr ⟨n, rfl⟩⟩
  obtain ⟨⟨l, c'⟩, v⟩ := z'
  obtain rfl : c' = 0 := tendsto_nhds_unique h2.snd_nhds (hc.comp hφ.tendsto_atTop)
  have h8 := h (hst 0) (d := d' - 1) (z := (l, v)) (by convert h5 using 1; ring) (by linarith)
    (by linarith) (Ends.mem_solutions_of_agreesAt hQ.toHasRegularSlices hPV.toHasRegularSlices
      ⟨rfl, funext₂ fun v x => by rw [hQt, hβ0, zero_smul, add_zero]⟩ h4 (by simp [hU]; ring))
    (isClosed_Icc.mem_of_tendsto h2.fst_nhds.snd_nhds (.of_forall fun n => hz1 (φ n)))
  linarith [le_of_tendsto' h3.abs fun n => (hzδ (φ n)).le]

end Path

/-- **Homotopies of region maps.**  The monopoles in a region along a path of equations are the
entries of a homotopy, which joins the numbers of monopoles from `s` to `t` in the region at both
ends of the path, if these monopoles stay in the region.  The equations in between may be changed by
small self-dual forms with support in `K`.  The set `A` contains small multiples of each such form,
and with the forms in `A` the solutions keep the allowed pairs. -/
theorem exists_clockEntries_sub_eq (hE : finrank ℝ E = 4) {P : S.Family (Unit × ℝ)}
    (hP : P.HasNecks V) (hPV : P.HasRegularEnds V fun _ _ => ())
    {b : Unit × ℝ → (M → PairSpace) → ℝ} (hb : S.theory.IsCondition b) {K : Set M}
    (hK : IsCompact K) (hKP : ∀ m, Disjoint K (P.neckTerm m).support)
    (hKU : ∀ U : Set M, IsClopen U → U.Nonempty → (U ∩ interior K).Nonempty)
    {A : Set (M → PairSpace)}
    (hA : ∀ η, S.IsForm η → tsupport η ⊆ K → ∀ᶠ c in 𝓝 (0 : ℝ), c • η ∈ A)
    (hA' : ∀ {η : M → PairSpace} (hη : S.IsForm η), tsupport η ⊆ K → η ∈ A →
      (P.addForm (b := fun _ => 1) contDiff_const hη).KeepsAllowed V)
    {F : ℤˣ → S.Family Unit} (hF : ∀ i, (F i).IsCylindrical V) {b' : ℤˣ → (M → PairSpace) → ℝ}
    (hPF : ∀ i : ℤˣ, P.AgreesAt ((), ((i : ℤ) : ℝ)) (F i) () ∧ b ((), ((i : ℤ) : ℝ)) = b' i)
    (hr : ∀ i x, ((F i).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ withLimits (Ends.toEnd V) x} 0) :
    let f (i : ℤˣ) := mapOfMatrix (V.clockEntries (hF i) (fun _ => ()) (b' i))
    ∃ h : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ),
      (∀ s t, V.StaysIn s t P b → (f 1 - f (-1)) (.single s 1) t =
        (h ∘ₗ N.differential + N'.differential ∘ₗ h) (.single s 1) t) ∧
      ∀ a c, h (.single a 1) c ≠ 0 → ∃ l ∈ Icc (-1 : ℝ) 1, ∃ η ∈ A, ∃ hη : S.IsForm η,
        tsupport η ⊆ K ∧ ∃ v ∈ withLimits (Ends.toEnd V) (limits a c), b ((), l) v < 0 ∧
          let R := ((P.comp (f := fun _ : Unit => ((), l)) contDiff_const).addForm (b := fun _ => 1)
            contDiff_const hη).problem fun _ _ => ()
          R.IsSolution ((), v) ∧ R.HasDimension ((), v) (-1) := by
  obtain ⟨B, hB⟩ := N.isRegular.exists_isFlowBound
  obtain ⟨B', hB'⟩ := N'.isRegular.exists_isFlowBound
  obtain ⟨δ, hδ, h1⟩ := exists_forall_le_abs hPV hb hB hB'
  -- with the forms in `A'` the solutions do not come near the border of the region
  let A' : Set (M → PairSpace) := {η | η ∈ A ∧ ∀ (hη : S.IsForm η) (s t), V.StaysIn s t P b →
    let R := (P.addForm (b := fun _ => 1) contDiff_const hη).problem fun _ _ => ()
    ∀ z ∈ R.solutions (Ends.ofDimension V R (limits s t) 1), z.1.2 ∈ Icc (-1) 1 →
      δ / 2 ≤ |b z.1 z.2|}
  have hA₁ (η : M → PairSpace) (hη : S.IsForm η) (hηK : tsupport η ⊆ K) :
      ∀ᶠ c in 𝓝 (0 : ℝ), c • η ∈ A' :=
    (hA η hη hηK).and ((eventually_forall_le_abs hPV hb hB hB' hP hδ h1 hη (hA η hη hηK) fun c =>
      hA' (hη.const_smul c)
        ((closure_mono (Function.support_const_smul_subset _ _)).trans hηK)).mono fun _ h _ => h)
  -- a regular path
  let g (z : Unit × ℝ) : Unit × ℝ := ((), 2 * Real.smoothTransition (z.2 + 1 / 2) - 1)
  have hg : ContDiff ℝ ∞ g := contDiff_const.prodMk
    ((contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))).sub contDiff_const)
  have hg0 (z : Unit × ℝ) (hz : z.2 ≤ -1 / 2) : g z = ((), (((-1 : ℤˣ) : ℤ) : ℝ)) := by
    simp only [g]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  have hg1 (z : Unit × ℝ) (hz : 1 / 2 ≤ z.2) : g z = ((), (((1 : ℤˣ) : ℤ) : ℝ)) := by
    simp only [g]
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num
  have hgI (z : Unit × ℝ) : (g z).2 ∈ Icc (-1 : ℝ) 1 := by
    have h1 := Real.smoothTransition.nonneg (z.2 + 1 / 2)
    have h2 := Real.smoothTransition.le_one (z.2 + 1 / 2)
    exact ⟨by simp only [g]; linarith, by simp only [g]; linarith⟩
  obtain ⟨_, ⟨β, hβ, η, hη, hηK, hηA, rfl⟩, h2, h3, h4⟩ := Family.exists_regular_path
    (A := fun R => ∃ (β : Unit × ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (η : M → PairSpace) (hη : S.IsForm η),
      tsupport η ⊆ K ∧ (∀ z, β z • η ∈ A') ∧ R = (P.comp hg).addForm hβ hη)
    (R₀ := P.comp hg) (fun hU hUc hV hUV hr => by
      obtain ⟨β, hβ, η, hη, ⟨D, hDU, hD, hbD⟩, hηK, hηA, h⟩ :=
        (hP.comp hg).exists_isRegularTo hPV.isRegular (hPV.exists_lt_time 0) (f := fun _ => ())
          contDiff_const (fun _ _ _ => ⟨0, rfl⟩) hK hKP hKU hU hUc hV hUV hr hA₁
      exact ⟨_, ⟨β, hβ, η, hη, hηK, hηA, rfl⟩, ⟨D, hDU, hD, fun z hz => ⟨rfl, funext₂
        fun v x => by rw [Family.addForm_term, hbD z hz, zero_smul, add_zero]⟩⟩, h⟩)
    (fun z hz => (P.agreesAt_comp hg z).trans (hg0 z hz ▸ (hPF (-1)).1))
    (fun z hz => (P.agreesAt_comp hg z).trans (hg1 z hz ▸ (hPF 1).1)) (hr (-1)) (hr 1)
  let R : S.Family (Unit × ℝ) := (P.comp hg).addForm hβ hη
  have h5 (z : Unit × ℝ) : R.AgreesAt z
      (P.addForm (b := fun _ => 1) contDiff_const (hη.const_smul (β z))) (g z) :=
    ⟨rfl, funext₂ fun v x => by
      rw [Family.addForm_term, Family.addForm_term, one_smul, Pi.smul_apply]
      rfl⟩
  have h6 (z : Unit × ℝ) : tsupport (β z • η) ⊆ K :=
    (closure_mono (Function.support_const_smul_subset _ _)).trans hηK
  have hC : S.theory.IsCondition fun (_ : Unit × ℝ) (_ : M → PairSpace) => () :=
    S.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const
  have hR : R.HasRegularEnds V fun _ _ => () :=
    ⟨⟨((hP.comp hg).addForm hβ hη).toIsCylindrical, hPV.isRegular, hPV.exists_lt_time, hC⟩,
      fun z v x hv => hA' (hη.const_smul (β z)) (h6 z) (hηA z).1 (g z) v x ⟨hv.isField,
        Eq.trans (funext fun x => congrArg₂ (fun q t => S.theory.equation q v x + t v x)
          (h5 z).1.symm (h5 z).2.symm) hv.equation_eq_zero, rfl⟩⟩
  have h7 (i : ℤˣ) : ∀ᶠ l in 𝓝 ((i : ℤ) : ℝ),
      R.AgreesAt ((), l) (F i) () ∧ b (g ((), l)) = b' i := by
    have h7 (l : ℝ) : Tendsto (fun l : ℝ => ((), l)) (𝓝 l) (𝓝 ((), l)) :=
      Continuous.tendsto (by fun_prop) l
    rcases Int.units_eq_one_or i with rfl | rfl
    · filter_upwards [(h7 _).eventually (by simpa using h3),
        lt_mem_nhds (show (1 / 2 : ℝ) < (((1 : ℤˣ) : ℤ) : ℝ) by norm_num)] with l h8 h9
      exact ⟨h8, by rw [hg1 _ h9.le, (hPF 1).2]⟩
    · filter_upwards [(h7 _).eventually (by simpa using h2),
        gt_mem_nhds (show (((-1 : ℤˣ) : ℤ) : ℝ) < -1 / 2 by norm_num)] with l h8 h9
      exact ⟨h8, by rw [hg0 _ h9.le, (hPF (-1)).2]⟩
  obtain ⟨h, h8, h9⟩ := exists_clockEntries_sub_eq_of_isRegularTo hR h4 (hb.precomp hg) hE
    (half_pos hδ) hF h7
  refine ⟨h, fun s t hst => h8 s t fun z hz _ => ?_, fun a c hac => ?_⟩
  · exact (hηA z.1).2 (hη.const_smul (β z.1)) s t hst (g z.1, z.2)
      (Ends.mem_solutions_of_agreesAt hR.toHasRegularSlices
        ⟨(hP.addForm _ _).toIsCylindrical, hPV.isRegular, hPV.exists_lt_time, hC⟩ (h5 z.1) hz rfl)
      (hgI z.1)
  · obtain ⟨z, hz, -, h10⟩ := h9 a c hac
    have h11 : ((P.comp (f := fun _ : Unit => ((), (g z.1).2)) contDiff_const).addForm
        (b := fun _ => 1) contDiff_const (hη.const_smul (β z.1))).AgreesAt () R z.1 :=
      ⟨rfl, funext₂ fun v x => by
        rw [Family.addForm_term, Family.addForm_term, one_smul]
        rfl⟩
    have h12 := Family.hasDimension_of_agreesAt h11 hz.2.2
    rw [finrank_prod, finrank_zero_of_subsingleton, finrank_self] at h12
    exact ⟨_, hgI z.1, _, (hηA z.1).1, hη.const_smul _, h6 z.1, z.2, hz.2.1, h10,
      ⟨hz.1.isField, Eq.trans (funext fun x => congrArg₂ (fun q t => S.theory.equation q z.2 x +
        t z.2 x) h11.1 h11.2) hz.1.equation_eq_zero, rfl⟩, h12⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Continuation
