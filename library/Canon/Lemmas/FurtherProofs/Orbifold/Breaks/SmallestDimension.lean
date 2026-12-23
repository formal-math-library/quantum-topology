/-
Solutions of the smallest dimension on a four-orbifold with ends, for parameters which converge.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ParameterSequences
import Canon.Lemmas.FurtherProofs.Orbifold.Count.BoundaryFormula
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CylindricalAfter
import Canon.Lemmas.FurtherProofs.Orbifold.Count.DimensionsFrom
import Canon.Lemmas.FurtherProofs.Orbifold.Count.GluedFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.FamilySlices
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.Persistence
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.Subsequences

/-!
# Solutions of the smallest dimension

A family of equations on a four-orbifold with cylindrical ends has no solutions below the dimension
`m` for one parameter.  Then solutions of this dimension converge if their parameters tend to this
one.  So equations whose solutions are regular have near equations with regular solutions.

## Main results

* `FurtherProofs.Orbifold.Family.IsCylindrical.hasDimension_comp_iff`: the dimension of a solution
  if the parameters depend on others.
* `FurtherProofs.Orbifold.Family.HasInnerLimits.exists_isClose`,
  `FurtherProofs.Orbifold.Family.HasInnerLimits.exists_tendsto_smul`: **limits** of solutions of
  the smallest dimension.
* `FurtherProofs.Orbifold.Family.HasInnerLimits.eventually_isRegularTo`: **regular equations**
  stay regular if they change a little.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ} {x : ∀ k, (N k).CriticalClass} {ν : ℕ}
  {l₀ : Λ} {m : ℤ}

omit [Finite κ] [FiniteDimensional ℝ Λ] in
/-- **Gauge transforms** of solutions which are regular for a fixed value of the further parameter.
-/
theorem Family.isRegularAt_of_isGaugeEquivalent {Λ' : Type*} [NormedAddCommGroup Λ']
    [NormedSpace ℝ Λ'] {P : Family F (Λ × Λ')} {z z' : (Λ × Λ') × (M → FormSpace)}
    (hz : F.theory.IsField z.2) (hz' : F.theory.IsField z'.2) (h : z.1 = z'.1)
    (h' : F.theory.IsGaugeEquivalent z.2 z'.2) (hr : (P.problem fun _ _ => ()).IsRegularAt z) :
    (P.problem fun _ _ => ()).IsRegularAt z' := by
  obtain ⟨l, A⟩ := z
  obtain ⟨l', B⟩ := z'
  obtain rfl : l = l' := h
  have h1 : ContDiff ℝ ∞ fun m : Λ => (m, l.2) := by fun_prop
  exact Problem.IsRegular.of_isGaugeEquivalent ((P.comp h1).isGaugeInvariant_problem
    (F.theory.isCondition_of_subsingleton fun (_ : Λ) _ => ())) hz hz' h' hr

/-- **Solutions of the smallest dimension** converge if their parameters do. -/
theorem Family.HasInnerLimits.exists_isClose (hL : P.HasInnerLimits W {l₀} ν)
    (hP : P.IsCylindrical W) (hN : ∀ k, (N k).IsMorse) (hm : m < ν)
    (h₀ : P.HasDimensionsFrom W {l₀} m) {ι : Type} {l : Ultrafilter ι}
    {z : ι → Λ × (M → FormSpace)} (hl : Tendsto (fun i => (z i).1) l (𝓝 l₀)) {d : ι → ℤ}
    (hd : ∀ i, d i ≤ m) (hz : ∀ i, z i ∈ (P.problem fun _ _ => ()).solutions
      (W.ofDimension (P.problem fun _ _ => ()) x (d i))) {ρ : ι → ℝ} (hρ : Tendsto ρ l atTop) :
    (∀ᶠ i in l, d i = m) ∧ ∃ B, (l₀, B) ∈ (P.problem fun _ _ => ()).solutions
      (W.ofDimension (P.problem fun _ _ => ()) x m) ∧ ∀ δ > 0, ∀ᶠ i in l, ∃ g ∈ F.gaugeGroup,
        T.IsClose ∅ (F.gaugeTransform g (z i).2) B δ := by
  have := Fintype.ofFinite κ
  obtain ⟨B, u, q, c, e, d', hB, hc, -, he, hd', hde⟩ :=
    hL.exists_isBrokenLimit hP hN hl (fun i => (hd i).trans_lt hm) hz hρ
  obtain ⟨t, ht, h1, h2⟩ := hB.exists_isLimitBefore
  have h3 : (l₀, B) ∈ (P.problem fun _ _ => ()).solutions
      (W.ofDimension (P.problem fun _ _ => ()) u d') :=
    ⟨⟨h1.isField, h1.equation_eq_zero, rfl⟩, h1.mem_withLimits, hd'⟩
  have h4 : m ≤ d' := h₀ _ h3 rfl
  rw [finsum_eq_sum_of_fintype] at hde
  have h5 : 0 ≤ ∑ k, (e k : ℤ) := Finset.sum_nonneg fun k _ => Int.natCast_nonneg _
  obtain ⟨i, hi⟩ := hde.exists
  have h6 := hd i
  obtain rfl : d' = m := by omega
  have h7 : ∑ k, (e k : ℤ) = 0 := by omega
  have h8 (k : κ) := (h2 k).eventually_isNearAfter ht (hc k) (by
    rw [he, Nat.cast_eq_zero]
    exact_mod_cast (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Int.natCast_nonneg (e k)).1 h7 k
      (Finset.mem_univ k))
  obtain rfl : u = x := funext fun k => (h8 k).1
  exact ⟨hde.mono fun i hi => by omega, B, h3, fun δ hδ =>
    hB.exists_isClose rfl rfl (funext fun k => (h8 k).2.1) hδ⟩

/-- **The space of solutions of the smallest dimension** is compact near one parameter. -/
theorem Family.HasInnerLimits.exists_tendsto_smul (hL : P.HasInnerLimits W {l₀} ν)
    (hP : P.IsCylindrical W) (hN : ∀ k, (N k).IsMorse) (hm : m < ν)
    (h₀ : P.HasDimensionsFrom W {l₀} m) {U : Set Λ} (hl₀ : l₀ ∈ U)
    [(P.problem fun _ _ => ()).IsInvariant
      {z | z ∈ W.ofDimension (P.problem fun _ _ => ()) x m ∧ z.1 ∈ U}]
    {y : ℕ → (P.problem fun _ _ => ()).SolutionSpace
      {z | z ∈ W.ofDimension (P.problem fun _ _ => ()) x m ∧ z.1 ∈ U}}
    (hy : Tendsto (fun n => (y n).parameter) atTop (𝓝 l₀)) :
    ∃ (z : (P.problem fun _ _ => ()).SolutionSpace
        {z | z ∈ W.ofDimension (P.problem fun _ _ => ()) x m ∧ z.1 ∈ U}) (φ : ℕ → ℕ)
      (g : ℕ → F.boundedGaugeGroup), z.parameter = l₀ ∧ StrictMono φ ∧
        Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z) := by
  have hl := hy.mono_left Nat.hyperfilter_le_atTop
  obtain ⟨-, B, hB, hc⟩ := hL.exists_isClose hP hN hm h₀ (l := hyperfilter ℕ)
    (z := fun n => (y n).1) hl (fun _ => le_rfl) (fun n => ⟨(y n).2.1, (y n).2.2.1⟩)
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)
  let z : (P.problem fun _ _ => ()).SolutionSpace
    {z | z ∈ W.ofDimension (P.problem fun _ _ => ()) x m ∧ z.1 ∈ U} := ⟨(l₀, B), hB.1, hB.2, hl₀⟩
  obtain ⟨φ, g, hφ, hg⟩ := Problem.SolutionSpace.exists_strictMono_tendsto_smul
    Nat.hyperfilter_le_atTop (z := z) hl hc
  exact ⟨z, φ, g, rfl, hφ, hg⟩

/-- **The dimension of a solution** of a family whose parameters depend on others. -/
theorem Family.IsCylindrical.hasDimension_comp_iff (hP : P.IsCylindrical W)
    (hN : ∀ k, (N k).IsMorse) {Λ' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
    [FiniteDimensional ℝ Λ'] {f : Λ' → Λ} (hf : ContDiff ℝ ∞ f) {z : Λ' × (M → FormSpace)}
    (hz : ((P.comp hf).problem fun _ _ => ()).IsSolution z) (hx : z.2 ∈ W.withLimits x) {d : ℤ} :
    ((P.comp hf).problem fun _ _ => ()).HasDimension z d ↔
      (P.problem fun _ _ => ()).HasDimension (f z.1, z.2) (d + finrank ℝ Λ - finrank ℝ Λ') := by
  have (k : κ) := (hN k).connectedSpace
  obtain ⟨c, -, hc, -⟩ := W.exists_hasIndices (fun k => (hN k).isRegular) hP.isAdapted
    fun k => (N k).isAdapted_family Unit
  obtain ⟨d₁, h1, h2⟩ := hc.exists_hasDimension (fun k => (hN k).isRegular) hP.isAdapted
    (F.theory.isCondition_of_subsingleton fun (_ : Λ) _ => ()) (z := (f z.1, z.2)) (hP.isStraight _)
      hz.isField hz.equation_eq_zero hx
  obtain ⟨d₂, h3, h4⟩ := QuaternionBundle.Ends.HasIndices.exists_hasDimension (P := P.comp hf)
    (fun k => (hN k).isRegular) hc hP.isAdapted
    (F.theory.isCondition_of_subsingleton fun (_ : Λ') _ => ()) (hP.isStraight _)
      hz.isField hz.equation_eq_zero hx
  have h5 : (d₁ : ℝ) = ((d₂ + finrank ℝ Λ - finrank ℝ Λ' : ℤ) : ℝ) := by
    push_cast
    linarith
  have h6 := Int.cast_injective h5
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rwa [QuaternionBundle.Ends.hasDimension_eq h h3, ← h6]
  · have h7 := QuaternionBundle.Ends.hasDimension_eq h h1
    rwa [show d = d₂ by omega]

/-- **Regular equations stay regular** if they change a little. -/
theorem Family.HasInnerLimits.eventually_isRegularTo {P : Family F (Unit × Λ)}
    (hL : P.HasInnerLimits W {((), l₀)} ν) (hP : P.IsCylindrical W) (hN : ∀ k, (N k).IsMorse)
    (hm : finrank ℝ Λ < ν) (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hr : ∀ x, ((P.comp (f := fun u => (u, l₀)) (by fun_prop)).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ W.withLimits x} 0) : ∀ᶠ l in 𝓝 l₀, ∀ x,
        ((P.comp (f := fun u => (u, l)) (by fun_prop)).problem fun _ _ => ()).IsRegularTo
          {z | z.2 ∈ W.withLimits x} 0 := by
  let R (l : Λ) := (P.comp (f := fun u : Unit => (u, l)) (by fun_prop)).problem fun _ _ => ()
  have (k : κ) := (hN k).connectedSpace
  have (k : κ) : Finite (N k).CriticalClass := (N k).term.finite_criticalClass (hN k).isRegular
  -- the dimensions for one parameter
  have hdim {l : Λ} {A : M → FormSpace} {x : ∀ k, (N k).CriticalClass} {d : ℤ}
      (h : (R l).IsSolution ((), A)) (hA : A ∈ W.withLimits x) :
      (R l).HasDimension ((), A) d ↔
        (P.problem fun _ _ => ()).HasDimension (((), l), A) (d + finrank ℝ Λ) := by
    rw [hP.hasDimension_comp_iff hN (by fun_prop) h hA, finrank_prod,
      finrank_zero_of_subsingleton (M := Unit)]
    simp
  have h₀ : P.HasDimensionsFrom W {((), l₀)} (finrank ℝ Λ) := by
    rintro x d ⟨⟨⟨⟩, l⟩, A⟩ ⟨hs, hx, hd⟩ ⟨⟩
    by_contra hd'
    have h1 : (R l₀).IsSolution ((), A) := ⟨hs.isField, hs.equation_eq_zero, rfl⟩
    have h2 := (hr x).nonneg ⟨h1, hx⟩ ((hdim (d := d - finrank ℝ Λ) h1 hx).2 (by simpa using hd))
      (by omega)
    omega
  refine eventually_all.2 fun x => ?_
  by_contra h0
  obtain ⟨l, hl, h1⟩ := exists_seq_forall_of_frequently (not_eventually.1 h0)
  simp only [Problem.IsRegularTo, not_forall] at h1
  choose z hz L hL' hF hi hs using h1
  have hl' : Tendsto (fun n => ((), l n)) atTop (𝓝 ((), l₀)) := tendsto_const_nhds.prodMk_nhds hl
  have hd (n : ℕ) : (((), l n), (z n).2) ∈ (P.problem fun _ _ => ()).solutions
      (W.ofDimension (P.problem fun _ _ => ()) x ((L n).toLinearMap.index + finrank ℝ Λ)) :=
    ⟨⟨(hz n).1.isField, (hz n).1.equation_eq_zero, rfl⟩, (hz n).2,
      (hdim (hz n).1 (hz n).2).1 ⟨L n, hL' n, hF n, rfl⟩⟩
  obtain ⟨h2, -⟩ := hL.exists_isClose hP hN (by simpa using hm) h₀ (l := hyperfilter ℕ)
    (hl'.mono_left Nat.hyperfilter_le_atTop) (fun n => by have := hi n; omega) hd
      (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)
  obtain ⟨ψ, hψ, h3⟩ := extraction_of_frequently_atTop
    (h2.frequently.filter_mono Nat.hyperfilter_le_atTop)
  have hC : F.theory.IsCondition fun (_ : Unit × Λ) (_ : M → FormSpace) => () :=
    F.theory.isCondition_of_subsingleton _
  have := W.isInvariant_ofDimension (P := P) x hC (finrank ℝ Λ) univ
  let y (n : ℕ) : (P.problem fun _ _ => ()).SolutionSpace
      {z | z ∈ W.ofDimension (P.problem fun _ _ => ()) x (finrank ℝ Λ) ∧ z.1 ∈ univ} :=
    ⟨(((), l (ψ n)), (z (ψ n)).2), (hd _).1, h3 n ▸ (hd _).2, trivial⟩
  obtain ⟨z₀, φ, g, hz₀, -, hg⟩ := hL.exists_tendsto_smul hP hN (by simpa using hm) h₀ (mem_univ _)
    (y := y) (hl'.comp hψ.tendsto_atTop)
  have h4 : (P.problem fun _ _ => ()).IsRegularAt (z₀.parameter, z₀.field) := by
    obtain ⟨hs, ⟨hx, hd⟩, -⟩ := z₀.2
    have h4 : z₀.1 = (((), l₀), z₀.field) := Prod.ext hz₀ rfl
    rw [h4] at hs hd
    have h5 : (R l₀).IsSolution ((), z₀.field) := ⟨hs.isField, hs.equation_eq_zero, rfl⟩
    rw [hz₀]
    exact (hr x).isRegular ⟨h5, hx⟩ ((hdim h5 hx).2 (by rwa [zero_add])) le_rfl
  obtain ⟨n, hn⟩ := (hg.eventually ((P.hasSlices hC hW (x := x) (fun k B _ _ hφ h0 =>
    (hN k).isRegular.eq_zero_of_covForm B.2 ⟨hφ, .of_compactSpace _, h0⟩) isOpen_univ
      (finrank ℝ Λ)).eventually_isRegularAt (fun _ hz _ hz' =>
        isRegularAt_of_isGaugeEquivalent hz.1.isField hz'.1.isField) h4)).exists
  obtain ⟨h5, h6⟩ := Problem.SolutionSpace.exists_smul_eq_iff.1
    ⟨g n, (rfl : g n • y (φ n) = g n • y (φ n))⟩
  obtain ⟨L', hL₁, e, rfl⟩ := isRegularAt_of_isGaugeEquivalent (g n • y (φ n)).isSolution.isField
    (y (φ n)).isSolution.isField h5.symm (F.theory.equivalence.symm h6) hn
  refine hs (ψ (φ n)) ?_
  rw [(hL' _).eq hL₁]
  exact e.surjective

end FurtherProofs.Orbifold
