/-
Regular solutions of lowest energy under small changes of the equation, over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Dimensions
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.LowSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.SmallestDimension
import Canon.Lemmas.FurtherProofs.Orbifold.Count.BoundaryFormula
import Canon.Lemmas.FurtherProofs.Orbifold.Count.GluedFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.FamilySlices
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.Persistence
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.UnitSigns

/-!
# Solutions of lowest energy persist over orbifolds

A family of equations has a further parameter.  For one value of it there are no solutions below
some energy, and the solutions with this energy are regular.  Then the same classes of solutions
exist for all nearby values, and they are regular.

## Main results

* `FurtherProofs.Orbifold.Family.IsCylindrical.eventually_nonempty_equiv`: the classes.
* `FurtherProofs.Orbifold.Family.IsCylindrical.eventually_exists_isRegular`: one class.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ]
  {N : κ → SliceDatum J} [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} {W : F.Ends N ε}
  {x : ∀ k, (N k).CriticalClass} {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
  {P : Family F (Λ × Λ')}

omit [SigmaCompactSpace M] in
/-- The dimension of a solution, and that for a fixed value of the further parameter. -/
private theorem Family.IsCylindrical.exists_hasDimension (hP : P.IsCylindrical W)
    (hN : ∀ k, (N k).term.IsRegular) :
    ∃ c₀ : (∀ k, (N k).CriticalClass) → ℝ, ∀ {l w A x},
      ((l, w), A) ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x} → ∃ d : ℤ,
        (d : ℝ) = 4 * F.charge A + c₀ x + finrank ℝ Λ ∧
          (P.problem fun _ _ => ()).HasDimension ((l, w), A) (d + finrank ℝ Λ') ∧
            ((P.comp (f := fun l => (l, w)) (by fun_prop)).problem fun _ _ => ()).HasDimension
              (l, A) d := by
  obtain ⟨c₀, -, h₀, -⟩ := W.exists_hasIndices hN hP.isAdapted
    (Q := fun k => (N k).perturbation) fun k => ⟨0, fun i A _ t y _ => by
      rcases i with i | i <;> exact one_smul ℝ _⟩
  refine ⟨c₀, fun {l w A x} hz => ?_⟩
  obtain ⟨d, hd, h1⟩ := h₀.exists_hasDimension hN hP.isAdapted
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) (z := ((l, w), A)) (hP.isStraight (l, w))
      hz.1.isField hz.1.equation_eq_zero hz.2
  obtain ⟨d', hd', h2⟩ := QuaternionBundle.Ends.HasIndices.exists_hasDimension
    (P := P.comp (f := fun l => (l, w)) (by fun_prop)) hN h₀ hP.isAdapted
      (F.theory.isCondition_of_subsingleton fun _ _ => ()) (z := (l, A)) (hP.isStraight (l, w))
        hz.1.isField hz.1.equation_eq_zero hz.2
  rw [finrank_zero_of_subsingleton (M := Unit), Nat.cast_zero, sub_zero] at h1 h2
  have h3 : d = d' + finrank ℝ Λ' := by
    rw [finrank_prod, Nat.cast_add, ← add_assoc, ← h2] at h1
    exact_mod_cast h1
  exact ⟨d', h2, h3 ▸ hd, hd'⟩

/-- **Regular solutions of lowest energy persist.**  For the value `w₀` of the further parameter
there are no solutions below the energy `e` over the closure of `U`, and those over `U` with the
limits `x` and the dimension `d` are regular. -/
theorem Family.IsCylindrical.eventually_nonempty_equiv (hP : P.IsCylindrical W)
    {ν : ℕ} (hM : HasIndexStep ν I M)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular)
    (hx : ∀ k B, (⟦B⟧ : (N k).CriticalClass) = x k → (N k).bundle.IsIrreducible B.1)
    {U : Set Λ} (hU : IsOpen U) (hU' : IsCompact (closure U)) {e : ℝ} {d : ℤ} {w₀ : Λ'}
    (he : ∀ z ∈ (P.problem fun _ _ => ()).solutions (W.ofDimension (P.problem fun _ _ => ()) x d),
      W.limitEnergy x (F.charge z.2) ≤ e)
    (h0 : ∀ l ∈ closure U, ∀ u A,
      ((l, w₀), A) ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits u} →
        e ≤ W.limitEnergy u (F.charge A))
    (hr : ∀ l ∈ closure U, ∀ A, ((l, w₀), A) ∈ (P.problem fun _ _ => ()).solutions
      (W.ofDimension (P.problem fun _ _ => ()) x d) →
        l ∈ U ∧ (P.problem fun _ _ => ()).IsRegularAt ((l, w₀), A)) :
    ∀ᶠ w in 𝓝 w₀, (∀ l ∈ U, ∀ A, ((l, w), A) ∈ (P.problem fun _ _ => ()).solutions
      (W.ofDimension (P.problem fun _ _ => ()) x d) →
        (P.problem fun _ _ => ()).IsRegularAt ((l, w), A)) ∧
      Nonempty ((P.problem fun _ _ => ()).ClassesAt {z | z ∈ W.ofDimension (P.problem fun _ _ => ())
        x d ∧ z.1 ∈ Prod.fst ⁻¹' U} w₀ ≃ (P.problem fun _ _ => ()).ClassesAt
          {z | z ∈ W.ofDimension (P.problem fun _ _ => ()) x d ∧ z.1 ∈ Prod.fst ⁻¹' U} w) := by
  set Q := P.problem fun _ _ => ()
  have hC : F.theory.IsCondition fun (_ : Λ × Λ') (_ : M → FormSpace) => () :=
    F.theory.isCondition_of_subsingleton _
  have := W.isInvariant_ofDimension (P := P) x hC d (Prod.fst ⁻¹' U)
  have hs := P.hasSlices hC (fun U hU => hW U (isClopenOnStrata hU)) hx
    (hU.preimage continuous_fst) d
  have hcompact (y : ℕ → Q.SolutionSpace {z | z ∈ W.ofDimension Q x d ∧ z.1 ∈ Prod.fst ⁻¹' U})
      (hy : Tendsto (fun n => (y n).parameter.2) atTop (𝓝 w₀)) :
      ∃ (z : Q.SolutionSpace {z | z ∈ W.ofDimension Q x d ∧ z.1 ∈ Prod.fst ⁻¹' U}) (φ : ℕ → ℕ)
        (g : ℕ → F.boundedGaugeGroup),
          StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z) := by
    obtain ⟨l₀, hl₀, hl⟩ := hU'.ultrafilter_le_nhds ((hyperfilter ℕ).map fun n => (y n).parameter.1)
      (tendsto_principal.2 (.of_forall fun n => subset_closure (y n).mem.2))
    have hl : Tendsto (fun n => (y n).parameter) (hyperfilter ℕ) (𝓝 (l₀, w₀)) :=
      Tendsto.prodMk_nhds hl (hy.mono_left Nat.hyperfilter_le_atTop)
    obtain ⟨B, hB, hq, hc⟩ := hP.isAdapted.exists_isClose_of_le hM hW hN
      (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop) (z := fun n => (y n).1) hl
        (fun n => ⟨(y n).2.1, (y n).2.2.1.1⟩) (fun n => he _ ⟨(y n).2.1, (y n).2.2.1⟩) (h0 l₀ hl₀)
    -- the dimension of the limit
    have hd : ((l₀, w₀), B) ∈ W.ofDimension Q x d := by
      obtain ⟨c₀, key⟩ := hP.exists_hasDimension hN
      obtain ⟨d', h1, hd', -⟩ := key hB
      have h2 (n : ℕ) : F.charge (y n).1.2 = F.charge B + (d - (d' + finrank ℝ Λ')) / 4 := by
        obtain ⟨d'', h2, hd'', -⟩ := key ⟨(y n).2.1, (y n).2.2.1.1⟩
        have h3 : (d : ℝ) = ((d'' + finrank ℝ Λ' : ℤ) : ℝ) :=
          congrArg _ (QuaternionBundle.Ends.hasDimension_eq (y n).2.2.1.2 hd'')
        push_cast at h3
        linarith
      have h3 := tendsto_nhds_unique hq (tendsto_const_nhds.congr fun n => (h2 n).symm)
      have h4 : (d : ℝ) = ((d' + finrank ℝ Λ' : ℤ) : ℝ) := by
        push_cast
        linarith
      exact ⟨hB.2, by rwa [Int.cast_injective h4]⟩
    let z : Q.SolutionSpace {z | z ∈ W.ofDimension Q x d ∧ z.1 ∈ Prod.fst ⁻¹' U} :=
      ⟨((l₀, w₀), B), hB.1, hd, (hr l₀ hl₀ B ⟨hB.1, hd⟩).1⟩
    obtain ⟨φ, g, h⟩ := Problem.SolutionSpace.exists_strictMono_tendsto_smul
      Nat.hyperfilter_le_atTop (z := z) hl hc
    exact ⟨z, φ, g, h⟩
  refine (hs.eventually_nonempty_equiv (fun _ hz _ hz' =>
    isRegularAt_of_isGaugeEquivalent hz.1.isField hz'.1.isField) hcompact fun z hz hw =>
      ?_).mono fun w hw => ⟨?_, hw.2⟩
  · subst hw
    exact (hr _ (subset_closure hz.2.2) _ ⟨hz.1, hz.2.1⟩).2
  · exact fun l hl A hA => hw.1 _ ⟨hA.1, hA.2, hl⟩ rfl

/-- **One regular solution of lowest energy** persists: for nearby values of the further parameter
there is one class of regular solutions. -/
theorem Family.IsCylindrical.eventually_exists_isRegular (hP : P.IsCylindrical W)
    {ν : ℕ} (hM : HasIndexStep ν I M)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular)
    (hx : ∀ k B, (⟦B⟧ : (N k).CriticalClass) = x k → (N k).bundle.IsIrreducible B.1)
    {U : Set Λ} (hU : IsOpen U) (hU' : IsCompact (closure U)) {l₀ : Λ} (hl₀ : l₀ ∈ U) {w₀ : Λ'}
    {A₀ : M → FormSpace} (hA₀ : ((l₀, w₀), A₀) ∈ (P.problem fun _ _ => ()).solutions
      {z | z.2 ∈ W.withLimits x}) (hr : (P.problem fun _ _ => ()).IsRegularAt ((l₀, w₀), A₀))
    (h0 : ∀ l ∈ closure U, ∀ u A,
      ((l, w₀), A) ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits u} →
        W.limitEnergy x (F.charge A₀) ≤ W.limitEnergy u (F.charge A))
    (h1 : ∀ l ∈ closure U, ∀ A,
      ((l, w₀), A) ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x} →
        F.charge A = F.charge A₀ → l = l₀ ∧ F.IsGaugeEquivalent A₀ A) :
    ∀ᶠ w in 𝓝 w₀, ((P.comp (f := fun l => (l, w)) (by fun_prop)).problem
      fun _ _ => ()).HasOneClass {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} := by
  set Q := P.problem fun _ _ => ()
  obtain ⟨c₀, key⟩ := hP.exists_hasDimension hN
  -- solutions which are regular for a fixed value have the dimension of the further parameter
  have h2 {l w A} (hA : ((l, w), A) ∈ Q.solutions {z | z.2 ∈ W.withLimits x})
      (hr : Q.IsRegularAt ((l, w), A)) : ((l, w), A) ∈ W.ofDimension Q x (finrank ℝ Λ') ∧
        (0 : ℝ) = 4 * F.charge A + c₀ x + finrank ℝ Λ := by
    obtain ⟨d, h2, h3, h4⟩ := key hA
    obtain rfl : d = 0 := QuaternionBundle.Ends.hasDimension_eq h4 hr.hasDimension
    exact ⟨⟨hA.2, by rwa [zero_add] at h3⟩, by exact_mod_cast h2⟩
  have h3 {z} (hz : z ∈ Q.solutions (W.ofDimension Q x (finrank ℝ Λ'))) :
      F.charge z.2 = F.charge A₀ := by
    obtain ⟨d, h3, h4, -⟩ := key ⟨hz.1, hz.2.1⟩
    have h5 := QuaternionBundle.Ends.hasDimension_eq h4 hz.2.2
    obtain rfl : d = 0 := by omega
    have h6 := (h2 hA₀ hr).2
    push_cast at h3
    linarith
  have hC : F.theory.IsCondition fun (_ : Λ) (_ : M → FormSpace) => () :=
    F.theory.isCondition_of_subsingleton _
  have hc (w : Λ') : ContDiff ℝ ∞ fun l : Λ => (l, w) := by fun_prop
  have h4 := hP.eventually_nonempty_equiv hM hW hN hx hU hU' (w₀ := w₀) (d := finrank ℝ Λ')
    (fun z hz => by rw [h3 hz]) h0 fun l hl A hA => by
      obtain ⟨rfl, h⟩ := h1 l hl A ⟨hA.1, hA.2.1⟩ (h3 (z := ((l, w₀), A)) hA)
      exact ⟨hl₀, hr.of_isGaugeEquivalent ((P.comp (hc w₀)).isGaugeInvariant_problem hC)
        hA₀.1.isField hA.1.isField h⟩
  let K : Set ((Λ × Λ') × (M → FormSpace)) :=
    {z | z ∈ W.ofDimension Q x (finrank ℝ Λ') ∧ z.1 ∈ Prod.fst ⁻¹' U}
  have h5 : Nat.card (Q.ClassesAt K w₀) = 1 := by
    have h5 (z : (Q.comp fun l => (l, w₀)).solutions {z | ((z.1, w₀), z.2) ∈ K}) :=
      h1 _ (subset_closure z.2.2.2) z.1.2 ⟨(Problem.mem_solutions_comp_iff.1 z.2).1, z.2.2.1.1⟩
        (h3 (z := ((z.1.1, w₀), z.1.2)) ⟨(Problem.mem_solutions_comp_iff.1 z.2).1, z.2.2.1⟩)
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨Quotient.ind₂ fun z z' => Quotient.sound ⟨?_, ?_⟩⟩,
      ⟨⟦⟨(l₀, A₀), Problem.mem_solutions_comp_iff.2 ⟨hA₀.1, (h2 hA₀ hr).1, hl₀⟩⟩⟧⟩⟩
    · exact (h5 z).1.trans (h5 z').1.symm
    · exact F.theory.equivalence.trans (F.theory.equivalence.symm (h5 z).2) (h5 z').2
  filter_upwards [h4] with w ⟨h6, ⟨e⟩⟩
  obtain ⟨h7, ⟨c⟩⟩ := Nat.card_eq_one_iff_unique.1 ((Nat.card_congr e).symm.trans h5)
  obtain ⟨z, hz⟩ := c.out
  refine ⟨z, ⟨hz.1, hz.2.1.1, hz.2.2⟩,
    h6 z.1 hz.2.2 z.2 ⟨(Problem.mem_solutions_comp_iff.1 hz).1, hz.2.1⟩, fun z' hz' hr' => ?_⟩
  exact Quotient.exact (h7.elim ⟦⟨z, hz⟩⟧ ⟦⟨z', hz'.1, (h2 ⟨⟨hz'.1.isField, hz'.1.equation_eq_zero,
    rfl⟩, hz'.2.1⟩ hr').1, hz'.2.2⟩⟧)

end FurtherProofs.Orbifold
