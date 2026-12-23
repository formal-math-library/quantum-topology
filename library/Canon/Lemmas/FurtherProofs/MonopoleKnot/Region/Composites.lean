/-
Composites of maps that count monopoles in a region.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Composites
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Persistence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.RegularRegion

/-!
# Composites of region maps

A cobordism with a long neck has a region of monopoles which is given on its first half.  The
monopoles in this region are counted by the composition of the map of the region of the first half
and the continuation map of the second half.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.IsRegion.ne_zero`: no monopole of dimension
  zero lies on the border of a region.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.exists_clockEntries_eq_comp`: the
  composition.
-/

open scoped ContDiff Topology
open Set Filter Module
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Continuation

open InstantonKnot

/-- **No monopole of dimension zero** lies on the border of a region. -/
theorem IsRegion.ne_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
    [SigmaCompactSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {N N' : CountedDatum}
    {V : S.Continuation N N'} {P : S.Family Unit} {b : (M → PairSpace) → ℝ} (hb : V.IsRegion P b)
    {x z} (hz : z ∈ (P.problem fun _ _ => ()).solutions
      (Ends.ofDimension V (P.problem fun _ _ => ()) x 0)) : b z.2 ≠ 0 := fun h => by
  have h0 := hb.isRegularOver.hasRegularEnds.toHasRegularSlices
  have h1 := Ends.mem_solutions_of_eq_zero (C' := fun _ => b) (d' := -1) h0
    ⟨h0.toIsCylindrical, h0.isRegular, h0.exists_lt_time, hb.isCondition⟩ ⟨rfl, rfl⟩ hz
    (by simp [finrank_zero_of_subsingleton (M := Unit)]) h
  have h2 := (hb.isRegularTo_border x).nonneg ⟨h1.1, h1.2.1⟩ h1.2.2 (by norm_num)
  norm_num at h2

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
  (hE : finrank ℝ E = 4) (hV : V''.ExtendsGauge) {e : (L → PairSpace) → ℝ}
  (he : V'.IsRegion P' e)
  (h'' : P''.IsRegularOver V'' (fun _ _ => ()) univ 0) {χ : ℕ → ℤˣ}
  (hχ : AreCompositeSigns X (fun n => (hX.hasRegularEnds n).toIsCylindrical)
    he.isRegularOver.hasRegularEnds.toIsCylindrical h''.hasRegularEnds.toIsCylindrical χ)
include hX hE hV he h'' hχ

/-- **Composites of region maps.**  On long necks the monopoles in a region of the first half are
counted by the composition of the map of this region and the continuation map of the second half,
up to the sign `χ n`. -/
theorem exists_clockEntries_eq_comp (hP : ∀ n, (P n).HasNecks (V n)) {K : ∀ n, Set (M n)}
    (hK : ∀ n, IsCompact (K n)) (hKP : ∀ n m, Disjoint (K n) ((P n).neckTerm m).support)
    (hKU : ∀ n, ∀ U : Set (M n), IsClopen U → U.Nonempty → (U ∩ interior (K n)).Nonempty)
    {A : ∀ n, Set (M n → PairSpace)}
    (hA : ∀ n η, (S n).IsForm η → tsupport η ⊆ K n → ∀ᶠ c in 𝓝 (0 : ℝ), c • η ∈ A n)
    (hA' : ∀ n, ∀ {η : M n → PairSpace} (hη : (S n).IsForm η), tsupport η ⊆ K n → η ∈ A n →
      (((P n).comp (f := fun _ : Unit => ((), ())) contDiff_const).addForm
        (b := fun _ => 1) contDiff_const hη).KeepsAllowed (V n))
    {b : ∀ n, (M n → PairSpace) → ℝ} (hb : ∀ n, (S n).theory.IsCondition fun _ : Unit => b n)
    (hbe : ∃ R₀, ∀ n v u, (S n).theory.IsField v → S'.theory.IsField u →
      (∀ x, t x < R₀ → v ((X n).left x) = u x) → b n v = e u) (k : ℤ) :
    ∀ᶠ n in atTop, ∃ (ζ : M n → PairSpace) (hζ : (S n).IsForm ζ), tsupport ζ ⊆ K n ∧ ζ ∈ A n ∧
      let R := ((P n).comp (f := fun _ : Unit => ((), ())) contDiff_const).addForm (b := fun _ => 1)
        contDiff_const hζ
      (∀ x, (R.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits (V n).toEnd x} k) ∧
        ∀ hR : R.IsCylindrical (V n), mapOfMatrix ((V n).clockEntries hR (fun _ => ()) (b n)) =
          χ n • V''.map h''.hasRegularEnds.toIsCylindrical ∘ₗ mapOfMatrix
            (V'.clockEntries he.isRegularOver.hasRegularEnds.toIsCylindrical (fun _ => ()) e) := by
  obtain ⟨R₀, hbe⟩ := hbe
  have h1 := he.isRegularOver
  exact exists_clockEntries_eq_smul_comp hX hE hV ⟨h1.hasRegularEnds, h1.isOpen,
    h1.isCompact_closure, fun x z hz L hL hF hi => h1.isRegularTo x z hz L hL hF
      (hi.trans zero_le_one), h1.notMem_frontier⟩ h'' he.isCondition (fun _ _ => he.ne_zero) hb hbe
        hχ hP hK hKP hKU hA hA' k

end FurtherProofs.MonopoleKnot.SpincBundle.Continuation
