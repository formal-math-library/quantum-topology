/-
Solutions over the halves of closed manifolds whose dimensions add up can be joined.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ConstantDimensions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularDimensions
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ClosedJumps
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckIndices

/-!
# Pairs of solutions on closed manifolds

Let longer and longer necks join two manifolds to closed ones.  Solutions over the halves with the
same limits on the neck can be joined if some connection over the closed manifold has the sum of
their dimensions: then the charges add up.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.canBeJoined_of_hasDimension`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R]
  [T2Space R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] [∀ i, PreconnectedSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η] [IsEmpty κ]
  [IsEmpty κ'] {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {P' : Perturbation F'}
  {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)} {u : ∀ k, (K k).CriticalClass}
  {x : ∀ k, (N k).CriticalClass} {y : ∀ k, (N' k).CriticalClass} {p q : ℕ}

/-- **Solutions over the halves of closed manifolds** can be joined if their dimensions add up to
that of a connection. -/
theorem IsStretching.canBeJoined_of_hasDimension
    (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
      (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    (hE : finrank ℝ E = 4) (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4)
    (hE' : finrank ℝ E' = 3) (hP' : W'.IsRegularUpTo P' 0) (hP'' : W''.IsRegularUpTo P'' 0)
    (a : P'.problem.SolutionSpace (W'.ofDimension P'.problem (Sum.rec u x) p))
    (b : P''.problem.SolutionSpace (W''.ofDimension P''.problem (Sum.rec u y) q))
    (hC : ∃ᶠ i in l, ∃ C, (F i).IsConnection C ∧ (P i).problem.HasDimension ((), C) (p + q)) :
    W'.CanBeJoined W'' a.field b.field := by
  have hK (k : η) : (K k).IsMorse := hP'.isMorse (.inl k)
  have (k : η) := (hK k).connectedSpace
  have hN (k : κ ⊕ κ') : (Sum.elim N N' k : SliceDatum J).term.IsRegular := isEmptyElim k
  obtain ⟨c', _, h1, h2, -⟩ := hP'.exists_isGrading hE₁ hE' le_rfl
  obtain ⟨c'', _, h3, h4, -⟩ := hP''.exists_isGrading hE₂ hE' le_rfl
  have h5 (i : ι) : ∃ c₀, (W i).HasIndices (P i) c₀ := by
    obtain ⟨c₀, -, h5, -⟩ := (W i).exists_hasIndices hE hE' hN (h.isAdapted i)
      (Q := fun k => isEmptyElim k) fun k => isEmptyElim k
    exact ⟨c₀, h5⟩
  choose c₀ h5 using h5
  obtain ⟨i, ⟨C, hC, hCd⟩, h6⟩ := (hC.and_eventually (h.eventually_eq_add
    (fun k => (hK k).isRegular) (fun k => isEmptyElim k) (fun k => isEmptyElim k) h1 h3 h5)).exists
  obtain ⟨m, hm, hm'⟩ := (h5 i).exists_hasDimension_of_constant (P := (P i).family Unit)
    (f := fun _ _ => ()) (x := Sum.rec x y) (R := 1) (l := ()) hN (h.isAdapted i)
      ((F i).theory.isCondition_of_subsingleton _) (fun _ => Matrix.PosDef.one) hC
        fun k => isEmptyElim k
  obtain ⟨p', hp, hp', -⟩ := h2.exists_int trivial a.isSolution.isField
    a.isSolution.equation_eq_zero a.mem.1
  obtain ⟨q', hq, hq', -⟩ := h4.exists_int trivial b.isSolution.isField
    b.isSolution.equation_eq_zero b.mem.1
  rw [← Ends.hasDimension_eq a.mem.2 hp] at hp'
  rw [← Ends.hasDimension_eq b.mem.2 hq] at hq'
  rw [← Ends.hasDimension_eq hCd hm] at hm'
  refine (X i).canBeJoined_of_charge (h.joinsEnds i) (h.hasOuterEnds i)
    (fun k => (hK k).isRegular) a.isSolution.isField.1 a.mem.1
    (h.isCylindrical_left.isAdapted.exists_isSolutionAfter a.isSolution.isField.1
      a.isSolution.equation_eq_zero) b.isSolution.isField.1 b.mem.1
    (h.isCylindrical_right.isAdapted.exists_isSolutionAfter b.isSolution.isField.1
      b.isSolution.equation_eq_zero) hC ?_
  have h7 := h6 u x y
  simp only [finrank_zero_of_subsingleton, Nat.cast_zero, add_zero, sub_zero] at hm'
  push_cast at hp' hq' hm'
  rw [show F'.charge a.field + F''.charge b.field - (F i).charge C = 0 by linarith]
  simp

end FurtherProofs.InstantonKnot.LongNeck
