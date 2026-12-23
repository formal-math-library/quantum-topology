/-
The dimensions of solutions of regular equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.RegularFamilies
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.DualBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Solution

/-!
# Dimensions of regular solutions

If the solutions and the trajectories at the ends are regular, then their dimensions are given by
their charges and their limits, and they are not negative.  The linearised equations at solutions of
small dimension are onto.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.isOntoAt`: the linearised equations.
* `FurtherProofs.InstantonKnot.SliceDatum.IsMorse.exists_mem_solutions`: the trajectories.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.exists_isGrading`: the
  dimensions.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {P : Perturbation F} {A : M → FormSpace} {d k : ℤ}

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- Solutions of the problem are solutions of the equation. -/
theorem Perturbation.isSolution_of_problem (h : P.problem.IsSolution ((), A)) :
    F.IsSolution P.toFun A := by
  refine ⟨h.isField.1, fun i y => ?_⟩
  refine Eq.trans ?_ (congrArg (fun a : FormSpace => a i.succ) (congrFun h.equation_eq_zero y))
  show _ = (F.theory.equation 1 A y + (P.family Unit).term () A y) i.succ
  rw [QuaternionBundle.equation_of_eq_one (fun _ => rfl) (h.isField.1.1.isSmoothAt y),
    P.family_term]
  rfl

/-- **The linearised equation at a regular solution** is onto. -/
theorem Perturbation.isOntoAt {K : Set (Unit × (M → FormSpace))} (h : P.problem.IsRegularTo K d)
    (hA : ((), A) ∈ P.problem.solutions K) (hk : P.problem.HasDimension ((), A) k) (hd : k ≤ d) :
    P.IsOntoAt A := by
  obtain ⟨L, hL, hF, hi⟩ := hk
  refine ⟨hA.1.isField.1, hA.1.isField.2, fun C hC v => ?_⟩
  obtain ⟨y, hy⟩ := h _ hA L hL hF (hi.trans_le hd) (v, ())
  refine ⟨y.2, ?_⟩
  rw [← Family.linearization_apply_zero (P := P.family Unit) (fun _ => rfl)
    (P.family_term ()).symm hA.1.isField.1 hL hA.1.isField.2 hC y.2]
  exact congrArg Prod.fst hy

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε}

/-- **The dimension of a trajectory** is given by its charge and its limits. -/
theorem SliceDatum.IsMorse.exists_mem_solutions {N : SliceDatum J} (hN : N.IsMorse)
    {c : N.CriticalClass → N.CriticalClass → ℝ}
    (h : N.cylinder.HasIndices N.perturbation fun z => c (z (.inl 0)) (z (.inr 0)))
    {B : ℝ × N.Slice → FormSpace} {s s' : N.CriticalClass} (hB : N.term.IsSolutionOn univ B)
    (hb : ∃ C, ∀ p, ‖B p‖ ≤ C) (hs : B ∈ N.cylinder.between (fun _ => s) fun _ => s')
    (hBd : 8 * N.bundle.cylinder.charge B + c s s' ≤ d) :
    ∃ d' ≤ d, ((), B) ∈ N.perturbation.problem.solutions
      (N.cylinder.ofDimension N.perturbation.problem (SliceDatum.limits s s') d') := by
  have hN' (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.IsRegular := by
    rcases k with k | k <;> exact hN.isRegular
  have (k : Fin 1 ⊕ Fin 1) :
      ConnectedSpace (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).Slice := by
    rcases k with k | k <;> exact hN.connectedSpace
  have hs : B ∈ N.cylinder.withLimits (SliceDatum.limits s s') := by
    rw [QuaternionBundle.Cobordism.between] at hs
    convert hs using 2
    funext k
    rcases k with k | k <;> rfl
  have h0 : N.perturbation.problem.equation ((), B) = 0 :=
    (SliceDatum.equation_family_eq_zero_iff_isSolutionOn hB.isConnection).2 hB
  obtain ⟨k, hk, hkd⟩ := h.exists_hasDimension (P := N.family Unit) (f := fun _ _ => ()) hN'
    (N.isAdapted_family Unit) (N.bundle.cylinder.theory.isCondition_of_subsingleton fun _ _ => ())
    (z := ((), B)) (fun _ => Matrix.PosDef.one) ⟨hB.isConnection, hb⟩ h0 hs
  refine ⟨k, ?_, ⟨⟨hB.isConnection, hb⟩, h0, rfl⟩, hs, hk⟩
  have h1 : (k : ℝ) ≤ d := by
    simp only [Module.finrank_zero_of_subsingleton, CharP.cast_eq_zero, add_zero, sub_zero] at hkd
    exact hkd.trans_le hBd
  exact_mod_cast h1

/-- **The dimensions of the solutions of a regular equation** are given by their charges and their
limits, and so are the dimensions of the trajectories. -/
theorem QuaternionBundle.Ends.IsRegularUpTo.exists_isGrading (hE : finrank ℝ E = 4)
    (hE' : finrank ℝ E' = 3) (hW : W.IsRegularUpTo P d) (hd : 0 ≤ d) :
    ∃ c₀ c, W.HasIndices P c₀ ∧ W.IsGrading P.problem univ c₀ c ∧
      ∀ k, (N k).cylinder.HasIndices (N k).perturbation fun z => c k (z (.inl 0)) (z (.inr 0)) := by
  have (k : κ) := (hW.isMorse k).connectedSpace
  have hN (k : κ) := (hW.isMorse k).isRegular
  obtain ⟨c₀, c, h₀, hc, hca, hadd⟩ := W.exists_hasIndices hE hE' hN hW.isCylindrical.isAdapted
    fun k => (N k).isAdapted_family Unit
  have h := Ends.isGrading (U := univ) (f := fun _ _ => ()) hN hW.isCylindrical.isAdapted
    (F.theory.isCondition_of_subsingleton _) (fun l _ => hW.isCylindrical.posDef l) h₀
    (fun k => (hW.isMorse k).isGrading hE' (hc k) (hca k)) hadd fun {z x k} _ hA he hx hk => by
      have h1 : 0 ≤ k := by
        by_contra! h
        exact h.not_ge ((hW.isRegularTo x).nonneg ⟨⟨hA, he, rfl⟩, hx⟩ hk (h.le.trans hd))
      exact ⟨by linarith, fun _ => h1⟩
  simp only [finrank_zero_of_subsingleton, Nat.cast_zero, add_zero, sub_zero] at h
  exact ⟨c₀, c, h₀, h, hc⟩

end FurtherProofs.InstantonKnot
