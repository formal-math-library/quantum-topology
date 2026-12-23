/-
The degrees of the limits of solutions of regular equations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ManyTimes
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.RegularFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Boundary
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Trajectories
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.RegularEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Cocycle

/-!
# Degrees for regular equations

If the solutions and the trajectories at the ends are regular, then the dimensions of the
trajectories are differences of degrees of their limits modulo four, or modulo two if the slices
have vertices.  Trajectories which are counted have dimension one.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.exists_isDegree`: the degrees.
* `FurtherProofs.Orbifold.SliceDatum.IsCount.exists_isSolutionOn`: counted trajectories.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsRegularUpTo.exists_isDegree`: both for the
  ends of a four-manifold.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsRegularUpTo.exists_isBrokenLimit`:
  sequences of solutions of one dimension have broken limits.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : SliceDatum J} {ν : ℕ}

variable [J.Boundaryless] [ConnectedSpace N.Slice] (hN : N.term.IsRegular)
  {c : N.CriticalClass → N.CriticalClass → ℝ}
  (h : N.cylinder.HasIndices N.perturbation fun z => c (z (.inl 0)) (z (.inr 0)))
include hN h

/-- **The dimensions of trajectories** modulo `ν` are differences of degrees of their limits. -/
theorem exists_isDegree (hν : HasIndexStep ν J N.Slice) (h4 : ν ∣ 4)
    (hc : ∀ s t u, c s t + c t u = c s u) : ∃ δ : N.CriticalClass → ZMod ν, N.IsDegree c δ := by
  obtain ⟨δ, hδ⟩ := exists_degree hν h4 (Q := N.perturbation) hc
    fun s t A R C hA hb hC hst => h hA hb hC hst
  refine ⟨δ, fun s t B d hB hst hd => ?_⟩
  rw [between_eq] at hst
  obtain ⟨A, R, hA, hn, hR⟩ := hst
  have hN' (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.IsRegular := by
    rcases k with k | k <;> exact hN
  have hC (k : Fin 1 ⊕ Fin 1) :
      ConnectedSpace (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).Slice := by
    rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace N.Slice)
  obtain ⟨K, hK⟩ := N.cylinder.exists_norm_le hA hR
  obtain ⟨S, hS⟩ := N.cylinder.isEndSystem.exists_isSobolevPiece_univ
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded hS
  rw [Ends.charge_eq hN' hA hn hR hB.isConnection fun k => ⟨0, fun r y _ i => by
    rcases k with k | k
    exacts [hB.selfDualCurvature_add (r + -1) (mem_univ _) y i,
      hB.selfDualCurvature_add (r + 1) (mem_univ _) y i]⟩] at hd
  have h1 := (h hA ⟨K, hK⟩ hC hR).trans hd
  rw [← Int.cast_natCast, Int.cast_inj] at h1
  rw [← hδ hA ⟨K, hK⟩ hC hR, h1, Int.cast_natCast]

/-- **Counted trajectories** have the dimension one. -/
theorem IsCount.exists_isSolutionOn {o : N.Signs} {n : N.CriticalClass → N.CriticalClass → ℤ}
    (ho : IsCount o n) {s t : N.CriticalClass} {S : SliceTerm N.bundle} (hS : N.IsClock S t)
    (hst : s ≠ t) (hn : n s t ≠ 0) : ∃ B, N.term.IsSolutionOn univ B ∧
      B ∈ N.cylinder.between (fun _ => s) (fun _ => t) ∧
        4 * N.bundle.cylinder.charge B + c s t = 1 := by
  have hN' (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.IsRegular := by
    rcases k with k | k <;> exact hN
  have hC (k : Fin 1 ⊕ Fin 1) :
      ConnectedSpace (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).Slice := by
    rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace N.Slice)
  obtain ⟨ρ, hρ⟩ := (ho.outgoing hS.isIndicator).exists
  obtain ⟨-, h1⟩ := hρ ρ ⟨by linarith, by linarith⟩ (ρ + 1) (lt_add_one ρ) s t
  have hst' : s ∈ ({t}ᶜ : Set N.CriticalClass) := hst
  rw [indicator_of_mem hst', indicator_of_notMem (by simp), Pi.one_apply, sub_zero, one_mul] at h1
  rw [← h1] at hn
  set f := fun (_ : Unit) A => N.cylinder.clock (k := .inr 0) S ρ (ρ + 1) A - ρ
  obtain ⟨z, ⟨hz, hzst⟩, L', hL', e, he⟩ : ∃ z ∈ ((N.family Unit).problem f).solutions
      {z | z.2 ∈ N.cylinder.withLimits (limits s t)}, ((N.family Unit).problem f).IsRegular z := by
    by_contra! h0
    exact hn (finsum_eq_zero_of_forall_eq_zero fun z => if_neg (h0 _ z.out.2))
  have hf : N.bundle.cylinder.theory.IsCondition f :=
    (N.cylinder.isCondition_clock (k := .inr 0) S (lt_add_one ρ) Unit).comp
      (f := fun p => p.2 - ρ) (contDiff_snd.sub contDiff_const)
  obtain ⟨d, ⟨L, hL, -, hd⟩, hd'⟩ := h.exists_hasDimension (P := N.family Unit) (f := f) hN'
    (N.isAdapted_family Unit) hf (fun _ => .one) hz.isField hz.equation_eq_zero hzst
  have hd0 : d = 0 := by
    rw [← hd, hL.eq hL', ← he]
    exact LinearEquiv.index_eq_zero (e := e.toLinearEquiv)
  refine ⟨z.2, ⟨hz.isField.1, fun r _ y => (equation_family_eq_zero_iff hz.isField.1 z.1 (r, y)).1
    (congrFun hz.equation_eq_zero _)⟩, (between_eq s t).symm ▸ hzst, ?_⟩
  rw [hd0, Int.cast_zero, finrank_zero_of_subsingleton, finrank_self, Nat.cast_zero, add_zero,
    Nat.cast_one] at hd'
  exact sub_eq_zero.1 hd'.symm

end SliceDatum

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {P : Perturbation F} {d : ℤ}
  {ν : ℕ}

omit [SigmaCompactSpace M] in
/-- **The dimensions of the solutions of a regular equation** are given by their charges and their
limits, and those of the trajectories at the ends by degrees of their limits modulo `ν`. -/
theorem QuaternionBundle.Ends.IsRegularUpTo.exists_isDegree (hW : W.IsRegularUpTo P d)
    (hd : 0 ≤ d) (hν : ∀ k, HasIndexStep ν J (N k).Slice) (h4 : ν ∣ 4) :
    ∃ c₀ c, ∃ δ : ∀ k, (N k).CriticalClass → ZMod ν, W.IsGrading P.problem univ c₀ c ∧
      (∀ k, (N k).IsDegree (c k) (δ k)) ∧
      ∀ k ⦃o : (N k).Signs⦄ ⦃n⦄, SliceDatum.IsCount o n → ∀ ⦃s t S⦄, (N k).IsClock S t → s ≠ t →
        n s t ≠ 0 → δ k s - δ k t = 1 := by
  have (k : κ) := (hW.isMorse k).connectedSpace
  have hN (k : κ) := (hW.isMorse k).isRegular
  obtain ⟨c₀, c, h₀, hc, hca, hadd⟩ := W.exists_hasIndices hN hW.isCylindrical.isAdapted
    fun k => (N k).isAdapted_family Unit
  choose δ hδ using fun k => SliceDatum.exists_isDegree (hN k) (hc k) (hν k) h4 (hca k)
  refine ⟨_, c, δ, Ends.isGrading hN hW.isCylindrical.isAdapted
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) (fun l _ => hW.isCylindrical.isStraight l)
    h₀ (fun k => (hW.isMorse k).isGrading (hc k) (hca k)) hadd fun {z x k} _ hA he hx hk => ?_,
    hδ, fun k o n ho s t S hS hst hn => ?_⟩
  · have h1 : 0 ≤ k := by
      by_contra! h
      exact h.not_ge ((hW.isRegularTo x).nonneg ⟨⟨hA, he, rfl⟩, hx⟩ hk (h.le.trans hd))
    exact ⟨(neg_nonpos.2 (Int.natCast_nonneg _)).trans h1, fun _ => h1⟩
  · obtain ⟨B, hB, hst, hB1⟩ := ho.exists_isSolutionOn (hN k) (hc k) hS hst hn
    rw [← hδ k hB hst (d := 1) (by rw [hB1, Nat.cast_one]), Nat.cast_one]

/-- **Sequences of solutions** of one dimension have broken limits. -/
theorem QuaternionBundle.Ends.IsRegularUpTo.exists_isBrokenLimit (hW : W.IsRegularUpTo P d)
    (hM : HasIndexStep ν I M)
    (hU : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {c₀ : (∀ k, (N k).CriticalClass) → ℝ} {c : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ℝ}
    (hg : W.IsGrading P.problem univ c₀ c) {x : ∀ k, (N k).CriticalClass} {m : ℤ}
    {z : ℕ → Unit × (M → FormSpace)}
    (hz : ∀ n, z n ∈ P.problem.solutions (W.ofDimension P.problem x m)) :
    ∃ z' u k q, ν ∣ k ∧ W.IsBrokenLimit P.problem (hyperfilter ℕ) z x z' u k q := by
  have (k : κ) := (hW.isMorse k).connectedSpace
  have hq (n : ℕ) : F.charge (z n).2 ≤ (m - c₀ x) / 4 := by
    obtain ⟨d', hd', h1, -⟩ := hg.exists_int (mem_univ _) (hz n).1.isField (hz n).1.equation_eq_zero
      (hz n).2.1
    rw [hasDimension_eq (hz n).2.2 hd', h1]
    linarith
  have hl : Tendsto (fun n => (z n).1) (hyperfilter ℕ) (𝓝 ()) := by
    rw [nhds_discrete]
    exact tendsto_pure.2 (.of_forall fun _ => rfl)
  obtain ⟨B, u, k, q, hk, hB⟩ := hW.isCylindrical.isAdapted.exists_isBrokenLimit
    (C := fun _ _ => ()) (l := hyperfilter ℕ) hM hU (fun k => (hW.isMorse k).isRegular)
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop) hl
    (fun n => (hz n).1.isField) (fun n => (hz n).1.equation_eq_zero) (fun n => (hz n).2.1) ⟨_, hq⟩
  exact ⟨_, u, k, q, hk, hB⟩

end FurtherProofs.Orbifold
