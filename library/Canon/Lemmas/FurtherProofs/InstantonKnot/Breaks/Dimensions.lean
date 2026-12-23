/-
The dimensions of solutions with non-degenerate limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.AtMostOnce
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.EndIndices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Dimension

/-!
# Dimensions and charges

The dimension of a solution with non-degenerate limits is eight times its charge, plus a number
which depends on the limits only.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasIndices.exists_hasDimension`: the
  dimension of a solution.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isGrading`: the dimensions of the solutions.
* `FurtherProofs.InstantonKnot.SliceDatum.isGrading`: the dimensions of the trajectories.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} {W : F.Ends N ε} {x : ∀ k, (N k).CriticalClass}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {P : Family F Λ}
  {f : Λ → (M → FormSpace) → Φ} {c₀ : (∀ k, (N k).CriticalClass) → ℝ}
  (hN : ∀ k, (N k).term.IsRegular)
include hN

/-- **The dimension of a solution** is given by its charge and its limits. -/
theorem QuaternionBundle.Ends.HasIndices.exists_hasDimension (h₀ : W.HasIndices P.fixedTerm c₀)
    (hP : P.IsAdapted W) (hf : F.theory.IsCondition f) {z : Λ × (M → FormSpace)}
    (hz : ∀ x, ((P.metric z.1).toFun x).PosDef) (hA : F.theory.IsField z.2)
    (he : (P.problem f).equation z = 0) (hx : z.2 ∈ W.withLimits x) :
    ∃ d : ℤ, (P.problem f).HasDimension z d ∧
      (d : ℝ) = 8 * F.charge z.2 + c₀ x + finrank ℝ Λ - finrank ℝ Φ := by
  obtain ⟨A₀, R, hA₀, hn, h⟩ := hx
  obtain ⟨K, hK⟩ := W.exists_norm_le hA₀ h
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hS
  refine ⟨_, W.hasDimension_of_memLp hP hN hA₀ h ⟨K, hK⟩ hC hA hn hz hf (he ▸ .zero), ?_⟩
  push_cast
  rw [Ends.charge_eq hN hA₀ hn h hA.1 fun k => hP.exists_isSolutionAfter hA.1 he k,
    h₀ hA₀ ⟨K, hK⟩ hC h]

/-- **The dimensions of solutions** are given by their charges and their limits. -/
theorem QuaternionBundle.Ends.isGrading (hP : P.IsAdapted W) (hf : F.theory.IsCondition f)
    {U : Set Λ} (hU : ∀ l ∈ U, ∀ x, ((P.metric l).toFun x).PosDef)
    {c : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ℝ} (h₀ : W.HasIndices P.fixedTerm c₀)
    (hc : ∀ k, (N k).IsGrading (c k)) (hadd : ∀ x y, c₀ y = c₀ x +
      ∑ᶠ k, if 0 < ε k then c k (x k) (y k) else c k (y k) (x k))
    (hreg : ∀ {z : Λ × (M → FormSpace)} {x : ∀ k, (N k).CriticalClass} {d : ℤ}, z.1 ∈ U →
      F.theory.IsField z.2 → (P.problem f).equation z = 0 → z.2 ∈ W.withLimits x →
        (P.problem f).HasDimension z d → -6 ≤ d ∧ (f z.1 z.2 = 0 → 0 ≤ d)) :
    W.IsGrading (P.problem f) U (fun x => c₀ x + finrank ℝ Λ - finrank ℝ Φ) c where
  isGrading := hc
  eq_add x y := by
    rw [hadd x y]
    ring
  exists_int hz hA he hx := by
    obtain ⟨d, hd, hd'⟩ := h₀.exists_hasDimension hN hP hf (hU _ hz) hA he hx
    exact ⟨d, hd, hd'.trans (by ring), hreg hz hA he hx hd⟩

end FurtherProofs.InstantonKnot

namespace FurtherProofs.InstantonKnot.SliceDatum

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {B : ℝ × N.Slice → FormSpace}

omit [J.Boundaryless] in
/-- The connections with the limits `s` and `t`. -/
theorem between_eq (s t : N.CriticalClass) :
    N.cylinder.between (fun _ => s) (fun _ => t) = N.cylinder.withLimits (limits s t) := by
  rw [Cobordism.between]
  congr 1
  funext k
  rcases k with k | k <;> rfl

/-- Trajectories are solutions on the cylinder. -/
private theorem isSolution_family (hB : N.term.IsSolutionOn univ B) (hb : ∃ C, ∀ p, ‖B p‖ ≤ C) :
    ((N.family Unit).problem fun _ _ => ()).IsSolution ((), B) :=
  ⟨⟨hB.isConnection, hb⟩, funext fun p => (equation_family_eq_zero_iff hB.isConnection () p).2
    (hB.selfDualCurvature_add p.1 (mem_univ _) p.2), rfl⟩

omit [J.Boundaryless] in
/-- Regular solutions have the dimension zero. -/
private theorem eq_zero_of_isRegular {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem N.bundle.cylinder.theory Λ Φ}
    {z : Λ × (ℝ × N.Slice → FormSpace)} {d : ℤ} (h : P.HasDimension z d) (hz : P.IsRegular z) :
    d = 0 := by
  obtain ⟨L, hL, -, rfl⟩ := h
  obtain ⟨L', hL', e, rfl⟩ := hz
  rw [hL.eq hL']
  exact LinearEquiv.index_eq_zero (e := e.toLinearEquiv)

/-- **The dimensions of trajectories** are given by their charges and their limits. -/
theorem isGrading [ConnectedSpace N.Slice] (hE : finrank ℝ E = 3) (hN : N.term.IsRegular)
    {c : N.CriticalClass → N.CriticalClass → ℝ}
    (h : N.cylinder.HasIndices N.perturbation fun z => c (z (.inl 0)) (z (.inr 0)))
    (hadd : ∀ s t u, c s t + c t u = c s u)
    (hreg : ∀ {B : ℝ × N.Slice → FormSpace} {x} {d : ℤ}, d ≤ 0 → B ∈ N.cylinder.withLimits x →
      ((N.family Unit).problem fun _ _ => ()).IsSolution ((), B) →
        ((N.family Unit).problem fun _ _ => ()).HasDimension ((), B) d →
          ((N.family Unit).problem fun _ _ => ()).IsRegular ((), B)) : N.IsGrading c where
  add := hadd
  exists_nat {B s s'} hB hb hx hi := by
    have hN' (k : Fin 1 ⊕ Fin 1) :
        (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.IsRegular := by
      rcases k with k | k <;> exact hN
    have hC (k : Fin 1 ⊕ Fin 1) :
        ConnectedSpace (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).Slice := by
      rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace N.Slice)
    have hs := isSolution_family hB hb
    rw [between_eq] at hx
    obtain ⟨A₀, R, hA₀, hn, hc⟩ := hx
    obtain ⟨K, hK⟩ := N.cylinder.exists_norm_le hA₀ hc
    obtain ⟨S, hS⟩ := N.cylinder.isEndSystem.exists_isSobolevPiece_univ
    have hC := N.bundle.cylinder.imaginaryForms.isEmbedded hS
    have h1 := N.cylinder.hasDimension_of_memLp (l := ()) (N.isAdapted_family Unit) hN' hA₀ hc
      ⟨K, hK⟩ hC hs.isField hn (fun _ => Matrix.PosDef.one)
        (N.bundle.cylinder.theory.isCondition_of_subsingleton fun (_ : Unit) _ => ())
        (hs.equation_eq_zero ▸ .zero)
    have h2 : (((N.family Unit).fixedTerm.sliceDeriv hA₀ ⟨K, hK⟩ hC 0).toLinearMap.index : ℝ) =
      8 * N.bundle.cylinder.charge A₀ + c s s' := h hA₀ ⟨K, hK⟩ hC hc
    have h3 : N.bundle.cylinder.charge B = N.bundle.cylinder.charge A₀ :=
      Ends.charge_eq hN' hA₀ hn hc hB.isConnection fun k =>
        (N.isAdapted_family Unit).exists_isSolutionAfter hB.isConnection hs.equation_eq_zero k
    set n := ((N.family Unit).fixedTerm.sliceDeriv hA₀ ⟨K, hK⟩ hC 0).toLinearMap.index
    rw [add_sub_cancel_right] at h1
    have hr (hn : n ≤ 0) := hreg hn ⟨A₀, R, hA₀, ‹_›, hc⟩ hs h1
    have h0 : 0 ≤ n := by
      by_contra h0
      have h4 := eq_zero_of_isRegular h1 (hr (not_le.1 h0).le)
      omega
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le h0
    rw [hd, ← h3] at h2
    refine ⟨d, h2.symm, fun hd0 => ?_, fun hss => ?_⟩
    · rw [hd0, Nat.cast_zero] at hd
      obtain ⟨b, hb, u, hu, h5⟩ := exists_constant hs ⟨A₀, R, hA₀, ‹_›, hc⟩ (hr hd.le)
      refine ⟨(congrFun hb (.inl 0)).trans (congrFun hb (.inr 0)).symm, ?_⟩
      rw [← charge_gaugeTransform hB.isConnection hu, h5, charge_pathForm b.2.1]
    · subst hss
      obtain ⟨k, hk⟩ := exists_int_charge_eq hE hN hs ⟨A₀, R, hA₀, ‹_›, hc⟩
      have h4 := hadd s s s
      rw [hk, add_eq_left.1 h4, add_zero] at h2
      exact Int.natCast_dvd_natCast.1 ⟨k, by exact_mod_cast h2⟩

end FurtherProofs.InstantonKnot.SliceDatum
