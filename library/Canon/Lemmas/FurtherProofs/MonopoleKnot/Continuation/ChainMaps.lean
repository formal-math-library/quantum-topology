/-
Continuation maps of monopole Floer theory commute with the differentials.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Differential

/-!
# Continuation maps are chain maps

At the ends of a family of dimension one the monopoles on a four-manifold with one incoming and one
outgoing end lose a trajectory.  The numbers of these pairs are the compositions of the matrix of
the monopoles of dimension zero with the differentials.  So the continuation map of regular
equations commutes with the differentials.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.lossNumber_inl`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.lossNumber_inr`: pairs of a monopole and a
  trajectory.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.hasLoss`: lost trajectories.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.differential_comp_map`: **chain maps**.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module Function
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Continuation

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {N N' : CountedDatum}
  {W : S.Continuation N N'}

/-- The numbers of trajectories at the ends. -/
private def trajectories (N N' : CountedDatum) :
    ∀ k, (slices N N' k).CriticalClass → (slices N N' k).CriticalClass → ℤ
  | .inl _ => fun a b : N.CriticalClass => MonopoleFloer.integralRigid N.orientation a b
  | .inr _ => fun a b : N'.CriticalClass => MonopoleFloer.integralRigid N'.orientation a b

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
private theorem changeSign_eq (x k s) : W.changeSign (fun _ => 0) parity x k s = 1 := by
  simp [Ends.changeSign]

private theorem update_inl {_ : DecidableEq (Unit ⊕ Unit)} (a s : N.CriticalClass)
    (b : N'.CriticalClass) : update (limits a b) (.inl ()) s = limits s b := funext fun k => by
  rcases k with k | k
  · exact update_self ..
  · exact update_of_ne (by simp) ..

private theorem update_inr {_ : DecidableEq (Unit ⊕ Unit)} (a : N.CriticalClass)
    (b s : N'.CriticalClass) : update (limits a b) (.inr ()) s = limits a s := funext fun k => by
  rcases k with k | k
  · exact update_of_ne (by simp) ..
  · exact update_self ..

section LossNumber

variable (n : ∀ k, (slices N N' k).CriticalClass → (slices N N' k).CriticalClass → ℤ)
  (m : (∀ k, (slices N N' k).CriticalClass) → ℤ) (a : N.CriticalClass) (b : N'.CriticalClass)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Pairs of a monopole and a trajectory at the incoming end. -/
theorem lossNumber_inl : W.lossNumber (fun _ => 0) parity n m (limits a b) (.inl ()) =
    (mapOfMatrix (fun a b => m (limits a b)) ∘ₗ mapOfMatrix fun a b : N.CriticalClass =>
      n (.inl ()) a b) (.single a 1) b := by
  have := N.isRegular.finite_criticalClass
  have := N'.isRegular.finite_criticalClass
  have := Fintype.ofFinite N.CriticalClass
  refine (finsum_eq_sum_of_fintype (α := N.CriticalClass) _).trans (Eq.trans ?_
    (DFunLike.congr_fun (LinearMap.congr_fun (mapOfMatrix_comp _ _) _) b).symm)
  rw [mapOfMatrix_single_apply, one_mul]
  refine Finset.sum_congr rfl fun s _ => congrArg₂ (· * ·) ((congrArg₂ (· * ·)
    (changeSign_eq ..) (if_neg ?_)).trans (one_mul _)) (congrArg m (update_inl ..))
  norm_num

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Pairs of a monopole and a trajectory at the outgoing end. -/
theorem lossNumber_inr : W.lossNumber (fun _ => 0) parity n m (limits a b) (.inr ()) =
    ((mapOfMatrix fun a b : N'.CriticalClass => n (.inr ()) a b) ∘ₗ
      mapOfMatrix fun a b => m (limits a b)) (.single a 1) b := by
  have := N'.isRegular.finite_criticalClass
  have := Fintype.ofFinite N'.CriticalClass
  refine (finsum_eq_sum_of_fintype (α := N'.CriticalClass) _).trans (Eq.trans ?_
    (DFunLike.congr_fun (LinearMap.congr_fun (mapOfMatrix_comp _ _) _) b).symm)
  rw [mapOfMatrix_single_apply, one_mul]
  refine Finset.sum_congr rfl fun s _ => (congrArg₂ (· * ·) ((congrArg₂ (· * ·)
    (changeSign_eq ..) (if_pos ?_)).trans (one_mul _)) (congrArg m (update_inr ..))).trans
      (mul_comm _ _)
  norm_num

end LossNumber

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] (a : N.CriticalClass)
  (b : N'.CriticalClass)

/-- **Lost trajectories** are counted by the differentials of the ends.  The monopoles may be
subject to the conditions `C`. -/
theorem hasLoss (hE : finrank ℝ E = 4) {Λ : Type} {Φ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    [FiniteDimensional ℝ Φ] {P : S.Family Λ} {C : Λ → (M → PairSpace) → Φ} {U : Set Λ}
    (hP : P.IsRegularOver W C U 1) (k : Unit ⊕ Unit) :
    let o := W.signs.signs hP.hasRegularEnds.toIsCylindrical
    let f := mapOfMatrix fun a b => (P.problem C).number
      {z | z.2 ∈ withLimits W.toEnd (limits a b) ∧ z.1 ∈ U} (o (limits a b)).sgn
    W.HasLoss (limits a b) (P.problem C) U ((o (limits a b)).sgn (Ψ := Φ × ℝ)) k
      (productSign Φ ℝ * Sum.elim
        (fun _ => -(-1) ^ finrank ℝ Λ * (f ∘ₗ N.differential) (.single a 1) b)
        (fun _ => (-1) ^ finrank ℝ Φ * (N'.differential ∘ₗ f) (.single a 1) b) k) := by
  intro o f
  let m (x) : ℤ := (P.problem C).number {z | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ U} (o x).sgn
  have ho := W.signs.isCoherent hP.hasRegularEnds.toIsCylindrical
  rcases k with k | k
  · have h := Ends.IsCoherent.hasLoss ho hP hE (k := (.inl k : Unit ⊕ Unit))
      N.isCoherent_normalSigns.isInvariant (n := trajectories N N') N.isCount_normalSigns
        N.integralRigid_self (limits a b)
    have h1 : W.lossNumber (fun _ => 0) parity (trajectories N N') m (limits a b) (.inl k) =
      (f ∘ₗ N.differential) (.single a 1) b := lossNumber_inl _ m a b
    rw [if_neg (by norm_num)] at h
    refine (congrArg (W.HasLoss _ _ _ _ _) ((congrArg (_ * ·) h1).trans ?_)).mp h
    rw [Sum.elim_inl]
    ring
  · have h := Ends.IsCoherent.hasLoss ho hP hE (k := (.inr k : Unit ⊕ Unit))
      N'.isCoherent_normalSigns.isInvariant (n := trajectories N N') N'.isCount_normalSigns
        N'.integralRigid_self (limits a b)
    have h1 : W.lossNumber (fun _ => 0) parity (trajectories N N') m (limits a b) (.inr k) =
      (N'.differential ∘ₗ f) (.single a 1) b := lossNumber_inr _ m a b
    rw [if_pos (by norm_num)] at h
    refine (congrArg (W.HasLoss _ _ _ _ _) ((congrArg (_ * ·) h1).trans ?_)).mp h
    rw [Sum.elim_inr]
    ring

/-- The continuation map of regular equations is a **chain map**. -/
theorem differential_comp_map (hE : finrank ℝ E = 4) {P : S.Family Unit}
    (hP : P.IsRegularOver W (fun _ _ => ()) univ 1) :
    N'.differential ∘ₗ W.map hP.hasRegularEnds.toIsCylindrical =
      W.map hP.hasRegularEnds.toIsCylindrical ∘ₗ N.differential := by
  refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring (Finsupp.ext fun b => ?_)
  have h0 (K : Set (Unit × (M → PairSpace))) (z) :
      z ∉ ((P.problem fun _ _ => ()).level (fun _ _ => -1) (0 : ℝ)).solutions K := fun hz => by
    simpa using (Problem.mem_solutions_level.1 hz).2
  have h1 : {_l : Unit | (-1 : ℝ) < 0} = univ := by simp
  have h2 := (hP.hasRegularEnds.number_level_add_sum_eq_zero hE (φ := fun _ => -1) contDiff_const
    one_pos (isCompact_univ.of_isClosed_subset (isClosed_le (by fun_prop) (by fun_prop))
      (subset_univ _)) (fun x => (hP.isRegularTo x).mono fun z hz => ⟨hz.1, by simp⟩)
    (fun x z hz => absurd hz (h0 _ _)) (limits a b) ((W.signs.isCoherent _).isInvariant _)).2
      fun k => (congrArg (W.HasLoss _ _ · _ k _) h1.symm).mp (hasLoss a b hE hP k)
  have h3 := (congrArg (· + _) (finsum_eq_zero_of_forall_eq_zero fun c =>
    absurd c.out.2 (h0 _ _)).symm).trans h2
  rw [zero_add, ← Finset.mul_sum, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique,
    Sum.elim_inl, Sum.elim_inr, finrank_zero_of_subsingleton, pow_zero, neg_one_mul, one_mul] at h3
  exact (eq_of_neg_add_eq_zero ((mul_eq_zero.1 h3).resolve_left
    (left_ne_zero_of_mul_eq_one productSign_mul_self))).symm

end FurtherProofs.MonopoleKnot.SpincBundle.Continuation
