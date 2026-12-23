/-
The boundary formula on a bordism over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.RegularCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Comparison
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FiniteLevel
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndNumber
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Differential

/-!
# The boundary formula on a bordism over orbifolds

The solutions of dimension one of a regular family of metrics and perturbations on a bordism form
curves.  They end where a function of the parameters is zero, or where a trajectory is lost at one
of the ends.  So the number of solutions on the level is given by the differentials of the ends.

## Main result

* `FurtherProofs.Orbifold.Bordism.IsCoherent.number_level_eq_of_hasInnerLimits`,
  `FurtherProofs.Orbifold.Bordism.IsCoherent.number_level_eq`: **the boundary formula**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Function Module
open FurtherProofs.InstantonKnot (productSign)

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {W : F.Ends (slice N N') (endSign ι κ)} {r : ι → ℕ} {r' : κ → ℕ} {Λ : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ}
  {o : ∀ x, P.Signs (W.withLimits x)} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

open QuaternionBundle.Ends (lossSign)

/-- **The boundary formula**, if solutions of small dimension have limits without bubbles.  The
numbers of solutions with `φ = 0` and of those which lose a trajectory at an end add up to zero. -/
theorem IsCoherent.number_level_eq_of_hasInnerLimits (ho : IsCoherent r r' P o)
    (hP : P.IsCylindrical W) {ν : ℕ} (hν : 1 < ν) {φ : Λ → ℝ} {c : ℝ}
    (hL : P.HasInnerLimits W {l | φ l ≤ c} ν)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hφ : ContDiff ℝ ∞ φ) (hc : 0 < c) (hφc : IsCompact {l | φ l ≤ c})
    (h1 : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ φ z.1 ≤ c} 1)
    (h0 : ∀ x, ((P.problem fun _ _ => ()).level (fun l _ => φ l) 0).IsRegularTo
      {z | z.2 ∈ W.withLimits x} 0) (x y) :
    Finite (Quotient (((P.problem fun _ _ => ()).level (fun l _ => φ l) 0).setoid
      (W.ofDimension (P.problem fun _ _ => ()) (limits x y) 1))) ∧
    let K : Entries N N' := entries o (P.problem fun _ _ => ()) {l | φ l < 0}
    ((P.problem fun _ _ => ()).level (fun l _ => φ l) 0).number
      {z | z.2 ∈ W.withLimits (limits x y)} (o (limits x y)).sgn =
        boundarySign Λ *
          (K.differentialRight r x y + (-1) ^ (finrank ℝ Λ + 1) * K.differentialLeft r' x y) := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  have hC : F.theory.IsCondition fun (_ : Λ) _ => () :=
    F.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const
  have hφC : F.theory.IsCondition fun (l : Λ) _ => φ l :=
    F.theory.isCondition_of_contDiff hφ
  have hN (e : ι ⊕ κ) : (slice N N' e).IsMorse := (Sum.elim N N' e).isMorse
  have hΦ : finrank ℝ Unit + 1 < ν := by rwa [finrank_zero_of_subsingleton]
  have h2 : P.IsRegularOn W (fun _ _ => ()) {l | φ l ≤ c} 1 :=
    ⟨hP, hC, hφc, h1, fun x z hz L hL hF hi => h1 x z hz L hL hF (hi.trans (by norm_num))⟩
  have h3 (x) (z) (hz : z ∈ (P.problem fun _ _ => ()).solutions
      (W.ofDimension (P.problem fun _ _ => ()) x 0)) : φ z.1 ≠ 0 := fun h3 => by
    have h4 := hz.2.2.level hz.1.isField hφC 0
    have h5 := (h0 x).nonneg ⟨(Problem.mem_solutions_level.2 ⟨hz, h3⟩).1, hz.2.1⟩ h4 (by norm_num)
    norm_num at h5
  have h4 : closure {l | φ l < 0} ⊆ {l | φ l ≤ 0} := closure_lt_subset_le hφ.continuous
    continuous_const
  have h5 : P.IsRegularOver W (fun _ _ => ()) {l | φ l < 0} 0 := by
    refine ⟨hP, hC, isOpen_lt hφ.continuous continuous_const,
      hφc.of_isClosed_subset isClosed_closure fun l hl => (h4 hl).trans hc.le,
      fun x z hz L hL hF hi => ?_, fun x z hz L hL hF hi => ?_, fun x z hz hf =>
      h3 x z hz (frontier_lt_subset_eq hφ.continuous continuous_const hf)⟩
    · exact h1 x z ⟨hz.1, hz.2.1, (h4 hz.2.2).trans hc.le⟩ L hL hF (hi.trans zero_le_one)
    · exact h1 x z ⟨hz.1, hz.2.1, (h4 hz.2.2).trans hc.le⟩ L hL hF (hi.trans (by norm_num))
  have h6 (e : ι ⊕ κ) := ho.hasLoss h5 hN (hL.mono (h4.trans fun _ h => h.trans hc.le)) hW
    ((lt_add_one _).trans hΦ)
    (fun x => (Sum.elim N N' e).isCoherent.isInvariant x) (k := e) (n := trajectories N N')
    (Sum.elim N N' e).isCount (Sum.elim N N' e).differential_self (limits x y)
  have h7 (e : ι ⊕ κ) (B) (_ : (⟦B⟧ : (slice N N' e).CriticalClass) = limits x y e) :
      (slice N N' e).bundle.IsIrreducible B.1 := fun _ hφ h0 =>
    (hN e).isRegular.eq_zero_of_covForm B.2 ⟨hφ, .of_compactSpace _, h0⟩
  have (U : Set Λ) := W.isInvariant_ofDimension (P := P) (limits x y) hC 1 U
  have h8 (e : ι ⊕ κ) : ∃ S, (slice N N' e).IsClock S (limits x y e) :=
    ((Sum.elim N N' e).exists_isSmoothTerm_isClock _).imp fun _ h => h.2
  have h9 := h2.breaksAtMostOnce_of_hasInnerLimits (x := limits x y) (by norm_num) hN hL hΦ
  have h10 (U : Set Λ) (hU : IsOpen U) := Family.hasSlices (P := P) hC hW h7 hU 1
  refine ⟨h9.finite_quotient_level hC hφ hc h10 (fun e s => h3 _) (h0 _) h8, ?_⟩
  have h11 := QuaternionBundle.Ends.number_level_add_sum_eq_zero hC hφ hc h9 (ho.isInvariant _) h10
    ((h1 _).mono fun z hz => ⟨hz.1, hz.2.trans hc.le⟩) (fun e s => h3 _) (h0 _) h8 h6
  have h12 (i : ι) : lossSign Λ Unit (endSign ι κ (.inl i)) =
      productSign Unit ℝ * (-1) ^ (finrank ℝ Λ + 1) := by
    rw [lossSign, if_neg (by norm_num [endSign])]
  have h13 (k : κ) : lossSign Λ Unit (endSign ι κ (.inr k)) = productSign Unit ℝ := by
    rw [lossSign, if_pos (by norm_num [endSign]), finrank_zero_of_subsingleton, pow_zero, mul_one]
  rw [Fintype.sum_sum_type] at h11
  simp only [h12, h13] at h11
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_lossNumber_inl W x y _
    FloerSlice.degree_of_differential_ne_zero, sum_lossNumber_inr W x y _
      FloerSlice.degree_of_differential_ne_zero] at h11
  have h14 : (-1 : ℤ) ^ finrank ℝ Λ * (-1) ^ finrank ℝ Λ = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  intro K
  change _ + (_ * K.differentialRight r x y + _ * K.differentialLeft r' x y) = 0 at h11
  rw [boundarySign]
  linear_combination h11 + productSign Unit ℝ * K.differentialLeft r' x y * h14

/-- **The boundary formula**, if all strata reach the ends. -/
theorem IsCoherent.number_level_eq (ho : IsCoherent r r' P o) (hP : P.IsCylindrical W) {ν : ℕ}
    (hM : HasIndexStep ν I M) (hν : 1 < ν)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) {φ : Λ → ℝ}
    {c : ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : 0 < c) (hφc : IsCompact {l | φ l ≤ c})
    (h1 : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ φ z.1 ≤ c} 1)
    (h0 : ∀ x, ((P.problem fun _ _ => ()).level (fun l _ => φ l) 0).IsRegularTo
      {z | z.2 ∈ W.withLimits x} 0) (x y) :
    Finite (Quotient (((P.problem fun _ _ => ()).level (fun l _ => φ l) 0).setoid
      (W.ofDimension (P.problem fun _ _ => ()) (limits x y) 1))) ∧
    let K : Entries N N' := entries o (P.problem fun _ _ => ()) {l | φ l < 0}
    ((P.problem fun _ _ => ()).level (fun l _ => φ l) 0).number
      {z | z.2 ∈ W.withLimits (limits x y)} (o (limits x y)).sgn =
        boundarySign Λ *
          (K.differentialRight r x y + (-1) ^ (finrank ℝ Λ + 1) * K.differentialLeft r' x y) := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  have hN (e : ι ⊕ κ) : (slice N N' e).IsMorse := (Sum.elim N N' e).isMorse
  have (e : ι ⊕ κ) := (hN e).connectedSpace
  exact ho.number_level_eq_of_hasInnerLimits hP hν (hP.hasInnerLimits hM hW
    (fun e => (hN e).isRegular) fun x d z hz hzc => by
      by_contra hd
      exact hd ((h1 x).nonneg ⟨hz.1, hz.2.1, hzc⟩ hz.2.2 (by omega)))
    (fun U hU => hW U (isClopenOnStrata hU)) hφ hc hφc h1 h0 x y

end FurtherProofs.Orbifold.Bordism
