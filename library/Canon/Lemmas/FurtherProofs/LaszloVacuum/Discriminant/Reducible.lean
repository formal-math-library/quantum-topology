/-
The discriminant vacuum vanishes at reducible bundles.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Adjoint
import Canon.Lemmas.FurtherProofs.LaszloLoops.Gluings
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Discriminant.Vacuum

/-!
# The discriminant at reducible bundles

A traceless matrix that commutes with the multipliers of a glued bundle gives a matrix of functions
on the curve.  Its loop multiplies the vector of the word by a number, so the columns of the
determinant that is the value of the discriminant vacuum are dependent.

## Main results

* `LaszloVacuum.exists_regular_conjugate`: the matrix of functions.
* `LaszloVacuum.det_pointOperator_eq_zero`: the determinant vanishes.
* `LaszloVacuum.det_pointOperator_eq_zero_of_not_isIrreducible`: the same for representations.
-/

noncomputable section

open Set Filter
open scoped TensorProduct MatrixGroups Topology
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear
open FlatConnection LaszloLoops LaszloRoute QuantumRep.SUn UpperHalfPlane

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloVacuum

variable {g N : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- The conjugates of a constant matrix by holomorphic matrices are holomorphic. -/
theorem differentiableOn_conj {S : Set ℂ} {A : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) S) (C : Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) : DifferentiableOn ℂ (fun z => ((A z).adjugate * C * A z) i j) S := by
  simp only [Matrix.mul_apply]
  exact DifferentiableOn.fun_sum fun k _ => (DifferentiableOn.fun_sum fun l _ =>
    (differentiableOn_adjugate hA i l).mul_const _).fun_mul (hA k j)

/-- **The endomorphisms of a glued bundle.** A matrix that commutes with the multipliers gives
functions on the curve, whose expansion is conjugate to a regular one under the word. -/
theorem exists_regular_conjugate {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ}
    {w : List (RootFactor N)} {r : ℝ} (hr : 0 < r) {A B : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hAB : IsGluingData h R w r A B) {C : Matrix (Fin N) (Fin N) ℂ} (hC : ∀ x, C * R x = R x * C)
    (htr : C.trace = 0) :
    ∃ (Y : ℂ → Matrix (Fin N) (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)),
      (∀ i j, IsRegularOffOrbit h fun z => Y z i j) ∧
      (∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → (Y z).trace = 0 ∧ (Y z = 0 → C = 0)) ∧
      Z.trace = 0 ∧ (∀ i j, VanishesBelow 0 (Z i j)) ∧
      IsMatrixExpansion ((seriesMatrix (w.map monomialFactor)).1 * Z *
        ((seriesMatrix (w.map monomialFactor))⁻¹).1) fun s => Y (Complex.I + s) := by
  have htrace : ∀ M : Matrix (Fin N) (Fin N) ℂ, (M.adjugate * C * M).trace = 0 := fun M => by
    rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, one_mul,
      Matrix.trace_smul, htr, smul_zero]
  choose Z hZ hZ0 using fun i j => LaurentSeries.exists_isExpansionAtZero_of_analyticAt
    ((differentiableOn_conj hAB.differentiableOn_disc C i j).analyticAt
      (Metric.ball_mem_nhds 0 hr))
  refine ⟨fun z => (A z).adjugate * C * A z, Matrix.of Z, fun i j =>
    ⟨differentiableOn_conj hAB.isHolomorphicOffOrbit C i j, fun x z hz => ?_⟩,
    fun z hz => ⟨htrace _, fun h0 => ?_⟩, ?_, hZ0, ?_⟩
  · have hx : ((markedGenerator h x • z : ℍ) : ℂ) ∉ markedOrbit h := fun hm =>
      hz ((smul_mem_markedOrbit_iff h (PresentedGroup.of (some x)) z).1 hm)
    have hR : (R x).det = 1 := by
      have h1 := hAB.det_eq_one _ hx
      rwa [hAB.map_generator x z hz, Matrix.det_mul, hAB.det_eq_one z hz, mul_one] at h1
    have h1 : (R x).adjugate * C * R x = C := by
      rw [mul_assoc, hC, ← mul_assoc, Matrix.adjugate_mul, hR, one_smul, one_mul]
    change ((A ((markedGenerator h x • z : ℍ) : ℂ)).adjugate * C * A _) i j = _
    rw [hAB.map_generator x z hz, Matrix.adjugate_mul_distrib]
    conv_rhs => rw [← h1]
    simp only [mul_assoc]
  · have h1 : A z * ((A z).adjugate * C * A z) * (A z).adjugate = C := by
      rw [mul_assoc (A z), mul_assoc _ (A z), Matrix.mul_adjugate, mul_assoc (A z).adjugate,
        ← mul_assoc (A z), Matrix.mul_adjugate, hAB.det_eq_one z hz, one_smul, one_mul, mul_one]
    rw [← h1, show (A z).adjugate * C * A z = 0 from h0, mul_zero, zero_mul]
  · have h1 := sum_mem (S := expansionPairs) (t := Finset.univ) fun i _ =>
      (show (Z i i, fun s => ((B s).adjugate * C * B s) i i) ∈ expansionPairs from hZ i i)
    refine LaurentSeries.IsExpansionAtZero.eq_zero_series
      ((congrArg₂ LaurentSeries.IsExpansionAtZero ?_ ?_).mp h1)
    · rw [Prod.fst_sum]
      rfl
    · rw [Prod.snd_sum]
      ext s
      exact (Finset.sum_apply _ _ _).trans (htrace (B s))
  · have h1 := ((isMatrixExpansion_loopMatrix w).mul (M' := Matrix.of Z) hZ).mul
      (isMatrixExpansion_loopMatrix w).adjugate
    intro i j
    refine (h1 i j).of_eventuallyEq ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr)]
      with s hs0 hsr
    have h2 : loopMatrix w s * (loopMatrix w s).adjugate = 1 := by
      rw [Matrix.mul_adjugate, det_loopMatrix, one_smul]
    refine congrFun (congrFun (f := loopMatrix w s * ((B s).adjugate * C * B s) *
      (loopMatrix w s).adjugate) ?_ i) j
    rw [hAB.eq_mul s hsr hs0, Matrix.adjugate_mul_distrib, show loopMatrix w s *
      ((loopMatrix w s).adjugate * (A (Complex.I + s)).adjugate * C *
        (A (Complex.I + s) * loopMatrix w s)) * (loopMatrix w s).adjugate = loopMatrix w s *
          (loopMatrix w s).adjugate * ((A (Complex.I + s)).adjugate * C * A (Complex.I + s)) *
            (loopMatrix w s * (loopMatrix w s).adjugate) by simp only [mul_assoc], h2, one_mul,
      mul_one]

/-- The centre of the traceless matrices is zero. -/
theorem eq_zero_of_forall_lie [NeZero N] {y : sl (Fin N) ℂ} (h : ∀ x : sl (Fin N) ℂ, ⁅x, y⁆ = 0) :
    y = 0 := by
  have h1 : ∀ A : Matrix (Fin N) (Fin N) ℂ, A * y.1 - y.1 * A = 0 := fun A => by
    have h2 := congrArg Subtype.val (h (slProjection A))
    rw [← slProjection_apply_sl y, slProjection_lie_slProjection] at h2
    refine Eq.trans ?_ h2
    change _ = A * y.1 - y.1 * A - (_ * Matrix.trace _) • 1
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, mul_zero, zero_smul, sub_zero]
  obtain ⟨c, hc⟩ := (Matrix.mem_range_scalar_iff_commute_single').2 fun i j =>
    sub_eq_zero.1 (h1 (Matrix.single i j 1))
  have h2 : y.1.trace = 0 := y.2
  rw [← hc, Matrix.scalar_apply, Matrix.trace_diagonal, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_eq_zero] at h2
  refine Subtype.ext ?_
  rw [← hc, h2.resolve_left (NeZero.ne _), map_zero]
  rfl

/-- A regular matrix, conjugated by the word, multiplies the vector of the word by a number. -/
theorem exists_matrixAction_loopOrbitVector [NeZero N] (hN : 2 ≤ N) (m : ℕ)
    (w : List (RootFactor N)) {Z : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (hZ : ∀ i j, VanishesBelow 0 (Z i j)) (htr : Z.trace = 0) :
    ∃ κ : ℂ, matrixAction (vacuumRep hN m)
      ((seriesMatrix (w.map monomialFactor)).1 * Z * ((seriesMatrix (w.map monomialFactor))⁻¹).1)
        (loopOrbitVector hN m w) = κ • loopOrbitVector hN m w := by
  have h1 := (isLoopOperator_seriesOperator hN m (w.map monomialFactor)).apply_eq htr
    (slHighestVector hN (vacuumWeight hN m))
  rw [matrixAction_slHighestVector hN m hZ, map_zero, ← loopOrbitVector_eq] at h1
  exact ⟨_, (eq_neg_of_add_eq_zero_left h1.symm).trans (_root_.neg_smul _ _).symm⟩

variable {hN : 2 ≤ N} {m : ℕ}

/-- A matrix of functions on the curve acts by its single entries. -/
theorem matrixAction_apply [NeZero N] (M : Matrix (Fin N) (Fin N) (LaurentSeries ℂ))
    (u : vacuumModule hN m) : matrixAction (vacuumRep hN m) M u =
      ∑ i, ∑ j, op (vacuumRep hN m) (M i j) (slProjection (Matrix.single i j 1)) u := by
  rw [matrixAction, LinearMap.comp_apply, matrixLoop_apply]
  simp only [map_sum, LinearMap.sum_apply]
  rfl

/-- **A loop with a pole past a matrix of functions**, in a vacuum. -/
theorem apply_op_matrixAction [NeZero N] {q : ℍ} {c : LaurentSeries ℂ} (hc : IsPolarExpansion h q c)
    {Y : ℂ → Matrix (Fin N) (Fin N) ℂ} (hY : ∀ i j, IsRegularOffOrbit h fun z => Y z i j)
    {M : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (hM : IsMatrixExpansion M fun s => Y (Complex.I + s)) (x : sl (Fin N) ℂ) :
    ∃ s : ℂ, ∀ φ ∈ vacuaFibre hN m h, ∀ u,
      φ (op (vacuumRep hN m) c x (matrixAction (vacuumRep hN m) M u)) =
        φ (op (vacuumRep hN m) c ⁅x, slProjection (Y q)⁆ u) + s * φ u := by
  refine ⟨∑ i, ∑ j, slTraceForm N x (slProjection (Matrix.single i j 1)) *
    LaurentSeries.residuePairing ℂ c (M i j) * m, fun φ hφ u => ?_⟩
  have h1 : ∀ i j, φ (op (vacuumRep hN m) c x (op (vacuumRep hN m) (M i j)
      (slProjection (Matrix.single i j 1)) u)) =
        φ (op (vacuumRep hN m) c ⁅x, slProjection (Matrix.single i j (Y q i j))⁆ u) +
          slTraceForm N x (slProjection (Matrix.single i j 1)) *
            LaurentSeries.residuePairing ℂ c (M i j) * m * φ u := by
    intro i j
    have h2 := loop_loop_apply (vacuumRep hN m) c (M i j) x (slProjection (Matrix.single i j 1)) u
    have h3 : φ (op (vacuumRep hN m) (M i j) (slProjection (Matrix.single i j 1))
        (op (vacuumRep hN m) c x u)) = 0 :=
      (Submodule.mem_dualAnnihilator φ).1 hφ _ (Submodule.subset_span
        ⟨_, _, _, _, hY i j, hM i j, rfl⟩)
    rw [op, op, h2, map_add, map_add, h3, zero_add, map_smul, smul_eq_mul,
      apply_op_mul hφ hc (hY i j) (hM i j)]
    refine congrArg (· + _) ?_
    rw [show Matrix.single i j (Y q i j) = Y q i j • Matrix.single i j 1 by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, lie_smul, op, op,
      TensorProduct.tmul_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul]
  have h2 : slProjection (Y q) = ∑ i, ∑ j, slProjection (Matrix.single i j (Y q i j)) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (Y q)]
    simp only [map_sum]
  rw [matrixAction_apply, h2]
  simp only [map_sum, h1, lie_sum, op, TensorProduct.tmul_sum, LinearMap.sum_apply,
    Finset.sum_add_distrib, Finset.sum_mul]

variable {L B : Type*} [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]

/-- **The discriminant vanishes at reducible bundles**: at a word that glues a bundle with a
traceless endomorphism. -/
theorem det_pointOperator_eq_zero [Nonempty L] (b : Module.Basis B ℂ (sl (Fin N) ℂ)) {q : L → ℍ}
    {c : L → LaurentSeries ℂ} (hc : ∀ l, IsPolarExpansion h (q l) (c l))
    (hq : ∀ l, (q l : ℂ) ∉ markedOrbit h)
    {φ : Option (L × B) → Module.Dual ℂ (vacuumModule hN m)} (hφ : ∀ i, φ i ∈ vacuaFibre hN m h)
    {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {w : List (RootFactor N)} {r : ℝ} (hr : 0 < r)
    {A B' : ℂ → Matrix (Fin N) (Fin N) ℂ} (hAB : IsGluingData h R w r A B')
    {C : Matrix (Fin N) (Fin N) ℂ} (hC : ∀ x, C * R x = R x * C) (htr : C.trace = 0)
    (h0 : C ≠ 0) :
    (Matrix.of fun i j => φ i (pointOperator hN m b c j (loopOrbitVector hN m w))).det = 0 := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨Y, Z, hY, hYq, hZtr, hZ, hYZ⟩ := exists_regular_conjugate hr hAB hC htr
  obtain ⟨κ, hκ⟩ := exists_matrixAction_loopOrbitVector hN m w hZ hZtr
  obtain ⟨l⟩ := ‹Nonempty L›
  set y : sl (Fin N) ℂ := slProjection (Y (q l)) with hy
  have hy0 : y ≠ 0 := fun hy' => h0 <| (hYq _ (hq l)).2 <| by
    have h1 := congrArg Subtype.val hy'
    change Y (q l) - (_ * (Y (q l)).trace) • 1 = 0 at h1
    rwa [(hYq _ (hq l)).1, mul_zero, zero_smul, sub_zero] at h1
  obtain ⟨x, hx⟩ : ∃ x : sl (Fin N) ℂ, ⁅x, y⁆ - κ • x ≠ 0 := by
    by_contra! hall
    have h1 := hall y
    rw [lie_self, zero_sub, neg_eq_zero, smul_eq_zero] at h1
    refine hy0 (eq_zero_of_forall_lie fun x => ?_)
    have h2 := hall x
    rwa [h1.resolve_right hy0, zero_smul, sub_zero] at h2
  obtain ⟨s, hs⟩ := apply_op_matrixAction (hN := hN) (m := m) (hc l) hY hYZ x
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun j => match j with
    | none => s
    | some p => if p.1 = l then b.repr (⁅x, y⁆ - κ • x) p.2 else 0, fun h1 => hx ?_, ?_⟩
  · refine b.repr.map_eq_zero_iff.1 (Finsupp.ext fun a => ?_)
    have h2 := congrFun h1 (some (l, a))
    dsimp only at h2
    rwa [if_pos rfl] at h2
  · ext i
    set u := loopOrbitVector hN m w
    have h1 := hs (φ i) (hφ i) u
    rw [hκ, map_smul, map_smul, smul_eq_mul] at h1
    have h2 : op (vacuumRep hN m) (c l) (⁅x, y⁆ - κ • x) u =
        ∑ a, b.repr (⁅x, y⁆ - κ • x) a • op (vacuumRep hN m) (c l) (b a) u := by
      conv_lhs => rw [← b.sum_repr (⁅x, y⁆ - κ • x)]
      simp only [op, TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul,
        LinearMap.sum_apply, LinearMap.smul_apply]
    have h3 : op (vacuumRep hN m) (c l) (⁅x, y⁆ - κ • x) u =
        op (vacuumRep hN m) (c l) ⁅x, y⁆ u - κ • op (vacuumRep hN m) (c l) x u := by
      simp only [op, TensorProduct.tmul_sub, TensorProduct.tmul_smul, map_sub, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply]
    have h4 : ∑ a, φ i (op (vacuumRep hN m) (c l) (b a) u) * b.repr (⁅x, y⁆ - κ • x) a =
        -(φ i u * s) := by
      refine Eq.trans ?_ ((congrArg (φ i) (h2.symm.trans h3)).trans ?_)
      · rw [map_sum]
        exact Finset.sum_congr rfl fun a _ => (mul_comm _ _).trans (map_smul (φ i) _ _).symm
      · rw [map_sub, map_smul, smul_eq_mul, h1]
        ring
    rw [Matrix.mulVec, dotProduct, Fintype.sum_option, Fintype.sum_prod_type,
      Finset.sum_eq_single l]
    · refine (congrArg (φ i u * s + ·) (Eq.trans ?_ h4)).trans (add_neg_cancel _)
      refine Finset.sum_congr rfl fun a _ => congrArg (_ * ·) (if_pos rfl)
    · exact fun l' _ hl' => Finset.sum_eq_zero fun a _ =>
        (congrArg (_ * ·) (if_neg hl')).trans (mul_zero _)
    · exact fun hl => absurd (Finset.mem_univ l) hl

/-- **The discriminant vanishes at reducible representations.** -/
theorem det_pointOperator_eq_zero_of_not_isIrreducible [Nonempty L] (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) (b : Module.Basis B ℂ (sl (Fin N) ℂ)) {q : L → ℍ}
    {c : L → LaurentSeries ℂ} (hc : ∀ l, IsPolarExpansion (mirrorMarking h) (q l) (c l))
    (hq : ∀ l, (q l : ℂ) ∉ markedOrbit (mirrorMarking h))
    {φ : Option (L × B) → Module.Dual ℂ (vacuumModule hN m)}
    (hφ : ∀ i, φ i ∈ vacuaFibre hN m (mirrorMarking h)) {ρ : Rep g N} {w : List (RootFactor N)}
    (hw : Glues h ρ w) (hρ : ρ.toModuli ∉ irreducibleModuli g N 0) :
    (Matrix.of fun i j => φ i (pointOperator hN m b c j (loopOrbitVector hN m w))).det = 0 := by
  obtain ⟨r, hr, A, B', hAB⟩ := exists_isGluingData hg hh hw
  have h1 : ¬ FlatConnection.IsIrreducible ρ.1 := fun h => hρ ⟨ρ, h, rfl⟩
  rw [FurtherTheory.Faithful.isIrreducible_iff (by omega)] at h1
  push Not at h1
  obtain ⟨C, hC, hC0⟩ := h1
  refine det_pointOperator_eq_zero b hc hq hφ hr hAB (C := C.1) (fun x => ?_) C.2.2
    fun h => hC0 (Subtype.ext h)
  have h2 := congrArg (fun Y => Y.1 * (ρ.1 (some x)).1) (hC (some x))
  rw [FurtherTheory.Faithful.coe_suAd, mul_assoc, FurtherTheory.Faithful.su_star_mul,
    mul_one] at h2
  exact h2.symm

end LaszloVacuum
