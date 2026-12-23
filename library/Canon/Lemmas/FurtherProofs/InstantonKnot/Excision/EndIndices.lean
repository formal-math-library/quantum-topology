/-
The indices of the linearised equation at connections with given limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.ConstantEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Constant
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Dimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.HessianFlow
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.EndCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends

/-!
# Indices, charges and limits

Over a four-manifold with cylindrical ends the index of the linearised equation at a connection
which is constant far out is eight times the charge plus a number which depends on the limits only.
If the limits change, this number changes by the numbers of the cylinders over the slices.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasIndices`: the numbers of a manifold.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_hasIndices`: the theorem.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The charges and the numbers `c x` give the indices of the linearised equation at connections
which are constant far out and have the limits `x`. -/
def QuaternionBundle.Ends.HasIndices (W : F.Ends N ε) (P : Perturbation F)
    (c : (∀ k, (N k).CriticalClass) → ℝ) : Prop :=
  ∀ ⦃x : ∀ k, (N k).CriticalClass⦄ ⦃A : M → FormSpace⦄ ⦃R : ℝ⦄ ⦃C : ℝ≥0⦄ (hA : F.IsConnection A)
    (hb : ∃ K, ∀ y, ‖A y‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C),
      (∀ k, (W.toEnd k).IsConstantAfter A (x k) R) →
        ((P.sliceDeriv hA hb hC 0).toLinearMap.index : ℝ) = 8 * F.charge A + c x

/-- The spectral flow of the Hessians between representatives of two critical classes, minus eight
times the difference of the values of the Chern-Simons function. -/
private def SliceDatum.excess (N : SliceDatum J) (s t : N.CriticalClass) : ℝ :=
  N.term.hessianFlow (Quotient.out s).2.1 (Quotient.out t).2.1 -
    8 * N.bundle.chernSimonsDifference (Quotient.out s).1 (Quotient.out t).1

namespace QuaternionBundle.Ends

variable (W : F.Ends N ε) {P Q : Perturbation F} {A B : M → FormSpace} {C D : ℝ≥0}
  {x y : ∀ k, (N k).CriticalClass}

/-- The numbers of two connections whose slices far out are the chosen representatives. -/
private theorem sub_eq_sum [Fintype κ] (hN : ∀ k, (N k).term.IsRegular)
    (hP : ∃ R, ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
    (hQ : ∃ R, ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R) (hA : F.IsConnection A)
    (hB : F.IsConnection B) (hA' : ∃ K, ∀ x, ‖A x‖ ≤ K) (hB' : ∃ K, ∀ x, ‖B x‖ ≤ K)
    (hC : F.imaginaryForms.IsEmbedded C) (hD : F.imaginaryForms.IsEmbedded D)
    (hAx : ∀ k t y, 1 < ε k * t →
      A ((W.toEnd k).toEnd.map (t, y)) = liftForm ((Quotient.out (x k)).1 y))
    (hBy : ∀ k t z, 1 < ε k * t →
      B ((W.toEnd k).toEnd.map (t, z)) = liftForm ((Quotient.out (y k)).1 z)) :
    ((Q.sliceDeriv hB hB' hD 0).toLinearMap.index - 8 * F.charge B : ℝ) -
        ((P.sliceDeriv hA hA' hC 0).toLinearMap.index - 8 * F.charge A) =
      ∑ k, ε k * (N k).excess (x k) (y k) := by
  obtain ⟨R, hP⟩ := hP
  obtain ⟨R', hQ⟩ := hQ
  have hR : 1 ≤ max 1 (max R R') := le_max_left _ _
  have hR' : max R R' ≤ max 1 (max R R') := le_max_right _ _
  have h1 := W.isEndSystem.index_sliceDeriv_sub_eq_sum (Φ := W.toEnd) (one_pos.trans_le hR)
    (fun k A hA t y ht => hP k A hA t y (((le_max_left _ _).trans hR').trans_lt ht))
    (fun k A hA t y ht => hQ k A hA t y (((le_max_right _ _).trans hR').trans_lt ht))
    hA hB hA' hB' hC hD
    (fun k => (Quotient.out (x k)).2.1) (fun k => (Quotient.out (y k)).2.1)
    (fun k t y ht => hAx k t y (hR.trans_lt ht)) (fun k t y ht => hBy k t y (hR.trans_lt ht))
    (fun k => hN k _ (Quotient.out (x k)).2) fun k => hN k _ (Quotient.out (y k)).2
  have h2 := W.isEndSystem.charge_sub_charge_eq_sum (Φ := W.toEnd) hA hB
    (fun k => (Quotient.out (x k)).2.1) (fun k => (Quotient.out (y k)).2.1) hAx hBy
  rw [sub_sub_sub_comm, ← mul_sub, h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have h3 (e a b : ℝ) : e * a - 8 * (e * b) = e * (a - 8 * b) := by ring
  exact Finset.sum_congr rfl fun k _ => h3 _ _ _

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] in
/-- There are connections whose slices far out are the chosen representatives. -/
private theorem exists_connection [Finite κ] (x : ∀ k, (N k).CriticalClass) :
    ∃ A, F.IsConnection A ∧ (∃ K, ∀ y, ‖A y‖ ≤ K) ∧ (∀ k t y, 1 < ε k * t →
      A ((W.toEnd k).toEnd.map (t, y)) = liftForm ((Quotient.out (x k)).1 y)) ∧
      ∀ k, (W.toEnd k).IsConstantAfter A (x k) 1 := by
  obtain ⟨A, hA, hAx⟩ := W.isEndSystem.exists_isConnection_map_eq (Φ := W.toEnd)
    fun k => (Quotient.out (x k)).2.1
  have h1 (k : κ) : (W.toEnd k).IsConstantAfter A (x k) 1 :=
    ⟨Quotient.out (x k), Quotient.out_eq (x k), hAx k⟩
  exact ⟨A, hA, W.exists_norm_le hA h1, hAx, h1⟩

/-- The forms of class `L²_1` are in `L⁴`. -/
private theorem exists_isEmbedded [Finite κ] (W : F.Ends N ε) :
    ∃ C, F.imaginaryForms.IsEmbedded C :=
  let ⟨_, h⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  ⟨_, F.imaginaryForms.isEmbedded h⟩

variable {W}

/-- The numbers of a manifold for different limits. -/
private theorem HasIndices.sub_eq_sum [Fintype κ] (hN : ∀ k, (N k).term.IsRegular)
    (hP : ∃ R, ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
    {c : (∀ k, (N k).CriticalClass) → ℝ} (h : W.HasIndices P c) (x y : ∀ k, (N k).CriticalClass) :
    c y - c x = ∑ k, ε k * (N k).excess (x k) (y k) := by
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  obtain ⟨A, hA, hA', hAx, hAx'⟩ := W.exists_connection x
  obtain ⟨B, hB, hB', hBy, hBy'⟩ := W.exists_connection y
  rw [← W.sub_eq_sum hN hP hP hA hB hA' hB' hC hC hAx hBy, h hA hA' hC hAx', h hB hB' hC hBy']
  ring

variable (W)

/-- The indices at connections with the same limits. -/
private theorem exists_hasIndices_aux [Finite κ] (hE : finrank ℝ E = 4)
    (hN : ∀ k, (N k).term.IsRegular) (hP : ∃ R, ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R) :
    ∃ c, W.HasIndices P c := by
  cases nonempty_fintype κ
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  choose A hA hA' hAx hAx' using W.exists_connection
  refine ⟨fun x => (P.sliceDeriv (hA x) (hA' x) hC 0).toLinearMap.index - 8 * F.charge (A x),
    fun x B R D hB hB' hD hBx => ?_⟩
  have h1 := W.index_sliceDeriv_sub hE hN hP (hA x) hB (hA' x) hB' hD (x := x) (R := max 1 R)
    (fun k => (hAx' x k).imp fun b hb => ⟨hb.1, fun t y ht =>
      hb.2 t y ((le_max_left _ _).trans_lt ht)⟩)
    fun k => (hBx k).imp fun b hb => ⟨hb.1, fun t y ht =>
      hb.2 t y ((le_max_right _ _).trans_lt ht)⟩
  have h2 := W.sub_eq_sum hN hP hP (hA x) (hA x) (hA' x) (hA' x) hC hC (hAx x) (hAx x)
  have h3 := W.sub_eq_sum hN hP hP (hA x) (hA x) (hA' x) (hA' x) hC hD (hAx x) (hAx x)
  linarith

end QuaternionBundle.Ends

namespace SliceDatum

variable (N : SliceDatum J) {Q : Perturbation N.bundle.cylinder}

/-- The sum over the ends of a cylinder. -/
private theorem sum_excess (s t s' t' : N.CriticalClass) :
    (∑ k : Fin 1 ⊕ Fin 1, Sum.elim (fun _ => (-1 : ℝ)) (fun _ => 1) k *
      excess (Sum.elim (fun _ => N) (fun _ => N) k) (limits s t k) (limits s' t' k)) =
      N.excess t t' - N.excess s s' := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
  show -1 * N.excess s s' + 1 * N.excess t t' = _
  ring

/-- The numbers of a constant connection. -/
private theorem index_constant (hN : N.term.IsRegular)
    (hQ : ∃ R, ∀ i, (N.cylinder.toEnd i).IsSliceTermAfter Q.toFun R) (s : N.CriticalClass)
    {C : ℝ≥0} (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C)
    (hA : N.bundle.cylinder.IsConnection (pathForm fun _ => (Quotient.out s).1))
    (hA' : ∃ K, ∀ p, ‖pathForm (fun _ => (Quotient.out s).1) p‖ ≤ K) :
    ((Q.sliceDeriv hA hA' hC 0).toLinearMap.index : ℝ) =
      8 * N.bundle.cylinder.charge (pathForm fun _ => (Quotient.out s).1) := by
  have h1 := N.cylinder.sub_eq_sum (fun k => by rcases k with k | k <;> exact hN)
    (P := N.perturbation) ⟨0, fun k A _ t y _ => by rcases k with k | k <;> exact one_smul ℝ _⟩ hQ
    hA hA hA' hA' hC hC (x := limits s s) (y := limits s s)
    (fun k t y _ => by rcases k with k | k <;> rfl) (fun k t y _ => by rcases k with k | k <;> rfl)
  obtain ⟨e, he⟩ := isInvertible_sliceDeriv (Quotient.out s).2.1 (hN _ (Quotient.out s).2) hA hA'
    (fun p => rfl) hC
  have h2 : (N.perturbation.sliceDeriv hA hA' hC 0).toLinearMap.index = 0 := by
    rw [← he]
    exact LinearEquiv.index_eq_zero (e := e.toLinearEquiv)
  obtain ⟨K, -, hK⟩ := (Quotient.out s).2.1.exists_energyDensity_pathForm_le
  rw [sum_excess, sub_self, h2, Int.cast_zero, zero_sub, sub_neg_eq_add, sub_add_cancel] at h1
  rw [h1, QuaternionBundle.charge, funext fun p => (hK p).1, integral_zero, mul_zero, mul_zero]

/-- The numbers of a cylinder. -/
private theorem exists_hasIndices (hE : finrank ℝ E' = 3) (hN : N.term.IsRegular)
    (hQ : ∃ R, ∀ i, (N.cylinder.toEnd i).IsSliceTermAfter Q.toFun R) :
    ∃ c : N.CriticalClass → N.CriticalClass → ℝ,
      (N.cylinder.HasIndices Q fun z => c (z (.inl 0)) (z (.inr 0))) ∧
      (∀ s t u, c s t + c t u = c s u) ∧ ∀ s t, c s t = N.excess s t - N.excess s s := by
  have hN' (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.IsRegular := by
    rcases k with k | k <;> exact hN
  obtain ⟨c, h⟩ := N.cylinder.exists_hasIndices_aux (by simp [hE]) hN' hQ
  obtain ⟨C, hC⟩ := N.cylinder.exists_isEmbedded
  have h1 (s t s' t' : N.CriticalClass) : c (limits s' t') - c (limits s t) =
      N.excess t t' - N.excess s s' :=
    (h.sub_eq_sum hN' hQ (limits s t) (limits s' t')).trans (N.sum_excess s t s' t')
  have h2 (s : N.CriticalClass) : c (limits s s) = 0 := by
    obtain ⟨hA, hA'⟩ := isField_constant (Quotient.out s).2.1
    have h3 := h hA hA' hC (x := limits s s) (R := 0) fun k => by
      rcases k with k | k <;> exact ⟨Quotient.out s, Quotient.out_eq s, fun t y _ => rfl⟩
    rwa [N.index_constant hN hQ s hC hA hA', left_eq_add] at h3
  refine ⟨fun s t => c (limits s t), fun z A R C hA hA' hC hz => (h hA hA' hC hz).trans ?_,
    fun s t u => ?_, fun s t => ?_⟩
  · refine congrArg (fun z => 8 * N.bundle.cylinder.charge A + c z) (funext fun k => ?_)
    rcases k with k | k <;> obtain rfl := Subsingleton.elim k 0 <;> rfl
  · linarith [h1 s t s u, h1 t t t u, h1 s t s t, h2 t]
  · linarith [h1 s s s t, h2 s]

end SliceDatum

/-- **Indices, charges and limits.** -/
theorem QuaternionBundle.Ends.exists_hasIndices [Finite κ] (hE : finrank ℝ E = 4)
    (hE' : finrank ℝ E' = 3) (W : F.Ends N ε) (hN : ∀ k, (N k).term.IsRegular) {P : Perturbation F}
    (hP : ∃ R, ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
    {Q : ∀ k, Perturbation (N k).bundle.cylinder}
    (hQ : ∀ k, ∃ R, ∀ i, ((N k).cylinder.toEnd i).IsSliceTermAfter (Q k).toFun R) :
    ∃ (c₀ : (∀ k, (N k).CriticalClass) → ℝ)
      (c : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ℝ),
      W.HasIndices P c₀ ∧
      (∀ k, (N k).cylinder.HasIndices (Q k) fun z => c k (z (.inl 0)) (z (.inr 0))) ∧
      (∀ k s t u, c k s t + c k t u = c k s u) ∧
      ∀ x y, c₀ y = c₀ x + ∑ᶠ k, if 0 < ε k then c k (x k) (y k) else c k (y k) (x k) := by
  cases nonempty_fintype κ
  obtain ⟨c₀, h₀⟩ := W.exists_hasIndices_aux hE hN hP
  choose c hc hca hcs using fun k => (N k).exists_hasIndices hE' (hN k) (hQ k)
  refine ⟨c₀, c, h₀, hc, hca, fun x y => ?_⟩
  have h1 := h₀.sub_eq_sum hN hP x y
  have h2 := h₀.sub_eq_sum hN hP x x
  have h3 (k : κ) : (if 0 < ε k then c k (x k) (y k) else c k (y k) (x k)) =
      ε k * (N k).excess (x k) (y k) - ε k * (N k).excess (x k) (x k) := by
    rw [← mul_sub, ← hcs]
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h
    · simp [h]
    · have h4 := hca k (x k) (y k) (x k)
      have h5 := hca k (x k) (x k) (x k)
      rw [if_neg (by norm_num [h]), h]
      linarith
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun k _ => h3 k, Finset.sum_sub_distrib]
  linarith

end FurtherProofs.InstantonKnot
