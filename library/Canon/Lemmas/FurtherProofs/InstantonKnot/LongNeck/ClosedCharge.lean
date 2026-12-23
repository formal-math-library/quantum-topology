/-
The charge and the dimension over a closed four-manifold with a neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ConstantDimensions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.ClosedCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckIndices

/-!
# Charge and dimension of closed manifolds with a neck

Let all ends of two four-manifolds be joined in a long neck.  The charge and the index on the closed
manifold are determined by one connection on each half which does not depend on the time far out,
and by their slices.  So they do not change if a half is replaced by another one which has a
connection with the same slices, the same charge and the same index.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.hasDimension_eq_of_constant`: the index on a
  four-manifold with ends, at a connection which is constant far out.
* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.charge_eq_of_constant`: **the charge**.
* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.hasDimension_eq_of_constant`: **the index**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L] {T' : MetricFrame I₁ L 4} {F' : QuaternionBundle T'} {a : L → FormSpace}

section Half

variable {κ : Type*} [Fintype κ] {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- **The dimension at a connection which is constant far out.** -/
theorem QuaternionBundle.Ends.hasDimension_eq_of_constant (W : F'.Ends N ε) (hE₁ : finrank ℝ E₁ = 4)
    (hE' : finrank ℝ E' = 3) (hN : ∀ k, (N k).term.IsRegular) {P : Perturbation F'}
    (hP : (P.family Unit).IsAdapted W) (ha : F'.IsConnection a) {x : ∀ k, (N k).CriticalClass}
    {R : ℝ} (hx : ∀ k, (W.toEnd k).IsConstantAfter a (x k) R) {δ : ℝ} (hδ : ∀ k, (N k).HasGap δ)
    {d : ℤ} (hd : P.problem.HasDimension ((), a) d) :
    (d : ℝ) = 8 * F'.charge a + W.innerPart δ + ∑ k, ε k * (N k).limitPart δ (x k) := by
  obtain ⟨c₀, -, h₀, -⟩ := QuaternionBundle.Ends.exists_hasIndices hE₁ hE' W hN hP
    (Q := fun k => (N k).perturbation) fun k => ⟨0, fun i A _ t y _ => by
      rcases i with i | i <;> exact one_smul ℝ _⟩
  obtain ⟨d', hd', h1⟩ := h₀.exists_hasDimension_of_constant (f := fun _ _ => ()) hN hP
    (F'.theory.isCondition_of_subsingleton fun (_ : Unit) _ => ()) (l := ())
      (fun _ => Matrix.PosDef.one) ha hx
  rw [Ends.hasDimension_eq hd hd', h1, h₀.eq_innerPart_add hN hP hδ, add_sub_cancel_right,
    add_assoc]

variable {η : Type*} [Fintype η] {K : η → SliceDatum J} [IsEmpty κ] {σ : ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)} {α : ∀ k, {a // (K k).term.IsCritical a}}
  {c : ℝ} (ha : F'.IsConnection a)
  (haα : ∀ k t y, c < σ * t → a ((W'.endAt (.inl k)).map (t, y)) = liftForm ((α k).1 y))
include ha haα

/-- The charge of a connection on a half. -/
private theorem charge_sub_charge_zero : F'.charge a - F'.charge 0 =
    σ * ∑ k, (K k).bundle.chernSimonsDifference 0 (α k).1 := by
  have h := W'.isEndSystem.charge_sub_charge_eq_sum (Φ := W'.toEnd) (R := c)
    (a := fun _ => 0) (b := Sum.rec (fun k => (α k).1) isEmptyElim) isConnection_zero ha
    (fun _ => isConnection_zero) (Sum.rec (fun k => (α k).2.1) isEmptyElim)
    (fun _ _ _ _ => PiLp.ext (Fin.cases rfl fun _ => rfl)) (Sum.rec haα isEmptyElim)
  refine h.trans ((Fintype.sum_sum_type _).trans ?_)
  rw [Fintype.sum_empty (ι := κ), add_zero, Finset.mul_sum]
  rfl

/-- The dimension at a connection on a half. -/
private theorem hasDimension_sub_charge (hE₁ : finrank ℝ E₁ = 4) (hE' : finrank ℝ E' = 3)
    (hK : ∀ k, (K k).term.IsRegular) {P : Perturbation F'} (hP : (P.family Unit).IsAdapted W')
    {δ : ℝ} (hδ : ∀ k, (K k).HasGap δ) {d : ℤ} (hd : P.problem.HasDimension ((), a) d) :
    d - 8 * F'.charge a = W'.innerPart δ + σ * ∑ k, (K k).limitPart δ ⟦α k⟧ := by
  have h := W'.hasDimension_eq_of_constant hE₁ hE' (Sum.rec hK isEmptyElim) hP ha (R := c)
    (x := Sum.rec (fun k => ⟦α k⟧) isEmptyElim)
    (Sum.rec (fun k => ⟨α k, rfl, haα k⟩) isEmptyElim) (Sum.rec hδ isEmptyElim) hd
  rw [h, add_assoc, add_sub_cancel_left]
  refine congrArg (_ + ·) ((Fintype.sum_sum_type _).trans ?_)
  rw [Fintype.sum_empty (ι := κ), add_zero, Finset.mul_sum]
  rfl

end Half

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R]
  [T2Space R] {T'' : MetricFrame I₂ R 4} {F'' : QuaternionBundle T''} {s : L → ℝ} {s' : R → ℝ}
  {r : ℝ} {X : LongNeck T' s T'' s' T r} {η κ κ' : Type*} [Fintype η] [IsEmpty κ] [IsEmpty κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {b : R → FormSpace} {A : M → FormSpace}
  {α β : ∀ k, {a // (K k).term.IsCritical a}} {c : ℝ}

namespace LongNeck.JoinsEnds

variable (hX : X.JoinsEnds F W' W'') (hA : F.IsConnection A) (ha : F'.IsConnection a)
  (hb : F''.IsConnection b)
  (haα : ∀ k t y, c < t → a ((W'.endAt (.inl k)).map (t, y)) = liftForm ((α k).1 y))
  (hbβ : ∀ k t y, c < -t → b ((W''.endAt (.inl k)).map (t, y)) = liftForm ((β k).1 y))
include hX hA ha hb haα hbβ

/-- **The charge of a closed manifold** with a neck is given by connections on the halves. -/
theorem charge_eq_of_constant (W : F.Ends (Sum.elim N N') (Sum.elim ε ε')) :
    F.charge A = F'.charge a + F''.charge b + ∑ k, ((K k).bundle.chernSimonsDifference 0 (β k).1 -
      (K k).bundle.chernSimonsDifference 0 (α k).1) := by
  cases nonempty_fintype κ
  cases nonempty_fintype κ'
  have h1 := hX.charge_zero_eq_add W
  have h2 := charge_sub_charge_zero ha fun k t y ht => haα k t y (ht.trans_eq (one_mul t))
  have h3 := charge_sub_charge_zero hb fun k t y ht => hbβ k t y (ht.trans_eq (neg_one_mul t))
  rw [charge_eq_of_compactSpace hA isConnection_zero, Finset.sum_sub_distrib]
  linarith

/-- **The dimension of a closed manifold** with a neck is given by connections on the halves. -/
theorem hasDimension_eq_of_constant (hW : X.HasOuterEnds W' W'' W) (hE : finrank ℝ E = 4)
    (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hE' : finrank ℝ E' = 3)
    (hK : ∀ k, (K k).term.IsRegular) {P : Perturbation F} (hP : (P.family Unit).IsAdapted W)
    {P' : Perturbation F'} (hP' : (P'.family Unit).IsAdapted W') {P'' : Perturbation F''}
    (hP'' : (P''.family Unit).IsAdapted W'') {d d' d'' : ℤ}
    (hd : P.problem.HasDimension ((), A) d) (hd' : P'.problem.HasDimension ((), a) d')
    (hd'' : P''.problem.HasDimension ((), b) d'') :
    ∀ᶠ δ in 𝓝[>] 0, d - 8 * F.charge A = (d' - 8 * F'.charge a) + (d'' - 8 * F''.charge b) +
      ∑ k, ((K k).limitPart δ ⟦β k⟧ - (K k).limitPart δ ⟦α k⟧) := by
  cases nonempty_fintype κ
  cases nonempty_fintype κ'
  filter_upwards [eventually_all.2 fun k => (K k).eventually_hasGap] with δ hδ
  have h0 := hX.innerPart_eq_add hW hδ isEmptyElim isEmptyElim
  have h1 := hasDimension_sub_charge ha (fun k t y ht => haα k t y (ht.trans_eq (one_mul t)))
    hE₁ hE' hK hP' hδ hd'
  have h2 := hasDimension_sub_charge hb (fun k t y ht => hbβ k t y (ht.trans_eq (neg_one_mul t)))
    hE₂ hE' hK hP'' hδ hd''
  have h3 := W.hasDimension_eq_of_constant hE hE' isEmptyElim hP hA (x := isEmptyElim) (R := 0)
    isEmptyElim (δ := δ) isEmptyElim hd
  rw [Fintype.sum_empty] at h3
  rw [Finset.sum_sub_distrib]
  linarith

end LongNeck.JoinsEnds

end FurtherProofs.InstantonKnot
