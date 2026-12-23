/-
The matrix of a composite over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ExistsRegular
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ModelSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Order
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.RegularComposite
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.RegularCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FiniteZero
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.PairLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OtherCoordinates

/-!
# The matrix of a composite over orbifolds

On a composite with a long neck the solutions are pairs of solutions on the parts whose limits on
the neck agree.  So its matrix is the product of those of the parts.

## Main results

* `FurtherProofs.Orbifold.Bordism.eventually_entries_eq`: the numbers of solutions on composites
  with long necks.
* `FurtherProofs.Orbifold.Bordism.exists_isCount_of_isStretching`: **the numbers of solutions on a
  composite**, if the parts have regular data and the signs on long necks multiply.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter Manifold MeasureTheory Module
open FurtherProofs.InstantonKnot
  (ImaginaryForm Orientation basisSign basisSign_mul_self gluedSign productSign_mul_self)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type} [Finite ι₁] [Finite ι₂] [Finite κ₁] [Finite κ₂] [Fintype η]
  [IsEmpty η'] {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice} {N₁' : κ₁ → FloerSlice}
  {N₂' : κ₂ → FloerSlice} {K : η → FloerSlice} {K' : η' → FloerSlice}
  {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')} {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)}
  {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')} {m₁ : L.Model} {m₂ : R.Model} {s : L.Space → ℝ}
  {s' : R.Space → ℝ} {ι : Type} {l : Filter ι} {ρ : ι → ℝ} {m : ι → X.Model}
  {Y : ∀ i, LongNeck m₁.frame s m₂.frame s' (m i).frame (ρ i)} {P' : Family m₁.bundle Unit}
  {P'' : Family m₂.bundle Unit} {Q : ∀ i, Family (m i).bundle (Unit × Unit)} {a : ℝ} {ha : 0 ≤ a}
  (h : LongNeck.IsStretching l Y (m₁.leftEnds.late ha) (m₂.rightEnds.late ha)
    (fun i => (m i).outerEnds.late ha) P' P'' Q (fun _ _ => ()) (fun _ _ => ())
      fun _ _ _ => ((), ()))
  (hP' : P'.IsRegularOver m₁.ends (fun _ _ => ()) univ 0)
  (hP'' : P''.IsRegularOver m₂.ends (fun _ _ => ()) univ 0)
  [l.NeBot] {o' : ∀ x, P'.Signs (m₁.ends.withLimits x)}
  {o'' : ∀ x, P''.Signs (m₂.ends.withLimits x)} {o : ∀ i x, (Q i).Signs ((m i).ends.withLimits x)}
  {r r' r₁ r₁' r₂ r₂'} (ho' : IsCoherent r₁ r₁' P' o') (ho'' : IsCoherent r₂ r₂' P'' o'')
  (ho : ∀ i, IsCoherent r r' (Q i) (o i)) {χ : ι → ℤ}
  {τ : (ι₁ ⊕ κ₁ → ZMod 2) → (ι₂ ⊕ κ₂ → ZMod 2) → ZMod 2 → ℤ}
  (hχ : ∀ (x : ∀ k, (slice N₁ N₁' k).CriticalClass) (y : ∀ k, (slice N₂ N₂' k).CriticalClass)
    (l₁ l₂ : Unit)
    (B : ∀ k, {B // (Sum.elim (fun k => (K k).datum) (slice N₁ N₁') k).term.IsCritical B})
    (B' : ∀ k, {B // (Sum.elim (fun k => (K k).datum) (slice N₂ N₂') k).term.IsCritical B}),
    (∀ k, B (.inl k) = B' (.inl k)) →
    (∀ k, (⟦B (.inr k)⟧ : (slice N₁ N₁' k).CriticalClass) = x k) →
    (∀ k, (⟦B' (.inr k)⟧ : (slice N₂ N₂' k).CriticalClass) = y k) → ∃ U₁ ∈ 𝓝 l₁, ∃ U₂ ∈ 𝓝 l₂,
      Orientation.IsGlued l (fun i => (Y i).pieces (ImaginaryForm 4)
        (h.isGluedProblem i).left.isIdentification_imaginaryForms
        (h.isGluedProblem i).right.isIdentification_imaginaryForms)
        (fun i _ _ => χ i * τ (fun k => (Sum.elim N₁ N₁' k).degree (x k))
          (fun k => (Sum.elim N₂ N₂' k).degree (y k)) (∑ k, (K k).degree ⟦B (.inl k)⟧))
        (fun i => ((m i).outerEnds.late ha).nearSigns ((m i).outerSigns ha (o i)) (U₁ ×ˢ U₂)
          (LongNeck.outerLimits B B'))
        ((m₁.leftEnds.late ha).nearSigns (m₁.leftSigns ha o') U₁ B)
        ((m₂.rightEnds.late ha).nearSigns (m₂.rightSigns ha o'') U₂ B'))
  [DecidableEq η]

include h hχ hP' hP'' ho' ho'' ho

/-- **The numbers of solutions on composites with long necks** are sums over the generators on the
neck of products of the numbers on the parts.  The signs depend only on the degrees. -/
theorem eventually_entries_eq (x : ∀ i, (Sum.elim N₁ N₂ i).Generator)
    (y : ∀ k, (Sum.elim N₁' N₂' k).Generator) :
    ∀ᶠ i in l, entries (o i) ((Q i).problem fun _ _ => ((), ())) univ x y =
      Nat.card ((η → ℤˣ) ⧸ (m₁.leftEnds.late ha).neckSigns (m₂.rightEnds.late ha)) *
        ∑ s : ∀ k, (K k).Generator,
          χ i * τ (Sum.elim (fun i => degrees x (.inl i)) fun k => degrees y (.inl k))
            (Sum.elim (fun i => degrees x (.inr i)) fun k => degrees y (.inr k))
              (∑ k, degrees s k) *
            (entries o' (P'.problem fun _ _ => ()) univ (Sum.rec (fun i => x (.inl i)) isEmptyElim)
              (Sum.rec (fun k => y (.inl k)) s) *
            entries o'' (P''.problem fun _ _ => ()) univ (Sum.rec (fun i => x (.inr i)) s)
              (Sum.rec (fun k => y (.inr k)) isEmptyElim)) := by
  have hK (k : η) := (K k).isMorse
  have hN (k : ι₁ ⊕ κ₁) := (Sum.elim N₁ N₁' k).isMorse
  have hN' (k : ι₂ ⊕ κ₂) := (Sum.elim N₂ N₂' k).isMorse
  have h3 : finrank ℝ Unit < 4 := finrank_zero_of_subsingleton.trans_lt four_pos
  have h4 := isRegularOver_leftEnds h hP'
  have h5 := isRegularOver_rightEnds h hP''
  have h6 := m₁.exists_late_time_pos (W := m₁.leftEnds) rfl ha
  have h7 := m₂.exists_late_time_pos (W := m₂.rightEnds) rfl ha
  filter_upwards [h.eventually_number_eq hK hN hN' (fun U hU => h6 U (isClopenOnStrata hU))
    (fun U hU => h7 U (isClopenOnStrata hU)) (canBeJoined_of_isStretching h) h4 h5
    (x := limits (fun i => x (.inl i)) fun k => y (.inl k))
    (y := limits (fun i => x (.inr i)) fun k => y (.inr k))
    (h.hasPairLimits hK hN hN' L.isLocallyDouble.hasIndexStep R.isLocallyDouble.hasIndexStep
      h6 h7 h3 h3 h4 h5 (canBeJoined_of_isStretching h))
    (fun i => ((ho i).outerSigns ha).isInvariant)
    (fun x => h4.isCounted le_rfl (Sum.rec hK hN) L.isLocallyDouble.hasIndexStep h6 h3
      ((ho'.leftSigns ha).isInvariant x))
    (fun x => h5.isCounted le_rfl (Sum.rec hK hN') R.isLocallyDouble.hasIndexStep h7 h3
      ((ho''.rightSigns ha).isInvariant x))
    (χ := fun i u => χ i * τ _ _ (∑ k, (K k).degree (u k))) (hχ _ _)] with i hi
  have h9 := hi.2.2
  have h10 : gluedSign Unit Unit Unit Unit = 1 := by
    rw [gluedSign, productSign_mul_self, finrank_zero_of_subsingleton, zero_mul, pow_zero, one_mul]
  rw [univ_prod_univ, h10, one_mul] at h9
  refine ((m i).number_outerSigns ha x y).symm.trans (h9.trans ?_)
  refine congrArg (_ * ·) ((finsum_eq_sum_of_fintype (α := ∀ k, (K k).Generator) _).trans
    (Finset.sum_congr rfl fun s _ => congrArg₂ (· * ·) ?_ ?_))
  · refine congrArg (fun a : ℤ => χ i * a) ?_
    exact congr (congrArg₂ τ (degree_limits _ _) (degree_limits _ _)) rfl
  · exact congrArg₂ (· * ·) (m₁.number_leftSigns ha _ _ s) (m₂.number_rightSigns ha _ _ s)

/-- **The numbers of solutions on a composite** are sums of products of the numbers on its parts,
with the signs `τ` and a common factor.  For one neck the factor is a sign. -/
theorem exists_isCount_of_isStretching (hr : Injective r) (hr' : Injective r')
    (hχ₀ : ∀ i, IsUnit (χ i)) (hQ : ∀ i, (Q i).IsCylindrical ((m i).outerEnds.late ha))
    (hs : ∀ i, ∃ R > 0, (Q i).IsSlicedAfter (m i).outerEnds 0 R)
    (hm : ∀ i, (Q i).metric ((), ()) = 1) :
    ∃ (n : ℕ) (e : ℤˣ), n ≠ 0 ∧ (∀ [Unique η], n = 1) ∧ IsCount X r r' fun x y =>
      n * e * ∑ s : ∀ j, (K j).Generator,
        τ (Sum.elim (fun i => degrees x (.inl i)) fun k => degrees y (.inl k))
          (Sum.elim (fun i => degrees x (.inr i)) fun k => degrees y (.inr k)) (∑ j, degrees s j) *
        (entries o' (P'.problem fun _ _ => ()) univ (Sum.rec (fun i => x (.inl i)) isEmptyElim)
            (Sum.rec (fun k => y (.inl k)) s) *
          entries o'' (P''.problem fun _ _ => ()) univ (Sum.rec (fun i => x (.inr i)) s)
            (Sum.rec (fun k => y (.inr k)) isEmptyElim)) := by
  obtain ⟨i, hi, hn⟩ := ((eventually_isRegularOver h hP' hP'' (fun N => N.isMorse) four_pos
    hQ).and (eventually_all.2 fun x =>
      eventually_all.2 (eventually_entries_eq h hP' hP'' ho' ho'' ho hχ x))).exists
  let e : Unit ≃L[ℝ] Unit × Unit := (ContinuousLinearEquiv.prodUnique ℝ Unit Unit).symm
  have hu : IsUnit (basisSign e * basisSign e.symm) :=
    (IsUnit.of_mul_eq_one _ (basisSign_mul_self e)).mul
      (IsUnit.of_mul_eq_one _ (basisSign_mul_self e.symm))
  obtain ⟨q, hq, hs⟩ := hs i
  refine ⟨Nat.card ((η → ℤˣ) ⧸ (m₁.leftEnds.late ha).neckSigns (m₂.rightEnds.late ha)),
    hu.unit * (hχ₀ i).unit, Nat.card_pos.ne', QuaternionBundle.Ends.card_neckSigns _ _,
    hr, hr', m i, (Q i).comp e.contDiff, fun x => (o i x).change e, hm i,
    ⟨q, hq, ((m i).isReindexed_ends.isSlicedAfter hs).comp e.contDiff⟩,
    hi.change e e.symm ((m i).bundle.theory.isCondition_of_subsingleton fun _ _ => _),
    (ho i).change e, funext₂ fun x y => Eq.symm ?_⟩
  refine (((ho i).isInvariant _).number_change e e.symm
    ((m i).bundle.theory.isCondition_of_subsingleton fun (_ : Unit × Unit) _ => ((), ()))
      univ).trans ((congrArg (_ * ·) (hn x y)).trans ?_)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec]
  ring

end FurtherProofs.Orbifold.Bordism
