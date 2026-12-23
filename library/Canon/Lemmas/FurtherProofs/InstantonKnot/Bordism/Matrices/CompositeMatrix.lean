/-
The matrix of a composite.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.ExistsRegular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.ModelSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Order
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.FiniteZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.PairLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OtherCoordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndSigns

/-!
# The matrix of a composite

On a composite with a long neck the solutions are pairs of solutions on the parts whose limits on
the neck agree.  So its matrix is the product of those of the parts.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.eventually_entries_eq`: the numbers of solutions on
  composites with long necks.
* `FurtherProofs.InstantonKnot.Bordism.exists_isCount_of_isStretching`: **the numbers of solutions
  on a composite**, if the parts have regular data and the signs on long necks multiply.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

/-- Each part of a bordism has points on the later ends. -/
private theorem Model.exists_late_time_pos {ι κ κ' : Type} [Finite κ'] {N : ι → FloerSlice}
    {N' : κ → FloerSlice} {X : Bordism N N'} (m : X.Model) {K : κ' → SliceDatum (𝓡 3)} {ε : κ' → ℝ}
    {W : m.bundle.Ends K ε} (hW : W.time = m.ends.time) {a : ℝ} (ha : 0 ≤ a) (U : Set X.Space)
    (hU : IsClopen U) (hne : U.Nonempty) : ∃ y ∈ U, 0 < (W.late ha).time y :=
  (W.isShift_late ha).exists_time_pos (fun _ hU hne => hW ▸ m.exists_time_pos hU hne) U hU hne

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type} [Finite ι₁] [Finite ι₂] [Finite κ₁] [Finite κ₂] [Fintype η]
  [IsEmpty η'] {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice} {N₁' : κ₁ → FloerSlice}
  {N₂' : κ₂ → FloerSlice} {K : η → FloerSlice} {K' : η' → FloerSlice}
  {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')} {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)}
  {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')} {m₁ : L.Model} {m₂ : R.Model} {s : L.Space → ℝ}
  {s' : R.Space → ℝ} {ι : Type*} {l : Filter ι} {ρ : ι → ℝ} {m : ι → X.Model}
  {Y : ∀ i, LongNeck m₁.frame s m₂.frame s' (m i).frame (ρ i)} {P' : Family m₁.bundle Unit}
  {P'' : Family m₂.bundle Unit} {Q : ∀ i, Family (m i).bundle (Unit × Unit)} {a : ℝ} {ha : 0 ≤ a}
  (h : LongNeck.IsStretching l Y (m₁.leftEnds.late ha) (m₂.rightEnds.late ha)
    (fun i => (m i).outerEnds.late ha) P' P'' Q (fun _ _ => ()) (fun _ _ => ())
      fun _ _ _ => ((), ()))
  (hP' : P'.IsRegularOver m₁.ends (fun _ _ => ()) univ 0)
  (hP'' : P''.IsRegularOver m₂.ends (fun _ _ => ()) univ 0)

include h hP' in
omit [Finite ι₂] [Finite κ₂] in
private theorem isRegularOver_left :
    P'.IsRegularOver (m₁.leftEnds.late ha) (fun _ _ => ()) univ 0 :=
  (m₁.isReindexed_leftEnds.isRegularOver hP').of_withLimits h.isCylindrical_left fun x =>
    ⟨x, (m₁.leftEnds.isShift_late ha).withLimits_eq x⟩

include h hP'' in
omit [Finite ι₁] [Finite κ₁] in
private theorem isRegularOver_right :
    P''.IsRegularOver (m₂.rightEnds.late ha) (fun _ _ => ()) univ 0 :=
  (m₂.isReindexed_rightEnds.isRegularOver hP'').of_withLimits h.isCylindrical_right fun x =>
    ⟨x, (m₂.rightEnds.isShift_late ha).withLimits_eq x⟩

include h hP' hP'' in
/-- On long necks the data are regular. -/
private theorem eventually_isRegularOver
    (hQ : ∀ i, (Q i).IsCylindrical ((m i).outerEnds.late ha)) :
    ∀ᶠ i in l, (Q i).IsRegularOver (m i).ends (fun _ _ => ((), ())) univ 0 := by
  have h1 : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by simp
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have h3 : finrank ℝ Unit ≤ 6 := finrank_zero_of_subsingleton.trans_le (Nat.zero_le _)
  have h4 := h.eventually_isRegularOver (fun k => (K k).isMorse)
    (fun k => (Sum.elim N₁ N₁' k).isMorse) (fun k => (Sum.elim N₂ N₂' k).isMorse)
    (m₁.exists_late_time_pos rfl ha) (m₂.exists_late_time_pos rfl ha) h1 h1 h1 h2 h3 h3
    (isRegularOver_left h hP') (isRegularOver_right h hP'')
    (fun i => (m i).exists_late_time_pos rfl ha) hQ
  refine h4.mono fun i hi => ?_
  rw [univ_prod_univ] at hi
  have h5 := (m i).isReindexed_ends
  exact hi.of_withLimits (h5.isCylindrical ((hQ i).of_late ha)) fun x => ⟨h5.limits x,
    (h5.withLimits_eq (h5.heq_limits x)).trans
      (((m i).outerEnds.isShift_late ha).withLimits_eq _).symm⟩

variable {o₀ : ∀ N : FloerSlice, N.datum.Signs} {o' : ∀ x, P'.Signs (m₁.ends.withLimits x)}
  {o'' : ∀ x, P''.Signs (m₂.ends.withLimits x)} {o : ∀ i x, (Q i).Signs ((m i).ends.withLimits x)}
  {r r' r₁ r₁' r₂ r₂'} (ho' : IsCoherent o₀ r₁ r₁' P' o') (ho'' : IsCoherent o₀ r₂ r₂' P'' o'')
  (ho : ∀ i, IsCoherent o₀ r r' (Q i) (o i)) {χ : ι → ℤ}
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
  have h1 : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by simp
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have h3 : finrank ℝ Unit ≤ 6 := finrank_zero_of_subsingleton.trans_le (Nat.zero_le _)
  have h4 := isRegularOver_left h hP'
  have h5 := isRegularOver_right h hP''
  have h6 := m₁.exists_late_time_pos (W := m₁.leftEnds) rfl ha
  have h7 := m₂.exists_late_time_pos (W := m₂.rightEnds) rfl ha
  have h8 (i) := (m i).exists_late_time_pos (W := (m i).outerEnds) rfl ha
  filter_upwards [h.eventually_number_eq hK hN hN' h6 h7 h8 h4 h5
    (x := limits (fun i => x (.inl i)) fun k => y (.inl k))
    (y := limits (fun i => x (.inr i)) fun k => y (.inr k))
    (h.hasPairLimits hK hN hN' h6 h7 h1 h1 h1 h2 h3 h3 h4 h5 h8)
    (fun i => ((ho i).outerSigns ha).isInvariant)
    (fun x => h4.isCounted le_rfl (Sum.rec hK hN) h6 h1 h2 h3 ((ho'.leftSigns ha).isInvariant x))
    (fun x => h5.isCounted le_rfl (Sum.rec hK hN') h7 h1 h2 h3 ((ho''.rightSigns ha).isInvariant x))
    (χ := fun i u => χ i * τ _ _ (∑ k, (K k).degree (u k))) (hχ _ _)] with i hi
  have h9 := congrArg (Int.cast : ℤ → ℂ) hi.2.2
  have h10 : gluedSign Unit Unit Unit Unit = 1 := by
    rw [gluedSign, productSign_mul_self, finrank_zero_of_subsingleton, zero_mul, pow_zero, one_mul]
  rw [univ_prod_univ, h10, one_mul] at h9
  refine ((m i).number_outerSigns ha x y).symm.trans (h9.trans ?_)
  rw [← finsum_comp_equiv (Equiv.piCongrRight fun k => (K k).classEquiv).symm,
    finsum_eq_sum_of_fintype, Int.cast_mul, Int.cast_sum]
  refine congrArg₂ (· * ·) (Int.cast_natCast _) (Finset.sum_congr rfl fun s _ => ?_)
  rw [Int.cast_mul]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine (Int.cast_mul _ _).trans (congrArg (fun a : ℤ => (χ i : ℂ) * a) ?_)
    exact congr (congrArg₂ τ (degree_limits _ _) (degree_limits _ _)) (Finset.sum_congr rfl
      fun k _ => congrArg (K k).parity ((K k).classEquiv.apply_symm_apply (s k)))
  · rw [Int.cast_mul]
    exact congrArg₂ (· * ·) (m₁.number_leftSigns ha _ _ s) (m₂.number_rightSigns ha _ _ s)

/-- **The numbers of solutions on a composite** are the products of the numbers `b` and `b'` on its
parts, up to signs which depend on the degrees and a common factor.  For one neck the factor is
one. -/
theorem exists_isCount_of_isStretching [l.NeBot] (hr : Injective r) (hr' : Injective r')
    (hχ₀ : ∀ i, IsUnit (χ i)) (hτ₀ : ∀ p q t, IsUnit (τ p q t))
    (hQ : ∀ i, (Q i).IsCylindrical ((m i).outerEnds.late ha))
    (hs : ∀ i, ∃ R > 0, (Q i).IsSlicedAfter (m i).outerEnds 0 R)
    (hm : ∀ i, (Q i).metric ((), ()) = 1) {b : Entries (Sum.elim N₁ K') (Sum.elim N₁' K)}
    {b' : Entries (Sum.elim N₂ K) (Sum.elim N₂' K')}
    (hb : b = entries o' (P'.problem fun _ _ => ()) univ)
    (hb' : b' = entries o'' (P''.problem fun _ _ => ()) univ)
    {t : (ι₁ → ZMod 2) → (κ₁ → ZMod 2) → ZMod 2}
    (ht : ∀ (x : ∀ i, (N₁ i).Generator) (y : ∀ k, (N₁' k).Generator) (s : ∀ j, (K j).Generator),
      b (Sum.rec x isEmptyElim) (Sum.rec y s) ≠ 0 → ∑ j, degrees s j = t (degrees x) (degrees y)) :
    ∃ (n : ℕ) (σ : (ι₁ ⊕ ι₂ → ZMod 2) → (κ₁ ⊕ κ₂ → ZMod 2) → ℤˣ),
      n ≠ 0 ∧ (∀ [Unique η], n = 1) ∧ IsCount o₀ X r r' fun x y =>
        n * (σ (degrees x) (degrees y) : ℤ) * ∑ s : ∀ j, (K j).Generator,
          b (Sum.rec (fun i => x (.inl i)) isEmptyElim) (Sum.rec (fun k => y (.inl k)) s) *
            b' (Sum.rec (fun i => x (.inr i)) s) (Sum.rec (fun k => y (.inr k)) isEmptyElim) := by
  obtain ⟨i, hi, hn⟩ := ((eventually_isRegularOver h hP' hP'' hQ).and (eventually_all.2 fun x =>
    eventually_all.2 (eventually_entries_eq h hP' hP'' ho' ho'' ho hχ x))).exists
  let e : Unit ≃L[ℝ] Unit × Unit := (ContinuousLinearEquiv.prodUnique ℝ Unit Unit).symm
  have hu : IsUnit (basisSign e * basisSign e.symm) :=
    (IsUnit.of_mul_eq_one _ (basisSign_mul_self e)).mul
      (IsUnit.of_mul_eq_one _ (basisSign_mul_self e.symm))
  obtain ⟨q, hq, hs⟩ := hs i
  refine ⟨Nat.card ((η → ℤˣ) ⧸ (m₁.leftEnds.late ha).neckSigns (m₂.rightEnds.late ha)),
    fun p q => hu.unit * (hχ₀ i).unit *
      (hτ₀ (Sum.elim (fun i => p (.inl i)) fun k => q (.inl k))
        (Sum.elim (fun i => p (.inr i)) fun k => q (.inr k))
          (t (fun i => p (.inl i)) fun k => q (.inl k))).unit, Nat.card_pos.ne',
    QuaternionBundle.Ends.card_neckSigns _ _,
    hr, hr', m i, (Q i).comp e.contDiff, fun x => (o i x).change e, hm i,
    ⟨q, hq, ((m i).isReindexed_ends.isSlicedAfter hs).comp e.contDiff⟩,
    hi.change e e.symm ((m i).bundle.theory.isCondition_of_subsingleton fun _ _ => _),
    (ho i).change e, funext₂ fun x y => Eq.symm ?_⟩
  refine (congrArg Int.cast (((ho i).isInvariant _).number_change e e.symm
    ((m i).bundle.theory.isCondition_of_subsingleton fun (_ : Unit × Unit) _ => ((), ()))
      univ)).trans ((Int.cast_mul _ _).trans ((congrArg (_ * ·) (hn x y)).trans ?_))
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, hb, hb']
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h4 : b (Sum.rec (fun i => x (.inl i)) isEmptyElim) (Sum.rec (fun k => y (.inl k)) s) = 0
  · rw [hb] at h4
    rw [h4]
    simp
  · have h5 : ∑ j, degrees s j = t (fun i => degrees x (.inl i)) fun k => degrees y (.inl k) :=
      ht _ _ s h4
    rw [h5]
    push_cast [IsUnit.unit_spec]
    ring

end FurtherProofs.InstantonKnot.Bordism
