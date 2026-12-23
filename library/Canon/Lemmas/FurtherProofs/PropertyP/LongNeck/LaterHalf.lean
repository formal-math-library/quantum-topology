/-
Halves with a later start of the neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Counting
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CutHalf

/-!
# A later start of the neck

In a half of a twisted space the neck may start at any later time: what comes before belongs to the
half then.  A union of two halves along a long neck is also the union, along a shorter one, of the
halves with later starts.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.later L b`: the half whose neck starts later.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_later`: the union of the new halves.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x}
  {τ : M → ℝ} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- An end with a later start. -/
theorem IsProductEnd.exists_later [Nonempty N] (h : IsProductEnd G f e τ A j) (b : ℝ≥0) :
    ∃ n : OpenPartialHomeomorph (ℝ × N) M,
      IsProductEnd G f e (fun x => lateTime (τ x - b)) A n ∧
        ∀ t y, n (t, y) = j (t + 2 + b, y) := by
  have h1 := h.isProductPart.isCylinder.shift (-(b : ℝ))
  have h2 : (· - -(b : ℝ)) ⁻¹' Ioi 0 = Ioi (-(b : ℝ)) := by
    ext t
    simp [neg_lt_iff_pos_add]
  rw [h2] at h1
  obtain ⟨n, hn, hn'⟩ := (h1.late (by linarith [b.2])).exists_isProductPart isOpen_Ioi
    h.contMDiff_turn h.turn_mem
  exact ⟨n, hn.isProductEnd, fun t y => (congrFun hn' _).trans
    (congrArg (fun s => j (s, y)) (sub_neg_eq_add _ _))⟩

/-- The part before a later start of the end. -/
theorem IsNeckHalf.exists_later {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [MulAction G P]
    {ι : Type*} {e' : ι → (x : P) → TangentSpace I x} {e : ι → (x : M) → TangentSpace I x}
    {i : OpenPartialHomeomorph P M} {s : P → ℝ} {σ : M → ℝ} {T : ℝ}
    (h : IsNeckHalf G e' e i s σ T) (hs : Continuous s) {b T' : ℝ} (hT' : 0 < T')
    (hT : 2 * T' + 2 + b ≤ 2 * T) :
    ∃ i' : OpenPartialHomeomorph P M, IsNeckHalf G e' e i' (fun x => lateTime (s x - b))
      (fun x => lateNeckTime T' (σ x + (T - T' - 2 - b))) T' ∧ i'.source ⊆ i.source ∧
        ∀ x, i' x = i x := by
  have h1 : ∀ x, lateTime (s x - b) < 2 * T' ↔ s x < 2 * T' + 2 + b := fun x => by
    rw [lateTime_lt_iff (mul_pos two_pos hT')]
    constructor <;> intro h1 <;> linarith
  have h2 : i.source ∩ {x | s x < 2 * T' + 2 + b} = {x | s x < 2 * T' + 2 + b} := by
    rw [h.source_eq]
    exact inter_eq_right.2 fun x hx => lt_of_lt_of_le hx hT
  refine ⟨i.restrOpen {x | s x < 2 * T' + 2 + b} (isOpen_lt hs continuous_const),
    IsNeckHalf.late_neck (σ := fun x => σ x + (T - T' - 2 - b)) ⟨⟨?_, ?_, ?_⟩, ?_, ?_,
      fun x hx => ?_, fun g x hx => ?_⟩ hT', inter_subset_left, fun _ => rfl⟩
  · exact h.identification.contMDiffOn.mono inter_subset_left
  · exact h.identification.contMDiffOn_symm.mono inter_subset_left
  · exact fun x hx => h.identification.mfderiv_eq x hx.1
  · exact h2.trans (Set.ext fun x => (h1 x).symm)
  · have h3 : ∀ y, lateTime (σ y + (T - T' - 2 - b) + (T' + 2)) - T' < T' ↔
        σ y + T < 2 * T' + 2 + b := fun y => by
      rw [sub_lt_iff_lt_add, ← two_mul, lateTime_lt_iff (mul_pos two_pos hT')]
      constructor <;> intro h3 <;> linarith
    ext y
    refine Iff.trans ⟨fun hy => ?_, fun hy => ?_⟩ (h3 y).symm
    · have h4 := i.map_target hy.1
      rw [h.source_eq] at h4
      have h5 := h.apply_eq _ h4
      rw [i.right_inv hy.1] at h5
      linarith [show s (i.symm y) < 2 * T' + 2 + b from hy.2]
    · have h4 : y ∈ i.target := h.target_eq.superset (show σ y < T by linarith)
      have h5 := i.map_target h4
      rw [h.source_eq] at h5
      have h6 := h.apply_eq _ h5
      rw [i.right_inv h4] at h6
      exact ⟨h4, show s (i.symm y) < 2 * T' + 2 + b by linarith⟩
  · have h3 := (h1 x).1 hx
    show lateTime (σ (i x) + (T - T' - 2 - b) + (T' + 2)) - T' = lateTime (s x - b) - T'
    rw [h.apply_eq x (by linarith)]
    congr 2
    ring
  · exact h.map_smul g x (by linarith [(h1 x).1 hx])

end End

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N] [Nonempty N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- The half `L` with a later start of the neck. -/
abbrev later (L : TwistedHalf f A c) (b : ℝ≥0) : TwistedHalf f A c where
  toPiece := L.toPiece
  time := L.time
  card := L.card
  ends := L.ends
  neckTime x := lateTime (L.neckTime x - b)
  neck := (L.isProductEnd.exists_later b).choose
  complexField := L.complexField
  isProductEnd := (L.isProductEnd.exists_later b).choose_spec.1
  isNeckTimeFunction := by simpa [sub_eq_add_neg] using L.isNeckTimeFunction.late (-b) 0
  contMDiff_time := L.contMDiff_time
  time_smul := L.time_smul
  time_toFun := L.time_toFun
  exists_toFun_eq := L.exists_toFun_eq
  eq_of_toFun_eq := L.eq_of_toFun_eq
  time_eq_of_neckTime x hx := L.time_eq_of_neckTime x (by
    linarith [lateTime_pos_iff.1 hx, b.2])
  neckTime_eq_of_time x hx := by
    rw [L.neckTime_eq_of_time x hx, lateTime_of_nonpos (by linarith [b.2])]
  isCompact_le r := by
    refine (L.isCompact_le (|r| + 3 + b)).of_isClosed_subset
      ((isClosed_le L.contMDiff_time.continuous continuous_const).inter (isClosed_le
        (contDiff_lateTime.continuous.comp (L.isNeckTimeFunction.contMDiff.continuous.sub
          continuous_const)) continuous_const)) fun x hx => ?_
    have h1 := (lateTime_lt_iff (by positivity)).1 (hx.2.trans_lt ((le_abs_self r).trans_lt
      (lt_add_one _)))
    exact ⟨by linarith [hx.1, le_abs_self r, b.2], by linarith⟩
  contMDiff_complexField := L.contMDiff_complexField
  complexField_mul_self := L.complexField_mul_self
  complexField_smul := L.complexField_smul
  complexField_neck t y ht := by
    rw [(L.isProductEnd.exists_later b).choose_spec.2]
    exact L.complexField_neck _ y (by linarith [b.2])
  exists_bound := L.exists_bound
  exists_leftCommutator_eq_zero := L.exists_leftCommutator_eq_zero

theorem later_neck (L : TwistedHalf f A c) (b : ℝ≥0) (t : ℝ) (y : N) :
    (L.later b).neck (t, y) = L.neck (t + 2 + b, y) :=
  (L.isProductEnd.exists_later b).choose_spec.2 t y

/-- **The union of two halves** is also a union of the halves with later starts of the neck. -/
theorem IsUnion.exists_later {L : TwistedHalf f A c} {R : TwistedHalf f' A' c} {X : TwistedSpace}
    {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {T T' : ℝ}
    (h : L.IsUnion R X i k T) {b b' : ℝ≥0} (hT' : 1 ≤ T') (hT : 2 * T = 2 * T' + 4 + b + b') :
    ∃ (i' : OpenPartialHomeomorph L.toPiece X) (k' : OpenPartialHomeomorph R.toPiece X),
      (L.later b).IsUnion (R.later b') X i' k' T' ∧ (i'.source ⊆ i.source ∧ ∀ x, i' x = i x) ∧
        k'.source ⊆ k.source ∧ ∀ x, k' x = k x := by
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  obtain ⟨i', h1, hi, hi'⟩ := hσ.left.exists_later hσ.time_left.contMDiff.continuous (b := b)
    (T' := T') (by linarith) (by linarith [b'.2])
  obtain ⟨k', h2, hk, hk'⟩ := hσ.right.exists_later hσ.time_right.contMDiff.continuous (b := b')
    (T' := T') (by linarith) (by linarith [b.2])
  refine ⟨i', k', ⟨hT', ⟨fun x => lateNeckTime T' (σ x + (T - T' - 2 - b)), h1, ?_, ?_,
    (L.later b).isNeckTimeFunction, (R.later b').isNeckTimeFunction⟩, fun t y ht ht' => ?_,
    fun x hx => by rw [hi', h.complexField_left x (hi hx)], fun x hx => by
      rw [hk', h.complexField_right x (hk hx)]⟩, ⟨hi, hi'⟩, hk, hk'⟩
  · convert h2 using 2 with x
    rw [← lateNeckTime_neg]
    congr 1
    linarith
  · exact (hσ.time.comp_real (b := fun t => t + (T - T' - 2 - b)) (b' := fun _ => 1)
      (contDiff_id.add contDiff_const) (fun t => (hasDerivAt_id t).add_const _)
      fun _ => by simp).late_neck (by linarith)
  · rw [hi', hk', later_neck, later_neck, h.apply_neck _ y (by linarith [b.2])
      (by linarith [b'.2])]
    congr 3
    linarith

end TwistedHalf

end FurtherProofs.PropertyP
