/-
The slicing of a manifold with a long neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfForms
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Perturbation

/-!
# Slicings of unions

Slicings of the halves of a manifold with a long neck are parts of a slicing of the manifold.  A
perturbation which on both halves depends on the connection along the slices does so on the
manifold.

## Main results

* `FurtherProofs.PropertyP.IsLongNeck.exists_slicing`: the slicing.
* `FurtherProofs.PropertyP.IsLongNeck.exists_isSlicedBy`: perturbations along the slices.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L]
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R]
  {G : Type*} [Group G] [MulAction G M] [MulAction G L] [MulAction G R]
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : L) → TangentSpace I x}
  {e'' : Fin 4 → (x : R) → TangentSpace I x} {i : OpenPartialHomeomorph L M}
  {k : OpenPartialHomeomorph R M} {s : L → ℝ} {s' : R → ℝ} {σ : M → ℝ} {T : ℝ} {τ₁ : L → ℝ}
  {τ₂ : R → ℝ}

/-- Functions are bounded on the compact parts of a half. -/
theorem IsNeckHalf.exists_le (h : IsNeckHalf G e' e i s σ T) (hs : Continuous s) (hT : 0 < T)
    {τ : M → ℝ} (hτ : Continuous τ) (hL : ∀ r, IsCompact {x | τ₁ x ≤ r ∧ s x ≤ r}) (r : ℝ) :
    ∃ r', ∀ x, τ₁ x ≤ r → s x ≤ T → τ (i x) ≤ r' := by
  have h1 : IsCompact ({x | τ₁ x ≤ max r T ∧ s x ≤ max r T} ∩ {x | s x ≤ T}) :=
    (hL _).inter_right (isClosed_le hs continuous_const)
  obtain ⟨r', hr'⟩ := h1.bddAbove_image (f := fun x => τ (i x))
    (hτ.comp_continuousOn (i.continuousOn.mono fun x hx => by
      have h2 : s x ≤ T := hx.2
      rw [h.source_eq]
      show s x < 2 * T
      linarith))
  exact ⟨r', fun x hx hxT => hr' ⟨x, ⟨⟨hx.trans (le_max_left _ _), hxT.trans (le_max_right _ _)⟩,
    hxT⟩, rfl⟩⟩

/-- Every point lies before the middle of the neck on one of the halves. -/
theorem IsLongNeck.exists_apply_eq (h : IsLongNeck G e' e'' e i k s s' σ T) (hT : 0 < T) (z : M) :
    (∃ x ∈ i.source, s x ≤ T ∧ i x = z) ∨ ∃ x ∈ k.source, s' x ≤ T ∧ k x = z := by
  rcases le_total (σ z) 0 with h1 | h1
  · have h2 : z ∈ i.target := by
      rw [h.left.target_eq]
      show σ z < T
      linarith
    have h3 : s (i.symm z) < 2 * T := h.left.source_eq.subset (i.map_target h2)
    have h4 := h.left.apply_eq _ h3
    rw [i.right_inv h2] at h4
    exact Or.inl ⟨_, i.map_target h2, by linarith, i.right_inv h2⟩
  · have h2 : z ∈ k.target := by
      rw [h.right.target_eq]
      show -σ z < T
      linarith
    have h3 : s' (k.symm z) < 2 * T := h.right.source_eq.subset (k.map_target h2)
    have h4 := h.right.apply_eq _ h3
    rw [k.right_inv h2] at h4
    exact Or.inr ⟨_, k.map_target h2, by linarith, k.right_inv h2⟩

variable [IsManifold I ∞ M] [IsManifold I ∞ L] [IsManifold I ∞ R] {he : IsLocalFrameOn I E ∞ e univ}
  {he' : IsLocalFrameOn I E ∞ e' univ} {he'' : IsLocalFrameOn I E ∞ e'' univ}
  {N : Type*} {Φ : ℝ × N → L} {Ψ : ℝ × N → R} {r₁ r₂ : ℝ} {S₁ : Slicing G he' τ₁ r₁}
  {S₂ : Slicing G he'' τ₂ r₂} {n₁ : N → S₁.index} {n₂ : N → S₂.index}

section Half

variable (h : IsNeckHalf G e' e i s σ T) (hs : IsNeckTimeFunction G e' s) (hT : 2 ≤ T)
include h hs hT

omit [IsManifold I ∞ M] in
/-- Functions which are constant on the slices, carried to a half. -/
theorem Slicing.IsEnd.isSliceFunction_toHalf (h₁ : S₁.IsEnd s Φ n₁) (hΦ : IsNeckEnd s Φ)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφG : ∀ (g : G) x, φ (g • x) = φ x)
    (hφS : ∀ l, ∀ x ∈ S₁.neck l ∩ i.source, ∀ y ∈ S₁.neck l ∩ i.source,
      S₁.time l x = S₁.time l y → φ (i x) = φ (i y)) :
    IsSliceFunction I G S₁.time S₁.neck (toHalf i s T φ) where
  contMDiff := h.contMDiff_toHalf hs hT hφ
  smul g x := by
    rcases lt_or_ge (s x) (2 * T) with hx | hx
    · rw [toHalf, toHalf, hs.smul, h.map_smul g x hx, hφG]
    · rw [toHalf, toHalf, hs.smul, halfCut_eq_zero (by linarith), zero_smul, zero_smul]
  eq_of_mem l x y hx hy hxy := by
    have h0 : ∀ {x y}, x ∈ S₁.neck l → y ∈ S₁.neck l → S₁.time l x = S₁.time l y → 0 < s x →
        s y = s x := fun {x y} hx hy hxy h1 => by
      obtain ⟨v, -, rfl, h2⟩ := h₁.exists_eq hΦ hx h1
      obtain ⟨-, -, -, h3⟩ := h₁.exists_eq hΦ hy (h₁.pos v hy (by rwa [← hxy, h2]))
      rw [← h3, ← hxy, h2]
    have h1 : halfCut (s x - T) = halfCut (s y - T) := by
      rcases lt_or_ge 0 (s x) with h2 | h2
      · rw [h0 hx hy hxy h2]
      rcases lt_or_ge 0 (s y) with h3 | h3
      · rw [h0 hy hx hxy.symm h3]
      · rw [halfCut_eq_one (by linarith), halfCut_eq_one (by linarith)]
    by_cases h2 : x ∈ i.source ∧ y ∈ i.source
    · rw [toHalf, toHalf, h1, hφS l x ⟨hx, h2.1⟩ y ⟨hy, h2.2⟩ hxy]
    · have h3 : halfCut (s x - T) = 0 := by
        rw [h.source_eq, not_and_or] at h2
        rcases h2 with h2 | h2
        · replace h2 : ¬s x < 2 * T := h2
          exact halfCut_eq_zero (by linarith)
        · replace h2 : ¬s y < 2 * T := h2
          rw [h1]
          exact halfCut_eq_zero (by linarith)
      rw [toHalf, toHalf, ← h1, h3, zero_smul, zero_smul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace L] [BorelSpace L] {q : G → ℍ[ℝ]}
  {P : Perturbation (I := I) e q} {P₁ : Perturbation (I := I) e' q}
  (hc : P₁.IsCarriedBy P (fun x => max 0 (s x)) i) {A a : Fin 4 → M → ℍ[ℝ]}
  (hA : IsConnection I q A) (ha : IsConnection I q a) {x : L} (hx : s x ≤ T)
include hc hA ha hx

/-- The derivative of a perturbation on the half. -/
theorem Perturbation.IsCarriedBy.deriv_eq_toHalf (m : Fin 3) : P.deriv A a m (i x) =
    P₁.deriv (fun l => toHalf i s T (A l)) (fun l => toHalf i s T (a l)) m x := by
  have h1 : ∀ y, max 0 (s y) = max 0 (s x) → s y ≤ T + 1 := fun y hy =>
    (le_max_right 0 (s y)).trans (hy.trans_le (max_le (by linarith) (by linarith)))
  refine hc.deriv_eq m hA ha (h.isConnection_toHalf hs hT hA) (h.isConnection_toHalf hs hT ha) ?_
    (fun y hy l => (toHalf_eq (h1 y hy)).symm) fun y hy l => (toHalf_eq (h1 y hy)).symm
  rw [h.source_eq]
  show s x < 2 * T
  linarith

/-- The derivative in the direction of a form which vanishes on the rest of the half. -/
theorem Perturbation.IsCarriedBy.deriv_eq_zero (hP : P₁.IsSliced S₁.free S₁.time S₁.neck)
    (h0 : ∀ l, ∀ y ∉ S₁.free, s y ≤ T + 3 / 2 → a l (i y) = 0) (m : Fin 3) :
    P.deriv A a m (i x) = 0 := by
  rw [hc.deriv_eq_toHalf h hs hT hA ha hx, hP.deriv_eq_zero (h.isConnection_toHalf hs hT hA)
    (h.isConnection_toHalf hs hT ha) fun l y hy => ?_]
  · rfl
  · rcases le_or_gt (s y) (T + 3 / 2) with h1 | h1
    · rw [toHalf, h0 l y hy h1, smul_zero]
    · rw [toHalf, halfCut_eq_zero (by linarith), zero_smul]

/-- The derivative commutes with functions which are constant on the slices of the half. -/
theorem Perturbation.IsCarriedBy.deriv_smul (h₁ : S₁.IsEnd s Φ n₁) (hΦ : IsNeckEnd s Φ)
    (hP : P₁.IsSliced S₁.free S₁.time S₁.neck)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφG : ∀ (g : G) x, φ (g • x) = φ x)
    (hφS : ∀ l, ∀ x ∈ S₁.neck l ∩ i.source, ∀ y ∈ S₁.neck l ∩ i.source,
      S₁.time l x = S₁.time l y → φ (i x) = φ (i y)) (m : Fin 3) :
    P.deriv A (fun l z => φ z • a l z) m (i x) = φ (i x) • P.deriv A a m (i x) := by
  have h1 : ∀ y, max 0 (s y) = max 0 (s x) → s y ≤ T + 1 := fun y hy =>
    (le_max_right 0 (s y)).trans (hy.trans_le (max_le (by linarith) (by linarith)))
  have h2 := h₁.isSliceFunction_toHalf h hs hT hΦ hφ hφG hφS
  have h3 := h.isConnection_toHalf hs hT hA
  have h4 := h.isConnection_toHalf hs hT ha
  have h5 : x ∈ i.source := by
    rw [h.source_eq]
    show s x < 2 * T
    linarith
  rw [hc.deriv_eq_toHalf h hs hT hA ha hx, ← toHalf_eq (f := φ) (h1 x rfl),
    hc.deriv_eq m hA (ha.fun_smul hφ hφG) h3 (h4.fun_smul h2.contMDiff h2.smul) h5
      (fun y hy l => (toHalf_eq (h1 y hy)).symm)
      fun y hy l => by rw [toHalf_eq (h1 y hy), toHalf_eq (h1 y hy)],
    hP.deriv_smul h3 h4 h2]

end Half

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [T2Space L] [SigmaCompactSpace L]
  [T2Space R] [SigmaCompactSpace R]

/-- **The slicing of a union.** -/
theorem IsLongNeck.exists_slicing (h : IsLongNeck G e' e'' e i k s s' σ T) (hT : 1 ≤ T)
    (hΦ : IsNeckEnd s Φ) (hΨ : IsNeckEnd s' Ψ)
    (hik : ∀ t y, 0 < t → t < 2 * T → i (Φ (t, y)) = k (Ψ (2 * T - t, y)))
    (h₁ : S₁.IsEnd s Φ n₁) (h₂ : S₂.IsEnd s' Ψ n₂) {τ : M → ℝ} (hτ : Continuous τ)
    (hL : ∀ r, IsCompact {x | τ₁ x ≤ r ∧ s x ≤ r}) (hR : ∀ r, IsCompact {x | τ₂ x ≤ r ∧ s' x ≤ r}) :
    ∃ (r : ℝ) (S : Slicing G he τ r),
      (∀ x, s x ≤ T → r < τ (i x) → r₁ < τ₁ x) ∧ (∀ x, s' x ≤ T → r < τ (k x) → r₂ < τ₂ x) ∧
      S.free = i '' (S₁.free ∩ {x | s x < 1}) ∪ k '' (S₂.free ∩ {x | s' x < 1}) ∧
      ∀ φ, IsSliceFunction I G S.time S.neck φ →
        (∀ l, ∀ x ∈ S₁.neck l ∩ i.source, ∀ y ∈ S₁.neck l ∩ i.source,
          S₁.time l x = S₁.time l y → φ (i x) = φ (i y)) ∧
        ∀ l, ∀ x ∈ S₂.neck l ∩ k.source, ∀ y ∈ S₂.neck l ∩ k.source,
          S₂.time l x = S₂.time l y → φ (k x) = φ (k y) := by
  have hT0 : 0 < T := by linarith
  have hki : ∀ t y, 0 < t → t < 2 * T → k (Ψ (t, y)) = i (Φ (2 * T - t, y)) := fun t y h5 h6 => by
    rw [hik _ y (by linarith) (by linarith), sub_sub_cancel]
  obtain ⟨c, hc⟩ := h.left.exists_le h.time_left.contMDiff.continuous hT0 hτ hL r₁
  obtain ⟨d, hd⟩ := h.right.exists_le h.time_right.contMDiff.continuous hT0 hτ hR r₂
  have hcL : ∀ x, s x ≤ T → max c d < τ (i x) → r₁ < τ₁ x := fun x hx hx' =>
    not_le.1 fun h3 => ((hc x h3 hx).trans (le_max_left c d)).not_gt hx'
  have hdR : ∀ x, s' x ≤ T → max c d < τ (k x) → r₂ < τ₂ x := fun x hx hx' =>
    not_le.1 fun h3 => ((hd x h3 hx).trans (le_max_right c d)).not_gt hx'
  choose y hy using fun l : range n₁ => l.2
  -- the necks on both halves
  set ν := {l // l ∉ range n₁} ⊕ {m // m ∉ range n₂} ⊕ range n₁
  set A : ν → Set M := Sum.elim (fun l => i '' S₁.neck l) (Sum.elim (fun m => k '' S₂.neck m)
    fun l => i '' (S₁.neck (n₁ (y l)) ∩ i.source) ∪ k '' (S₂.neck (n₂ (y l)) ∩ k.source))
  set a : ν → Option S₁.index :=
    Sum.elim (fun l => some l) (Sum.elim (fun _ => none) fun l => some l)
  set b : ν → Option S₂.index :=
    Sum.elim (fun _ => none) (Sum.elim (fun l => some l) fun l => some (n₂ (y l)))
  have ha : ∀ p, ∀ x ∈ i.source, i x ∈ A p ↔ ∃ l ∈ a p, x ∈ S₁.neck l := by
    rintro (l | l | l) x hx
    · exact ⟨fun ⟨v, hv, hvx⟩ =>
        ⟨l, rfl, i.injOn (h.left.neck_subset hT0 hΦ h₁ l.2 hv) hx hvx ▸ hv⟩,
        fun ⟨l', hl', h3⟩ => ⟨x, (Option.some.inj hl') ▸ h3, rfl⟩⟩
    · refine ⟨fun ⟨w, hw, hwx⟩ => ?_, fun ⟨l', hl', _⟩ => (Option.some_ne_none _ hl'.symm).elim⟩
      exact ((h.exists_eq_of_apply_eq hΦ hΨ hik hx (h.right.neck_subset hT0 hΨ h₂ l.2 hw)
        hwx.symm).2.1.not_ge (h₂.le_zero hΨ l.2 hw)).elim
    · refine (h.apply_mem_union_iff hΦ hΨ hik hT0 h₁ h₂ hx).trans ?_
      rw [hy]
      exact ⟨fun h3 => ⟨_, rfl, h3⟩, fun ⟨l', hl', h3⟩ => (Option.some.inj hl') ▸ h3⟩
  have hb : ∀ p, ∀ x ∈ k.source, k x ∈ A p ↔ ∃ l ∈ b p, x ∈ S₂.neck l := by
    rintro (l | l | l) x hx
    · refine ⟨fun ⟨w, hw, hwx⟩ => ?_, fun ⟨l', hl', _⟩ => (Option.some_ne_none _ hl'.symm).elim⟩
      exact ((h.exists_eq_of_apply_eq hΦ hΨ hik (h.left.neck_subset hT0 hΦ h₁ l.2 hw) hx
        hwx).1.not_ge (h₁.le_zero hΦ l.2 hw)).elim
    · exact ⟨fun ⟨v, hv, hvx⟩ =>
        ⟨l, rfl, k.injOn (h.right.neck_subset hT0 hΨ h₂ l.2 hv) hx hvx ▸ hv⟩,
        fun ⟨l', hl', h3⟩ => ⟨x, (Option.some.inj hl') ▸ h3, rfl⟩⟩
    · refine Iff.trans ?_ ((h.symm.apply_mem_union_iff hΨ hΦ hki hT0 h₂ h₁ (y := y l) hx).trans ?_)
      · exact iff_of_eq (congrArg (k x ∈ ·) (union_comm _ _))
      · exact ⟨fun h3 => ⟨_, rfl, h3⟩, fun ⟨l', hl', h3⟩ => (Option.some.inj hl') ▸ h3⟩
  have ha' : ∀ p p' l, l ∈ a p → l ∈ a p' → p = p' := by
    rintro (l | l | l) (l' | l' | l') m h3 h4
    all_goals first
      | exact (Option.some_ne_none _ h3.symm).elim
      | exact (Option.some_ne_none _ h4.symm).elim
      | skip
    · exact congrArg Sum.inl (Subtype.ext (Option.some.inj (h3.trans h4.symm)))
    · exact (l.2 ((Option.some.inj (h3.trans h4.symm)) ▸ l'.2)).elim
    · exact (l'.2 ((Option.some.inj (h4.trans h3.symm)) ▸ l.2)).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (Option.some.inj (h3.trans h4.symm)))
  have hb' : ∀ p p' l, l ∈ b p → l ∈ b p' → p = p' := by
    rintro (l | l | l) (l' | l' | l') m h3 h4
    all_goals first
      | exact (Option.some_ne_none _ h3.symm).elim
      | exact (Option.some_ne_none _ h4.symm).elim
      | skip
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (Option.some.inj (h3.trans h4.symm)))
    · exact (l.2 ⟨_, (Option.some.inj (h3.trans h4.symm)).symm⟩).elim
    · exact (l'.2 ⟨_, (Option.some.inj (h4.trans h3.symm)).symm⟩).elim
    · refine congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext ?_)
      rw [← hy l, ← hy l']
      exact h.symm.neck_eq_of_neck_eq hΨ hΦ hki hT0 h₂ h₁ (Option.some.inj (h3.trans h4.symm))
  have ha'' : ∀ l, ∃ p, l ∈ a p := fun l => by
    by_cases hl : l ∈ range n₁
    exacts [⟨.inr (.inr ⟨l, hl⟩), rfl⟩, ⟨.inl ⟨l, hl⟩, rfl⟩]
  have hb'' : ∀ l, ∃ p, l ∈ b p := fun l => by
    by_cases hl : l ∈ range n₂
    · obtain ⟨z, rfl⟩ := hl
      refine ⟨.inr (.inr ⟨n₁ z, mem_range_self z⟩), congrArg some ?_⟩
      exact h.neck_eq_of_neck_eq hΦ hΨ hik hT0 h₁ h₂ (hy ⟨n₁ z, mem_range_self z⟩)
    · exact ⟨.inr (.inl ⟨l, hl⟩), rfl⟩
  -- the times
  set θ : ν → M → ℝ := Sum.elim (fun l z => S₁.time l (i.symm z))
    (Sum.elim (fun l z => S₂.time l (k.symm z)) fun l =>
      neckGlue i k σ (fun x => S₁.time (n₁ (y l)) x - T) fun w => T - S₂.time (n₂ (y l)) w)
  set B : ν → Set ℝ := Sum.elim (fun l => S₁.times l) (Sum.elim (fun l => S₂.times l) fun l =>
    {t | t + T ∈ S₁.times (n₁ (y l)) ∩ Iio (2 * T)} ∪
      {t | T - t ∈ S₂.times (n₂ (y l)) ∩ Iio (2 * T)})
  have hθa : ∀ p l, l ∈ a p → ∃ c : ℝ, ∀ x ∈ S₁.neck l ∩ i.source,
      θ p (i x) = S₁.time l x + c := by
    rintro (l | l | l) m hm
    · obtain rfl := Option.some.inj hm
      exact ⟨0, fun x hx => (congrArg (S₁.time l) (i.left_inv hx.2)).trans (add_zero _).symm⟩
    · exact (Option.some_ne_none _ hm.symm).elim
    · obtain rfl := (hy l).trans (Option.some.inj hm)
      exact ⟨-T, fun x hx => ((h.neckGlue_time hΦ hΨ hik hT0 h₁ h₂ (y l)).1 x hx).trans
        (sub_eq_add_neg _ _)⟩
  have hθb : ∀ p l, l ∈ b p → ∃ ε c : ℝ, ∀ x ∈ S₂.neck l ∩ k.source,
      θ p (k x) = ε * S₂.time l x + c := by
    rintro (l | l | l) m hm
    · exact (Option.some_ne_none _ hm.symm).elim
    · obtain rfl := Option.some.inj hm
      exact ⟨1, 0, fun x hx => (congrArg (S₂.time l) (k.left_inv hx.2)).trans (by ring)⟩
    · obtain rfl := Option.some.inj hm
      exact ⟨-1, T, fun x hx => ((h.neckGlue_time hΦ hΨ hik hT0 h₁ h₂ (y l)).2 x hx).trans
        (by ring)⟩
  have hiG := fun (g : G) x => h.left.smul_mem_source h.time_left g (x := x)
  have hkG := fun (g : G) x => h.right.smul_mem_source h.time_right g (x := x)
  have hAG : ∀ p (g : G), ∀ z ∈ A p, g • z ∈ A p ∧ θ p (g • z) = θ p z := by
    intro p g z hz
    rcases h.exists_apply_eq hT0 z with ⟨x, hx, -, rfl⟩ | ⟨x, hx, -, rfl⟩
    · obtain ⟨l, hl, hxl⟩ := (ha p x hx).1 hz
      obtain ⟨c', hc'⟩ := hθa p l hl
      obtain ⟨h3, h4⟩ := hiG g x hx
      have h5 := S₁.isNeckSystem.smul_mem_neck l g x hxl
      rw [← h4, hc' _ ⟨h5, h3⟩, hc' x ⟨hxl, hx⟩, S₁.time_smul l g x hxl]
      exact ⟨(ha p _ h3).2 ⟨l, hl, h5⟩, rfl⟩
    · obtain ⟨l, hl, hxl⟩ := (hb p x hx).1 hz
      obtain ⟨ε, c', hc'⟩ := hθb p l hl
      obtain ⟨h3, h4⟩ := hkG g x hx
      have h5 := S₂.isNeckSystem.smul_mem_neck l g x hxl
      rw [← h4, hc' _ ⟨h5, h3⟩, hc' x ⟨hxl, hx⟩, S₂.time_smul l g x hxl]
      exact ⟨(hb p _ h3).2 ⟨l, hl, h5⟩, rfl⟩
  set Ω : Set M := i '' (S₁.free ∩ {x | s x < 1}) ∪ k '' (S₂.free ∩ {x | s' x < 1})
  have hi1 : S₁.free ∩ {x | s x < 1} ⊆ i.source := fun x hx => by
    have h3 : s x < 1 := hx.2
    rw [h.left.source_eq]
    show s x < 2 * T
    linarith
  have hk1 : S₂.free ∩ {x | s' x < 1} ⊆ k.source := fun x hx => by
    have h3 : s' x < 1 := hx.2
    rw [h.right.source_eq]
    show s' x < 2 * T
    linarith
  have hcover : ∀ z, z ∈ Ω ∨ ∃ p, z ∈ A p := by
    intro z
    rcases h.exists_apply_eq hT0 z with ⟨x, hx, -, rfl⟩ | ⟨x, hx, -, rfl⟩
    · suffices h3 : x ∈ S₁.free ∩ {x | s x < 1} ∨ ∃ l, x ∈ S₁.neck l by
        refine h3.imp (fun h3 => Or.inl ⟨x, h3, rfl⟩) fun ⟨l, hl⟩ => ?_
        obtain ⟨p, hp⟩ := ha'' l
        exact ⟨p, (ha p x hx).2 ⟨l, hp, hl⟩⟩
      rcases lt_or_ge (s x) 1 with h3 | h3
      · exact (S₁.isNeckSystem.mem_or_exists_mem x).imp_left fun h4 => ⟨h4, h3⟩
      · obtain ⟨v, hv⟩ := hΦ.exists_eq x (by linarith)
        exact Or.inr ⟨n₁ v, hv ▸ h₁.mem_neck v (by linarith)⟩
    · suffices h3 : x ∈ S₂.free ∩ {x | s' x < 1} ∨ ∃ l, x ∈ S₂.neck l by
        refine h3.imp (fun h3 => Or.inr ⟨x, h3, rfl⟩) fun ⟨l, hl⟩ => ?_
        obtain ⟨p, hp⟩ := hb'' l
        exact ⟨p, (hb p x hx).2 ⟨l, hp, hl⟩⟩
      rcases lt_or_ge (s' x) 1 with h3 | h3
      · exact (S₂.isNeckSystem.mem_or_exists_mem x).imp_left fun h4 => ⟨h4, h3⟩
      · obtain ⟨v, hv⟩ := hΨ.exists_eq x (by linarith)
        exact Or.inr ⟨n₂ v, hv ▸ h₂.mem_neck v (by linarith)⟩
  have hfar : ∀ z, max c d < τ z → ∀ p, z ∉ A p := by
    intro z hz p hp
    rcases h.exists_apply_eq hT0 z with ⟨x, hx, hxT, rfl⟩ | ⟨x, hx, hxT, rfl⟩
    · obtain ⟨l, -, hl⟩ := (ha p x hx).1 hp
      exact S₁.notMem_neck l x (hcL x hxT hz) hl
    · obtain ⟨l, -, hl⟩ := (hb p x hx).1 hp
      exact S₂.notMem_neck l x (hdR x hxT hz) hl
  have hΩ : IsNeckSystem G he Ω θ A B :=
    { isOpen := by
        refine (i.isOpen_image_of_subset_source ?_ hi1).union
          (k.isOpen_image_of_subset_source ?_ hk1)
        · exact S₁.isNeckSystem.isOpen.inter
            (isOpen_lt h.time_left.contMDiff.continuous continuous_const)
        · exact S₂.isNeckSystem.isOpen.inter
            (isOpen_lt h.time_right.contMDiff.continuous continuous_const)
      isNeck := by
        rintro (l | l | l)
        exacts [h.left.isNeck_image hT0 hΦ h₁ l.2, h.right.isNeck_image hT0 hΨ h₂ l.2,
          h.isNeck_union hΦ hΨ hik hT0 h₁ h₂ (y l)]
      mem_or_exists_mem := hcover
      eq_of_mem := fun p p' z hz hz' => by
        rcases h.exists_apply_eq hT0 z with ⟨x, hx, -, rfl⟩ | ⟨x, hx, -, rfl⟩
        · obtain ⟨l, hl, hxl⟩ := (ha p x hx).1 hz
          obtain ⟨l', hl', hxl'⟩ := (ha p' x hx).1 hz'
          exact ha' p p' l hl (S₁.isNeckSystem.eq_of_mem l l' x hxl hxl' ▸ hl')
        · obtain ⟨l, hl, hxl⟩ := (hb p x hx).1 hz
          obtain ⟨l', hl', hxl'⟩ := (hb p' x hx).1 hz'
          exact hb' p p' l hl (S₂.isNeckSystem.eq_of_mem l l' x hxl hxl' ▸ hl')
      smul_mem := by
        rintro g _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact Or.inl ⟨g • x, ⟨S₁.isNeckSystem.smul_mem g x hx.1,
            (h.time_left.smul g x).trans_lt hx.2⟩, (hiG g x (hi1 hx)).2⟩
        · exact Or.inr ⟨g • x, ⟨S₂.isNeckSystem.smul_mem g x hx.1,
            (h.time_right.smul g x).trans_lt hx.2⟩, (hkG g x (hk1 hx)).2⟩
      smul_mem_neck := fun p g z hz => (hAG p g z hz).1
      exists_inter_eq := by
        rintro (l | l | l)
        · exact h.exists_image_inter_eq hΦ hT h₁ l.2
        · obtain ⟨O, hO, h3⟩ := h.symm.exists_image_inter_eq (S₂ := S₁) hΨ hT h₂ l.2
          rw [union_comm] at h3
          exact ⟨O, hO, h3⟩
        · exact h.exists_union_inter_eq hΦ hΨ hik hT0 h₁ h₂ hT (y l)
      isPreconnected := by
        rintro (l | l | l) O hO hO' hOB
        · exact h.left.isPreconnected_image h.time_left hT0 hΦ h₁ l.2 hO hO' hOB
        · exact h.right.isPreconnected_image h.time_right hT0 hΨ h₂ l.2 hO hO' hOB
        · exact h.isPreconnected_union hΦ hΨ hik hT0 h₁ h₂ (y l) hO hO' hOB }
  refine ⟨max c d, ⟨ν, Ω, θ, A, B, hΩ, fun p g z hz => (hAG p g z hz).2, fun z hz =>
    (hcover z).resolve_right fun ⟨p, hp⟩ => hfar z hz p hp, fun p z hz => hfar z hz p⟩, hcL, hdR,
    rfl, fun φ hφ => ⟨fun l x hx x' hx' hxx => ?_, fun l x hx x' hx' hxx => ?_⟩⟩
  · obtain ⟨p, hp⟩ := ha'' l
    obtain ⟨c', hc'⟩ := hθa p l hp
    exact hφ.eq_of_mem p _ _ ((ha p x hx.2).2 ⟨l, hp, hx.1⟩) ((ha p x' hx'.2).2 ⟨l, hp, hx'.1⟩)
      ((hc' x hx).trans ((congrArg (· + c') hxx).trans (hc' x' hx').symm))
  · obtain ⟨p, hp⟩ := hb'' l
    obtain ⟨ε, c', hc'⟩ := hθb p l hp
    exact hφ.eq_of_mem p _ _ ((hb p x hx.2).2 ⟨l, hp, hx.1⟩) ((hb p x' hx'.2).2 ⟨l, hp, hx'.1⟩)
      ((hc' x hx).trans ((congrArg (ε * · + c') hxx).trans (hc' x' hx').symm))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace L]
  [BorelSpace L] [MeasurableSpace R] [BorelSpace R] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {P₁ : Perturbation (I := I) e' q} {P₂ : Perturbation (I := I) e'' q}

/-- **Perturbations along the slices** of both halves are perturbations along slices of the
union. -/
theorem IsLongNeck.exists_isSlicedBy (h : IsLongNeck G e' e'' e i k s s' σ T) (hT : 5 / 2 ≤ T)
    (he : IsLocalFrameOn I E ∞ e univ) (hΦ : IsNeckEnd s Φ) (hΨ : IsNeckEnd s' Ψ)
    (hik : ∀ t y, 0 < t → t < 2 * T → i (Φ (t, y)) = k (Ψ (2 * T - t, y)))
    (h₁ : S₁.IsEnd s Φ n₁) (h₂ : S₂.IsEnd s' Ψ n₂) {τ : M → ℝ} (hτ : Continuous τ)
    (hL : ∀ r, IsCompact {x | τ₁ x ≤ r ∧ s x ≤ r}) (hR : ∀ r, IsCompact {x | τ₂ x ≤ r ∧ s' x ≤ r})
    (hP₁ : P₁.IsSlicedBy S₁) (hP₂ : P₂.IsSlicedBy S₂)
    (hc₁ : P₁.IsCarriedBy P (fun x => max 0 (s x)) i)
    (hc₂ : P₂.IsCarriedBy P (fun x => max 0 (s' x)) k)
    (hP : P.support ⊆ {y | σ y ≤ 0 ∧ i.symm y ∈ P₁.support ∨ 0 < σ y ∧ k.symm y ∈ P₂.support}) :
    ∃ (r : ℝ) (S : Slicing G he τ r), P.IsSlicedBy S := by
  have hT0 : 0 < T := by linarith
  have hT2 : 2 ≤ T := by linarith
  obtain ⟨r, S, h3, h4, h5, h6⟩ :=
    h.exists_slicing (he := he) (by linarith) hΦ hΨ hik h₁ h₂ hτ hL hR
  have hi : ∀ {x}, s x < 2 * T → x ∈ i.source := fun hx => by rwa [h.left.source_eq]
  have hk : ∀ {x}, s' x < 2 * T → x ∈ k.source := fun hx => by rwa [h.right.source_eq]
  refine ⟨r, S, ⟨fun {A a} hA ha h0 => ?_, fun {A a φ} hA ha hφ => ?_⟩, fun z hz => ?_⟩
  · funext m z
    rcases h.exists_apply_eq hT0 z with ⟨x, hx, hxT, rfl⟩ | ⟨x, hx, hxT, rfl⟩
    · refine hc₁.deriv_eq_zero h.left h.time_left hT2 hA ha hxT hP₁.1
        (fun l y hy hyT => h0 l _ ?_) m
      rw [h5]
      rintro (⟨v, ⟨hv, hv1 : s v < 1⟩, hvy⟩ | ⟨v, ⟨hv, hv1 : s' v < 1⟩, hvy⟩)
      · exact hy (i.injOn (hi (by linarith)) (hi (by linarith)) hvy ▸ hv)
      · have h7 := h.left.apply_eq y (by linarith)
        have h8 := h.right.apply_eq v (by linarith)
        rw [hvy] at h8
        linarith
    · refine hc₂.deriv_eq_zero h.right h.time_right hT2 hA ha hxT hP₂.1
        (fun l y hy hyT => h0 l _ ?_) m
      rw [h5]
      rintro (⟨v, ⟨hv, hv1 : s v < 1⟩, hvy⟩ | ⟨v, ⟨hv, hv1 : s' v < 1⟩, hvy⟩)
      · have h7 := h.left.apply_eq v (by linarith)
        have h8 := h.right.apply_eq y (by linarith)
        rw [hvy] at h7
        linarith
      · exact hy (k.injOn (hk (by linarith)) (hk (by linarith)) hvy ▸ hv)
  · funext m z
    rcases h.exists_apply_eq hT0 z with ⟨x, hx, hxT, rfl⟩ | ⟨x, hx, hxT, rfl⟩
    · exact hc₁.deriv_smul h.left h.time_left hT2 hA ha hxT h₁ hΦ hP₁.1 hφ.contMDiff hφ.smul
        (h6 φ hφ).1 m
    · exact hc₂.deriv_smul h.right h.time_right hT2 hA ha hxT h₂ hΨ hP₂.1 hφ.contMDiff hφ.smul
        (h6 φ hφ).2 m
  · refine not_lt.1 fun hzr => ?_
    rcases hP hz with ⟨h7, h8⟩ | ⟨h7, h8⟩
    · have h9 : z ∈ i.target := by
        rw [h.left.target_eq]
        show σ z < T
        linarith
      have h10 := h.left.apply_eq _ (h.left.source_eq.subset (i.map_target h9))
      rw [i.right_inv h9] at h10
      exact (h3 (i.symm z) (by linarith) (by rwa [i.right_inv h9])).not_ge (hP₁.2 _ h8)
    · have h9 : z ∈ k.target := by
        rw [h.right.target_eq]
        show -σ z < T
        linarith
      have h10 := h.right.apply_eq _ (h.right.source_eq.subset (k.map_target h9))
      rw [k.right_inv h9] at h10
      exact (h4 (k.symm z) (by linarith) (by rwa [k.right_inv h9])).not_ge (hP₂.2 _ h8)

end FurtherProofs.PropertyP
