/-
The ends of an orbifold with a long neck.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FreeTime
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Joined

/-!
# Ends beside long necks

The halves of an orbifold with a long neck are parts of two orbifolds with ends.  Some of these ends
run through the neck.  The others are ends of the whole orbifold.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.End.push`: an end of a part of an orbifold.

## Main result

* `FurtherProofs.Orbifold.LongNeck.exists_isEndSystem`: the ends of the whole orbifold.
-/

open scoped Manifold ContDiff Topology
open Set Manifold
open FurtherProofs.PropertyP (lateTime_lt_iff)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] [I₁.Boundaryless] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I₂ R] [I₂.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {n : ℕ}
  {T : MetricFrame I X (n + 1)} {T₁ : MetricFrame I₁ L (n + 1)} {T₂ : MetricFrame I₂ R (n + 1)}

/-- An end of an orbifold which is a part of another one. -/
@[simps]
def MetricFrame.End.push (e : T₁.End J) {j : OpenPartialHomeomorph L X}
    (hj : T₁.IsIdentification T j) (h : e.map.target ⊆ j.source) : T.End J where
  Slice := e.Slice
  frame := e.frame
  sign := e.sign
  sign_mul_self := e.sign_mul_self
  map := e.map.trans j
  mem_source_map p := by
    rw [← e.mem_source_map]
    exact ⟨And.left, fun hp => ⟨hp, h (e.map.map_source hp)⟩⟩
  isIdentification := (e.isIdentification.trivial (V := ℝ)).trans (hj.trivial (V := ℝ))
    |>.toIsIdentification

variable {K K' A B : Type*} {Φ : A → T₁.End J} {Ψ : K → T₁.End J} {Φ' : B → T₂.End J}
  {Ψ' : K' → T₂.End J} {τ s : L → ℝ} {τ' s' : R → ℝ} {r : ℝ}

/-- The time on the ends `Φ a`. -/
private theorem exists_time [T2Space L]
    (h : IsEndSystem τ (Sum.elim Φ Ψ)) (hs : IsEndTime Ψ s) :
    ∃ σ : L → ℝ, IsSmoothFunction I₁ σ ∧
      (∀ a, ∀ p ∈ (Φ a).map.source, σ ((Φ a).map p) = (Φ a).sign * p.1) ∧
      (∀ x, 0 < σ x → ∃ a, x ∈ (Φ a).map.target) ∧ (∀ x, 0 < s x → σ x = -1) ∧
      ∀ r C, IsCompact {x | s x ≤ r ∧ σ x ≤ C} := by
  obtain ⟨σ, hσ, h1, h2, h3⟩ := h.exists_time (range Sum.inl)
  have h1' (a : A) (p) (hp : p ∈ (Φ a).map.source) : σ ((Φ a).map p) = (Φ a).sign * p.1 :=
    h1 _ (mem_range_self a) p hp
  refine ⟨σ, hσ, h1', fun x hx => ?_, fun x hx => ?_, fun r C => ?_⟩
  · by_contra! h4
    refine (h2 x ?_).not_gt hx
    rintro _ ⟨a, rfl⟩
    exact h4 a
  · by_contra h4
    refine hx.not_ge ((hs.eq_neg_one x fun h5 => h4 ?_).trans_le (by norm_num))
    obtain ⟨k, hk⟩ := mem_iUnion.1 h5
    exact h3 (.inr k) (by simp) x hk
  · refine (h.isCompact_le (max C (max r 0 + 4))).of_isClosed_subset
      ((isClosed_le hs.contMDiff.continuous continuous_const).inter
        (isClosed_le hσ.continuous continuous_const)) fun x hx => ?_
    rcases le_or_gt (τ x) 0 with h4 | h4
    · exact h4.trans ((by positivity : (0 : ℝ) ≤ max r 0 + 4).trans (le_max_right _ _))
    obtain ⟨a | k, p, hp, rfl⟩ := h.exists_map_eq h4
    · exact ((h.apply_map (.inl a) p hp).trans (h1' a p hp).symm).trans_le
        (hx.2.trans (le_max_left _ _))
    · have h5 : s ((Ψ k).map p) < max r 0 + 1 :=
        hx.1.trans_lt ((le_max_left r 0).trans_lt (lt_add_one _))
      rw [hs.apply_map k p hp, lateTime_lt_iff (by positivity)] at h5
      have h6 : (Ψ k).sign * p.1 ≤ max r 0 + 4 := by linarith
      exact ((h.apply_map (.inr k) p hp).trans_le h6).trans (le_max_right _ _)

/-- **The ends beside the neck** are ends of the whole orbifold. -/
theorem LongNeck.exists_isEndSystem
    [T2Space L] [T2Space R]
    (Z : LongNeck T₁ s T₂ s' T r) (h : IsEndSystem τ (Sum.elim Φ Ψ))
    (h' : IsEndSystem τ' (Sum.elim Φ' Ψ')) (hs : IsEndTime Ψ s) (hs' : IsEndTime Ψ' s')
    (hΦ : ∀ a, (Φ a).map.target ⊆ Z.left.source)
    (hΦ' : ∀ b, (Φ' b).map.target ⊆ Z.right.source) : ∃ σ, IsEndSystem σ (Sum.elim
      (fun a => (Φ a).push Z.isNeckHalf_left.toIsIdentification (hΦ a))
        fun b => (Φ' b).push Z.isNeckHalf_right.toIsIdentification (hΦ' b)) := by
  obtain ⟨σ₁, hσ₁, h1, h2, h3, h4⟩ := exists_time h hs
  obtain ⟨σ₂, hσ₂, h1', h2', h3', h4'⟩ := exists_time h' hs'
  have hj := Z.isNeckHalf_left
  have hj' := Z.isNeckHalf_right
  have hr := Z.pos
  have hl {x : L} (hx : x ∈ Z.left.source) : Z.time (Z.left x) = s x - r :=
    hj.apply_eq x (hj.source_eq.le hx)
  have hl' {x : R} (hx : x ∈ Z.right.source) : -Z.time (Z.right x) = s' x - r :=
    hj'.apply_eq x (hj'.source_eq.le hx)
  have hp {p : X} (h : Z.time p ≤ 0) : ∃ x ∈ Z.left.source, Z.left x = p ∧ s x ≤ r := by
    have h5 : p ∈ Z.left.target := hj.target_eq ▸ (h.trans_lt hr : _ < r)
    have h6 := hl (Z.left.map_target h5)
    rw [Z.left.right_inv h5] at h6
    exact ⟨_, Z.left.map_target h5, Z.left.right_inv h5, by linarith⟩
  have hp' {p : X} (h : 0 ≤ Z.time p) : ∃ x ∈ Z.right.source, Z.right x = p ∧ s' x ≤ r := by
    have h5 : p ∈ Z.right.target := hj'.target_eq ▸ ((neg_nonpos.2 h).trans_lt hr : _ < r)
    have h6 := hl' (Z.right.map_target h5)
    rw [Z.right.right_inv h5] at h6
    exact ⟨_, Z.right.map_target h5, Z.right.right_inv h5, by linarith⟩
  classical
  set σ : X → ℝ := fun p => if p ∈ Z.left.target then σ₁ (Z.left.symm p) else σ₂ (Z.right.symm p)
    with hσ
  have h5 {x : L} (hx : x ∈ Z.left.source) : σ (Z.left x) = σ₁ x := by
    rw [hσ]
    simp only [Z.left.map_source hx, if_true, Z.left.left_inv hx]
  have h5' {x : R} (hx : x ∈ Z.right.source) : σ (Z.right x) = σ₂ x := by
    by_cases hp : Z.right x ∈ Z.left.target
    · obtain ⟨z, hz, he⟩ : ∃ z ∈ Z.left.source, Z.left z = Z.right x :=
        ⟨_, Z.left.map_target hp, Z.left.right_inv hp⟩
      have h6 := hl hz
      have h7 := hl' hx
      have h8 : s z < 2 * r := hj.source_eq.le hz
      have h9 : s' x < 2 * r := hj'.source_eq.le hx
      rw [he] at h6
      rw [← he, h5 hz, h3 z (by linarith), h3' x (by linarith)]
    · rw [hσ]
      simp only [hp, if_false, Z.right.left_inv hx]
  have h6 : IsSmoothFunction I σ := isSmoothFunction_iff.2 fun p => by
    rcases le_total (Z.time p) 0 with h | h
    · obtain ⟨x, hx, rfl, -⟩ := hp h
      refine (hj.toIsIdentification.isSmoothFunctionAt_comp_iff hx).1
        ((hσ₁.isSmoothFunctionAt x).congr_of_eventuallyEq ?_)
      filter_upwards [Z.left.open_source.mem_nhds hx] with q hq using h5 hq
    · obtain ⟨x, hx, rfl, -⟩ := hp' h
      refine (hj'.toIsIdentification.isSmoothFunctionAt_comp_iff hx).1
        ((hσ₂.isSmoothFunctionAt x).congr_of_eventuallyEq ?_)
      filter_upwards [Z.right.open_source.mem_nhds hx] with q hq using h5' hq
  have h7 (a : A) (b : B) : Disjoint ((Φ a).push hj.toIsIdentification (hΦ a)).map.target
      ((Φ' b).push hj'.toIsIdentification (hΦ' b)).map.target := by
    refine disjoint_left.2 fun p h8 h9 => ?_
    have h10 := hl (Z.left.map_target h8.1)
    have h11 := hl' (Z.right.map_target h9.1)
    rw [Z.left.right_inv h8.1, hs.eq_neg_one _ fun h12 => ?_] at h10
    · rw [Z.right.right_inv h9.1, hs'.eq_neg_one _ fun h12 => ?_] at h11
      · linarith
      · obtain ⟨k, hk⟩ := mem_iUnion.1 h12
        exact disjoint_left.1 (h'.disjoint (i := .inl b) (j := .inr k) (by simp)) h9.2 hk
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h12
      exact disjoint_left.1 (h.disjoint (i := .inl a) (j := .inr k) (by simp)) h8.2 hk
  set Θ : A ⊕ B → T.End J := Sum.elim (fun a => (Φ a).push hj.toIsIdentification (hΦ a))
    fun b => (Φ' b).push hj'.toIsIdentification (hΦ' b)
  have h8 : ∀ k, ∀ p ∈ (Θ k).map.source, σ ((Θ k).map p) = (Θ k).sign * p.1 := by
    rintro (a | b) p hp
    · exact (h5 hp.2).trans (h1 a p hp.1)
    · exact (h5' hp.2).trans (h1' b p hp.1)
  refine ⟨σ, h6, fun C => ?_, h8, ?_, ?_⟩
  · refine IsCompact.of_isClosed_subset
      (((h4 r C).image_of_continuousOn (Z.left.continuousOn.mono fun x hx => ?_)).union
        ((h4' r C).image_of_continuousOn (Z.right.continuousOn.mono fun x hx => ?_)))
      (isClosed_le h6.continuous continuous_const) fun p hC => ?_
    · exact hj.source_eq.ge (hx.1.trans_lt (by linarith))
    · exact hj'.source_eq.ge (hx.1.trans_lt (by linarith))
    rcases le_total (Z.time p) 0 with h | h
    · obtain ⟨x, hx, rfl, h9⟩ := hp h
      exact Or.inl ⟨x, ⟨h9, (h5 hx).symm.trans_le hC⟩, rfl⟩
    · obtain ⟨x, hx, rfl, h9⟩ := hp' h
      exact Or.inr ⟨x, ⟨h9, (h5' hx).symm.trans_le hC⟩, rfl⟩
  · refine Subset.antisymm (iUnion_subset fun k p hk => ?_) fun p hσp => ?_
    · have h9 := h8 k _ ((Θ k).map.map_target hk)
      rw [(Θ k).map.right_inv hk] at h9
      exact (((Θ k).mem_source_map _).1 ((Θ k).map.map_target hk)).trans_eq h9.symm
    rcases le_total (Z.time p) 0 with h | h
    · obtain ⟨x, hx, rfl, -⟩ := hp h
      obtain ⟨a, ha⟩ := h2 x ((h5 hx).le.trans_lt' hσp)
      exact mem_iUnion.2 ⟨.inl a, Z.left.map_source hx, by rwa [mem_preimage, Z.left.left_inv hx]⟩
    · obtain ⟨x, hx, rfl, -⟩ := hp' h
      obtain ⟨b, hb⟩ := h2' x ((h5' hx).le.trans_lt' hσp)
      exact mem_iUnion.2 ⟨.inr b, Z.right.map_source hx,
        by rwa [mem_preimage, Z.right.left_inv hx]⟩
  · rintro (a | b) (a' | b') hk
    · exact disjoint_left.2 fun p h9 h10 => disjoint_left.1
        (h.disjoint (i := .inl a) (j := .inl a') (by simpa using hk)) h9.2 h10.2
    · exact h7 a b'
    · exact (h7 a' b).symm
    · exact disjoint_left.2 fun p h9 h10 => disjoint_left.1
        (h'.disjoint (i := .inl b) (j := .inl b') (by simpa using hk)) h9.2 h10.2

end FurtherProofs.Orbifold
