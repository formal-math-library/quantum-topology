/-
Cuts of the ends of the halves of a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndNeck
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndNeck
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Joined
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.SharedCylinder

/-!
# Cuts of the ends of halves

Some ends of two manifolds are joined in a long neck.  The other ends are ends of the whole
manifold, and they are cut at the same places.  A cut of a joined end is a cut of the neck at an
early place.

Two ends have the same slices here, but the types of the slices may be different.

## Main results

* `FurtherProofs.Orbifold.IsEndSystem.isLater_neck_of_half`: **the cuts of an outer end**.
* `FurtherProofs.Orbifold.IsEndSystem.isShared_neck`: **the cuts of a joined end**.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.PropertyP (neckLeft_eq_one neckLeft_eq_zero)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I₂ R] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {n : ℕ} {T : MetricFrame I M (n + 1)} {T₁ : MetricFrame I₁ L (n + 1)}
  {T₂ : MetricFrame I₂ R (n + 1)} {κ κ₁ κ₂ K K' : Type*} {τ : M → ℝ} {τ₁ : L → ℝ} {τ₂ : R → ℝ}
  {Φ : κ → T.End J} {Φ₁ : κ₁ → T₁.End J} {Φ₂ : κ₂ → T₂.End J} {f₁ : K → κ₁} {f₂ : K' → κ₂}
  {s : L → ℝ} {s' : R → ℝ} {a b r : ℝ}

/-- The time on an end does not change if the end is carried into another manifold. -/
private theorem lateTimeOn_apply (h : IsEndSystem τ Φ) (h₂ : IsEndSystem τ₂ Φ₂) {k : κ} {k₂ : κ₂}
    {j : OpenPartialHomeomorph R M} {σ : (Φ k).Slice → (Φ₂ k₂).Slice} (hσ : σ.Surjective)
    (hs : (Φ₂ k₂).sign = (Φ k).sign)
    (hj : ∀ p, 0 < (Φ k).sign * p.1 → (Φ₂ k₂).map (p.1, σ p.2) ∈ j.source ∧
      (Φ k).map p = j ((Φ₂ k₂).map (p.1, σ p.2))) {x : R} (hx : x ∈ j.source) :
    lateTimeOn τ Φ {k} (j x) = lateTimeOn τ₂ Φ₂ {k₂} x := by
  by_cases h1 : x ∈ (Φ₂ k₂).map.target
  · obtain ⟨⟨t, y⟩, hp, rfl⟩ : ∃ p ∈ (Φ₂ k₂).map.source, (Φ₂ k₂).map p = x :=
      ⟨_, (Φ₂ k₂).map.map_target h1, (Φ₂ k₂).map.right_inv h1⟩
    obtain ⟨y, rfl⟩ := hσ y
    have h2 : 0 < (Φ k).sign * t := hs ▸ ((Φ₂ k₂).mem_source_map _).1 hp
    rw [← (hj (t, y) h2).2, h.lateTimeOn_map (mem_singleton k) (((Φ k).mem_source_map (t, y)).2 h2),
      h₂.lateTimeOn_map (mem_singleton k₂) hp, hs]
  · have h2 : j x ∉ (Φ k).map.target := fun h2 => h1 (by
      have h3 := ((Φ k).mem_source_map _).1 ((Φ k).map.map_target h2)
      rw [← j.injOn (hj _ h3).1 hx ((hj _ h3).2.symm.trans ((Φ k).map.right_inv h2))]
      exact (Φ₂ k₂).map.map_source (((Φ₂ k₂).mem_source_map _).2 (hs ▸ h3)))
    rw [lateTimeOn, lateTimeOn, biUnion_singleton, biUnion_singleton, indicator_of_notMem h1,
      indicator_of_notMem h2]

/-- **A manifold has a neck `X` and an end `Φ k`**, which is the end `Φ₂ k₂` of the second half.
Here `D` is a far part of the end of this half. -/
theorem IsEndSystem.isLater_neck_of_half (h : IsEndSystem τ Φ) (h₂ : IsEndSystem τ₂ Φ₂)
    {X : LongNeck T₁ s T₂ s' T r} (hs : IsEndTime (fun k => Φ₂ (f₂ k)) s') {k : κ} {k₂ : κ₂}
    (hk : ∀ k, f₂ k ≠ k₂) {σ : (Φ k).Slice → (Φ₂ k₂).Slice} (hσ : σ.Surjective)
    (hk₂ : (Φ₂ k₂).sign = (Φ k).sign)
    (hX : ∀ p, 0 < (Φ k).sign * p.1 → (Φ k).map p = X.right ((Φ₂ k₂).map (p.1, σ p.2))) (hb : 0 < b)
    {D : LongNeck T₂ (lateTimeOn τ₂ Φ₂ {k₂}) (Φ k).frame.cylinder (fun p => -(Φ k).sign * p.1) T₂ b}
    (hD : D.IsSelf) (hDt : ∀ x, D.time x = lateTimeOn τ₂ Φ₂ {k₂} x - b)
    (hDr : ∀ p, D.right p = (Φ₂ k₂).map (p.1 + (Φ k).sign * (2 * b + 3), σ p.2)) :
    (h.neck k hb).IsLater X D := by
  have hr := X.pos
  have h1 (p : ℝ × (Φ k).Slice) (hp : 0 < (Φ k).sign * p.1) :
      s' ((Φ₂ k₂).map (p.1, σ p.2)) = -1 := hs.eq_neg_one _ fun h1 => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 h1
    exact disjoint_left.1 (h₂.disjoint (hk l)) hl ((Φ₂ k₂).map.map_source
      (((Φ₂ k₂).mem_source_map _).2 (hk₂ ▸ hp)))
  have h2 (p) (hp : p ∈ (h.neck k hb).right.source) :
      s' (D.right p) = -1 ∧ X.right (D.right p) = (h.neck k hb).right p := by
    have h2 : 0 < (Φ k).sign * (p.1 + (Φ k).sign * (2 * b + 3)) := by
      have h3 : -(Φ k).sign * p.1 < 2 * b := (h.neck k hb).isNeckHalf_right.source_eq.subset hp
      linear_combination h3 - (2 * b + 3) * (Φ k).sign_mul_self
    rw [hDr]
    exact ⟨h1 (_, p.2) h2, (hX (_, p.2) h2).symm⟩
  have h3 {x : R} (hx : s' x = -1) : x ∈ X.right.source :=
    X.isNeckHalf_right.source_eq.superset (hx.trans_lt (by linarith))
  refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, hD, fun y hy => ?_, fun x hx => ?_, fun p hp => ?_⟩
  · have h4 : X.time y / r < 1 / 2 := not_le.1 fun h4 => hy (neckLeft_eq_zero h4)
    rw [div_lt_iff₀ hr] at h4
    refine neckLeft_eq_one ((div_le_iff₀ hb).2 (not_lt.1 fun h5 => ?_))
    have h6 : y ∈ (h.neck k hb).right.target :=
      (h.neck k hb).isNeckHalf_right.target_eq.superset (show -(h.neck k hb).time y < b by linarith)
    obtain ⟨h7, h8⟩ := h2 _ ((h.neck k hb).right.map_target h6)
    have h9 := X.isNeckHalf_right.apply_eq _ (h7.trans_lt (by linarith))
    rw [h8, (h.neck k hb).right.right_inv h6] at h9
    linarith
  · rw [hDt, ← lateTimeOn_apply h h₂ hσ hk₂ (fun p hp => ⟨h3 (h1 p hp), hX p hp⟩) hx]
    rfl
  · obtain ⟨h4, h5⟩ := h2 p (not_not.1 fun h4 => hp ((h.neck k hb).swap.isSharedCutoff.eq_zero h4))
    exact ⟨h3 h4, h5⟩

/-- The time on some ends is the time on one of them. -/
theorem IsEndTime.eq_lateTimeOn (hs : IsEndTime (fun k => Φ₂ (f₂ k)) s') (h : IsEndSystem τ₂ Φ₂)
    (k : K') (x : R) (hx : 0 < lateTimeOn τ₂ Φ₂ {f₂ k} x) : s' x = lateTimeOn τ₂ Φ₂ {f₂ k} x := by
  obtain ⟨_, rfl, p, hp, rfl⟩ := h.lateTimeOn_pos_iff.1 hx
  have h1 := ((Φ₂ (f₂ k)).mem_source_map p).2 (by linarith)
  rw [h.lateTimeOn_map (mem_singleton _) h1, hs.apply_map k p h1]

/-- **The ends `Φ₁ (f₁ k)` and `Φ₂ (f₂ k')` are joined in a neck `X`**.  Here `D` is a far part of
the second one. -/
theorem IsEndSystem.isShared_neck (h₁ : IsEndSystem τ₁ Φ₁) (h₂ : IsEndSystem τ₂ Φ₂)
    {X : LongNeck T₁ s T₂ s' T r} (hs : IsEndTime (fun k => Φ₁ (f₁ k)) s)
    (hs' : IsEndTime (fun k => Φ₂ (f₂ k)) s') {k : K} {k' : K'}
    {σ : (Φ₁ (f₁ k)).Slice → (Φ₂ (f₂ k')).Slice} (hk : (Φ₂ (f₂ k')).sign = -(Φ₁ (f₁ k)).sign)
    (hX : ∀ p, (Φ₁ (f₁ k)).sign * p.1 ∈ Ioo 3 (2 * r + 3) → X.left ((Φ₁ (f₁ k)).map p) =
      X.right ((Φ₂ (f₂ k')).map (p.1 - (Φ₁ (f₁ k)).sign * (2 * r + 6), σ p.2)))
    (ha : 0 < a) (har : 3 * a ≤ r)
    {D : LongNeck T₂ (lateTimeOn τ₂ Φ₂ {f₂ k'}) (Φ₁ (f₁ k)).frame.cylinder
      (fun p => -(Φ₂ (f₂ k')).sign * p.1) T₂ r}
    (hD : D.IsSelf) (hDt : ∀ x, D.time x = lateTimeOn τ₂ Φ₂ {f₂ k'} x - r)
    (hDr : ∀ p, D.right p = (Φ₂ (f₂ k')).map (p.1 + (Φ₂ (f₂ k')).sign * (2 * r + 3), σ p.2))
    {j : ℝ × (Φ₁ (f₁ k)).Slice → ℝ × (Φ₁ (f₁ k)).Slice}
    (hj : ∀ p, j p = (p.1 + (Φ₁ (f₁ k)).sign * (2 * a), p.2)) :
    X.IsShared (h₁.neck (f₁ k) ha) D j where
  isSelf_left := ⟨fun _ => rfl, fun _ => rfl⟩
  isSelf_right := hD
  three_mul_le := har
  time_left _ := rfl
  time_right := hDt
  eq_left := hs.eq_lateTimeOn h₁ k
  eq_right := hs'.eq_lateTimeOn h₂ k'
  add_eq p := by
    rw [hj, hk]
    linear_combination (2 * a) * (Φ₁ (f₁ k)).sign_mul_self
  apply_eq p hp hp' := by
    have h1 : -(Φ₁ (f₁ k)).sign * p.1 < 2 * a :=
      (h₁.neck (f₁ k) ha).isNeckHalf_right.source_eq.subset hp
    have h2 : -(Φ₂ (f₂ k')).sign * (j p).1 < 2 * r := D.isNeckHalf_right.source_eq.subset hp'
    have h3 := (Φ₁ (f₁ k)).sign_mul_self
    rw [hj, hk] at h2
    rw [hDr, hj, hk]
    refine (hX (p.1 + (Φ₁ (f₁ k)).sign * (2 * a + 3), p.2) ⟨?_, ?_⟩).trans ?_
    · linear_combination h1 - (2 * a + 3) * h3
    · linear_combination h2 + 3 * h3
    · ring_nf

end FurtherProofs.Orbifold
