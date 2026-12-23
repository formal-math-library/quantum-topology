import Canon.Lemmas.GarsideBaxter.Orthoscheme.Fan.Basic

/-!
# Fans near a point and along segments

A segment of weighted flags that stays in a fan is a geodesic of the fan. Near a point `m` every
point of the fan shares a chamber with `m` and has the levels of `m` among its levels, so the fan
near `m` depends only on the subspaces comparable with all levels of `m`.

* `GarsideBaxter.Orthoscheme.Fan.dist_eq_dist_flag`: segments inside a fan.
* `GarsideBaxter.Orthoscheme.Fan.exists_near`: the points near a point.
* `GarsideBaxter.Orthoscheme.Fan.exists_ball_isometry`: fans that agree near a point.
-/

open Set

namespace GarsideBaxter.Orthoscheme

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite V]

namespace WeightedFlag

end WeightedFlag

namespace Fan

variable {P Q : Set (Submodule K V)} {p q : Fan P}

/-- If the segment of flags between two points stays in the fan, their distance is that of their
flags. -/
theorem dist_eq_dist_flag
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, (p.flag.segment q.flag t).level s ∈ P) :
    dist p q = dist p.flag q.flag := by
  refine le_antisymm ?_ (dist_flag_le p q)
  obtain ⟨N, τ, hτ, h0, h1, hI, hk⟩ :=
    WeightedFlag.exists_segment_subdivision p.flag q.flag
  let u : ℕ → Fan P := fun k => ⟨_, h (τ k) (hI k)⟩
  have hu : ∀ k ≤ N, dist p (u k) ≤ τ k * dist p.flag q.flag := fun k hkN => by
    induction k with
    | zero =>
      have : u 0 = p := Fan.ext (by simp [u, h0])
      simp [this, h0]
    | succ k ih =>
      have hstep : dist (u k) (u (k + 1)) = (τ (k + 1) - τ k) * dist p.flag q.flag := by
        rw [dist_eq_of_comonotone (hk k (Nat.lt_of_succ_le hkN)),
          WeightedFlag.dist_segment_segment (hI k).1 (hI k).2 (hI (k + 1)).1 (hI (k + 1)).2,
          abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hτ (Nat.le_succ k)))]
      linarith [ih (Nat.le_of_succ_le hkN), dist_triangle p (u k) (u (k + 1))]
  have : u N = q := Fan.ext (by simp [u, h1])
  simpa [this, h1] using hu N le_rfl

/-- Near a point `m` every point shares a chamber with `m`, is as far from it as its flag, and
has the levels of `m` among its levels. -/
theorem exists_near (m : Fan P) :
    ∃ ε > (0 : ℝ), ∀ p : Fan P, dist m.flag p.flag < ε → m.flag.Comonotone p.flag ∧
      dist m p = dist m.flag p.flag ∧ ∀ s, ∃ r, p.flag.level r = m.flag.level s := by
  obtain ⟨ε, hε, h⟩ := m.flag.exists_gap
  exact ⟨ε, hε, fun p hp =>
    ⟨(h _ hp).1, dist_eq_of_comonotone (h _ hp).1, (h _ hp).2⟩⟩

/-- Two sets of subspaces agree at a flag when they contain the same subspaces among those
comparable with all of its levels. -/
def AgreeAt (P Q : Set (Submodule K V)) (v : WeightedFlag K V) : Prop :=
  ∀ W : Submodule K V, (∀ s, W ≤ v.level s ∨ v.level s ≤ W) → (W ∈ P ↔ W ∈ Q)

omit [Finite V] in
/-- A point lies in every fan that agrees with its fan at it. -/
theorem AgreeAt.level_mem {m : Fan P} (h : AgreeAt P Q m.flag) (s : ℝ) : m.flag.level s ∈ Q :=
  (h _ fun r => (le_total r s).imp (fun hrs => m.flag.level_antitone hrs)
    fun hsr => m.flag.level_antitone hsr).1 (m.level_mem s)

/-- Broken lines near a point are broken lines in every fan agreeing there. -/
private theorem IsBrokenLine.transfer {m : WeightedFlag K V} {ε L : ℝ}
    (hmem : ∀ v, dist m v < ε → (∀ s, v.level s ∈ P) → ∀ s, v.level s ∈ Q)
    (h : IsBrokenLine p q L) :
    dist m p.flag + L < ε → ∀ p' q' : Fan Q, p'.flag = p.flag → q'.flag = q.flag →
      IsBrokenLine p' q' L := by
  induction h with
  | refl p =>
    intro _ p' q' hp hq
    obtain rfl : p' = q' := Fan.ext (hp.trans hq.symm)
    exact .refl p'
  | @cons a b c L hab hbc ih =>
    intro hlt p' q' hp hq
    have hb : dist m b.flag + L < ε := by
      linarith [dist_triangle m a.flag b.flag]
    let b' : Fan Q := ⟨b.flag, hmem _ (lt_of_le_of_lt (le_add_of_nonneg_right
      (dist_nonneg.trans hbc.dist_flag_le)) hb) b.level_mem⟩
    rw [← hp]
    exact .cons (q := b') (hp ▸ hab) (ih hb b' q' rfl hq)

/-- If two sets of subspaces agree at a point `m` of their fans, the small balls about `m` in the
two fans consist of the same flags and are isometric. -/
theorem exists_ball_isometry (m : Fan P) (m' : Fan Q) (hm : m'.flag = m.flag)
    (hPQ : AgreeAt P Q m.flag) :
    ∃ ε > (0 : ℝ), ∃ e : Metric.ball m ε ≃ᵢ Metric.ball m' ε,
      ∀ p, (e p : Fan Q).flag = (p : Fan P).flag := by
  obtain ⟨ε₀, hε₀, hgap⟩ := m.flag.exists_gap
  have hagree : ∀ v : WeightedFlag K V, dist m.flag v < ε₀ → ∀ s,
      (v.level s ∈ P ↔ v.level s ∈ Q) := fun v hv s => hPQ _ fun r =>
    (hgap v hv).1.symm.level_total s r
  refine ⟨ε₀ / 4, by linarith, ?_⟩
  have hle : ∀ {R S : Set (Submodule K V)} (o : Fan R) (a b : Fan R) (a' b' : Fan S),
      o.flag = m.flag → (∀ v, dist m.flag v < ε₀ → (∀ s, v.level s ∈ R) → ∀ s, v.level s ∈ S) →
      a'.flag = a.flag → b'.flag = b.flag → dist o a < ε₀ / 4 → dist o b < ε₀ / 4 →
      dist a' b' ≤ dist a b := by
    intro R S o a b a' b' ho hRS ha hb hoa hob
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    obtain ⟨L, hL, hline⟩ := exists_isBrokenLine_lt a b
      (c := dist a b + min δ (ε₀ / 4)) (lt_add_of_pos_right _ (lt_min hδ (by linarith)))
    have h1 : dist m.flag a.flag < ε₀ / 4 := ho ▸ (dist_flag_le o a).trans_lt hoa
    have h2 := dist_le_of_isBrokenLine (hline.transfer hRS
      (by linarith [dist_triangle_left a b o, min_le_right δ (ε₀ / 4)]) a' b' ha hb)
    linarith [min_le_left δ (ε₀ / 4)]
  have hball : ∀ {R S : Set (Submodule K V)} (o : Fan R) (o' : Fan S) (a : Fan R) (a' : Fan S),
      o.flag = m.flag → o'.flag = m.flag → a'.flag = a.flag → dist o a < ε₀ / 4 →
      dist o' a' < ε₀ / 4 := by
    intro R S o o' a a' ho ho' ha hoa
    have h := (dist_flag_le o a).trans_lt hoa
    rw [ho] at h
    rw [dist_eq_of_comonotone (by rw [ho', ha]; exact (hgap _ (by linarith)).1), ho', ha]
    exact h
  have hPtoQ : ∀ v, dist m.flag v < ε₀ → (∀ s, v.level s ∈ P) → ∀ s, v.level s ∈ Q :=
    fun v hv h s => (hagree v hv s).1 (h s)
  have hQtoP : ∀ v, dist m.flag v < ε₀ → (∀ s, v.level s ∈ Q) → ∀ s, v.level s ∈ P :=
    fun v hv h s => (hagree v hv s).2 (h s)
  have hin : ∀ a : Fan P, dist a m < ε₀ / 4 → dist m.flag a.flag < ε₀ := fun a ha => by
    linarith [dist_flag_le m a, dist_comm a m]
  have hin' : ∀ a : Fan Q, dist a m' < ε₀ / 4 → dist m.flag a.flag < ε₀ := fun a ha => by
    have := dist_flag_le m' a
    rw [hm] at this
    linarith [dist_comm a m']
  let f : Metric.ball m (ε₀ / 4) → Metric.ball m' (ε₀ / 4) := fun a =>
    ⟨⟨a.1.flag, hPtoQ _ (hin a.1 a.2) a.1.level_mem⟩, by
      rw [Metric.mem_ball']
      exact hball m m' a.1 _ rfl hm rfl (Metric.mem_ball'.1 a.2)⟩
  let g : Metric.ball m' (ε₀ / 4) → Metric.ball m (ε₀ / 4) := fun a =>
    ⟨⟨a.1.flag, hQtoP _ (hin' a.1 a.2) a.1.level_mem⟩, by
      rw [Metric.mem_ball']
      exact hball m' m a.1 _ hm rfl rfl (Metric.mem_ball'.1 a.2)⟩
  refine ⟨⟨⟨f, g, fun a => Subtype.ext (Fan.ext rfl), fun a => Subtype.ext (Fan.ext rfl)⟩,
    Isometry.of_dist_eq fun a b => ?_⟩, fun a => rfl⟩
  exact le_antisymm
    (hle m a.1 b.1 _ _ rfl hPtoQ rfl rfl (Metric.mem_ball'.1 a.2) (Metric.mem_ball'.1 b.2))
    (hle m' (f a).1 (f b).1 _ _ hm hQtoP rfl rfl (Metric.mem_ball'.1 (f a).2)
      (Metric.mem_ball'.1 (f b).2))

end Fan

end GarsideBaxter.Orthoscheme
