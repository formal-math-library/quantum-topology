import Mathlib.Algebra.Order.Group.End
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Stable translation length of a graph automorphism

For an automorphism `e` of a connected graph the numbers `d(v, eⁿ v) / n` converge to a limit
independent of `v`; the orbit displacement is at least the limit times `|k|`, and a positive
limit makes every orbit map a quasi-isometric embedding of the integers.
-/

namespace SimpleGraph

open Filter Topology

variable {V : Type*} {G : SimpleGraph V}

/-- A graph automorphism preserves distances. -/
theorem Iso.dist_map (e : G ≃g G) (hG : G.Connected) (u v : V) :
    G.dist (e u) (e v) = G.dist u v := by
  have key : ∀ (f : G ≃g G) (a b : V), G.dist (f a) (f b) ≤ G.dist a b := by
    intro f a b
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
    exact (dist_le (p.map f.toHom)).trans (by rw [Walk.length_map, hp])
  refine le_antisymm (key e u v) ?_
  simpa using key e.symm (e u) (e v)

/-- Integer powers act additively on orbit distances. -/
theorem dist_zpow_zpow (e : G ≃g G) (hG : G.Connected) (v : V) (i j : ℤ) :
    G.dist ((e ^ i) v) ((e ^ j) v) = G.dist v ((e ^ (j - i)) v) := by
  rw [← Iso.dist_map (e ^ i) hG v ((e ^ (j - i)) v), ← RelIso.mul_apply, ← zpow_add,
    add_sub_cancel]

/-- Displacement by a power is at most the exponent times the displacement by the automorphism. -/
theorem dist_pow_le (e : G ≃g G) (hG : G.Connected) (v : V) :
    ∀ n : ℕ, G.dist v ((e ^ n) v) ≤ n * G.dist v (e v)
  | 0 => by simp
  | n + 1 => by
    have h1 : G.dist v ((e ^ (n + 1)) v) ≤ _ := hG.dist_triangle (v := e v)
    have h2 : G.dist (e v) ((e ^ (n + 1)) v) = G.dist v ((e ^ n) v) := by
      rw [pow_succ', RelIso.mul_apply, Iso.dist_map e hG]
    have := dist_pow_le e hG v n
    rw [h2] at h1
    linarith

/-- An automorphism of a connected graph has a stable translation length `τ`: it is the limit of
`d(v, eⁿ v) / n` for every vertex, it bounds every displacement from below, and when it is
positive all orbit maps are quasi-isometric embeddings. -/
theorem exists_translationLength (e : G ≃g G) (hG : G.Connected) :
    ∃ τ : ℝ,
      (∀ v, Tendsto (fun n : ℕ => (G.dist v ((e ^ n) v) : ℝ) / n) atTop (𝓝 τ)) ∧
      (∀ (v : V) (k : ℤ), τ * |(k : ℝ)| ≤ G.dist v ((e ^ k) v)) ∧
      (0 < τ → ∀ v : V, ∃ L C : ℝ, 1 ≤ L ∧ 0 ≤ C ∧ ∀ i j : ℤ,
        |(i : ℝ) - j| / L - C ≤ G.dist ((e ^ i) v) ((e ^ j) v) ∧
          (G.dist ((e ^ i) v) ((e ^ j) v) : ℝ) ≤ L * |(i : ℝ) - j| + C) := by
  obtain ⟨v₀⟩ := hG.nonempty
  let u : V → ℕ → ℝ := fun v n => G.dist v ((e ^ n) v)
  have hu : ∀ v, Subadditive (u v) := fun v m n => by
    have h1 : G.dist v ((e ^ (m + n)) v) ≤ _ := hG.dist_triangle (v := (e ^ m) v)
    have h2 : G.dist ((e ^ m) v) ((e ^ (m + n)) v) = G.dist v ((e ^ n) v) := by
      rw [pow_add, RelIso.mul_apply, Iso.dist_map (e ^ m) hG]
    rw [h2] at h1
    simp only [u]
    exact_mod_cast h1
  have hbdd : ∀ v, BddBelow (Set.range fun n => u v n / n) := fun v =>
    ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have hlim : ∀ v, Tendsto (fun n : ℕ => u v n / n) atTop (𝓝 (hu v₀).lim) := by
    intro v
    have h0 := (hu v₀).tendsto_lim (hbdd v₀)
    have hd : Tendsto (fun n : ℕ => u v n / n - u v₀ n / n) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_)
        (tendsto_const_div_atTop_nhds_zero_nat (2 * G.dist v v₀ : ℝ))
      rw [Real.norm_eq_abs, ← sub_div, abs_div, Nat.abs_cast]
      gcongr
      have hn : G.dist ((e ^ n) v₀) ((e ^ n) v) = G.dist v₀ v := Iso.dist_map _ hG _ _
      have hn' : G.dist ((e ^ n) v) ((e ^ n) v₀) = G.dist v v₀ := Iso.dist_map _ hG _ _
      have h1 : G.dist v ((e ^ n) v) ≤ _ := hG.dist_triangle (v := v₀)
      have h2 : G.dist v₀ ((e ^ n) v) ≤ _ := hG.dist_triangle (v := (e ^ n) v₀)
      have h3 : G.dist v₀ ((e ^ n) v₀) ≤ _ := hG.dist_triangle (v := v)
      have h4 : G.dist v ((e ^ n) v₀) ≤ _ := hG.dist_triangle (v := (e ^ n) v)
      rw [hn, dist_comm (u := v₀) (v := v)] at h2
      rw [hn'] at h4
      have h5 : G.dist v₀ v = G.dist v v₀ := dist_comm
      simp only [u]
      rw [abs_sub_le_iff]
      constructor <;>
      · rw [sub_le_iff_le_add]
        norm_cast
        omega
    simpa using hd.add h0
  have hlow : ∀ (v : V) (n : ℕ), (hu v₀).lim * n ≤ u v n := by
    intro v n
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [u]
    · rw [← le_div_iff₀ (by positivity)]
      have heq : (hu v₀).lim = (hu v).lim :=
        tendsto_nhds_unique (hlim v) ((hu v).tendsto_lim (hbdd v))
      rw [heq]
      exact (hu v).lim_le_div (hbdd v) hn.ne'
  have hnat : ∀ (v : V) (k : ℤ), G.dist v ((e ^ k) v) = G.dist v ((e ^ k.natAbs) v) := by
    intro v k
    rcases k.natAbs_eq with h | h
    · conv_lhs => rw [h, zpow_natCast]
    · conv_lhs => rw [h, zpow_neg, zpow_natCast]
      rw [← Iso.dist_map (e ^ k.natAbs) hG, ← RelIso.mul_apply, mul_inv_cancel, RelIso.one_apply,
        dist_comm]
  have hzlow : ∀ (v : V) (k : ℤ), (hu v₀).lim * |(k : ℝ)| ≤ G.dist v ((e ^ k) v) := by
    intro v k
    rw [hnat v k, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact hlow v k.natAbs
  refine ⟨(hu v₀).lim, hlim, hzlow, fun hτ v => ?_⟩
  refine ⟨max (max 1 (G.dist v (e v) : ℝ)) (1 / (hu v₀).lim), 0,
    le_max_of_le_left (le_max_left _ _), le_rfl, fun i j => ?_⟩
  set L := max (max 1 (G.dist v (e v) : ℝ)) (1 / (hu v₀).lim)
  have hij : |(i : ℝ) - j| = |((j - i : ℤ) : ℝ)| := by rw [Int.cast_sub, abs_sub_comm]
  rw [sub_zero, add_zero, dist_zpow_zpow e hG v i j, hij]
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ (hzlow v (j - i))
    rw [div_le_iff₀ (lt_max_of_lt_right (by positivity))]
    have hL : 1 ≤ (hu v₀).lim * L := by
      rw [← div_le_iff₀' hτ]
      exact le_max_right _ _
    calc |((j - i : ℤ) : ℝ)| = 1 * |((j - i : ℤ) : ℝ)| := (one_mul _).symm
      _ ≤ (hu v₀).lim * L * |((j - i : ℤ) : ℝ)| := by gcongr
      _ = (hu v₀).lim * |((j - i : ℤ) : ℝ)| * L := by ring
  · rw [hnat, ← Int.cast_abs, ← Nat.cast_natAbs]
    calc (G.dist v ((e ^ (j - i).natAbs) v) : ℝ) ≤ ((j - i).natAbs * G.dist v (e v) : ℕ) := by
          exact_mod_cast dist_pow_le e hG v _
      _ ≤ L * (j - i).natAbs := by
          push_cast
          rw [mul_comm]
          gcongr
          exact le_max_of_le_left (le_max_right _ _)

end SimpleGraph
