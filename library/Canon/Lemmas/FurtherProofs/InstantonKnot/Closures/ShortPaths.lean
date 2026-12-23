/-
Cocycles that are trivial on short loops, as functions of two nearby points.
-/
import Canon.Lemmas.FundamentalGroup.CocycleUnion
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Values of a cocycle on short paths

Let `Φ` be a cocycle on the paths inside a set `O` of a metric space which is trivial on the loops
near each point of `O`.  Its value on a short path depends only on the end points, so it is a
function of two nearby points.  There is one function that does this near all points of `O` at once.

## Main results

* `InstantonKnot.exists_forall_path_eq`
-/

open Set Metric Topology

namespace FurtherProofs.InstantonKnot

variable {X H : Type*} [PseudoMetricSpace X] [Group H] {O : Set X} {Φ : ∀ a b : X, Path a b → H}

/-- If a cocycle is trivial on the loops near each point of a set, there is a function of two points
which near each point of the set is the value of the cocycle on all short paths between them. -/
theorem exists_forall_path_eq [LocallyPathConnectedSpace X] (hΦ : VanKampen.IsCocycleOn O Φ)
    (hloc : ∀ z ∈ O, ∃ N ∈ 𝓝 z, N ⊆ O ∧
      ∀ {a : X} (p : Path a a), (∀ t, p t ∈ N) → Φ a a p = 1) :
    ∃ ε : X → X → H, ∀ z ∈ O, ∃ N ∈ 𝓝 z, IsPathConnected N ∧ N ⊆ O ∧
      ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ N) → ε a b = Φ a b p := by
  classical
  -- the balls without values
  let P : ℕ → X → Prop := fun n x => ball x ((1 / 2) ^ n) ⊆ O ∧
    ∀ {a : X} (p : Path a a), (∀ t, p t ∈ ball x ((1 / 2) ^ n)) → Φ a a p = 1
  have hP : ∀ x ∈ O, ∃ n, P n x := by
    intro x hx
    obtain ⟨N, hN, hNO, hN1⟩ := hloc x hx
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hN
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
    have hsub := (ball_subset_ball hn.le).trans hball
    exact ⟨n, hsub.trans hNO, fun p hp => hN1 p fun t => hsub (hp t)⟩
  have hmono : ∀ {m n x y}, P n x → ball y ((1 / 2) ^ m) ⊆ ball x ((1 / 2) ^ n) → P m y :=
    fun h hs => ⟨hs.trans h.1, fun p hp => h.2 p fun t => hs (hp t)⟩
  let ν : X → ℕ := fun x => if h : ∃ n, P n x then Nat.find h else 0
  have hν : ∀ x ∈ O, P (ν x) x := fun x hx => by
    simp only [ν, dif_pos (hP x hx)]
    exact Nat.find_spec (hP x hx)
  have hνle : ∀ {m x}, P m x → ν x ≤ m := fun {m x} h => by
    simp only [ν, dif_pos (⟨m, h⟩ : ∃ n, P n x)]
    exact Nat.find_min' _ h
  let ε : X → X → H := fun a b =>
    if h : ∃ p : Path a b, ∀ t, p t ∈ ball a ((1 / 2) ^ ν a) then Φ a b h.choose else 1
  -- two paths in a ball without values
  have heq : ∀ {x}, x ∈ O → ∀ {a b : X} (p q : Path a b), (∀ t, p t ∈ ball x ((1 / 2) ^ ν x)) →
      (∀ t, q t ∈ ball x ((1 / 2) ^ ν x)) → Φ a b p = Φ a b q := by
    intro x hx a b p q hp hq
    have hO := (hν x hx).1
    have h1 := (hν x hx).2 (p.trans q.symm) (Path.trans_mem hp (Path.symm_mem hq))
    have h2 := (hν x hx).2 (q.trans q.symm) (Path.trans_mem hq (Path.symm_mem hq))
    rw [hΦ.1 _ _ (fun t => hO (hp t)) fun t => hO (Path.symm_mem hq t)] at h1
    rw [hΦ.1 _ _ (fun t => hO (hq t)) fun t => hO (Path.symm_mem hq t)] at h2
    exact mul_right_cancel (h1.trans h2.symm)
  refine ⟨ε, fun z hz => ?_⟩
  set r : ℝ := (1 / 2) ^ ν z with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨N, ⟨hN, hNc⟩, hNr⟩ := (LocallyPathConnectedSpace.path_connected_basis z).mem_iff.1
    (ball_mem_nhds z (ε := r / 8) (by linarith))
  have hNO : N ⊆ O := fun a ha => (hν z hz).1 (ball_subset_ball (by linarith) (hNr ha))
  refine ⟨N, hN, hNc, hNO, fun {a b} p hp => ?_⟩
  have ha : a ∈ N := p.source ▸ hp 0
  have hda : dist a z < r / 8 := hNr ha
  have hPa : P (ν z + 1) a := by
    refine hmono (hν z hz) fun y hy => ?_
    have hy' : dist y a < r * (1 / 2) := by rw [hr, ← pow_succ]; exact hy
    have := dist_triangle y a z
    exact mem_ball.2 (show dist y z < r by linarith)
  have hball : ∀ t, p t ∈ ball a ((1 / 2) ^ ν a) := by
    intro t
    have h1 : dist (p t) z < r / 8 := hNr (hp t)
    have h2 : r * (1 / 2) ≤ (1 / 2) ^ ν a := by
      rw [hr, ← pow_succ]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hνle hPa)
    have := dist_triangle_right (p t) a z
    exact mem_ball.2 (by linarith)
  have h : ∃ p : Path a b, ∀ t, p t ∈ ball a ((1 / 2) ^ ν a) := ⟨p, hball⟩
  simp only [ε, dif_pos h]
  exact heq (hNO ha) _ _ h.choose_spec hball

end FurtherProofs.InstantonKnot
