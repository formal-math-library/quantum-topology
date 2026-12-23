/-
What is left of a relative 2-handlebody after a loop through its last 1-handle is deleted.
-/
import Canon.Lemmas.FurtherNotions.KirbyErase.Deleted
import Canon.Lemmas.FurtherNotions.KirbyErase.Shapes
import Canon.Lemmas.FurtherNotions.KirbySlide.AddPair
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardLink
import Canon.Lemmas.Tangle.FramedTensorIsotopy

/-!
# The standard form after a loop and its handle are deleted

The framed link of a relative 2-handlebody consists of a loop through the last standing 1-handle and
of the framed link of the standard form over the other handles.  If the tangle of the latter has
only vertical lines and high cups at the heights of the loop, the loop and the handle are a
cancelling pair, and what is left is in standard form.

## Main results

* `FurtherNotions.KirbyErase.lt_or_lt_of_mem`: the place of the framed link that is left.
* `FurtherNotions.KirbyErase.exists_isBuiltFrom_isCancellingPair`
-/

open Set Function Metric Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyErase

open RelativeHandlebody

variable {a c s m t n : ℕ} {k : ℕ → ℕ} {ε x₀ : ℝ} {S : FramedTangleB a c} {X : Set ℝ}
  {G : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}

/-- The legs of the first `i + 1` handles lie to the left of the next handle. -/
theorem lt_of_mem_legs {i n : ℕ} {p : Space} (hp : p ∈ legs i n ε) : p 0 < 2 * i + 7 / 4 := by
  obtain ⟨h0, -, j, hj, h⟩ := hp
  have h1 := (spread_pos h0).le
  have h2 := spread_le_one (p 2)
  have h3 := abs_lt.1 (abs_offset_lt hj)
  obtain h | h := h <;> rw [h] <;> nlinarith

/-- The lower legs lie to the left of the next handle. -/
theorem lt_of_mem_lowerLegs {p : Space} (hp : p ∈ lowerLegs s m k ε) :
    p 0 < 2 * (s + m : ℕ) - 1 / 4 := by
  obtain ⟨-, ⟨i, hi, h⟩ | ⟨i, hi, h⟩⟩ := hp
  · have h1 := lt_of_mem_legs h
    have h2 : (i : ℝ) + 1 ≤ (s + m : ℕ) := by exact_mod_cast (by omega : i + 1 ≤ s + m)
    linarith
  · have h1 := lt_of_mem_legs h
    have h2 : ((s + i : ℕ) : ℝ) + 1 ≤ (s + m : ℕ) := by
      exact_mod_cast (by omega : s + i + 1 ≤ s + m)
    have h3 : (raise (-1 / 2) p) 0 = p 0 := by simp [raise]
    rw [h3] at h1
    linarith

/-- The framed link over vertical lines, cups and a tangle above them lies to the left of the next
handle or high above it. -/
theorem lt_or_lt_of_mem (hS : IsPlaced s t m k S) (hS2 : 2 < S.height)
    (hG : S.framing = upright (lines X ∪ cups x₀ n) ∪ G)
    (hG2 : ∀ q ∈ G, ∀ r, |r| ≤ ε → 2 < (q.1 + r • q.2).2.2) {p : Space}
    (hp : p ∈ lowerLegs s m k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t (S.height + 2) ε) :
    p 0 < 2 * (s + m : ℕ) - 1 / 4 ∨ 3 < p 2 := by
  obtain (h | ⟨p, ⟨q, hq, r, hr, e⟩, rfl⟩) | h := hp
  · exact Or.inl (lt_of_mem_lowerLegs h)
  · have e0 : (raise 1 p) 0 = p 0 := by simp [raise]
    have e2 : (raise 1 p) 2 = p 2 + 1 := by simp [raise]
    rw [e0, e2]
    have h0 := congrArg Prod.fst e
    have h2 := congrArg (fun x => x.2.2) e
    dsimp only at h0 h2
    rw [hG] at hq
    obtain ⟨⟨x, z⟩, hx | ⟨hz, j, hj, v, hv⟩, rfl⟩ | hq := hq
    · have h3 : ((x, 0, 0), (0, -1, 0)) ∈ S.framing := by
        rw [hG]
        exact Or.inl ⟨(x, 0), Or.inl ⟨hx.1, by simp⟩, rfl⟩
      have h4 := lt_of_mem_lowerLegs ((hS.bottom x).1 (S.fst_mem_carrier_of_mem_framing h3))
      left
      simpa [h0] using h4
    · right
      have h3 := congrArg Prod.snd hv
      simp only [arch] at h3
      have h4 : p 2 = z := by simpa using h2
      have h5 : (0 : ℝ) ≤ (j + 1) / (n + 1) := by positivity
      rw [h4, h3]
      nlinarith [sq_nonneg v]
    · right
      have := hG2 q hq r hr
      linarith
  · right
    linarith [h.1]

/-- **The rest after a loop through the last handle is deleted**: if the framed link consists of a
loop through the last standing handle and of the framed link of the standard form over the other
handles, the loop and the handle are a cancelling pair. -/
theorem exists_isBuiltFrom_isCancellingPair {W : Handlebody s t} (hS : IsPlaced s t m k S)
    (hε : IsThin ε S) (hS2 : 2 < S.height) (hG : S.framing = upright (lines X ∪ cups x₀ n) ∪ G)
    (hG2 : ∀ q ∈ G, ∀ r, |r| ≤ ε → 2 < (q.1 + r • q.2).2.2) (hh : W.height = S.height + 2)
    (hV : W.handles = {φ | ∃ i < m + 1, φ = standardFoot (s + i) (1 / 2)}) {c' : ℝ} {γ : ℝ → Space}
    {f : ℝ × ℝ → Space} (hf : W.region.IsHoop (standardFoot (s + m) (1 / 2)) c' γ f)
    (hfY : f '' {p | -1 < c' * p.1 ∧ -1 < c' * (1 - p.1) ∧ |p.2| ≤ 1} ⊆
      {p | 2 * (s + m : ℕ) - 1 / 4 ≤ p 0 ∧ p 2 ≤ 3})
    (hW : W.trace = ((W.region.outside : Set Space) ∩
      (lowerLegs s m k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t W.height ε)) ∪
        f '' {p | -1 < c' * p.1 ∧ -1 < c' * (1 - p.1) ∧ |p.2| ≤ 1}) :
    ∃ W' : Handlebody s t, W'.IsBuiltFrom m k S ∧ W'.IsCancellingPair W := by
  obtain ⟨W', hB, htr⟩ := hS.exists_isBuiltFrom hε
  obtain ⟨K, hK, hK1, hK2⟩ := hf.exists_runsOnce
  have hleft : ∀ p ∈ lowerLegs s m k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t (S.height + 2) ε,
      p 0 < 2 * (s + m : ℕ) - 1 / 4 ∨ 3 < p 2 := fun p hp => lt_or_lt_of_mem hS hS2 hG hG2 hp
  have hleft' : ∀ p ∈ W'.trace, p 0 < 2 * (s + m : ℕ) - 1 / 4 ∨ 3 < p 2 := fun p hp => by
    rw [htr, hB.height_eq] at hp
    exact hleft p hp.2
  have hball : ∀ b, ∀ v ∈ closedBall (0 : Space) 2,
      2 * (s + m : ℕ) - 1 / 4 ≤ standardFoot (s + m) (1 / 2) b v 0 ∧
        standardFoot (s + m) (1 / 2) b v 2 ≤ 3 := fun b v hv => by
    have h0 := abs_le.1 (abs_apply_le hv 0)
    have h2 := abs_le.1 (abs_apply_le hv 2)
    rw [standardFoot_apply_two, standardFoot_apply_zero]
    constructor
    · cases b <;> simp <;> linarith
    · linarith
  have hφ : standardFoot (s + m) (1 / 2) ∉ W'.handles := by
    rw [hB.handles_eq]
    rintro ⟨i, hi, e⟩
    have h0 := congrArg (fun φ : AttachingMap => φ false 0 0) e
    simp [standardFoot] at h0
    omega
  have hins : W.handles = insert (standardFoot (s + m) (1 / 2)) W'.handles := by
    rw [hV, hB.handles_eq]
    ext φ
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain h | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
      · exact Or.inr ⟨i, h, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨m, m.lt_succ_self, rfl⟩
      · exact ⟨i, hi.trans m.lt_succ_self, rfl⟩
  have hhW : W.height = W'.height := hh.trans hB.height_eq.symm
  have hout : ∀ p ∈ lowerLegs s m k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t W.height ε,
      p ∈ W.region.outside ↔ p ∈ W'.region.outside := fun p hp => by
    have h1 : p ∉ ⋃ b, standardFoot (s + m) (1 / 2) b '' closedBall 0 (1 / 2) := fun h => by
      obtain ⟨b, v, hv, rfl⟩ := mem_iUnion.1 h
      have h2 := hball b v (closedBall_subset_closedBall (by norm_num) hv)
      rw [hh] at hp
      obtain h | h := hleft _ hp <;> linarith
    show p ∈ (slab W.height : Set Space) \ ⋃ φ ∈ W.region.feet, ⋃ b, φ b '' closedBall 0 (1 / 2) ↔
      p ∈ (slab W'.height : Set Space) \ ⋃ φ ∈ W'.region.feet, ⋃ b, φ b '' closedBall 0 (1 / 2)
    rw [(Handlebody.notMem_feet hφ hhW hins).2, hhW, biUnion_insert]
    exact and_congr_right fun _ => not_congr (or_iff_right h1)
  refine ⟨W', hB, _, hφ, hhW, hins, ?_, K, hK, hK1, ?_, ?_⟩
  · refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨_, rfl, b, v, hv, rfl⟩ := hp'
    have := hball b v hv
    obtain h | h := hleft' _ hp <;> linarith
  · rw [hK2]
    refine disjoint_left.2 fun p hp hp' => ?_
    have := hfY hp'
    obtain h | h := hleft' _ hp <;> linarith [this.1, this.2]
  · rw [hK2, hW, htr, ← hhW]
    congr 1
    ext p
    exact ⟨fun h => ⟨(hout p h.2).1 h.1, h.2⟩, fun h => ⟨(hout p h.2).2 h.1, h.2⟩⟩

end FurtherNotions.KirbyErase

end
