/-
Colourings of the plane about a scanned foam.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.CornerPoints

/-!
# Colourings of the plane about a scanned foam

The colourings of the levels of a picture are the colourings of the plane about the foam.

## Main results

* `FoamCat.SpaceFoam.IsScan.exists_isColourField`: the colouring of the plane.
* `FoamCat.SpaceFoam.IsScan.exists_isLevelColouring`: the colouring of the levels.
-/

open Set Filter Topology FurtherNotions.PlanarIsotopy

namespace FoamCat.SpaceFoam

variable {K : Type*} {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {F : SpaceFoam ι} {N : ℕ} {x : List ℕ}
  {D : List Layer} {z : ℕ → ℂ} {a b : ℕ → ℕ} {ν : ℂ → ℂ} {d e : ℂ → ℕ → K}
  {Φ : ℕ → ℕ → Prop → K} {k : ℕ}

/-- The crossings and dots are among the nodes. -/
theorem IsScan.exists_eq_of_mem_corners (hF : F.IsLeftDirected κ N) (hs : F.IsScan κ x D z a b)
    {q : ℂ} (hq : q ∈ F.corners) : ∃ k < D.length, q = z k := by
  obtain ⟨k, hk, h, -⟩ := (hs.mem_corners_iff hF).1 hq
  exact ⟨k, hk, h.symm⟩

/-- The nodes that are crossings or dots. -/
theorem IsScan.isDisc_iff (hF : F.IsLeftDirected κ N) (hs : F.IsScan κ x D z a b)
    (hk : k < D.length) : D[k].2.1.IsDisc ↔ z k ∈ F.corners := by
  refine ⟨fun h => (hs.mem_corners_iff hF).2 ⟨k, hk, rfl, h⟩, fun h => ?_⟩
  obtain ⟨j, hj, h₁, h₂⟩ := (hs.mem_corners_iff hF).1 h
  rcases lt_trichotomy j k with h₃ | rfl | h₃
  · exact absurd (congrArg Complex.im h₁) (hs.isScanned.im_lt j k h₃ hk).ne
  · exact h₂
  · exact absurd (congrArg Complex.im h₁) (hs.isScanned.im_lt k j h₃ hj).ne'

/-- Next to a minimum or maximum all strands that end there have one colour. -/
theorem nodeRule_iff_exists {d e : ℕ → K} {r : ℕ} {g : Node} {c c' : ℕ → Prop → K}
    (hg : ¬g.IsDisc) : NodeRule d e r g c c' ↔
      ∃ κ, (∀ j < g.dom.length, c j True = κ) ∧ ∀ j < g.cod.length, c' j True = κ := by
  have key : ∀ c : ℕ → Prop → K, c 0 True = c 1 True ↔ ∃ κ, ∀ j < 2, c j True = κ := fun c =>
    ⟨fun h => ⟨_, fun j hj => by interval_cases j; exacts [rfl, h.symm]⟩,
      fun ⟨κ, h⟩ => (h 0 two_pos).trans (h 1 one_lt_two).symm⟩
  cases g with
  | cup m => simpa [NodeRule, Node.dom, Node.cod] using key c'
  | cap m => simpa [NodeRule, Node.dom, Node.cod] using key c
  | cross i j => exact (hg trivial).elim
  | dot m i j => exact (hg trivial).elim

/-- The levels of a picture are coloured as the rows of the foam, with the colours `d` and `e` at
the crossings and dots. -/
theorem IsScan.isLevelColouring_iff (hF : F.IsLeftDirected κ N) (hs : F.IsScan κ x D z a b) :
    IsLevelColouring (F.decorate ν z D) d e Φ ↔
      IsRowColouring F.trace F.corners z D.length a b Φ ∧
      ∀ k (hk : k < D.length), z k ∈ F.corners → NodeRule (d (ν (z k))) (e (ν (z k)))
        (F.turns (z k) D[k].2.1) D[k].2.1 (fun t => Φ k (leftCount F.trace (z k) + t))
        fun t => Φ (k + 1) (leftCount F.trace (z k) + t) := by
  have hlen : (F.decorate ν z D).length = D.length := F.length_decorate ν z D
  have hget : ∀ k (hk : k < D.length), (F.decorate ν z D)[k]'(hlen.symm ▸ hk) =
      (D[k], ν (z k), F.turns (z k) D[k].2.1) := fun k hk => by simp [decorate]
  have hleg : ∀ k (hk : k < D.length), z k ∉ F.corners → (NodeRule (d (ν (z k))) (e (ν (z k)))
      (F.turns (z k) D[k].2.1) D[k].2.1 (fun t => Φ k (leftCount F.trace (z k) + t))
      (fun t => Φ (k + 1) (leftCount F.trace (z k) + t)) ↔
        ∃ κ, (∀ j < a k, Φ k (leftCount F.trace (z k) + j) True = κ) ∧
          ∀ j < b k, Φ (k + 1) (leftCount F.trace (z k) + j) True = κ) := fun k hk hc => by
    rw [nodeRule_iff_exists ((hs.isDisc_iff hF hk).not.2 hc), hs.dom k hk, hs.cod k hk]
  constructor
  · intro h
    have h₀ : ∀ k (hk : k < D.length), NodeRule (d (ν (z k))) (e (ν (z k)))
        (F.turns (z k) D[k].2.1) D[k].2.1 (fun t => Φ k (leftCount F.trace (z k) + t))
        fun t => Φ (k + 1) (leftCount F.trace (z k) + t) := fun k hk => by
      simpa only [hget k hk, hs.leftCount_eq k hk] using h.node k (hlen.symm ▸ hk)
    refine ⟨⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
      fun k hk hc => (hleg k hk hc).1 (h₀ k hk)⟩, fun k hk _ => h₀ k hk⟩
    · simpa only [hget k hk, hs.leftCount_eq k hk] using h.gap k (hlen.symm ▸ hk)
    · simpa only [hget k hk, hs.leftCount_eq k hk] using h.strand k (hlen.symm ▸ hk)
    · simpa only [hget k hk, hs.leftCount_eq k hk, hs.dom k hk, hs.cod k hk] using
        h.right k (hlen.symm ▸ hk)
  · rintro ⟨h, h'⟩
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩ <;>
      rw [hlen] at hk <;> rw [hget k hk, ← hs.leftCount_eq k hk]
    · exact h.gap k hk
    · exact h.strand k hk
    · rw [← hs.dom k hk, ← hs.cod k hk]
      exact h.right k hk
    · by_cases hc : z k ∈ F.corners
      exacts [h' k hk hc, (hleg k hk hc).2 (h.leg k hk hc)]

/-- The colours next to a crossing or dot in the levels are those around it in the plane. -/
theorem IsScan.nodeRule_iff (hF : F.IsLeftDirected κ N) (hs : F.IsScan κ x D z a b) {h : ℂ → K}
    (hh : IsField F.trace F.corners h) {c : ℕ → Prop → K}
    (hΦ : ∀ y, (∀ k < D.length, (z k).im ≠ y) → IsRowAt F.trace h c y (Φ (storey z D.length y)))
    (hk : k < D.length) (hc : z k ∈ F.corners) (d e : ℕ → K) :
    NodeRule d e (F.turns (z k) D[k].2.1) D[k].2.1 (fun t => Φ k (leftCount F.trace (z k) + t))
        (fun t => Φ (k + 1) (leftCount F.trace (z k) + t)) ↔
      (∀ i j, i < j → F.gap i (z k) = 0 → F.gap j (z k) = 0 →
        IsAround (F.gap i) (F.gap j) (z k) h d e) ∧
      ∀ i, F.dot i = z k → ∀ᶠ q in 𝓝[≠] z k, h q = d 0 := by
  have hV := fun q => hs.exists_eq_of_mem_corners hF (q := q)
  have h₁ := hs.isNodeAt k hk
  have h₂ := hs.dom k hk
  have h₃ := hs.cod k hk
  have h₄ := (hs.isDisc_iff hF hk).2 hc
  revert h₁ h₂ h₃ h₄
  generalize D[k].2.1 = g
  intro h₁ h₂ h₃ h₄
  cases g with
  | cup m => exact h₄.elim
  | cap m => exact h₄.elim
  | cross i j =>
    refine (nodeRule_cross_iff hF hs.isScanned hV hh hΦ hk h₁ h₂ h₃ d e).trans
      ⟨fun H => ⟨fun i' j' hij hi hj => ?_, fun m hm => (h₁.2.2.2.2.2.2 m hm).elim⟩, fun H => ?_⟩
    · have h₅ : ∀ m, F.gap m (z k) = 0 → m = i ∨ m = j := fun m hm => by
        by_contra h₅
        rw [not_or] at h₅
        exact h₁.2.2.2.2.2.1 m h₅.1 h₅.2 hm
      obtain ⟨rfl, rfl⟩ : i' = min i j ∧ j' = max i j := by
        have := h₅ i' hi
        have := h₅ j' hj
        omega
      exact H
    · rcases lt_trichotomy i j with hij | rfl | hij
      · rw [min_eq_left hij.le, max_eq_right hij.le]
        exact H.1 i j hij h₁.1 h₁.2.1
      · exact (lt_irrefl _ h₁.2.2.2.2.1).elim
      · rw [min_eq_right hij.le, max_eq_left hij.le]
        exact H.1 j i hij h₁.2.1 h₁.1
  | dot m i j =>
    refine (nodeRule_dot_iff hs.isScanned hV hh hΦ hk h₂ h₃ d e _).trans
      ⟨fun H => ⟨fun i _ _ hi => (h₁.1 i hi).elim, fun _ _ => H⟩, fun H => ?_⟩
    obtain ⟨i, hi, -⟩ := h₁.2
    exact H.2 i hi

/-- A colouring of the levels gives a colouring of the plane. -/
theorem IsScan.exists_isColourField (hF : F.IsLeftDirected κ N) (hs : F.IsScan κ x D z a b)
    (hΦ : IsLevelColouring (F.decorate ν z D) d e Φ) :
    ∃ (h : ℂ → K) (c : ℕ → Prop → K), F.IsColourField ν d e h ∧
      ∀ y, (∀ k < D.length, (z k).im ≠ y) →
        IsRowAt F.trace h c y (Φ (storey z D.length y)) := by
  obtain ⟨h₁, h₂⟩ := (hs.isLevelColouring_iff hF).1 hΦ
  obtain ⟨h, c, hh, hc⟩ := hs.isScanned.exists_isField
    (fun q => hs.exists_eq_of_mem_corners hF) h₁
  refine ⟨h, c, ⟨hh, fun i j q hij hi hj => ?_, fun i => ?_⟩, hc⟩
  · have hq : q ∈ F.corners := .inr ⟨i, j, hij.ne, hi, hj⟩
    obtain ⟨k, hk, rfl⟩ := hs.exists_eq_of_mem_corners hF hq
    exact ((hs.nodeRule_iff hF hh hc hk hq _ _).1 (h₂ k hk hq)).1 i j hij hi hj
  · have hq : F.dot i ∈ F.corners := .inl ⟨i, rfl⟩
    obtain ⟨k, hk, h₃⟩ := hs.exists_eq_of_mem_corners hF hq
    rw [h₃] at hq ⊢
    exact ((hs.nodeRule_iff hF hh hc hk hq _ _).1 (h₂ k hk hq)).2 i h₃

/-- A colouring of the plane gives a colouring of the levels. -/
theorem IsScan.exists_isLevelColouring (hF : F.IsLeftDirected κ N) (hs : F.IsScan κ x D z a b)
    {h : ℂ → K} (hh : F.IsColourField ν d e h) (c : ℕ → Prop → K) :
    ∃ Φ, IsLevelColouring (F.decorate ν z D) d e Φ ∧
      ∀ y, (∀ k < D.length, (z k).im ≠ y) →
        IsRowAt F.trace h c y (Φ (storey z D.length y)) := by
  obtain ⟨Φ, h₁, h₂⟩ := hs.isScanned.exists_isRowColouring
    (fun q => hs.exists_eq_of_mem_corners hF) hh.isField c
  refine ⟨Φ, (hs.isLevelColouring_iff hF).2 ⟨h₁, fun k hk hc => ?_⟩, h₂⟩
  exact (hs.nodeRule_iff hF hh.isField h₂ hk hc _ _).2
    ⟨fun i j => hh.isAround i j _, fun i hi => hi ▸ hh.dot i⟩

end FoamCat.SpaceFoam
