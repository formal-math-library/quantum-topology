/-
The two pieces of a surface cut along a curve of a level plane, from the output of a surgery.
-/
import Canon.Lemmas.Knot.LevelPlane

/-!
# The two sides of a level curve in a surgered surface

Let a set `S` of `ℝ³` be surgered along a curve `γ` of the plane `x₀ = a` into two closed disjoint
sets `S₁`, `S₂` which agree with `S` off a compact set `N`, with `S₁ ∩ N` below and `S₂ ∩ N` above
the plane, and with `S` inside `N` near the curve.  Then the parts
`S \ (S₂ ∪ N ∩ {a ≤ x₀})` and `S \ (S₁ ∪ N ∩ {x₀ ≤ a})` of `S` are the traces on `S` of two open
sets; they are disjoint, miss the curve, and near the curve the first contains the points of `S`
below the plane and the second those above.  `Knot.exists_sidePieces_of_surgery` records this,
with the pieces named after two points `p`, `q` of `S₁ ∪ S₂` off `N`, one on each of `S₁`, `S₂`.
-/

open Set

namespace Knot

/-- The two pieces of a surgered surface `S` minus the curve of the surgery: open sets `O₁ ∋ p`,
`O₂ ∋ q` with disjoint connected traces on `S`, off the curve, such that near the curve the
points of `S` on the side of the plane `x₀ = a` given by the sign of `d` lie in `O₁` and those on
the other side in `O₂`.  Here `p` lies on the lower piece `S₁` and `q` on the upper piece `S₂`
when `d < 0`, and the other way round when `0 < d`. -/
theorem exists_sidePieces_of_surgery {S S₁ S₂ N V : Set (EuclideanSpace ℝ (Fin 3))} {a : ℝ}
    {γ : Circle → ℂ} (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂) (hN : IsCompact N)
    (hd : Disjoint S₁ S₂) (hNS : ∀ p, p ∉ N → (p ∈ S₁ ∪ S₂ ↔ p ∈ S))
    (h₁ : ∀ p ∈ N, p ∈ S₁ → p 0 < a) (h₂ : ∀ p ∈ N, p ∈ S₂ → a < p 0)
    (hc₁ : IsConnected (S \ (S₂ ∪ N ∩ {p | a ≤ p 0})))
    (hc₂ : IsConnected (S \ (S₁ ∪ N ∩ {p | p 0 ≤ a})))
    (hγS : ∀ z ∈ range γ, levelPoint a z ∈ S) (hγV : levelPoint a '' range γ ⊆ V)
    (hSV : S ∩ V ⊆ N)
    {p q : EuclideanSpace ℝ (Fin 3)} (hpN : p ∉ N) (hqN : q ∉ N) {d : ℝ}
    (hpos : (p ∈ S₁ ∧ q ∈ S₂ ∧ d < 0) ∨ (p ∈ S₂ ∧ q ∈ S₁ ∧ 0 < d)) :
    ∃ O₁ O₂ : Set (EuclideanSpace ℝ (Fin 3)), IsOpen O₁ ∧ IsOpen O₂ ∧
      IsPreconnected (S ∩ O₁) ∧ IsPreconnected (S ∩ O₂) ∧ Disjoint (S ∩ O₁) (S ∩ O₂) ∧
      (∀ z ∈ range γ, levelPoint a z ∉ O₁ ∪ O₂) ∧ p ∈ O₁ ∧ q ∈ O₂ ∧
      (∀ y ∈ V ∩ S, 0 < (y 0 - a) * d → y ∈ O₁) ∧ ∀ y ∈ V ∩ S, (y 0 - a) * d < 0 → y ∈ O₂ := by
  have hc0 : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  -- the lower piece `L` and the upper piece `U`
  have hLo : IsOpen (S₂ ∪ N ∩ {y | a ≤ y 0})ᶜ :=
    (hS₂.union (hN.isClosed.inter (isClosed_le continuous_const hc0))).isOpen_compl
  have hUo : IsOpen (S₁ ∪ N ∩ {y | y 0 ≤ a})ᶜ :=
    (hS₁.union (hN.isClosed.inter (isClosed_le hc0 continuous_const))).isOpen_compl
  have hdis : Disjoint (S ∩ (S₂ ∪ N ∩ {y | a ≤ y 0})ᶜ) (S ∩ (S₁ ∪ N ∩ {y | y 0 ≤ a})ᶜ) := by
    rw [Set.disjoint_left]
    rintro y ⟨hyS, hy2⟩ ⟨-, hy1⟩
    by_cases hyN : y ∈ N
    · have ha : ¬ a ≤ y 0 := fun h => hy2 (Or.inr ⟨hyN, h⟩)
      have hb : ¬ y 0 ≤ a := fun h => hy1 (Or.inr ⟨hyN, h⟩)
      exact ha (le_of_not_ge hb)
    · rcases (hNS y hyN).2 hyS with h | h
      · exact hy1 (Or.inl h)
      · exact hy2 (Or.inl h)
  have hγL : ∀ z ∈ range γ, levelPoint a z ∉
      (S₂ ∪ N ∩ {y | a ≤ y 0})ᶜ ∪ (S₁ ∪ N ∩ {y | y 0 ≤ a})ᶜ := by
    intro z hz
    have hzN : levelPoint a z ∈ N := hSV ⟨hγS z hz, hγV (mem_image_of_mem _ hz)⟩
    have h0 : levelPoint a z 0 = a := rfl
    rintro (h | h)
    · exact h (Or.inr ⟨hzN, h0.ge⟩)
    · exact h (Or.inr ⟨hzN, h0.le⟩)
  -- membership of the points of `S₁`, `S₂` off `N`
  have hL : ∀ y ∈ S₁, y ∉ N → y ∈ (S₂ ∪ N ∩ {y | a ≤ y 0})ᶜ := by
    rintro y hy hyN (h | h)
    · exact Set.disjoint_left.1 hd hy h
    · exact hyN h.1
  have hU : ∀ y ∈ S₂, y ∉ N → y ∈ (S₁ ∪ N ∩ {y | y 0 ≤ a})ᶜ := by
    rintro y hy hyN (h | h)
    · exact Set.disjoint_left.1 hd h hy
    · exact hyN h.1
  -- the collars
  have hVL : ∀ y ∈ V ∩ S, y 0 < a → y ∈ (S₂ ∪ N ∩ {y | a ≤ y 0})ᶜ := by
    rintro y ⟨hyV, hyS⟩ hya (h | h)
    · exact absurd (h₂ y (hSV ⟨hyS, hyV⟩) h) (not_lt.2 hya.le)
    · exact absurd h.2 (not_le.2 hya)
  have hVU : ∀ y ∈ V ∩ S, a < y 0 → y ∈ (S₁ ∪ N ∩ {y | y 0 ≤ a})ᶜ := by
    rintro y ⟨hyV, hyS⟩ hya (h | h)
    · exact absurd (h₁ y (hSV ⟨hyS, hyV⟩) h) (not_lt.2 hya.le)
    · exact absurd h.2 (not_le.2 hya)
  have e₁ : S ∩ (S₂ ∪ N ∩ {y | a ≤ y 0})ᶜ = S \ (S₂ ∪ N ∩ {y | a ≤ y 0}) := rfl
  have e₂ : S ∩ (S₁ ∪ N ∩ {y | y 0 ≤ a})ᶜ = S \ (S₁ ∪ N ∩ {y | y 0 ≤ a}) := rfl
  rcases hpos with ⟨hp, hq, hd0⟩ | ⟨hp, hq, hd0⟩
  · refine ⟨_, _, hLo, hUo, hc₁.isPreconnected, hc₂.isPreconnected, hdis, hγL, hL p hp hpN,
      hU q hq hqN, fun y hy h => hVL y hy ?_, fun y hy h => hVU y hy ?_⟩
    · have := neg_of_mul_pos_left h hd0.le
      linarith
    · have := pos_of_mul_neg_left h hd0.le
      linarith
  · refine ⟨_, _, hUo, hLo, hc₂.isPreconnected, hc₁.isPreconnected, hdis.symm, ?_, hU p hp hpN,
      hL q hq hqN, fun y hy h => hVU y hy ?_, fun y hy h => hVL y hy ?_⟩
    · intro z hz
      rw [union_comm]
      exact hγL z hz
    · have := pos_of_mul_pos_left h hd0.le
      linarith
    · have := neg_of_mul_neg_left h hd0.le
      linarith

end Knot
