/-
Two saddles in `ℝ × S³` in balls that are moved in time.
-/
import Canon.InstantonFloer.FamilyCount
import Canon.Lemmas.InstantonFloer.ClosedCaps
import Canon.Lemmas.InstantonFloer.SaddlePair
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.FrameStructure

/-!
# Two saddles in balls

The two saddles of `SaddlePair` lie in the cylinders over caps of the sphere around `1` and `-1`.
When the parts over balls that contain them are moved in time, the saddles move, and the metric
stays an orbifold metric.

## Main definition

* `saddleCaps c`: closed caps around the two points.

## Main results

* `movedSurface_eq_saddles`, `isOrbifoldMetricAlong_saddles`: the moved surface and metric.
* `isProductOutsidePieces_saddles`: outside the pieces they are products.
-/

open Set SaddlePair SingularInstanton
open InstantonFloer.CubeExample (saddleTime)
open FurtherProofs.SingularCube (productGram_one surfaceConeForm)
open scoped ContDiff Quaternion

noncomputable section

namespace Supplements.InstantonFamilies

section Moved

variable {N : ℕ} {B : Fin N → Set ℍ[ℝ]} {I : Finset (Fin N)} {τ : Fin N → ℝ} {τ' : Fin 2 → ℝ}
  (h : ∀ t x, ‖x‖ = 1 → ∃ a b : ℝ, |a| < 1 / 2 ∧ |b| < 1 / 2 ∧
    movedTime B I τ t x = movedBack a b τ' t x)
include h

/-- **The moved surface**: the saddles at the times `τ' 0 + 1/2` and `τ' 1 + 1/2`. -/
theorem movedSurface_eq_saddles :
    movedSurface B I (surface saddleTime saddleTime) τ = saddles τ' := by
  ext ⟨t, x⟩
  by_cases hx : ‖x‖ = 1
  · obtain ⟨a, b, ha, hb, h⟩ := h t x hx
    rw [← movedBack_mem_iff ha hb, ← h]
    rfl
  · exact iff_of_false (fun h => hx h.1) fun h => hx h.1

/-- **The moved metric** is an orbifold metric along the moved saddles, if the metric `M` to which
the cone form is added stays smooth and positive. -/
theorem isOrbifoldMetricAlong_saddles {M M' : Gram4}
    (hM : ∀ a b, |a| < 1 / 2 → |b| < 1 / 2 → ∀ t x, M (movedBack a b τ' t x) x = M' t x)
    (hs : ∀ μ ν, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => M' p.1 (‖p.2‖⁻¹ • p.2) μ ν) {p | p.2 ≠ 0})
    (hp : ∀ t x, ‖x‖ = 1 → (M' t x).PosDef) :
    IsOrbifoldMetricAlong (saddles τ') (movedGram B I (gram M saddleTime saddleTime) τ) := by
  have key : ∀ t x, ‖x‖ = 1 → movedGram B I (gram M saddleTime saddleTime) τ t x =
      saddlesGram M' τ' t x := fun t x hx => by
    obtain ⟨a, b, ha, hb, h⟩ := h t x hx
    rw [movedGram, h, gram_movedBack ha hb, show (fun t x => M (movedBack a b τ' t x) x) = M' from
      funext fun t => funext fun x => hM a b ha hb t x]
  obtain ⟨h1, h2⟩ := isOrbifoldMetricAlong (isProfile_saddleTime (τ' 0))
    (isProfile_saddleTime (τ' 1)) hs hp
  refine ⟨fun t x hx hS => key t x hx ▸ h1 t x hx hS, fun t x hx => ?_⟩
  obtain ⟨U, ζ, Q, hU, hζ, hQ, h3, h4, h5⟩ := h2 t x hx
  exact ⟨U, ζ, Q, hU, hζ, hQ, h3, fun t x w hw => key t x hw.1 ▸ h4 t x w hw, h5⟩

end Moved

/-- **Outside the pieces** the saddles and their metric are products. -/
theorem isProductOutsidePieces_saddles {N : ℕ} {B : Fin N → Set ℍ[ℝ]} {I : Finset (Fin N)}
    (h : ∀ x, ‖x‖ = 1 → (∀ i ∈ I, x ∉ B i) → |x.re| < 1 / 2) : IsProductOutsidePieces B I
      (surface saddleTime saddleTime) (gram 1 saddleTime saddleTime) := by
  have h1 : productGram 1 = 1 := productGram_one
  let g (s : ℝ) : Gram := fun x k l => (1 : Matrix (Fin 3) (Fin 3) ℝ) k l +
    surfaceConeForm (equation saddleTime saddleTime) s x k.succ l.succ
  exact ⟨g 0, g 1, fun t x hx => ⟨fun h' => (static (s := 0) (h'.imp (fun h => ⟨h, le_rfl⟩)
    fun h' => .inr (h x hx h'))).imp_right fun h _ => h h1.symm, fun h => (static (s := 1) (.inr
      (.inl ⟨h, le_rfl⟩))).imp_right fun h _ => h h1.symm⟩⟩

/-! ### Closed caps -/

/-- The closed caps of the sphere of the height `c` around the points `1` and `-1`. -/
def saddleCaps (c : ℝ) (i : Fin 2) : Set ℍ[ℝ] :=
  {x | ‖x‖ = 1 ∧ c ≤ (star ((![1, -1] : Fin 2 → ℍ[ℝ]) i) * x).re}

variable {c : ℝ}

theorem mem_saddleCaps_zero {x : ℍ[ℝ]} (hx : ‖x‖ = 1) : x ∈ saddleCaps c 0 ↔ c ≤ x.re := by
  simp [saddleCaps, hx]

theorem mem_saddleCaps_one {x : ℍ[ℝ]} (hx : ‖x‖ = 1) : x ∈ saddleCaps c 1 ↔ x.re ≤ -c := by
  simp [saddleCaps, hx, le_neg]

/-- They are closed balls. -/
theorem isClosedBall_saddleCaps (hc : |c| < 1) (i : Fin 2) : IsClosedBall (saddleCaps c i) :=
  isClosedBall_cap (by fin_cases i <;> simp) (abs_lt.1 hc).1 (abs_lt.1 hc).2

/-- The saddles lie in them. -/
theorem mem_saddleCaps (hc : c ≤ 1) (i : Fin 2) : (![1, -1] : Fin 2 → ℍ[ℝ]) i ∈ saddleCaps c i := by
  fin_cases i <;> simpa [saddleCaps] using hc

/-- Caps of a positive height do not meet. -/
theorem pairwiseDisjoint_saddleCaps (hc : 0 < c) (I : Set (Fin 2)) :
    I.PairwiseDisjoint (saddleCaps c) := by
  have h : Disjoint (saddleCaps c 0) (saddleCaps c 1) := disjoint_left.2 fun x h h' => by
    linarith [(mem_saddleCaps_zero h.1).1 h, (mem_saddleCaps_one h.1).1 h']
  rintro i - j - hij
  fin_cases i <;> fin_cases j
  exacts [absurd rfl hij, h, h.symm, absurd rfl hij]

/-- The times in the caps move as the saddles do. -/
theorem exists_movedTime_saddleCaps (hc : |c| < 1 / 2) (τ : Fin 2 → ℝ) (t : ℝ) (x : ℍ[ℝ])
    (hx : ‖x‖ = 1) : ∃ a b : ℝ, |a| < 1 / 2 ∧ |b| < 1 / 2 ∧
      movedTime (saddleCaps c) Finset.univ τ t x = movedBack a b τ t x := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hc
  have key (s : ℝ) : ∃ a : ℝ, |a| < 1 / 2 ∧ (c ≤ s ↔ a < s) := by
    by_cases h : c ≤ s
    · exact ⟨(c - 1 / 2) / 2, abs_lt.2 ⟨by linarith, by linarith⟩, iff_of_true h (by linarith)⟩
    · exact ⟨c, hc, iff_of_false h (by linarith)⟩
  obtain ⟨a, ha, ha'⟩ := key x.re
  obtain ⟨b, hb, hb'⟩ := key (-x.re)
  refine ⟨a, -b, ha, by rwa [abs_neg], ?_⟩
  rw [movedTime, movedBack, Fin.sum_univ_two]
  simp [saddleCaps, indicator_apply, hx, ha', hb', lt_neg]

end Supplements.InstantonFamilies
