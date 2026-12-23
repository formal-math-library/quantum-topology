/-
The places of the feet of a configuration on a string picture.
-/
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.Config
import Canon.Lemmas.Kontsevich.Invariance.WordIntegrable

/-!
# The places of the feet of a configuration

Two feet of a configuration of chords and marks on a string picture that lie on one strand
stand at different places, as soon as the chords have different heights and join different edges
(`StringPicture.keyInj_cfg`).  The Kontsevich integral with marks, seen through a functional,
depends on the marks only through the values of the functional on the classes of the
configurations whose chords all join points of their edges
(`StringPicture.markedFn_congr`, `StringPicture.markedValue_append_cons_congr`).
-/

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance Jacobi Jacobi.Forest

namespace StringPicture

variable {m d n n' : ℕ} (N : StringPicture m)

/-- Two places along the strings agree only for the same edge, the same height and the same
last entry. -/
theorem edgeKey_eq_iff {e e' : Fin N.c} {t t' : ℝ} {r r' : ℕ} :
    N.edgeKey e t r = N.edgeKey e' t' r' ↔ e = e' ∧ t = t' ∧ r = r' := by
  unfold edgeKey
  constructor
  · intro h
    have h1 := congrArg ofLex h
    rw [ofLex_toLex, ofLex_toLex, Prod.mk.injEq] at h1
    obtain ⟨he, h2⟩ := h1
    have he' : e = e' := Fin.ext he
    subst he'
    have h3 := congrArg ofLex h2
    rw [ofLex_toLex, ofLex_toLex, Prod.mk.injEq] at h3
    refine ⟨rfl, ?_, h3.2⟩
    have h4 := h3.1
    split_ifs at h4
    · exact h4
    · exact neg_injective h4
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- The comparison of two places along the strings: first the edges, then the heights, downwards
on a descending edge and upwards on an ascending edge, then the last entries. -/
theorem edgeKey_lt_iff {e e' : Fin N.c} {t t' : ℝ} {r r' : ℕ} :
    N.edgeKey e t r < N.edgeKey e' t' r' ↔
      e < e' ∨ e = e' ∧ ((if N.up e then t < t' else t' < t) ∨ t = t' ∧ r < r') := by
  unfold edgeKey
  rw [Prod.Lex.toLex_lt_toLex]
  dsimp only
  rw [Fin.val_fin_lt, Fin.val_inj]
  refine or_congr_right (and_congr_right fun he => ?_)
  subst he
  rw [Prod.Lex.toLex_lt_toLex]
  dsimp only
  split_ifs
  · rfl
  · rw [neg_lt_neg_iff, neg_inj]

/-- Two feet of a configuration on one strand stand at different places, when the chords have
different heights and each of them joins two different edges. -/
theorem keyInj_cfg {w : Fin d → Fin N.c × Fin N.c} (hw : ∀ j, (w j).1 ≠ (w j).2)
    {τ : Fin d → ℝ} (hτ : Function.Injective τ) (μ : Fin n → Fin N.c × ℝ) :
    KeyInj (N.cfgSite w μ) (N.cfgKey w τ μ) := by
  rintro ⟨j | a, b⟩ ⟨j' | a', b'⟩ hs hk
  · change N.edgeKey (N.footEdge w (j, b)) (τ j) 0 = N.edgeKey (N.footEdge w (j', b')) (τ j') 0
      at hk
    obtain ⟨he, ht, -⟩ := N.edgeKey_eq_iff.mp hk
    have hj : j = j' := hτ ht
    subst hj
    have hb : b = b' := by
      cases b <;> cases b'
      · rfl
      · exact absurd he (hw j)
      · exact absurd he.symm (hw j)
      · rfl
    rw [hb]
  · cases b' with
    | false =>
      change N.edgeKey (N.footEdge w (j, b)) (τ j) 0 = N.edgeKey (μ a').1 (μ a').2 ((a' : ℕ) + 1)
        at hk
      exact absurd (N.edgeKey_eq_iff.mp hk).2.2 (Nat.succ_ne_zero _).symm
    | true => exact absurd hs (by simp [cfgSite])
  · cases b with
    | false =>
      change N.edgeKey (μ a).1 (μ a).2 ((a : ℕ) + 1) = N.edgeKey (N.footEdge w (j', b')) (τ j') 0
        at hk
      exact absurd (N.edgeKey_eq_iff.mp hk).2.2 (Nat.succ_ne_zero _)
    | true => exact absurd hs (by simp [cfgSite])
  · cases b <;> cases b'
    · change N.edgeKey (μ a).1 (μ a).2 ((a : ℕ) + 1) = N.edgeKey (μ a').1 (μ a').2 ((a' : ℕ) + 1)
        at hk
      have h := (N.edgeKey_eq_iff.mp hk).2.2
      have ha : a = a' := Fin.ext (Nat.succ_injective h)
      rw [ha]
    · exact absurd hs (by simp [cfgSite])
    · exact absurd hs (by simp [cfgSite])
    · change (toLex (2 * (a : ℕ) + 1, toLex ((0 : ℝ), 0)) : ℕ ×ₗ ℝ ×ₗ ℕ)
        = toLex (2 * (a' : ℕ) + 1, toLex ((0 : ℝ), 0)) at hk
      have h := congrArg (fun x => (ofLex x).1) hk
      have ha : a = a' := Fin.ext (by simpa using h)
      rw [ha]

/-- The Kontsevich integral with marks does not change when the marks are numbered through an
equality of their numbers. -/
theorem markedFn_comp_cast (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ) (d : ℕ) (h : n = n')
    (μ : Fin n' → Fin N.c × ℝ) :
    N.markedFn ℓ d (μ ∘ Fin.cast h) = N.markedFn ℓ d μ := by
  subst h
  rfl

/-- The Kontsevich integral with the marks of a list is the one of any family that lists the
same marks. -/
theorem markedValue_eq_markedFn (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ) (d : ℕ)
    (μ : List (Fin N.c × ℝ)) (h : n = μ.length) :
    N.markedValue ℓ d μ = N.markedFn ℓ d (μ.get ∘ Fin.cast h) :=
  (N.markedFn_comp_cast ℓ d h μ.get).symm

/-- Two families of marks have the same Kontsevich integral with marks, seen through a
functional, when the functional takes the same values on the classes of their configurations
with chords `e < f` at strictly decreasing heights, each chord joining points of its two
edges. -/
theorem markedFn_congr (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ) (d : ℕ)
    {μ μ' : Fin n → Fin N.c × ℝ}
    (H : ∀ (w : Fin d → Fin N.c × Fin N.c) (τ : Fin d → ℝ), (∀ j, (w j).1 < (w j).2) →
      StrictAnti τ → (∀ j, N.Alive (w j).1 (τ j) ∧ N.Alive (w j).2 (τ j)) →
      ℓ (N.cfgClass w τ μ) = ℓ (N.cfgClass w τ μ')) :
    N.markedFn ℓ d μ = N.markedFn ℓ d μ' := by
  unfold markedFn
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs with hw
  · congr 1
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_strictAnti d) fun τ hτ => ?_
    by_cases hal : ∀ j, N.Alive (w j).1 (τ j) ∧ N.Alive (w j).2 (τ j)
    · rw [H w τ hw hτ hal]
    · rw [Picture.wordIntegrand_eq_zero N.toPicture w τ hal, zero_mul, zero_mul]
  · rfl

/-- Replacing one mark of a list: the Kontsevich integral with marks, seen through a functional,
does not change when the functional takes the same values on the classes of the configurations
before and after the replacement, for chords `e < f` at strictly decreasing heights that join
points of their two edges. -/
theorem markedValue_append_cons_congr (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ) (d : ℕ)
    (μ₁ μ₂ : List (Fin N.c × ℝ)) (x y : Fin N.c × ℝ)
    (H : ∀ (w : Fin d → Fin N.c × Fin N.c) (τ : Fin d → ℝ), (∀ j, (w j).1 < (w j).2) →
      StrictAnti τ → (∀ j, N.Alive (w j).1 (τ j) ∧ N.Alive (w j).2 (τ j)) →
      ℓ (N.cfgClass w τ
          (Function.update (μ₁ ++ x :: μ₂).get ⟨μ₁.length, by simp⟩ y))
        = ℓ (N.cfgClass w τ (μ₁ ++ x :: μ₂).get)) :
    N.markedValue ℓ d (μ₁ ++ y :: μ₂) = N.markedValue ℓ d (μ₁ ++ x :: μ₂) := by
  have hlen : (μ₁ ++ x :: μ₂).length = (μ₁ ++ y :: μ₂).length := by simp
  have hget : (μ₁ ++ y :: μ₂).get ∘ Fin.cast hlen
      = Function.update (μ₁ ++ x :: μ₂).get ⟨μ₁.length, by simp⟩ y := by
    funext a
    by_cases ha : a = ⟨μ₁.length, by simp⟩
    · subst ha
      simp
    · rw [Function.update_of_ne ha]
      have ha' : (a : ℕ) ≠ μ₁.length := fun h => ha (Fin.ext h)
      simp only [Function.comp_apply, List.get_eq_getElem, Fin.val_cast]
      rcases lt_or_gt_of_ne ha' with h | h
      · rw [List.getElem_append_left h, List.getElem_append_left h]
      · rw [List.getElem_append_right h.le, List.getElem_append_right h.le]
        obtain ⟨i, hi⟩ : ∃ i, (a : ℕ) - μ₁.length = i + 1 :=
          ⟨(a : ℕ) - μ₁.length - 1, by omega⟩
        simp only [hi, List.getElem_cons_succ]
  rw [N.markedValue_eq_markedFn ℓ d (μ₁ ++ y :: μ₂) hlen, hget]
  exact N.markedFn_congr ℓ d H

end StringPicture

end Milnor

end Kontsevich

end
