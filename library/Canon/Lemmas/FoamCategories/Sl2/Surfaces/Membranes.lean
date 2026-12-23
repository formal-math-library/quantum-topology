/-
The matrices of the membranes in the surfaces of sl2 foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Levels

/-!
# Membranes between two rows

The membrane of an elementary foam changes the height at one brick. It lies between two rows, in
the column between the uprights at which the labels change there. Its matrix on families of heights
moves some pigments at this brick.

* `FoamCat.Sl2.IsMembrane.exists_matrix`: the matrix of a membrane.
* `FoamCat.Sl2.Shows.eq_brick`: where its brick is.
* `FoamCat.Sl2.IsMembrane.exists_weights`: both together.
-/

open PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ} {H H' : ℤ × ℤ →₀ ℤ}

/-- The matrix of a membrane. -/
theorem IsMembrane.exists_matrix {S : FoamBetween (web H) (web H')} (hS : IsMembrane S) :
    ∃ (p : ℤ × ℤ) (e : ℤ) (k : ℕ)
      (W : Matrix (HeightFamily H 2) (HeightFamily H' 2) (RatFunInt 2)),
      (e = 1 ∨ e = -1) ∧ 0 < k ∧ H' = H + single p (e * k) ∧ HasWeights S W ∧
        ∀ b a, W b a = open Classical in
          if ∀ x, a.1 x = b.1 x + single p (if a.1 x p ≠ b.1 x p then e else 0) then
            stepWeight p b.1 a.1 else 0 := by
  have key : ∀ {p : ℤ × ℤ} {e : ℤ} {k : ℕ} {P : Fin 6 → ℝ × ℝ}
      (h : IsPolygonStep (web H) (web H') k P (hexCentre p)), 0 < k →
      (P = hexPoint p ∧ e = 1) ∨ (P = hexPoint p ∘ Fin.rev ∧ e = -1) → H' = H + single p (e * k) →
      ∃ W : Matrix (HeightFamily H 2) (HeightFamily H' 2) (RatFunInt 2),
        HasWeights (FoamBetween.polygonStep h 1) W ∧ ∀ b a, W b a = open Classical in
          if ∀ x, a.1 x = b.1 x + single p (if a.1 x p ≠ b.1 x p then e else 0) then
            stepWeight p b.1 a.1 else 0 := fun {p e k P} h hk hP hH => by
    refine ⟨_, hasWeights_step h 1 hP hH, fun b a => ?_⟩
    subst hH
    split_ifs with hx
    · have he : e ≠ 0 := by rcases hP with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
      rw [stepNumerator, dif_pos (card_moved he b a hx)]
      simp
    · rfl
  cases hS with
  | raise p hk =>
    obtain ⟨W, h, h'⟩ := key (isPolygonStep_raise _ p hk) hk (Or.inl ⟨rfl, rfl⟩) (by simp)
    exact ⟨p, 1, _, W, Or.inl rfl, hk, by simp, h, h'⟩
  | lower p hk =>
    obtain ⟨W, h, h'⟩ := key (isPolygonStep_lower _ p hk) hk (Or.inr ⟨rfl, rfl⟩) (by simp)
    exact ⟨p, -1, _, W, Or.inr rfl, hk, by simp, h, h'⟩

variable {ℓ : Labels m} {w w' : Rows m} {x₁ x₂ y₁ y₂ : Option (Rung m)}

/-- If the labels between two rows change at a rung and the height at one brick, the brick is the
one between the uprights of the rung. -/
theorem Shows.eq_brick {p : ℤ × ℤ} {d : ℤ} (hH : Shows ℓ (w ++ [x₁, x₂] ++ w') H)
    (hH' : Shows ℓ (w ++ [y₁, y₂] ++ w') H') (hd : H' = H + single p d) {r : Rung m}
    (h : wordAct Rung.act (y₂ :: w').reduceOption (some ℓ) =
      r.act (wordAct Rung.act (x₂ :: w').reduceOption (some ℓ))) :
    p = (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) ∧ d = r.step.1 * r.label := by
  have drop₁ : ∀ z₁ z₂ : Option (Rung m), (w ++ [z₁, z₂] ++ w').drop (w.length + 1) = z₂ :: w' :=
    fun z₁ z₂ => by
      rw [show w ++ [z₁, z₂] ++ w' = (w ++ [z₁]) ++ (z₂ :: w') by simp, List.drop_left' (by simp)]
  have drop₂ : ∀ z₁ z₂ : Option (Rung m), (w ++ [z₁, z₂] ++ w').drop (w.length + 2) = w' :=
    fun z₁ z₂ => List.drop_left' (by simp)
  obtain ⟨ℓ₁, h₁, e₁⟩ := hH (w.length + 1) (by simp)
  obtain ⟨ℓ₂, h₂, e₂⟩ := hH (w.length + 2) (by simp)
  obtain ⟨ℓ₃, h₃, e₃⟩ := hH' (w.length + 1) (by simp)
  obtain ⟨ℓ₄, h₄, e₄⟩ := hH' (w.length + 2) (by simp)
  rw [drop₁] at h₁ h₃
  rw [drop₂] at h₂ h₄
  obtain rfl := Option.some_injective _ (h₂.symm.trans h₄)
  rw [h₁, h₃] at h
  have hm := r.step.2.2
  have hsum := labelSum_act h.symm
  have hne : (r.step.1 : ℤ) * r.label ≠ 0 :=
    mul_ne_zero r.step.1.ne_zero (by cases r <;> simp [Rung.label])
  have key : ∀ q, H' q - H q = if p = q then d else 0 := fun q => by
    rw [hd, Finsupp.add_apply, Finsupp.single_apply]
    ring
  have h₀ : H' (0, 0) = H (0, 0) := by
    have k₀ := key (((0 : ℕ) : ℤ), ((w.length + 2 : ℕ) : ℤ))
    have k₁ := key (((1 : ℕ) : ℤ), ((w.length + 2 : ℕ) : ℤ))
    rw [e₂ 0 (by omega), e₄ 0 (by omega)] at k₀
    rw [e₂ 1 (by omega), e₄ 1 (by omega)] at k₁
    split_ifs at k₀ k₁ with c₀ c₁
    · exact absurd (congrArg Prod.fst (c₀.symm.trans c₁)) (by simp)
    all_goals omega
  have hi := key ((((r.step.2 : ℕ) + 1 : ℕ) : ℤ), ((w.length + 1 : ℕ) : ℤ))
  have hs := hsum ((r.step.2 : ℕ) + 1)
  unfold labelSum at hs
  rw [e₁ _ (by omega), e₃ _ (by omega), h₀, hs, if_pos rfl] at hi
  split_ifs at hi with hp
  · exact ⟨hp.trans (by push_cast; rfl), by linarith⟩
  · exact absurd (by linarith) hne

/-- **The matrix of a membrane** between two rows at which the labels change by a rung: it raises or
lowers the heights of some pigments at the brick between the uprights of the rung. -/
theorem IsMembrane.exists_weights {S : FoamBetween (web H) (web H')} (hS : IsMembrane S)
    (hH : Shows ℓ (w ++ [x₁, x₂] ++ w') H) (hH' : Shows ℓ (w ++ [y₁, y₂] ++ w') H') {r : Rung m}
    {σ : ℤ} (h : (wordAct Rung.act (y₂ :: w').reduceOption (some ℓ) =
        r.act (wordAct Rung.act (x₂ :: w').reduceOption (some ℓ)) ∧ σ = r.step.1) ∨
      (wordAct Rung.act (x₂ :: w').reduceOption (some ℓ) =
        r.act (wordAct Rung.act (y₂ :: w').reduceOption (some ℓ)) ∧ σ = -r.step.1)) :
    H' = H + single (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) (σ * r.label) ∧
      ∃ W : Matrix (HeightFamily H 2) (HeightFamily H' 2) (RatFunInt 2), HasWeights S W ∧
        ∀ b a, W b a = open Classical in if ∀ x, a.1 x = b.1 x +
            single (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1)
              (if a.1 x (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) ≠
                b.1 x (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) then σ else 0) then
          stepWeight (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) b.1 a.1 else 0 := by
  obtain ⟨p, e, k, W, he, hk, hd, hW, hW'⟩ := hS.exists_matrix
  have hl : 0 < r.label := by cases r <;> simp [Rung.label]
  obtain ⟨rfl, hσ⟩ : p = (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) ∧ e * k = σ * r.label := by
    rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact hH.eq_brick hH' hd h
    · have := hH'.eq_brick hH (d := -(e * k)) (p := p) (by rw [hd, Finsupp.single_neg]; abel) h
      exact ⟨this.1, by linarith [this.2]⟩
  obtain rfl : e = σ := by
    have hσ' : σ = 1 ∨ σ = -1 := by
      rcases Int.units_eq_one_or r.step.1 with h' | h' <;> rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
        simp [h']
    rcases he with rfl | rfl <;> rcases hσ' with rfl | rfl <;> first | rfl | omega
  exact ⟨hσ ▸ hd, W, hW, hW'⟩

end FoamCat.Sl2
