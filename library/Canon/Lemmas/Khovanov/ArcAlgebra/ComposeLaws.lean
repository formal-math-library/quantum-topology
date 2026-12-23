import Canon.Lemmas.Khovanov.ArcAlgebra.ComposeGluing
import Canon.Lemmas.Khovanov.ArcAlgebra.ContractionLaws

/-!
# The laws of the contraction of the middle line

Khovanov's contraction `ψ` of two stacked resolutions is balanced over the middle arc algebra,
commutes with the actions of the outer arc algebras and has degree zero.

## Main results

* `KhovanovArc.composeMap_balanced`, `KhovanovArc.composeMap_leftMul`,
  `KhovanovArc.composeMap_rightMul`.
* `KhovanovArc.degree_of_composeCoeff_ne_zero`.
-/

noncomputable section

open TangleB Finset EdgeProduct

namespace KhovanovArc

variable {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)} {s₂ : D₂.State}
  {s₁ : D₁.State} {s : (D₂.stack D₁).State} (hs : s = Fin.append s₂ s₁)

/-- For matching inner and outer arcs the coefficient of the contraction is that of the surface.
-/
theorem composeCoeff_self (c : Matching n) (d : Matching m) (e : Matching k)
    (ℓ₂ : Circle D₂ s₂ d e → Bool) (ℓ₁ : Circle D₁ s₁ c d → Bool)
    (ℓ : Circle (D₂.stack D₁) s c e → Bool) :
    composeCoeff hs ⟨(d, e), ℓ₂⟩ ⟨(c, d), ℓ₁⟩ ⟨(c, e), ℓ⟩ = composeSurfaceCoeff hs ℓ₂ ℓ₁ ℓ :=
  dif_pos ⟨rfl, rfl, rfl⟩

/-- The contraction vanishes when the middle matchings differ. -/
theorem composeCoeff_of_ne (v₂ : Generator D₂ s₂) (v₁ : Generator D₁ s₁)
    (w : Generator (D₂.stack D₁) s) (hne : v₂.1.1 ≠ v₁.1.2) : composeCoeff hs v₂ v₁ w = 0 :=
  dif_neg fun e => hne e.1

/-- The contraction only has generators with the outer matchings of its factors. -/
theorem composeCoeff_of_outer_ne (v₂ : Generator D₂ s₂) (v₁ : Generator D₁ s₁)
    (w : Generator (D₂.stack D₁) s) (hne : ¬(w.1.1 = v₁.1.1 ∧ w.1.2 = v₂.1.2)) :
    composeCoeff hs v₂ v₁ w = 0 :=
  dif_neg fun e => hne e.2

/-- A sum against the coefficients of the contraction is one over the circles of the result. -/
theorem sum_composeCoeff_mul (c : Matching n) (d : Matching m) (e : Matching k)
    (ℓ₂ : Circle D₂ s₂ d e → Bool) (ℓ₁ : Circle D₁ s₁ c d → Bool)
    (F : Generator (D₂.stack D₁) s → ℤ) :
    ∑ u, composeCoeff hs ⟨(d, e), ℓ₂⟩ ⟨(c, d), ℓ₁⟩ u * F u =
      ∑ ℓ, composeSurfaceCoeff hs ℓ₂ ℓ₁ ℓ * F ⟨(c, e), ℓ⟩ := by
  refine (Fintype.sum_sigma _).trans ((Fintype.sum_eq_single (c, e) fun p hp => ?_).trans
    (Finset.sum_congr rfl fun ℓ _ => by rw [composeCoeff_self]))
  refine Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_left (dif_neg ?_) _
  rintro ⟨-, h₁, h₂⟩
  exact hp (Prod.ext h₁ h₂)

/-- The contraction is balanced over the middle arc algebra. -/
theorem composeMap_balanced (x : Generator D₂ s₂ → ℤ)
    (r : Generator (vertical m) (verticalState m) → ℤ) (y : Generator D₁ s₁ → ℤ) :
    composeMap hs (rightMul D₂ s₂ x r) y = composeMap hs x (leftMul D₁ s₁ r y) := by
  refine (bilinearOfCoeff_assoc _ _ _ _ ?_ x r y).symm
  rintro ⟨⟨d₀, e⟩, ℓ₂⟩ ⟨⟨a, b⟩, ℓᵣ⟩ ⟨⟨c, d⟩, ℓ₁⟩ ⟨⟨c', e'⟩, ℓ'⟩
  by_cases hb : b = d₀
  · subst hb
    rw [sum_rightCoeff_mul D₂ s₂ a b e ℓ₂ ℓᵣ]
    by_cases hd : d = a
    · subst hd
      rw [sum_leftCoeff_mul D₁ s₁ c d b ℓᵣ ℓ₁]
      by_cases hw : c' = c ∧ e' = e
      · obtain ⟨rfl, rfl⟩ := hw
        simp only [composeCoeff_self]
        exact (sum_composeSurfaceCoeff_middle hs c' d b e' ℓ₂ ℓᵣ ℓ₁ ℓ').symm
      · exact (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _
            (composeCoeff_of_outer_ne hs _ _ _ hw)).trans
          (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _
            (composeCoeff_of_outer_ne hs _ _ _ hw)).symm
    · exact (Finset.sum_eq_zero fun u _ =>
          mul_eq_zero_of_left (leftCoeff_of_ne D₁ s₁ _ _ _ hd) _).trans
        (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _
          (composeCoeff_of_ne hs _ _ _ fun e => hd e.symm)).symm
  · refine Eq.trans ?_ (Finset.sum_eq_zero fun u _ =>
      mul_eq_zero_of_left (rightCoeff_of_ne D₂ s₂ _ _ _ hb) _).symm
    by_cases hd : d = a
    · subst hd
      rw [sum_leftCoeff_mul D₁ s₁ c d b ℓᵣ ℓ₁]
      exact Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _
        (composeCoeff_of_ne hs _ _ _ fun e => hb e.symm)
    · exact Finset.sum_eq_zero fun u _ =>
        mul_eq_zero_of_left (leftCoeff_of_ne D₁ s₁ _ _ _ hd) _

/-- The contraction commutes with the left action of the outer arc algebra. -/
theorem composeMap_leftMul (h : Generator (vertical k) (verticalState k) → ℤ)
    (x : Generator D₂ s₂ → ℤ) (y : Generator D₁ s₁ → ℤ) :
    composeMap hs (leftMul D₂ s₂ h x) y = leftMul (D₂.stack D₁) s h (composeMap hs x y) := by
  refine (bilinearOfCoeff_assoc _ _ _ _ ?_ h x y).symm
  rintro ⟨⟨e₀, e₁⟩, ℓₗ⟩ ⟨⟨d, e⟩, ℓ₂⟩ ⟨⟨c, d₀⟩, ℓ₁⟩ ⟨⟨c', e'⟩, ℓ'⟩
  by_cases hd : d = d₀
  · subst hd
    rw [sum_composeCoeff_mul hs c d e ℓ₂ ℓ₁]
    by_cases he : e = e₀
    · subst he
      rw [sum_leftCoeff_mul D₂ s₂ d e e₁ ℓₗ ℓ₂]
      by_cases hw : c' = c ∧ e' = e₁
      · obtain ⟨rfl, rfl⟩ := hw
        simp only [composeCoeff_self, leftCoeff_self]
        exact sum_composeSurfaceCoeff_left hs c' d e e' ℓₗ ℓ₂ ℓ₁ ℓ'
      · exact (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _
            (leftCoeff_of_outer_ne _ _ _ _ _ hw)).trans
          (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _
            (composeCoeff_of_outer_ne hs _ _ _ hw)).symm
    · exact (Finset.sum_eq_zero fun u _ =>
          mul_eq_zero_of_right _ (leftCoeff_of_ne _ _ _ _ _ he)).trans
        (Finset.sum_eq_zero fun u _ =>
          mul_eq_zero_of_left (leftCoeff_of_ne D₂ s₂ _ _ _ he) _).symm
  · refine Eq.trans (Finset.sum_eq_zero fun u _ =>
      mul_eq_zero_of_left (composeCoeff_of_ne hs _ _ _ hd) _) ?_
    by_cases he : e = e₀
    · subst he
      rw [sum_leftCoeff_mul D₂ s₂ d e e₁ ℓₗ ℓ₂]
      exact (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _
        (composeCoeff_of_ne hs _ _ _ hd)).symm
    · exact (Finset.sum_eq_zero fun u _ =>
        mul_eq_zero_of_left (leftCoeff_of_ne D₂ s₂ _ _ _ he) _).symm

/-- The contraction commutes with the right action of the outer arc algebra. -/
theorem composeMap_rightMul (x : Generator D₂ s₂ → ℤ) (y : Generator D₁ s₁ → ℤ)
    (h : Generator (vertical n) (verticalState n) → ℤ) :
    composeMap hs x (rightMul D₁ s₁ y h) = rightMul (D₂.stack D₁) s (composeMap hs x y) h := by
  refine bilinearOfCoeff_assoc _ _ _ _ ?_ x y h
  rintro ⟨⟨d, e⟩, ℓ₂⟩ ⟨⟨c, d₀⟩, ℓ₁⟩ ⟨⟨a, b⟩, ℓᵣ⟩ ⟨⟨c', e'⟩, ℓ'⟩
  by_cases hd : d = d₀
  · subst hd
    rw [sum_composeCoeff_mul hs c d e ℓ₂ ℓ₁]
    by_cases hb : b = c
    · subst hb
      rw [sum_rightCoeff_mul D₁ s₁ a b d ℓ₁ ℓᵣ]
      by_cases hw : c' = a ∧ e' = e
      · obtain ⟨rfl, rfl⟩ := hw
        simp only [composeCoeff_self, rightCoeff_self]
        exact (sum_composeSurfaceCoeff_right hs c' b d e' ℓ₂ ℓ₁ ℓᵣ ℓ').symm
      · exact (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _
            (composeCoeff_of_outer_ne hs _ _ _ hw)).trans
          (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _
            (rightCoeff_of_outer_ne _ _ _ _ _ hw)).symm
    · exact (Finset.sum_eq_zero fun u _ =>
          mul_eq_zero_of_left (rightCoeff_of_ne D₁ s₁ _ _ _ hb) _).trans
        (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _
          (rightCoeff_of_ne _ _ _ _ _ hb)).symm
  · refine Eq.trans ?_ (Finset.sum_eq_zero fun u _ =>
      mul_eq_zero_of_left (composeCoeff_of_ne hs _ _ _ hd) _).symm
    by_cases hb : b = c
    · subst hb
      rw [sum_rightCoeff_mul D₁ s₁ a b d₀ ℓ₁ ℓᵣ]
      exact Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _
        (composeCoeff_of_ne hs _ _ _ hd)
    · exact Finset.sum_eq_zero fun u _ =>
        mul_eq_zero_of_left (rightCoeff_of_ne D₁ s₁ _ _ _ hb) _

open scoped Classical in
/-- The contraction surface has one saddle for each arc of the middle matching. -/
theorem sum_middleSaddles_univ (c : Matching n) (d : Matching m) (e : Matching k) :
    ∑ x, middleSaddles D₂ D₁ (closing D₂ s₂ d e) (closing D₁ s₁ c d) x = m := by
  have h := sum_middleSaddles (D₂ := D₂) (D₁ := D₁) (s₂ := s₂) (s₁ := s₁) (c := c) (d := d)
    (e := e) (fun _ => ()) ()
  simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  omega

/-- The contraction of the middle line has degree zero. -/
theorem degree_of_composeCoeff_ne_zero {v₂ : Generator D₂ s₂} {v₁ : Generator D₁ s₁}
    {w : Generator (D₂.stack D₁) s} (hne : composeCoeff hs v₂ v₁ w ≠ 0) :
    w.degree = v₂.degree + v₁.degree := by
  obtain ⟨⟨d', e⟩, ℓ₂⟩ := v₂
  obtain ⟨⟨c, d⟩, ℓ₁⟩ := v₁
  obtain ⟨⟨c', e'⟩, ℓ'⟩ := w
  obtain rfl : d' = d :=
    not_imp_comm.1 (composeCoeff_of_ne hs ⟨(d', e), ℓ₂⟩ ⟨(c, d), ℓ₁⟩ ⟨(c', e'), ℓ'⟩) hne
  obtain ⟨rfl, rfl⟩ : c' = c ∧ e' = e := not_imp_comm.1
    (composeCoeff_of_outer_ne hs ⟨(d', e), ℓ₂⟩ ⟨(c, d'), ℓ₁⟩ ⟨(c', e'), ℓ'⟩) hne
  rw [composeCoeff_self] at hne
  obtain ⟨S⟩ := nonempty_composePresentation hs c' d' e'
  have := S.degree_of_surfaceCoeff_ne_zero hne
  rw [← Nat.cast_sum, sum_middleSaddles_univ] at this
  have hT := card_filter_elim ℓ₂ ℓ₁ true
  have hF := card_filter_elim ℓ₂ ℓ₁ false
  erw [hT, hF] at this
  push_cast at this
  have key : ∀ x y p q r t l : ℤ,
      x - y = p + r - (q + t) + l → x - y + n = p - q + l + (r - t + n) := fun _ _ _ _ _ _ _ h => by
    linarith
  exact key _ _ _ _ _ _ _ this

end KhovanovArc
