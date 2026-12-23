import Canon.Lemmas.Khovanov.ArcAlgebra.ContractionGluing
import Canon.Lemmas.Khovanov.ArcAlgebra.ContractionUnit

/-!
# The laws of the contraction and saddle maps

The contraction maps make the arc algebra associative with unit and every space `F(D(s))` a
bimodule over two arc algebras; saddles commute with both contractions and with each other; all
these maps are homogeneous.

## Main results

* `KhovanovArc.leftMul_leftMul`, `KhovanovArc.rightMul_rightMul`,
  `KhovanovArc.leftMul_rightMul`, `KhovanovArc.leftMul_unitVector`,
  `KhovanovArc.rightMul_unitVector`, `KhovanovArc.leftMul_vertical_unitVector`.
* `KhovanovArc.saddleMap_leftMul`, `KhovanovArc.saddleMap_rightMul`, `KhovanovArc.saddleMap_comm`.
* `KhovanovArc.degree_of_leftCoeff_ne_zero`, `KhovanovArc.degree_of_rightCoeff_ne_zero`,
  `KhovanovArc.degree_of_saddleCoeff_ne_zero`.
-/

noncomputable section

open TangleB Finset EdgeProduct

namespace KhovanovArc

section Bilinear

variable {P Q R U U' W : Type} [Fintype P] [Fintype Q] [Fintype R] [Fintype U] [Fintype U']
  [Fintype W]

omit [Fintype R] [Fintype U] [Fintype U'] [Fintype W] in
/-- The bilinear map of a table of coefficients, evaluated at a coordinate. -/
theorem bilinearOfCoeff_apply (κ : P → Q → R → ℤ) (x : P → ℤ) (y : Q → ℤ) (r : R) :
    bilinearOfCoeff κ x y r = ∑ p, ∑ q, x p * y q * κ p q r := rfl

omit [Fintype W] in
/-- Associativity of bilinear maps from that of their matrices. -/
theorem bilinearOfCoeff_assoc (κ₁ : Q → R → U → ℤ) (κ₂ : P → U → W → ℤ) (κ₃ : P → Q → U' → ℤ)
    (κ₄ : U' → R → W → ℤ)
    (h : ∀ p q r w, ∑ u, κ₁ q r u * κ₂ p u w = ∑ u, κ₃ p q u * κ₄ u r w)
    (x : P → ℤ) (y : Q → ℤ) (v : R → ℤ) :
    bilinearOfCoeff κ₂ x (bilinearOfCoeff κ₁ y v) =
      bilinearOfCoeff κ₄ (bilinearOfCoeff κ₃ x y) v := by
  funext w
  have e₁ : bilinearOfCoeff κ₂ x (bilinearOfCoeff κ₁ y v) w =
      ∑ p, ∑ q, ∑ r, x p * y q * v r * ∑ u, κ₁ q r u * κ₂ p u w := by
    simp only [bilinearOfCoeff_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => by ring
  have e₂ : bilinearOfCoeff κ₄ (bilinearOfCoeff κ₃ x y) v w =
      ∑ p, ∑ q, ∑ r, x p * y q * v r * ∑ u, κ₃ p q u * κ₄ u r w := by
    simp only [bilinearOfCoeff_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun u' _ => by ring
  simp only [e₁, e₂, h]

omit [Fintype W] in
/-- A linear map commuting with the right factor of a bilinear map, from matrices. -/
theorem vecMul_bilinearOfCoeff (κ : P → Q → U → ℤ) (M : U → W → ℤ) (N : Q → U' → ℤ)
    (κ' : P → U' → W → ℤ)
    (h : ∀ p q w, ∑ u, κ p q u * M u w = ∑ u, N q u * κ' p u w) (x : P → ℤ) (y : Q → ℤ) :
    Matrix.vecMul (bilinearOfCoeff κ x y) (Matrix.of M) =
      bilinearOfCoeff κ' x (Matrix.vecMul y (Matrix.of N)) := by
  funext w
  have e₁ : Matrix.vecMul (bilinearOfCoeff κ x y) (Matrix.of M) w =
      ∑ p, ∑ q, x p * y q * ∑ u, κ p q u * M u w := by
    simp only [Matrix.vecMul, dotProduct, bilinearOfCoeff_apply, Matrix.of_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun u _ => by ring
  have e₂ : bilinearOfCoeff κ' x (Matrix.vecMul y (Matrix.of N)) w =
      ∑ p, ∑ q, x p * y q * ∑ u, N q u * κ' p u w := by
    simp only [Matrix.vecMul, dotProduct, bilinearOfCoeff_apply, Matrix.of_apply, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun u _ => by ring
  simp only [e₁, e₂, h]

omit [Fintype W] in
/-- A linear map commuting with the left factor of a bilinear map, from matrices. -/
theorem vecMul_bilinearOfCoeff' (κ : P → Q → U → ℤ) (M : U → W → ℤ) (N : P → U' → ℤ)
    (κ' : U' → Q → W → ℤ)
    (h : ∀ p q w, ∑ u, κ p q u * M u w = ∑ u, N p u * κ' u q w) (x : P → ℤ) (y : Q → ℤ) :
    Matrix.vecMul (bilinearOfCoeff κ x y) (Matrix.of M) =
      bilinearOfCoeff κ' (Matrix.vecMul x (Matrix.of N)) y := by
  funext w
  have e₁ : Matrix.vecMul (bilinearOfCoeff κ x y) (Matrix.of M) w =
      ∑ p, ∑ q, x p * y q * ∑ u, κ p q u * M u w := by
    simp only [Matrix.vecMul, dotProduct, bilinearOfCoeff_apply, Matrix.of_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun u _ => by ring
  have e₂ : bilinearOfCoeff κ' (Matrix.vecMul x (Matrix.of N)) y w =
      ∑ p, ∑ q, x p * y q * ∑ u, N p u * κ' u q w := by
    simp only [Matrix.vecMul, dotProduct, bilinearOfCoeff_apply, Matrix.of_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun q _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun u' _ => by ring
  simp only [e₁, e₂, h]

end Bilinear

variable {m n : ℕ} (D : PD (2 * n) (2 * m)) (s : D.State)

/-- The left coefficient of matching generators is that of the contraction surface. -/
theorem leftCoeff_self (a : Matching n) (c d : Matching m)
    (ℓ₁ : Circle (vertical m) (verticalState m) c d → Bool) (ℓ₂ : Circle D s a c → Bool)
    (ℓ' : Circle D s a d → Bool) :
    leftCoeff D s ⟨(c, d), ℓ₁⟩ ⟨(a, c), ℓ₂⟩ ⟨(a, d), ℓ'⟩ =
      leftSurfaceCoeff D s a c d ℓ₁ ℓ₂ ℓ' :=
  dif_pos ⟨rfl, rfl, rfl⟩

/-- The right coefficient of matching generators is that of the contraction surface. -/
theorem rightCoeff_self (a a' : Matching n) (c : Matching m) (ℓ₁ : Circle D s a' c → Bool)
    (ℓ₂ : Circle (vertical n) (verticalState n) a a' → Bool) (ℓ' : Circle D s a c → Bool) :
    rightCoeff D s ⟨(a', c), ℓ₁⟩ ⟨(a, a'), ℓ₂⟩ ⟨(a, c), ℓ'⟩ =
      rightSurfaceCoeff D s a a' c ℓ₁ ℓ₂ ℓ' :=
  dif_pos ⟨rfl, rfl, rfl⟩

/-- The saddle coefficient of generators on one closure is that of the saddle surface. -/
theorem saddleCoeff_self (t : D.State) (k : D.Crossing) (a : Matching n) (c : Matching m)
    (ℓ : Circle D s a c → Bool) (ℓ' : Circle D t a c → Bool) :
    saddleCoeff D s t k ⟨(a, c), ℓ⟩ ⟨(a, c), ℓ'⟩ = saddleSurfaceCoeff D s t k a c ℓ ℓ' :=
  dif_pos ⟨rfl, rfl⟩

/-- A sum against a left coefficient runs over the labellings of the output closure only. -/
theorem sum_leftCoeff_mul (a : Matching n) (c d : Matching m)
    (ℓ₁ : Circle (vertical m) (verticalState m) c d → Bool) (ℓ₂ : Circle D s a c → Bool)
    (F : Generator D s → ℤ) :
    ∑ u, leftCoeff D s ⟨(c, d), ℓ₁⟩ ⟨(a, c), ℓ₂⟩ u * F u =
      ∑ ℓ, leftSurfaceCoeff D s a c d ℓ₁ ℓ₂ ℓ * F ⟨(a, d), ℓ⟩ := by
  refine (Fintype.sum_sigma _).trans ((Fintype.sum_eq_single (a, d) fun p hp => ?_).trans
    (Finset.sum_congr rfl fun ℓ _ => by rw [leftCoeff_self]))
  refine Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_left (dif_neg ?_) _
  rintro ⟨-, h₁, h₂⟩
  exact hp (Prod.ext h₁ h₂)

/-- The left coefficient vanishes when the inner matchings differ. -/
theorem leftCoeff_of_ne (h : Generator (vertical m) (verticalState m)) (v w : Generator D s)
    (hne : v.1.2 ≠ h.1.1) : leftCoeff D s h v w = 0 :=
  dif_neg fun e => hne e.1

/-- A sum against a right coefficient runs over the labellings of the output closure only. -/
theorem sum_rightCoeff_mul (a a' : Matching n) (c : Matching m) (ℓ₁ : Circle D s a' c → Bool)
    (ℓ₂ : Circle (vertical n) (verticalState n) a a' → Bool) (F : Generator D s → ℤ) :
    ∑ u, rightCoeff D s ⟨(a', c), ℓ₁⟩ ⟨(a, a'), ℓ₂⟩ u * F u =
      ∑ ℓ, rightSurfaceCoeff D s a a' c ℓ₁ ℓ₂ ℓ * F ⟨(a, c), ℓ⟩ := by
  refine (Fintype.sum_sigma _).trans ((Fintype.sum_eq_single (a, c) fun p hp => ?_).trans
    (Finset.sum_congr rfl fun ℓ _ => by rw [rightCoeff_self]))
  refine Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_left (dif_neg ?_) _
  rintro ⟨-, h₁, h₂⟩
  exact hp (Prod.ext h₁ h₂)

/-- The right coefficient vanishes when the inner matchings differ. -/
theorem rightCoeff_of_ne (v : Generator D s) (h : Generator (vertical n) (verticalState n))
    (w : Generator D s) (hne : h.1.2 ≠ v.1.1) : rightCoeff D s v h w = 0 :=
  dif_neg fun e => hne e.1

/-- A sum against a saddle coefficient runs over the labellings of the same closure only. -/
theorem sum_saddleCoeff_mul (t : D.State) (k : D.Crossing) (a : Matching n) (c : Matching m)
    (ℓ : Circle D s a c → Bool) (F : Generator D t → ℤ) :
    ∑ u, saddleCoeff D s t k ⟨(a, c), ℓ⟩ u * F u =
      ∑ ℓ', saddleSurfaceCoeff D s t k a c ℓ ℓ' * F ⟨(a, c), ℓ'⟩ := by
  refine (Fintype.sum_sigma _).trans ((Fintype.sum_eq_single (a, c) fun p hp => ?_).trans
    (Finset.sum_congr rfl fun ℓ' _ => by rw [saddleCoeff_self]))
  refine Finset.sum_eq_zero fun ℓ' _ => mul_eq_zero_of_left (dif_neg ?_) _
  rintro ⟨h₁, h₂⟩
  exact hp (Prod.ext h₁ h₂)

/-- The left coefficient vanishes off the output closure. -/
theorem leftCoeff_of_outer_ne (h : Generator (vertical m) (verticalState m))
    (v w : Generator D s) (hne : ¬(w.1.1 = v.1.1 ∧ w.1.2 = h.1.2)) : leftCoeff D s h v w = 0 :=
  dif_neg fun e => hne e.2

/-- The right coefficient vanishes off the output closure. -/
theorem rightCoeff_of_outer_ne (v : Generator D s) (h : Generator (vertical n) (verticalState n))
    (w : Generator D s) (hne : ¬(w.1.1 = h.1.1 ∧ w.1.2 = v.1.2)) : rightCoeff D s v h w = 0 :=
  dif_neg fun e => hne e.2

/-- The saddle coefficient vanishes between different closures. -/
theorem saddleCoeff_of_ne {t : D.State} (k : D.Crossing) (v : Generator D s) (w : Generator D t)
    (hne : w.1 ≠ v.1) : saddleCoeff D s t k v w = 0 :=
  dif_neg fun e => hne (Prod.ext e.1 e.2)

/-- The left contraction is associative. -/
theorem leftMul_leftMul (x y : Generator (vertical m) (verticalState m) → ℤ)
    (v : Generator D s → ℤ) :
    leftMul D s x (leftMul D s y v) =
      leftMul D s (leftMul (vertical m) (verticalState m) x y) v := by
  refine bilinearOfCoeff_assoc _ _ _ _ ?_ x y v
  rintro ⟨⟨d', e⟩, ℓ₁⟩ ⟨⟨c, d⟩, ℓ₂⟩ ⟨⟨a, c'⟩, ℓ₃⟩ ⟨⟨a', e'⟩, ℓ'⟩
  by_cases hd : d = d'
  · subst hd
    rw [sum_leftCoeff_mul (vertical m) (verticalState m) c d e ℓ₁ ℓ₂]
    by_cases hc : c' = c
    · subst hc
      rw [sum_leftCoeff_mul D s a c' d ℓ₂ ℓ₃]
      by_cases hw : a' = a ∧ e' = e
      · obtain ⟨rfl, rfl⟩ := hw
        simp only [leftCoeff_self]
        exact sum_leftSurfaceCoeff_left D s a' c' d e' ℓ₁ ℓ₂ ℓ₃ ℓ'
      · exact (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _
            (leftCoeff_of_outer_ne D s _ _ _ hw)).trans
          (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _
            (leftCoeff_of_outer_ne D s _ _ _ hw)).symm
    · exact (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_left (leftCoeff_of_ne D s _ _ _ hc) _).trans
        (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (leftCoeff_of_ne D s _ _ _ hc)).symm
  · refine Eq.trans ?_ (Finset.sum_eq_zero fun u _ =>
      mul_eq_zero_of_left (leftCoeff_of_ne _ _ _ _ _ hd) _).symm
    by_cases hc : c' = c
    · subst hc
      rw [sum_leftCoeff_mul D s a c' d ℓ₂ ℓ₃]
      exact Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (leftCoeff_of_ne D s _ _ _ hd)
    · exact Finset.sum_eq_zero fun u _ => mul_eq_zero_of_left (leftCoeff_of_ne D s _ _ _ hc) _

/-- The right contraction is associative. -/
theorem rightMul_rightMul (v : Generator D s → ℤ)
    (x y : Generator (vertical n) (verticalState n) → ℤ) :
    rightMul D s (rightMul D s v x) y =
      rightMul D s v (leftMul (vertical n) (verticalState n) x y) := by
  refine (bilinearOfCoeff_assoc _ _ _ _ ?_ v x y).symm
  rintro ⟨⟨a₂, c⟩, ℓ₁⟩ ⟨⟨a₁, b₁⟩, ℓ₂⟩ ⟨⟨a, b⟩, ℓ₃⟩ ⟨⟨a', c'⟩, ℓ'⟩
  by_cases hb : b₁ = a₂
  · subst hb
    rw [sum_rightCoeff_mul D s a₁ b₁ c ℓ₁ ℓ₂]
    by_cases ha : b = a₁
    · subst ha
      rw [sum_leftCoeff_mul (vertical n) (verticalState n) a b b₁ ℓ₂ ℓ₃]
      by_cases hw : a' = a ∧ c' = c
      · obtain ⟨rfl, rfl⟩ := hw
        simp only [rightCoeff_self]
        exact (sum_rightSurfaceCoeff_right D s a' b b₁ c' ℓ₁ ℓ₂ ℓ₃ ℓ').symm
      · exact (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _
            (rightCoeff_of_outer_ne D s _ _ _ hw)).trans
          (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _
            (rightCoeff_of_outer_ne D s _ _ _ hw)).symm
    · exact (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_left (leftCoeff_of_ne _ _ _ _ _ ha) _).trans
        (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (rightCoeff_of_ne D s _ _ _ ha)).symm
  · refine Eq.trans ?_ (Finset.sum_eq_zero fun u _ =>
      mul_eq_zero_of_left (rightCoeff_of_ne D s _ _ _ hb) _).symm
    by_cases ha : b = a₁
    · subst ha
      rw [sum_leftCoeff_mul (vertical n) (verticalState n) a b b₁ ℓ₂ ℓ₃]
      exact Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (rightCoeff_of_ne D s _ _ _ hb)
    · exact Finset.sum_eq_zero fun u _ => mul_eq_zero_of_left (leftCoeff_of_ne _ _ _ _ _ ha) _

/-- The two contractions commute. -/
theorem leftMul_rightMul (x : Generator (vertical m) (verticalState m) → ℤ)
    (v : Generator D s → ℤ) (y : Generator (vertical n) (verticalState n) → ℤ) :
    leftMul D s x (rightMul D s v y) = rightMul D s (leftMul D s x v) y := by
  refine bilinearOfCoeff_assoc _ _ _ _ ?_ x v y
  rintro ⟨⟨c₀, d⟩, ℓ₁⟩ ⟨⟨a₀, c⟩, ℓ₂⟩ ⟨⟨a, b⟩, ℓ₃⟩ ⟨⟨a', d'⟩, ℓ'⟩
  by_cases hb : b = a₀
  · subst hb
    rw [sum_rightCoeff_mul D s a b c ℓ₂ ℓ₃]
    by_cases hc : c = c₀
    · subst hc
      rw [sum_leftCoeff_mul D s b c d ℓ₁ ℓ₂]
      by_cases hw : a' = a ∧ d' = d
      · obtain ⟨rfl, rfl⟩ := hw
        simp only [leftCoeff_self, rightCoeff_self]
        exact sum_leftSurfaceCoeff_right D s a' b c d' ℓ₁ ℓ₂ ℓ₃ ℓ'
      · exact (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _
            (leftCoeff_of_outer_ne D s _ _ _ hw)).trans
          (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _
            (rightCoeff_of_outer_ne D s _ _ _ hw)).symm
    · exact (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (leftCoeff_of_ne D s _ _ _ hc)).trans
        (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_left (leftCoeff_of_ne D s _ _ _ hc) _).symm
  · refine Eq.trans (Finset.sum_eq_zero fun u _ =>
      mul_eq_zero_of_left (rightCoeff_of_ne D s _ _ _ hb) _) ?_
    by_cases hc : c = c₀
    · subst hc
      rw [sum_leftCoeff_mul D s a₀ c d ℓ₁ ℓ₂]
      exact (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _
        (rightCoeff_of_ne D s _ _ _ hb)).symm
    · exact (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_left
        (leftCoeff_of_ne D s _ _ _ hc) _).symm

/-- The unit generator acts on the left as the identity. -/
theorem leftCoeff_unit (u w : Generator D s) :
    leftCoeff D s ⟨(u.1.2, u.1.2), fun _ => false⟩ u w = if u = w then 1 else 0 := by
  obtain ⟨⟨a, c⟩, ℓ⟩ := u
  obtain ⟨⟨a', c'⟩, ℓ'⟩ := w
  by_cases hw : a' = a ∧ c' = c
  · obtain ⟨rfl, rfl⟩ := hw
    refine (leftCoeff_self D s a' c' c' _ ℓ ℓ').trans
      ((leftSurfaceCoeff_self D s a' c' ℓ ℓ').trans ?_)
    by_cases h : ℓ = ℓ'
    · subst h
      exact (if_pos rfl).trans (if_pos rfl).symm
    · exact (if_neg h).trans (if_neg fun e => h (eq_of_heq (Sigma.mk.inj e).2)).symm
  · refine (leftCoeff_of_outer_ne D s _ _ _ hw).trans (if_neg fun e => hw ?_).symm
    have e' := congrArg Sigma.fst e
    exact ⟨(Prod.ext_iff.1 e').1.symm, (Prod.ext_iff.1 e').2.symm⟩

/-- The unit of the arc algebra acts as the identity from the left. -/
theorem leftMul_unitVector (v : Generator D s → ℤ) :
    leftMul D s (unitVector m) v = v := by
  funext w
  rw [leftMul, bilinearOfCoeff_apply, Finset.sum_comm]
  have key : ∀ u : Generator D s,
      ∑ h, unitVector m h * v u * leftCoeff D s h u w = v u * if u = w then 1 else 0 := by
    intro u
    refine (Fintype.sum_eq_single
      (⟨(u.1.2, u.1.2), fun _ => false⟩ : Generator _ _) fun h hh => ?_).trans ?_
    · by_cases hu : h.1.1 = h.1.2 ∧ ∀ C, h.2 C = false
      · refine mul_eq_zero_of_right _ (leftCoeff_of_ne D s _ _ _ fun e => hh ?_)
        obtain ⟨⟨c₁, c₂⟩, ℓ₁⟩ := h
        obtain ⟨⟨a, c⟩, ℓ⟩ := u
        obtain rfl : c₁ = c₂ := hu.1
        obtain rfl : c = c₁ := e
        obtain rfl : ℓ₁ = fun _ => false := funext hu.2
        rfl
      · exact mul_eq_zero_of_left (mul_eq_zero_of_left (if_neg hu) _) _
    · refine (congrArg (fun z => _ * z) (leftCoeff_unit D s _ _)).trans (congrArg (· * _) ?_)
      exact (congrArg (· * _) (if_pos ⟨rfl, fun _ => rfl⟩)).trans (one_mul _)
  simp only [key, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The unit generator acts on the right as the identity. -/
theorem rightCoeff_unit (u w : Generator D s) :
    rightCoeff D s u ⟨(u.1.1, u.1.1), fun _ => false⟩ w = if u = w then 1 else 0 := by
  obtain ⟨⟨a, c⟩, ℓ⟩ := u
  obtain ⟨⟨a', c'⟩, ℓ'⟩ := w
  by_cases hw : a' = a ∧ c' = c
  · obtain ⟨rfl, rfl⟩ := hw
    refine (rightCoeff_self D s a' a' c' ℓ _ ℓ').trans
      ((rightSurfaceCoeff_self D s a' c' ℓ ℓ').trans ?_)
    by_cases h : ℓ = ℓ'
    · subst h
      exact (if_pos rfl).trans (if_pos rfl).symm
    · exact (if_neg h).trans (if_neg fun e => h (eq_of_heq (Sigma.mk.inj e).2)).symm
  · refine (rightCoeff_of_outer_ne D s _ _ _ hw).trans (if_neg fun e => hw ?_).symm
    have e' := congrArg Sigma.fst e
    exact ⟨(Prod.ext_iff.1 e').1.symm, (Prod.ext_iff.1 e').2.symm⟩

/-- The unit of the arc algebra acts as the identity from the right. -/
theorem rightMul_unitVector (v : Generator D s → ℤ) :
    rightMul D s v (unitVector n) = v := by
  funext w
  rw [rightMul, bilinearOfCoeff_apply]
  have key : ∀ u : Generator D s,
      ∑ h, v u * unitVector n h * rightCoeff D s u h w = v u * if u = w then 1 else 0 := by
    intro u
    refine (Fintype.sum_eq_single
      (⟨(u.1.1, u.1.1), fun _ => false⟩ : Generator _ _) fun h hh => ?_).trans ?_
    · by_cases hu : h.1.1 = h.1.2 ∧ ∀ C, h.2 C = false
      · refine mul_eq_zero_of_right _ (rightCoeff_of_ne D s _ _ _ fun e => hh ?_)
        obtain ⟨⟨c₁, c₂⟩, ℓ₁⟩ := h
        obtain ⟨⟨a, c⟩, ℓ⟩ := u
        obtain rfl : c₁ = c₂ := hu.1
        obtain rfl : c₁ = a := e
        obtain rfl : ℓ₁ = fun _ => false := funext hu.2
        rfl
      · exact mul_eq_zero_of_left (mul_eq_zero_of_right _ (if_neg hu)) _
    · refine (congrArg (fun z => _ * z) (rightCoeff_unit D s _ _)).trans (congrArg (· * _) ?_)
      exact (congrArg (_ * ·) (if_pos ⟨rfl, fun _ => rfl⟩)).trans (mul_one _)
  simp only [key, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The unit generator is a unit from the other side in the arc algebra. -/
theorem leftCoeff_vertical_unit (u w : Generator (vertical m) (verticalState m)) :
    leftCoeff (vertical m) (verticalState m) u ⟨(u.1.1, u.1.1), fun _ => false⟩ w = if u = w then 1 else 0 := by
  obtain ⟨⟨a, c⟩, ℓ⟩ := u
  obtain ⟨⟨a', c'⟩, ℓ'⟩ := w
  by_cases hw : a' = a ∧ c' = c
  · obtain ⟨rfl, rfl⟩ := hw
    refine (leftCoeff_self (vertical m) (verticalState m) a' a' c' ℓ _ ℓ').trans
      ((leftSurfaceCoeff_vertical_self a' c' ℓ ℓ').trans ?_)
    by_cases h : ℓ = ℓ'
    · subst h
      exact (if_pos rfl).trans (if_pos rfl).symm
    · exact (if_neg h).trans (if_neg fun e => h (eq_of_heq (Sigma.mk.inj e).2)).symm
  · refine (leftCoeff_of_outer_ne _ _ _ _ _ hw).trans (if_neg fun e => hw ?_).symm
    have e' := congrArg Sigma.fst e
    exact ⟨(Prod.ext_iff.1 e').1.symm, (Prod.ext_iff.1 e').2.symm⟩

/-- The unit of the arc algebra is a right unit of its product. -/
theorem leftMul_vertical_unitVector (v : Generator (vertical m) (verticalState m) → ℤ) :
    leftMul (vertical m) (verticalState m) v (unitVector m) = v := by
  funext w
  rw [leftMul, bilinearOfCoeff_apply]
  have key : ∀ u : Generator (vertical m) (verticalState m),
      ∑ h, v u * unitVector m h * leftCoeff (vertical m) (verticalState m) u h w = v u * if u = w then 1 else 0 := by
    intro u
    refine (Fintype.sum_eq_single
      (⟨(u.1.1, u.1.1), fun _ => false⟩ : Generator _ _) fun h hh => ?_).trans ?_
    · by_cases hu : h.1.1 = h.1.2 ∧ ∀ C, h.2 C = false
      · refine mul_eq_zero_of_right _ (leftCoeff_of_ne _ _ _ _ _ fun e => hh ?_)
        obtain ⟨⟨c₁, c₂⟩, ℓ₁⟩ := h
        obtain ⟨⟨a, c⟩, ℓ⟩ := u
        obtain rfl : c₁ = c₂ := hu.1
        obtain rfl : c₁ = a := e
        obtain rfl : ℓ₁ = fun _ => false := funext hu.2
        rfl
      · exact mul_eq_zero_of_left (mul_eq_zero_of_right _ (if_neg hu)) _
    · refine (congrArg (fun z => _ * z) (leftCoeff_vertical_unit _ _)).trans (congrArg (· * _) ?_)
      exact (congrArg (_ * ·) (if_pos ⟨rfl, fun _ => rfl⟩)).trans (mul_one _)
  simp only [key, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The saddle map is multiplication by the matrix of saddle coefficients. -/
theorem saddleMap_apply (t : D.State) (k : D.Crossing) (v : Generator D s → ℤ) :
    saddleMap D s t k v = Matrix.vecMul v (Matrix.of (saddleCoeff D s t k)) := rfl

/-- A saddle commutes with the left contraction. -/
theorem saddleMap_leftMul {k : D.Crossing} (hk : s k = false)
    (x : Generator (vertical m) (verticalState m) → ℤ) (v : Generator D s → ℤ) :
    saddleMap D s (Function.update s k true) k (leftMul D s x v) =
      leftMul D (Function.update s k true) x (saddleMap D s (Function.update s k true) k v) := by
  refine vecMul_bilinearOfCoeff _ _ _ _ ?_ x v
  rintro ⟨⟨c₀, d⟩, ℓ₁⟩ ⟨⟨a, c⟩, ℓ₂⟩ ⟨⟨a', d'⟩, ℓ'⟩
  rw [sum_saddleCoeff_mul D s _ k a c ℓ₂]
  by_cases hc : c = c₀
  · subst hc
    rw [sum_leftCoeff_mul D s a c d ℓ₁ ℓ₂]
    by_cases hw : a' = a ∧ d' = d
    · obtain ⟨rfl, rfl⟩ := hw
      simp only [leftCoeff_self, saddleCoeff_self]
      exact sum_saddleSurfaceCoeff_left D s hk a' c d' ℓ₁ ℓ₂ ℓ'
    · exact (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _
          (saddleCoeff_of_ne D s k _ _ fun e => hw (Prod.ext_iff.1 e))).trans
        (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _
          (leftCoeff_of_outer_ne D _ _ _ _ hw)).symm
  · exact (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_left (leftCoeff_of_ne D s _ _ _ hc) _).trans
      (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (leftCoeff_of_ne D _ _ _ _ hc)).symm

/-- A saddle commutes with the right contraction. -/
theorem saddleMap_rightMul {k : D.Crossing} (hk : s k = false) (v : Generator D s → ℤ)
    (y : Generator (vertical n) (verticalState n) → ℤ) :
    saddleMap D s (Function.update s k true) k (rightMul D s v y) =
      rightMul D (Function.update s k true) (saddleMap D s (Function.update s k true) k v) y := by
  refine vecMul_bilinearOfCoeff' _ _ _ _ ?_ v y
  rintro ⟨⟨a₀, c⟩, ℓ₁⟩ ⟨⟨a, b⟩, ℓ₂⟩ ⟨⟨a', c'⟩, ℓ'⟩
  rw [sum_saddleCoeff_mul D s _ k a₀ c ℓ₁]
  by_cases hb : b = a₀
  · subst hb
    rw [sum_rightCoeff_mul D s a b c ℓ₁ ℓ₂]
    by_cases hw : a' = a ∧ c' = c
    · obtain ⟨rfl, rfl⟩ := hw
      simp only [rightCoeff_self, saddleCoeff_self]
      exact sum_saddleSurfaceCoeff_right D s hk a' b c' ℓ₁ ℓ₂ ℓ'
    · exact (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _
          (saddleCoeff_of_ne D s k _ _ fun e => hw (Prod.ext_iff.1 e))).trans
        (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _
          (rightCoeff_of_outer_ne D _ _ _ _ hw)).symm
  · exact (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_left (rightCoeff_of_ne D s _ _ _ hb) _).trans
      (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (rightCoeff_of_ne D _ _ _ _ hb)).symm

/-- Two saddles commute. -/
theorem saddleMap_comm {k l : D.Crossing} (hk : s k = false) (hl : s l = false) (hkl : k ≠ l)
    (v : Generator D s → ℤ) :
    saddleMap D (Function.update s k true) (Function.update (Function.update s k true) l true) l
        (saddleMap D s (Function.update s k true) k v) =
      saddleMap D (Function.update s l true) (Function.update (Function.update s k true) l true) k
        (saddleMap D s (Function.update s l true) l v) := by
  simp only [saddleMap_apply, Matrix.vecMul_vecMul]
  congr 1
  refine Matrix.ext fun u w => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply]
  obtain ⟨⟨a, c⟩, ℓ⟩ := u
  obtain ⟨⟨a', c'⟩, ℓ'⟩ := w
  rw [sum_saddleCoeff_mul, sum_saddleCoeff_mul]
  by_cases hw : (a', c') = (a, c)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hw
    simp only [saddleCoeff_self]
    exact sum_saddleSurfaceCoeff_comm D s hkl hk hl a' c' ℓ ℓ'
  · exact (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (saddleCoeff_of_ne D _ l _ _ hw)).trans
      (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (saddleCoeff_of_ne D _ k _ _ hw)).symm

/-- The labels of a given value in a pair of labellings are counted separately. -/
theorem card_filter_elim {A B : Type*} [Fintype A] [Fintype B] (ℓ : A → Bool) (ℓ' : B → Bool)
    (b : Bool) : (univ.filter fun x => Sum.elim ℓ ℓ' x = b).card =
      (univ.filter fun x => ℓ x = b).card + (univ.filter fun y => ℓ' y = b).card := by
  simp only [Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- The left contraction has degree zero. -/
theorem degree_of_leftCoeff_ne_zero {h : Generator (vertical m) (verticalState m)}
    {v w : Generator D s} (hne : leftCoeff D s h v w ≠ 0) :
    w.degree = h.degree + v.degree := by
  obtain ⟨⟨c, d⟩, ℓ₁⟩ := h
  obtain ⟨⟨a, c'⟩, ℓ₂⟩ := v
  obtain ⟨⟨a', d'⟩, ℓ'⟩ := w
  obtain rfl : c' = c :=
    not_imp_comm.1 (leftCoeff_of_ne D s ⟨(c, d), ℓ₁⟩ ⟨(a, c'), ℓ₂⟩ ⟨(a', d'), ℓ'⟩) hne
  obtain ⟨rfl, rfl⟩ : a' = a ∧ d' = d :=
    not_imp_comm.1 (leftCoeff_of_outer_ne D s ⟨(c', d), ℓ₁⟩ ⟨(a, c'), ℓ₂⟩ ⟨(a', d'), ℓ'⟩) hne
  rw [leftCoeff_self] at hne
  obtain ⟨S⟩ := nonempty_leftPresentation s a' c' d'
  have := S.degree_of_surfaceCoeff_ne_zero hne
  rw [← Nat.cast_sum, sum_topSaddles_univ] at this
  have hT := card_filter_elim ℓ₁ ℓ₂ true
  have hF := card_filter_elim ℓ₁ ℓ₂ false
  erw [hT, hF] at this
  push_cast at this
  have key : ∀ x y p q r t k : ℤ,
      x - y = p + r - (q + t) + k → x - y + n = p - q + k + (r - t + n) := fun _ _ _ _ _ _ _ h => by
    linarith
  exact key _ _ _ _ _ _ _ this

/-- The right contraction has degree zero. -/
theorem degree_of_rightCoeff_ne_zero {v : Generator D s}
    {h : Generator (vertical n) (verticalState n)} {w : Generator D s}
    (hne : rightCoeff D s v h w ≠ 0) : w.degree = v.degree + h.degree := by
  obtain ⟨⟨a₀, c⟩, ℓ₁⟩ := v
  obtain ⟨⟨a, b⟩, ℓ₂⟩ := h
  obtain ⟨⟨a', c'⟩, ℓ'⟩ := w
  obtain rfl : b = a₀ :=
    not_imp_comm.1 (rightCoeff_of_ne D s ⟨(a₀, c), ℓ₁⟩ ⟨(a, b), ℓ₂⟩ ⟨(a', c'), ℓ'⟩) hne
  obtain ⟨rfl, rfl⟩ : a' = a ∧ c' = c :=
    not_imp_comm.1 (rightCoeff_of_outer_ne D s ⟨(b, c), ℓ₁⟩ ⟨(a, b), ℓ₂⟩ ⟨(a', c'), ℓ'⟩) hne
  rw [rightCoeff_self] at hne
  obtain ⟨S⟩ := nonempty_rightPresentation s a' b c'
  have := S.degree_of_surfaceCoeff_ne_zero hne
  rw [← Nat.cast_sum, sum_bottomSaddles_univ] at this
  have hT := card_filter_elim ℓ₁ ℓ₂ true
  have hF := card_filter_elim ℓ₁ ℓ₂ false
  erw [hT, hF] at this
  push_cast at this
  have key : ∀ x y p q r t k : ℤ,
      x - y = p + r - (q + t) + k → x - y + n = p - q + n + (r - t + k) := fun _ _ _ _ _ _ _ h => by
    linarith
  exact key _ _ _ _ _ _ _ this

/-- A saddle raises the degree by one. -/
theorem degree_of_saddleCoeff_ne_zero {k : D.Crossing} (hk : s k = false) {v : Generator D s}
    {w : Generator D (Function.update s k true)}
    (hne : saddleCoeff D s (Function.update s k true) k v w ≠ 0) : w.degree = v.degree + 1 := by
  obtain ⟨⟨a, c⟩, ℓ⟩ := v
  obtain ⟨⟨a', c'⟩, ℓ'⟩ := w
  obtain ⟨rfl, rfl⟩ : a' = a ∧ c' = c :=
    Prod.ext_iff.1 (not_imp_comm.1 (saddleCoeff_of_ne D s k _ _) hne)
  rw [saddleCoeff_self] at hne
  obtain ⟨S⟩ := nonempty_saddlePresentation s hk a' c'
  have := S.degree_of_surfaceCoeff_ne_zero hne
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at this
  exact (congrArg (· + (n : ℤ)) this).trans (add_right_comm _ _ _)

/-- The closure of a matching by its mirror image has one circle for each arc. -/
theorem card_circle_vertical_self (a : Matching m) :
    Fintype.card (Circle (vertical m) (verticalState m) a a) = m := by
  let f : Fin (2 * m) → Circle (vertical m) (verticalState m) a a := fun i =>
    Quotient.mk _ (Sum.inl (Sum.inr (Sum.inr i)))
  have hedge : ∀ i, f i = Quotient.mk _ (Sum.inl (Sum.inr (Sum.inl i))) := fun i =>
    Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl rfl))
  have hpart : ∀ i, f (a.partner i) = f i := fun i =>
    Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl)))
  have hcard : (Finset.univ.filter fun i : Fin (2 * m) => i < a.partner i).card = m := by
    have h := card_filter_eq_two_mul a (F := fun _ => ()) (fun _ => rfl) ()
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin, and_true] at h
    omega
  refine Eq.trans (Finset.card_univ.symm.trans (Finset.card_bij (s := Finset.univ.filter
    fun i : Fin (2 * m) => i < a.partner i) (fun i _ => f i) (fun _ _ => Finset.mem_univ _)
      ?_ ?_).symm) hcard
  · intro i hi j hj h
    exact eq_of_mk_top_eq a (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
      (Quotient.exact h)
  · intro C _
    obtain ⟨p, rfl⟩ := Quotient.exists_rep C
    obtain ⟨i, hi⟩ : ∃ i, f i = Quotient.mk _ p := by
      rcases p with (x | i | i) | l
      · exact x.1.elim0
      · exact ⟨i, hedge i⟩
      · exact ⟨i, rfl⟩
      · exact l.elim0
    rcases lt_or_gt_of_ne (a.partner_ne i).symm with h | h
    · exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, hi⟩
    · exact ⟨a.partner i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [a.partner_partner]⟩,
        (hpart i).trans hi⟩

/-- The unit of the arc algebra has degree zero. -/
theorem degree_eq_zero_of_unitVector_ne_zero {v : Generator (vertical m) (verticalState m)}
    (hv : unitVector m v ≠ 0) : v.degree = 0 := by
  obtain ⟨⟨a, b⟩, ℓ⟩ := v
  obtain ⟨(rfl : a = b), hℓ⟩ : a = b ∧ ∀ C, ℓ C = false := by_contra fun h => hv (if_neg h)
  obtain rfl : ℓ = fun _ => false := funext hℓ
  simp only [Generator.degree, Bool.false_eq_true, Finset.filter_false, Finset.card_empty,
    Finset.filter_true, Finset.card_univ, card_circle_vertical_self]
  simp

end KhovanovArc
