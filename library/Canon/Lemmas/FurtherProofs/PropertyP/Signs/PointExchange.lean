/-
The exchange of two halves, for operators with conditions at points of the halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.HalfExchange

/-!
# The exchange of halves with conditions at points

Let operators on manifolds which are made up of two halves be given, with conditions at points of
the left half and at points of the right half.  If the exchange of halves nearly commutes with the
operators, and if it carries the conditions on the kernels to nearby ones, up to turns which
preserve the orientation, then the signs satisfy the relation of exchange.

## Main definition

* `FurtherProofs.PropertyP.IsExchangeTurn`: the turns of the conditions.

## Main result

* `FurtherProofs.PropertyP.complexSign_mul_eq_of_isExchangeTurn`: the signs.
-/

noncomputable section

namespace FurtherProofs.PropertyP

variable {κ κ' : Type*} {ι₁ : κ → Type*} {ι₂ : κ' → Type*}

section Values

variable (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The values at the points of the left half, when the right half is replaced. -/
private def keepLeft (a : κ) (b b' : κ') : (ι₁ a ⊕ ι₂ b → Z) →L[ℝ] ι₁ a ⊕ ι₂ b' → Z :=
  .pi (Sum.elim (fun n => .proj (.inl n)) 0)

/-- The values at the points of the right half, when the left half is replaced. -/
private def keepRight (t : ℝ) (a a' : κ) (b : κ') : (ι₁ a ⊕ ι₂ b → Z) →L[ℝ] ι₁ a' ⊕ ι₂ b → Z :=
  .pi (Sum.elim 0 fun n => t • .proj (.inr n))

variable {Z} [∀ a, Fintype (ι₁ a)] [∀ b, Fintype (ι₂ b)]

private theorem isComplexIso_keep {j : Z →L[ℝ] Z}
    {J : ∀ a b, (ι₁ a ⊕ ι₂ b → Z) →L[ℝ] ι₁ a ⊕ ι₂ b → Z} (hJ : ∀ a b y n, J a b y n = j (y n))
    {t : ℝ} (ht : t * t = 1) (a a' : κ) (b b' : κ') :
    IsComplexIso ((J a b).prodMap (J a' b')) ((J a b').prodMap (J a' b))
      (exchange (keepLeft (ι₁ := ι₁) (ι₂ := ι₂) Z) (keepRight Z t) a a' b b') := by
  refine isComplexIso_exchange (fun a a' b b' y => funext fun n => ?_)
    (fun a a' b b' y => funext fun n => ?_) (fun a b b' y => funext fun n => ?_)
    (fun a a' b y => funext fun n => ?_) a a' b b'
  · rcases n with n | n
    · simp [keepLeft, keepRight]
    · simp [keepLeft, keepRight, smul_smul, ht]
  · rcases n with n | n <;> simp [keepLeft, keepRight]
  · rw [hJ]
    rcases n with n | n <;> simp [keepLeft, hJ]
  · rw [hJ]
    rcases n with n | n <;> simp [keepRight, hJ]

private theorem exchange_keep (t : ℝ) (a a' : κ) (b b' : κ')
    (y : (ι₁ a ⊕ ι₂ b → Z) × (ι₁ a' ⊕ ι₂ b' → Z)) :
    exchange (E := fun a b => ι₁ a ⊕ ι₂ b → Z) (keepLeft Z) (keepRight Z t) a a' b b' y =
      (Sum.elim (fun n => y.1 (.inl n)) fun n => t • y.2 (.inr n),
        Sum.elim (fun n => y.2 (.inl n)) fun n => -(t • y.1 (.inr n))) := by
  refine Prod.ext (funext fun n => ?_) (funext fun n => ?_) <;>
    rcases n with n | n <;> simp [exchange_apply, keepLeft, keepRight]

end Values

/-- Functions which an operator nearly sends to zero, and conditions. -/
private theorem norm_le_of_border {E F V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {D : E →L[ℝ] F} {l : E →L[ℝ] V} {m : W →L[ℝ] V}
    {c θ : ℝ} (hc : 0 ≤ c) (hθ : 0 ≤ θ) (h : ∀ z, ‖z‖ ≤ c * ‖border D l m z‖)
    (hcθ : 2 * (c * θ) ≤ 1) {x : E} {w : W} (hx : ‖D x‖ ≤ θ * ‖x‖) :
    c * ‖D x‖ ≤ 2 * (c ^ 2 * θ) * ‖l x + m w‖ := by
  have h1 : ‖border D l m (x, w)‖ ≤ ‖D x‖ + ‖l x + m w‖ := norm_prod_le_iff.2
    ⟨le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left (norm_nonneg _)⟩
  have h2 := norm_fst_le (x, w)
  have h3 : ‖(x, w)‖ ≤ 2 * c * ‖l x + m w‖ := by
    have h3 := (h (x, w)).trans (mul_le_mul_of_nonneg_left h1 hc)
    have h4 : c * ‖D x‖ ≤ c * θ * ‖(x, w)‖ := by
      rw [mul_assoc]
      gcongr
      exact hx.trans (by gcongr)
    nlinarith [norm_nonneg (x, w)]
  calc c * ‖D x‖ ≤ c * (θ * (2 * c * ‖l x + m w‖)) := by
        gcongr
        exact hx.trans (by gcongr; exact h2.trans h3)
    _ = _ := by ring

variable [∀ a, Fintype (ι₁ a)] [∀ b, Fintype (ι₂ b)] {E F : κ → κ' → Type*}
  [∀ a b, NormedAddCommGroup (E a b)] [∀ a b, NormedSpace ℝ (E a b)]
  [∀ a b, NormedAddCommGroup (F a b)] [∀ a b, NormedSpace ℝ (F a b)] {Y Z : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Let `S` be operators and `l₀` and `l₁` conditions for functions on manifolds with two halves,
and `m` conditions for points.  The map `B` turns the conditions `l₁` on elements of the kernels on
the manifolds with exchanged halves, which `l` and `r` carry along, to nearly the conditions `l₀`,
with the constants `c` and `δ`. -/
structure IsExchangeTurn (l : ∀ a b b', E a b →L[ℝ] E a b') (r : ∀ a a' b, E a b →L[ℝ] E a' b)
    (S : ∀ a b, E a b →L[ℝ] F a b) (l₀ l₁ : ∀ a b, E a b →L[ℝ] ι₁ a ⊕ ι₂ b → Z)
    (m : ∀ a b, (ι₁ a ⊕ ι₂ b → Y) →L[ℝ] ι₁ a ⊕ ι₂ b → Z) (c δ : ℝ) (a a' : κ) (b b' : κ')
    (B : (ι₁ a ⊕ ι₂ b → Z) →L[ℝ] ι₁ a ⊕ ι₂ b → Z) : Prop where
  isInvertible : B.IsInvertible
  det_pos : 0 < LinearMap.det B.toLinearMap
  norm_sub_le {x : E a b'} {y : E a' b} {u : ι₁ a ⊕ ι₂ b → Y} {v : ι₁ a ⊕ ι₂ b' → Y}
    {w : ι₁ a' ⊕ ι₂ b → Y} {t : ℝ} : S a b' x = 0 → S a' b y = 0 →
    (∀ n, u (.inl n) = v (.inl n)) → (∀ n, u (.inr n) = w (.inr n)) → 0 < t →
    c * ‖S a b (l a b' b x + r a' a b y)‖ ≤ δ * t →
    ‖l₀ a b (l a b' b x + r a' a b y) + m a b u‖ ≤ t →
    ‖B (Sum.elim (fun n => (l₁ a b' x + m a b' v) (.inl n))
        fun n => (l₁ a' b y + m a' b w) (.inr n)) -
      (l₀ a b (l a b' b x + r a' a b y) + m a b u)‖ ≤ 1 / 4 * t

variable [∀ a b, CompleteSpace (E a b)] [∀ a b, CompleteSpace (F a b)] [FiniteDimensional ℝ Y]
  [FiniteDimensional ℝ Z] {S : ∀ a b, E a b →L[ℝ] F a b}
  {l₀ l₁ : ∀ a b, E a b →L[ℝ] ι₁ a ⊕ ι₂ b → Z}
  {m : ∀ a b, (ι₁ a ⊕ ι₂ b → Y) →L[ℝ] ι₁ a ⊕ ι₂ b → Z} {J : ∀ a b, E a b →L[ℝ] E a b}
  {J' : ∀ a b, F a b →L[ℝ] F a b} {K : ∀ a b, (ι₁ a ⊕ ι₂ b → Y) →L[ℝ] ι₁ a ⊕ ι₂ b → Y}
  {K' : ∀ a b, (ι₁ a ⊕ ι₂ b → Z) →L[ℝ] ι₁ a ⊕ ι₂ b → Z} {j : Y →L[ℝ] Y} {j' : Z →L[ℝ] Z}
  {l : ∀ a b b', E a b →L[ℝ] E a b'} {r : ∀ a a' b, E a b →L[ℝ] E a' b}
  {lF : ∀ a b b', F a b →L[ℝ] F a b'} {rF : ∀ a a' b, F a b →L[ℝ] F a' b} {c δ θ : ℝ}

/-- **The signs of operators with conditions on two halves** satisfy the relation of exchange. -/
theorem complexSign_mul_eq_of_isExchangeTurn (hJ : ∀ a b, J a b ∘L J a b = -.id ℝ _)
    (hJ' : ∀ a b, J' a b ∘L J' a b = -.id ℝ _) (hK : ∀ a b, K a b ∘L K a b = -.id ℝ _)
    (hK' : ∀ a b, K' a b ∘L K' a b = -.id ℝ _) (hj : ∀ a b y n, K a b y n = j (y n))
    (hj' : ∀ a b y n, K' a b y n = j' (y n)) (hS : ∀ a b, IsAlmostComplex (J a b) (J' a b) (S a b))
    (h₀ : ∀ a b, (border (S a b) (l₀ a b) (m a b)).IsInvertible) (hc : 0 ≤ c)
    (hc₀ : ∀ a b z, ‖z‖ ≤ c * ‖border (S a b) (l₀ a b) (m a b) z‖)
    (h₁ : ∀ a b, (border (S a b) (l₁ a b) (m a b)).IsInvertible)
    (hC : ∀ a a' b b', IsComplexIso ((J a b).prodMap (J a' b')) ((J a b').prodMap (J a' b))
      (exchange l r a a' b b'))
    (hCC : ∀ a a' b b' x,
      exchange l (fun a a' b => -r a a' b) a a' b' b (exchange l r a a' b b' x) = x)
    (hF : ∀ a a' b b', IsComplexIso ((J' a b).prodMap (J' a' b')) ((J' a b').prodMap (J' a' b))
      (exchange lF rF a a' b b')) (hFn : ∀ a a' b b' y, ‖y‖ ≤ 2 * ‖exchange lF rF a a' b b' y‖)
    (hθ : 0 ≤ θ) (hl : ∀ a b b' x, ‖S a b' (l a b b' x) - lF a b b' (S a b x)‖ ≤ θ * ‖x‖)
    (hr : ∀ a a' b x, ‖S a' b (r a a' b x) - rF a a' b (S a b x)‖ ≤ θ * ‖x‖)
    (hθc : 8 * ((c + 1) * θ) < 1) (hθδ : 8 * (c ^ 2 * θ) ≤ δ)
    (hB : ∀ a a' b b', ∃ B, IsExchangeTurn l r S l₀ l₁ m c δ a a' b b' B) (a a' : κ) (b b' : κ') :
    complexSign ((J a b').prodMap (K a b')) ((J' a b').prodMap (K' a b'))
          (border (S a b') (l₁ a b') (m a b')) *
        complexSign ((J a' b).prodMap (K a' b)) ((J' a' b).prodMap (K' a' b))
          (border (S a' b) (l₁ a' b) (m a' b)) =
      complexSign ((J a b).prodMap (K a b)) ((J' a b).prodMap (K' a b))
          (border (S a b) (l₀ a b) (m a b)) *
        complexSign ((J a' b').prodMap (K a' b')) ((J' a' b').prodMap (K' a' b'))
          (border (S a' b') (l₀ a' b') (m a' b')) := by
  obtain ⟨B₁, hB₁⟩ := hB a a' b b'
  obtain ⟨B₂, hB₂⟩ := hB a' a b' b
  have hcc := norm_le_border_prodMap hc (hc₀ a b) (hc₀ a' b')
  have hSC := norm_comp_exchange_sub_le hθ hl hr a a' b b'
  have hcθ : 0 ≤ c * θ := mul_nonneg hc hθ
  rw [← complexSign_border_prodMap (hJ a b') (hJ' a b') (hK a b') (hK' a b') (hJ a' b) (hJ' a' b)
    (hK a' b) (hK' a' b) (h₁ a b') (hS a b') (h₁ a' b) (hS a' b),
    ← complexSign_border_prodMap (hJ a b) (hJ' a b) (hK a b) (hK' a b) (hJ a' b') (hJ' a' b')
      (hK a' b') (hK' a' b') (h₀ a b) (hS a b) (h₀ a' b') (hS a' b')]
  refine complexSign_border_eq_of_exchange (prodMap_comp_self (hJ a b) (hJ a' b'))
    (prodMap_comp_self (hJ' a b) (hJ' a' b')) (prodMap_comp_self (hK a b) (hK a' b'))
    (prodMap_comp_self (hK' a b) (hK' a' b')) (prodMap_comp_self (hJ a b') (hJ a' b))
    (prodMap_comp_self (hJ' a b') (hJ' a' b)) (prodMap_comp_self (hK a b') (hK a' b))
    (prodMap_comp_self (hK' a b') (hK' a' b)) (isInvertible_border_prodMap (h₀ a b) (h₀ a' b'))
    ((hS a b).prodMap (hS a' b')) (isInvertible_border_prodMap (h₁ a b') (h₁ a' b))
    ((hS a b').prodMap (hS a' b)) (c := (c + 1)⁻¹) (fun z => ?_) (hC a a' b b') (hF a a' b b')
    (hFn a a' b b') ?_ (isComplexIso_keep hj' (t := -1) (by norm_num) a a' b' b)
    (isComplexIso_keep hj (t := 1) (by norm_num) a a' b b') (B := B₁.prodMap B₂)
    (hB₁.isInvertible.prodMap hB₂.isInvertible) ?_ fun x w hx =>
      le_of_forall_pos_le_add fun t ht => ?_
  · rw [inv_mul_le_iff₀ (by positivity)]
    exact (hcc z).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · rw [← one_div, lt_div_iff₀ (by positivity)]
    nlinarith
  · exact (mul_pos hB₁.det_pos hB₂.det_pos).trans_eq
      (LinearMap.det_prodMap B₁.toLinearMap B₂.toLinearMap).symm
  set y := exchange l r a a' b b' x
  set u := ((l₀ a b).prodMap (l₀ a' b')) x + ((m a b).prodMap (m a' b')) w
  have h4 : c * ‖((S a b).prodMap (S a' b')) x‖ ≤ δ * (‖u‖ + t) := by
    have h2 := ContinuousLinearMap.le_of_opNorm_le _ hSC x
    have h3 := hFn a a' b b' (((S a b).prodMap (S a' b')) x)
    rw [sub_apply, ContinuousLinearMap.comp_apply, hx, zero_sub, norm_neg,
      ContinuousLinearMap.comp_apply] at h2
    have h4 := norm_le_of_border (w := w) hc (by positivity : 0 ≤ 4 * θ) hcc (by linarith)
      (by linarith : _ ≤ 4 * θ * ‖x‖)
    have h6 : 0 ≤ δ := le_trans (by positivity) hθδ
    calc _ ≤ 2 * (c ^ 2 * (4 * θ)) * ‖u‖ := h4
      _ = 8 * (c ^ 2 * θ) * ‖u‖ := by ring
      _ ≤ δ * (‖u‖ + t) := by gcongr; linarith
  have h5 : l a b' b y.1 + r a' a b (-y.2) = x.1 := by
    have h5 : l a b' b y.1 + (-r a' a b) y.2 = x.1 := congrArg Prod.fst (hCC a a' b b' x)
    rwa [neg_apply, ← map_neg] at h5
  have h6 : l a' b b' y.2 + r a a' b' y.1 = x.2 := by
    have h6 : l a' b b' y.2 - (-r a a' b') y.1 = x.2 := congrArg Prod.snd (hCC a a' b b' x)
    rwa [neg_apply, sub_neg_eq_add] at h6
  have h7 := hB₁.norm_sub_le (x := y.1) (y := -y.2) (u := w.1)
    (v := Sum.elim (fun n => w.1 (.inl n)) fun n => (1 : ℝ) • w.2 (.inr n))
    (w := -Sum.elim (fun n => w.2 (.inl n)) fun n => -((1 : ℝ) • w.1 (.inr n)))
    (t := ‖u‖ + t) (congrArg Prod.fst hx) (by
      rw [map_neg, neg_eq_zero]
      exact congrArg Prod.snd hx) (fun n => rfl) (fun n => by simp) (by positivity)
    (by
      rw [h5]
      exact (mul_le_mul_of_nonneg_left (norm_fst_le (((S a b).prodMap (S a' b')) x)) hc).trans h4)
    (by
      rw [h5]
      exact (norm_fst_le u).trans (by linarith))
  have h8 := hB₂.norm_sub_le (x := y.2) (y := y.1) (u := w.2)
    (v := Sum.elim (fun n => w.2 (.inl n)) fun n => -((1 : ℝ) • w.1 (.inr n)))
    (w := Sum.elim (fun n => w.1 (.inl n)) fun n => (1 : ℝ) • w.2 (.inr n))
    (t := ‖u‖ + t) (congrArg Prod.snd hx) (congrArg Prod.fst hx) (fun n => rfl)
    (fun n => by simp) (by positivity)
    (by
      rw [h6]
      exact (mul_le_mul_of_nonneg_left (norm_snd_le (((S a b).prodMap (S a' b')) x)) hc).trans h4)
    (by
      rw [h6]
      exact (norm_snd_le u).trans (by linarith))
  rw [h5] at h7
  rw [h6] at h8
  rw [exchange_keep, exchange_keep]
  refine (norm_prod_le_iff.2 ⟨?_, ?_⟩ : _ ≤ 1 / 4 * (‖u‖ + t)).trans (by linarith [norm_nonneg u])
  · refine (congrArg norm (congrArg (fun z => B₁ z - u.1) (funext fun n => ?_))).trans_le h7
    rcases n with n | n
    · rfl
    · rw [map_neg, map_neg, ← neg_add]
      exact neg_one_smul ℝ _
  · refine (congrArg norm (congrArg (fun z => B₂ z - u.2) (funext fun n => ?_))).trans_le h8
    rcases n with n | n
    · rfl
    · exact (congrArg Neg.neg (neg_one_smul ℝ _)).trans (neg_neg _)

end FurtherProofs.PropertyP
