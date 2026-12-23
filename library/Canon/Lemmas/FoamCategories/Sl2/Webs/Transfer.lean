/-
Relations between foams in one closed web hold in all others.
-/
import Canon.Lemmas.FoamCategories.Sl2.Webs.Closures
import Canon.Lemmas.FoamCategories.Sl2.Webs.MovieFoams

/-!
# From one closed web to all

The operator of a composite of elementary foams depends only on the heights near the bricks where it
takes place.  So a relation between such composites holds in every closed web, if it holds in one in
which all colourings are seen.

* `FoamCat.Sl2.StripMultiple.exists_isSumOfShifts`: **webs that are sums of shifts of another one.**
-/

open GlFoam GlFoam.Brick
open MvPolynomial (X)
open scoped Polynomial

noncomputable section

namespace FoamCat.Sl2

variable {m N : ℕ} {ℓ ℓ' : Labels m} {W W' V : ℤ × ℤ → ℤ} {K : Type} [Field K]
  {φ : MvPolynomial (Fin 2) ℤ →+* K} {H H' : ℤ × ℤ →₀ ℤ} {R R' : Set (ℤ × ℤ)}

/-! ### Closing off with a given parity -/

/-- There are finitely many bricks in a square. -/
theorem finite_box (N : ℕ) : (box N).Finite :=
  (Set.finite_Icc (-(N : ℤ), -(N : ℤ)) (N, N)).subset fun _ h =>
    ⟨⟨(abs_le.1 h.1).1, (abs_le.1 h.2).1⟩, (abs_le.1 h.1).2, (abs_le.1 h.2).2⟩

/-- A brick next to one outside a square is outside the next smaller square. -/
theorem notMem_box_of_notMem (s : Segment)
    (h : leftBrick s ∉ box (N + 1) ∨ rightBrick s ∉ box (N + 1)) :
    leftBrick s ∉ box N ∧ rightBrick s ∉ box N := by
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨h₁, h₂⟩ := bricks_mem_box hp (Or.inl rfl)
    exact h.elim (· h₁) (· h₂)
  · obtain ⟨h₁, h₂⟩ := bricks_mem_box hp (Or.inr rfl)
    exact h.elim (· h₁) (· h₂)

/-- The closed web can be chosen so that the heights of the second pigment are changed by an even
number. -/
theorem IsWeb.exists_evenClosure (hW : IsWeb ℓ ℓ' W) : ∃ r : ℕ, ∀ n ≥ r, ∃ H₀ : ℤ × ℤ →₀ ℤ,
    IsBounded 2 H₀ ∧ (∀ p ∈ box n, H₀ p = 1 + W p) ∧ ∀ b : Fin 2 → ℤ × ℤ → ℤ, ColoursOn n W b →
      ∃ (b₀ : HeightFamily H₀ 2) (d : Fin 2 → ℤ), Even (d 1) ∧
        ∀ x, ∀ p ∈ box n, b x p = d x + b₀.1 x p := by
  classical
  obtain ⟨r, hr⟩ := hW.exists_closure
  refine ⟨r, fun n hn => ?_⟩
  obtain ⟨H₀, hb, hH₀, hext⟩ := hr n hn
  -- a plateau round the web
  obtain ⟨M, hnM, hM⟩ : ∃ M : ℕ, n ≤ M ∧ ∀ p ∉ box M, H₀ p = 0 := by
    refine ⟨max n (H₀.support.sup fun p => max p.1.natAbs p.2.natAbs), le_max_left _ _,
      fun p hp => ?_⟩
    by_contra h
    have := Finset.le_sup (f := fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs)
      (Finsupp.mem_support_iff.2 h)
    refine hp ⟨?_, ?_⟩ <;> rw [Int.abs_eq_natAbs] <;> norm_cast <;> omega
  let E : ℤ × ℤ →₀ ℤ := Finsupp.ofSupportFinite (fun p => if p ∈ box (M + 1) then 1 else 0)
    ((finite_box (M + 1)).subset fun p hp => by_contra fun h => hp (if_neg h))
  have hE : ∀ p, E p = if p ∈ box (M + 1) then 1 else 0 := fun _ => rfl
  have hjump : ∀ s, jump E s = 0 ∨ (jump E s = 1 ∨ jump E s = -1) ∧ jump H₀ s = 0 := fun s => by
    by_cases h : leftBrick s ∈ box (M + 1) ∧ rightBrick s ∈ box (M + 1)
    · left
      rw [jump, hE, hE, if_pos h.1, if_pos h.2, sub_self]
    · obtain ⟨hl, hr⟩ := notMem_box_of_notMem s (not_and_or.1 h)
      rw [jump, jump, hM _ hl, hM _ hr, hE, hE]
      split_ifs <;> simp
  refine ⟨H₀ + E, fun s => ?_, fun p hp => ?_, fun b hb => ?_⟩
  · rw [jump_add]
    have := hb s
    rcases hjump s with h | ⟨h | h, h'⟩ <;> omega
  · rw [Finsupp.add_apply, hE, if_pos (box_mono (hnM.trans M.le_succ) hp), hH₀ p hp, add_comm]
  · obtain ⟨b₀, d, hd⟩ := hext b hb
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin 2, Even (d 1 - if 1 = x₀ then 1 else 0) := by
      rcases (d 1).even_or_odd with h | h
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h.sub_odd odd_one⟩
    refine ⟨⟨fun x => b₀.1 x + if x = x₀ then E else 0, ?_, fun x s => ?_⟩,
      fun x => d x - if x = x₀ then 1 else 0, hx₀, fun x p hp => ?_⟩
    · rw [Finset.sum_add_distrib, b₀.2.1]
      simp
    · have := b₀.2.2 x s
      rw [jump_add, jump_add]
      rcases hjump s with h | ⟨h, h'⟩
      · have : jump (if x = x₀ then E else 0) s = 0 := by
          split_ifs
          exacts [h, by simp [jump]]
        rwa [h, this, add_zero, add_zero]
      · rw [h', Int.sign_zero, or_self] at this
        rw [this, h', zero_add, zero_add]
        split_ifs
        · right
          rcases h with h | h <;> rw [h] <;> rfl
        · left
          simp [jump]
    · rw [hd x p hp, Finsupp.add_apply]
      have := hE p
      rw [if_pos (box_mono (hnM.trans M.le_succ) hp)] at this
      beta_reduce
      split_ifs
      · rw [this]
        ring
      · simp

/-! ### Sums of shifts through operators -/

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {t : ι → ℤ}
  {t' : κ → ℤ}

/-- The web `W` is the sum of the shifts of the web `V` by the `t i`, by combinations of foams whose
operators are inverse. -/
def IsOperatorSum (φ : MvPolynomial (Fin 2) ℤ →+* K) (W V : ℤ × ℤ → ℤ) (t : ι → ℤ) : Prop :=
  ∃ (N : ℕ) (F G : ι → FreeAlgebra (SymPoly 2 ℤ) Move), (∀ p ∉ box N, V p = W p) ∧
    ∀ (H H' : ℤ × ℤ →₀ ℤ) (c : ℤ), IsBounded 2 H → (∀ p ∈ box (N + 1), H p = c + W p) →
      (∀ p, H' p = H p + (V p - W p)) →
        (∀ i, (∃ f, (F i, f) ∈ compositeValues (box N) H H' (t i)) ∧
          ∃ g, (G i, g) ∈ compositeValues (box N) H' H (-t i)) ∧
        (∀ v (b : HeightFamily H 2), moveHom φ (∑ i, F i * G i) v b.1 = v b.1) ∧
          ∀ i j v (b : HeightFamily H' 2),
            moveHom φ (G i * F j) v b.1 = if i = j then v b.1 else 0

/-- The web of `H` is the sum of the shifts of that of `H'` by the `t i`, by matrices of foams in a
set of bricks. -/
def IsMatrixSum (φ : MvPolynomial (Fin 2) ℤ →+* K) (R : Set (ℤ × ℤ)) (H H' : ℤ × ℤ →₀ ℤ)
    (t : ι → ℤ) : Prop :=
  ∃ (P : ι → Matrix (HeightFamily H 2) (HeightFamily H' 2) K)
    (Q : ι → Matrix (HeightFamily H' 2) (HeightFamily H 2) K),
    (∀ i, P i ∈ movieHom φ R H H' (t i)) ∧ (∀ i, Q i ∈ movieHom φ R H' H (-t i)) ∧
      ∑ i, P i * Q i = 1 ∧ ∀ i j, Q i * P j = if i = j then 1 else 0

/-- **From one closed web to all.** -/
theorem IsWeb.isOperatorSum (hφ : φ (X 0) ≠ φ (X 1)) (hW : IsWeb ℓ ℓ' W)
    (hV : ∀ p ∉ box N, V p = W p) (h : ∀ (H H' : ℤ × ℤ →₀ ℤ) (c : ℤ), IsBounded 2 H →
      (∀ p ∈ box (N + 1), H p = c + W p) → (∀ p, H' p = H p + (V p - W p)) →
        IsMatrixSum φ (box N) H H' t) : IsOperatorSum φ W V t := by
  obtain ⟨r, hr⟩ := hW.exists_evenClosure
  obtain ⟨H₁, hb₁, hH₁, hext⟩ := hr (max r (N + 1)) (le_max_left _ _)
  have hn : box (N + 1) ⊆ box (max r (N + 1)) := box_mono (le_max_right _ _)
  have hN : box N ⊆ box (max r (N + 1)) := (box_subset_box_succ N).trans hn
  let D : ℤ × ℤ →₀ ℤ := Finsupp.ofSupportFinite (fun p => V p - W p)
    ((finite_box N).subset fun p hp => by_contra fun h => hp (by simp [hV p h]))
  have hD : ∀ p, D p = V p - W p := fun _ => rfl
  obtain ⟨P, Q, hP, hQ, h₁, h₂⟩ := h H₁ (H₁ + D) 1 hb₁ (fun p hp => hH₁ p (hn hp)) fun _ => rfl
  choose F hF using fun i => exists_isDrawnMovie (hP i)
  choose G hG using fun i => exists_isDrawnMovie (hQ i)
  refine ⟨max r (N + 1), F, G, fun p hp => hV p fun h => hp (hN h), fun H H' c hb hH hH' => ?_⟩
  obtain rfl : H' = H + D := Finsupp.ext hH'
  have hHn : ∀ p ∈ box (max r (N + 1)), H p = c + W p := fun p hp =>
    hH p (box_subset_box_succ _ hp)
  have hH₀ : ∀ p ∈ box (N + 1), H p = c - 1 + H₁ p := fun p hp => by
    rw [hHn p (hn hp), hH₁ p (hn hp)]
    ring
  have hF' : ∀ i, ∃ f, (F i, f) ∈ compositeValues (box N) H (H + D) (t i) := fun i =>
    (hF i).exists_mem H _ (c - 1) hH₀ (by rw [add_sub_cancel_left])
  have hG' : ∀ i, ∃ f, (G i, f) ∈ compositeValues (box N) (H + D) H (-t i) := fun i =>
    (hG i).exists_mem (H + D) H (c - 1) (fun p hp => by
      rw [Finsupp.add_apply, Finsupp.add_apply, hH₀ p hp, add_assoc]) (by abel)
  refine ⟨fun i => ⟨(hF' i).imp fun _ h => compositeValues_mono hN h,
    (hG' i).imp fun _ h => compositeValues_mono hN h⟩, fun v b => ?_, fun i j v b => ?_⟩
  · obtain ⟨b₁, d, hd, hb₁⟩ := hext _ (coloursOn_of_heightFamily hHn b)
    have hτ : IsFlat N (b.1 - b₁.1) := ⟨d, hd, fun x q hq => by simp [hb₁ x q (hn hq)]⟩
    obtain ⟨f, hf⟩ := exists_sum_mem_compositeValues (d := 0) fun i => by
      obtain ⟨f, hf⟩ := hF' i
      obtain ⟨f', hf'⟩ := hG' i
      simpa using exists_mul_mem_compositeValues hf hf'
    have := moveHom_add hφ hτ hf v b₁.1
    rw [add_sub_cancel] at this
    rw [this, map_sum, LinearMap.sum_apply, Finset.sum_apply]
    simp only [(hF _).mul_apply (hG _)]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← Matrix.sum_apply, h₁, Matrix.one_apply]
    simp
  · -- a pair of heights of the first web that is the same outside
    obtain ⟨P', Q', -, hQ', -, h₂'⟩ := h H (H + D) c hb (fun p hp => hHn p (hn hp)) hH'
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show (Q' i * P' i) b b ≠ 0 by rw [h₂', if_pos rfl, Matrix.one_apply_eq]; exact one_ne_zero)
    have hab : ∀ x, ∀ q ∉ box N, a.1 x q = b.1 x q := fun x q hq =>
      eq_of_movieHom_ne_zero (hQ' i) (left_ne_zero_of_mul ha) x hq
    obtain ⟨a₁, d, hd, ha₁⟩ := hext _ (coloursOn_of_heightFamily hHn a)
    have hτ : IsFlat N (a.1 - a₁.1) := ⟨d, hd, fun x q hq => by simp [ha₁ x q (hn hq)]⟩
    have hb₁ : IsHeightFamily (H₁ + D) (a₁.1 + (b.1 - a.1)) := by
      refine ⟨?_, fun x s => ?_⟩
      · simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          a₁.2.1, b.2.1, a.2.1, add_sub_cancel_left]
      · by_cases hs : leftBrick s ∈ box (N + 1) ∧ rightBrick s ∈ box (N + 1)
        · have e₁ : ∀ q ∈ box (N + 1), (a₁.1 + (b.1 - a.1)) x q = b.1 x q - d x := fun q hq => by
            simp only [Pi.add_apply, Pi.sub_apply, Finsupp.add_apply, Finsupp.sub_apply,
              ha₁ x q (hn hq)]
            ring
          have e₂ : ∀ q ∈ box (N + 1), (H₁ + D) q = (H + D) q - (c - 1) := fun q hq => by
            rw [Finsupp.add_apply, Finsupp.add_apply, hH₀ q hq]
            ring
          have := b.2.2 x s
          rwa [jump, jump, e₁ _ hs.1, e₁ _ hs.2, e₂ _ hs.1, e₂ _ hs.2, sub_sub_sub_cancel_right,
            sub_sub_sub_cancel_right]
        · obtain ⟨hl, hr⟩ := notMem_box_of_notMem s (not_and_or.1 hs)
          have := a₁.2.2 x s
          simpa [jump, hab x _ hl, hab x _ hr, hD, hV _ hl, hV _ hr] using this
    obtain ⟨f, hf⟩ := hG' i
    obtain ⟨f', hf'⟩ := hF' j
    obtain ⟨f'', hf''⟩ := exists_mul_mem_compositeValues hf hf'
    have e : b.1 = a₁.1 + (b.1 - a.1) + (a.1 - a₁.1) := by abel
    have := moveHom_add hφ hτ hf'' v (a₁.1 + (b.1 - a.1))
    rw [← e] at this
    rw [this, (hG i).mul_apply (hF j) _ ⟨_, hb₁⟩, h₂]
    split_ifs
    · simp [Matrix.one_apply, ← e]
    · simp

/-- **Sums of sums.** -/
theorem IsOperatorSum.trans (h : IsOperatorSum φ W W' t) (hW' : IsPlaneWeb W')
    (h' : IsOperatorSum φ W' V t') :
    IsOperatorSum φ W V fun i : ι × κ => t i.1 + t' i.2 := by
  obtain ⟨N, F, G, hN, h⟩ := h
  obtain ⟨N', F', G', hN', h'⟩ := h'
  have hm : box N ⊆ box (max N N') := box_mono (le_max_left _ _)
  have hm' : box N' ⊆ box (max N N') := box_mono (le_max_right _ _)
  refine ⟨max N N', fun i => F i.1 * F' i.2, fun i => G' i.2 * G i.1, fun p hp => ?_,
    fun H H' c hb hH hH' => ?_⟩
  · rw [hN' p fun h => hp (hm' h), hN p fun h => hp (hm h)]
  obtain ⟨H₁, hD⟩ := exists_replaced H hN
  have hH₁ : ∀ p ∈ box (N + 1), H p = c + W p := fun p hp =>
    hH p (box_mono (Nat.succ_le_succ (le_max_left _ _)) hp)
  obtain ⟨h₁, h₂, h₃⟩ := h H H₁ c hb hH₁ hD
  obtain ⟨k₁, k₂, k₃⟩ := h' H₁ H' c (hW'.isBounded hN hb hH₁ hD)
    (fun p hp => by
      rw [hD, hH p (box_mono (Nat.succ_le_succ (le_max_right _ _)) hp)]
      ring) fun p => by
      rw [hD, hH']
      ring
  refine ⟨fun i => ⟨?_, ?_⟩, fun v b => ?_, fun i j v b => ?_⟩
  · obtain ⟨f, hf⟩ := (h₁ i.1).1
    obtain ⟨f', hf'⟩ := (k₁ i.2).1
    exact exists_mul_mem_compositeValues (compositeValues_mono hm hf)
      (compositeValues_mono hm' hf')
  · obtain ⟨f, hf⟩ := (h₁ i.1).2
    obtain ⟨f', hf'⟩ := (k₁ i.2).2
    rw [neg_add_rev]
    exact exists_mul_mem_compositeValues (compositeValues_mono hm' hf')
      (compositeValues_mono hm hf)
  · have e : ∑ i : ι × κ, F i.1 * F' i.2 * (G' i.2 * G i.1) =
        ∑ i, F i * ((∑ j, F' j * G' j) * G i) := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [e, ← h₂ v b]
    simp only [map_sum, map_mul, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨f, hf⟩ := (h₁ i).1
    simpa only [map_sum, map_mul, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply] using
      moveHom_congr hf (k₂ (moveHom φ (G i) v)) b
  · obtain ⟨f, hf⟩ := (k₁ i.2).2
    have e : G' i.2 * G i.1 * (F j.1 * F' j.2) = G' i.2 * ((G i.1 * F j.1) * F' j.2) := by
      simp only [mul_assoc]
    rw [e, map_mul, Module.End.mul_apply, moveHom_congr hf
      (w := if i.1 = j.1 then moveHom φ (F' j.2) v else 0) (fun a => ?_) b]
    · have := k₃ i.2 j.2 v b
      rw [map_mul, Module.End.mul_apply] at this
      by_cases h : i.1 = j.1
      · simp [h, this, Prod.ext_iff]
      · simp [h, Prod.ext_iff]
    · rw [map_mul, Module.End.mul_apply, h₃]
      split_ifs <;> rfl

/-- **Foams with inverse operators are inverse**: their composites evaluate like the identity,
however they are closed off. -/
theorem IsOperatorSum.isSumOfShifts {θ : ℤ[X] →+* K} (hθ : Function.Injective θ)
    (hφθ : ∀ s : SymPoly 2 ℤ, φ s.1 = θ (oppositeValue s)) (hφ : φ (X 0) ≠ φ (X 1))
    (h : IsOperatorSum φ W V t) {n : ℕ} (e : ι ≃ Fin n) : IsSumOfShifts W V (t ∘ e.symm) := by
  obtain ⟨N, F, G, hN, h⟩ := h
  refine ⟨N, F ∘ e.symm, G ∘ e.symm, hN, fun H H' c hb hH hH' => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := h H H' c hb hH hH'
  refine ⟨fun i => h₁ (e.symm i), ?_, fun i j => ?_⟩
  · obtain ⟨f, hf⟩ := exists_sum_mem_compositeValues (d := 0) fun i => by
      obtain ⟨⟨f, hf⟩, f', hf'⟩ := h₁ i
      simpa using exists_mul_mem_compositeValues hf hf'
    have he : ∑ i, (F ∘ e.symm) i * (G ∘ e.symm) i = ∑ i, F i * G i :=
      e.symm.sum_comp fun i => F i * G i
    rw [he]
    exact isScalar_of_moveHom hθ hφθ hφ hf fun v b => by rw [h₂, Int.cast_one, one_mul]
  · obtain ⟨f, hf⟩ := (h₁ (e.symm i)).2
    obtain ⟨f', hf'⟩ := (h₁ (e.symm j)).1
    obtain ⟨f'', hf''⟩ := exists_mul_mem_compositeValues hf hf'
    rw [neg_add_eq_sub] at hf''
    refine isScalar_of_moveHom hθ hφθ hφ hf'' fun v b => (h₃ _ _ v b).trans ?_
    simp only [e.symm.injective.eq_iff]
    split_ifs <;> simp

/-- A web that is changed in a square has the same ends. -/
theorem IsWeb.of_eq_outside (hW : IsWeb ℓ ℓ' W) (hW' : IsPlaneWeb W')
    (h : ∀ p ∉ box N, W' p = W p) : IsWeb ℓ ℓ' W' := by
  obtain ⟨r, hr⟩ := hW.straight
  exact ⟨hW', hW.sum_eq, max r N, fun p hp =>
    (h p fun h => hp (box_mono (le_max_right _ _) h)).trans
      (hr p fun h => hp (box_mono (le_max_left _ _) h))⟩

/-- **Webs that are sums of shifts by the matrices of foams** are so by their operators. The shifts
are the same for all such webs. -/
theorem exists_isOperatorSum (hφ : φ (X 0) ≠ φ (X 1)) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (t : ι → ℤ), Fintype.card ι = 2 ^ n ∧
      ∀ {W V : ℤ × ℤ → ℤ}, IsWeb ℓ ℓ' W → StripMultiple φ V W n → IsOperatorSum φ W V t := by
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ => 0, rfl, fun hW h => ?_⟩
    cases h with
    | iso _ h =>
      obtain ⟨N, hN, h⟩ := h
      refine hW.isOperatorSum hφ hN fun H H' c hb hH hH' => ?_
      obtain ⟨P, hP, Q, hQ, h₁, h₂⟩ := h H H' c hb hH hH'
      exact ⟨fun _ => P, fun _ => Q, fun _ => hP, fun _ => by simpa using hQ, by simpa using h₁,
        fun _ _ => by simpa using h₂⟩
  | succ n ih =>
    obtain ⟨ι, _, _, t, hι, ih⟩ := ih
    refine ⟨Fin 2 × ι, inferInstance, inferInstance, fun i => ![1, -1] i.1 + t i.2, by
      rw [Fintype.card_prod, hι, Fintype.card_fin, pow_succ'], fun hW h => ?_⟩
    cases h with
    | @split _ W' _ _ h h' =>
      obtain ⟨N, hN, h⟩ := h
      have hW' : IsPlaneWeb W' := by cases h' <;> assumption
      refine (hW.isOperatorSum (t := ![1, -1]) hφ hN fun H H' c hb hH hH' => ?_).trans hW'
        (ih (hW.of_eq_outside hW' hN) h')
      obtain ⟨P, hP, Q, hQ, P', hP', Q', hQ', h₁, h₂, h₃, h₄, h₅⟩ := h H H' c hb hH hH'
      refine ⟨![P, P'], ![Q, Q'], fun i => ?_, fun i => ?_, ?_, fun i j => ?_⟩
      · fin_cases i
        exacts [hP, hP']
      · fin_cases i
        exacts [hQ, by simpa using hQ']
      · simpa using h₅
      · fin_cases i <;> fin_cases j
        exacts [h₁, h₃, h₄, h₂]

/-- **A web is a direct sum of shifts of another one**, if it is so by the matrices of foams. -/
theorem StripMultiple.exists_isSumOfShifts {θ : ℤ[X] →+* K} (hθ : Function.Injective θ)
    (hφθ : ∀ s : SymPoly 2 ℤ, φ s.1 = θ (oppositeValue s)) (hφ : φ (X 0) ≠ φ (X 1))
    (hW : IsWeb ℓ ℓ' W) {n : ℕ} (h : StripMultiple φ V W n) :
    ∃ t : Fin (2 ^ n) → ℤ, IsSumOfShifts W V t := by
  obtain ⟨ι, _, _, t, hι, ht⟩ := exists_isOperatorSum (ℓ := ℓ) (ℓ' := ℓ') hφ n
  exact ⟨_, (ht hW h).isSumOfShifts hθ hφθ hφ (Fintype.equivFinOfCardEq hι)⟩

end FoamCat.Sl2
