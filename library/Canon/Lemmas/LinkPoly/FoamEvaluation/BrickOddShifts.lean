/-
The weights of steps if the heights of one pigment are shifted by an odd number.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickLiftWeights
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickStepTurns

/-!
# Odd shifts of the heights

The weight of a coloured step with two pigments depends on the Euler characteristic of the part of
the surface of the first pigment where the height of the second one is odd. If that height is
shifted by an odd number, the other part counts. Both parts together are the surface, and they meet
in arcs that begin and end at trivalent vertices. So the weights change only by signs of the pairs
of heights below and above the step.

* `GlFoam.Brick.ringEuler_add_ringEuler`: the two parts of the surface.
* `GlFoam.Brick.merges`, `GlFoam.Brick.oddExponent`: the sign of a pair of heights.
* `GlFoam.Brick.specialValue_stepWeight_add`: **the weights of steps after an odd shift.**
-/

namespace GlFoam.Brick

open Finsupp (single)

/-- Round a point where three bricks meet, from the lowest one on, first the height of the second
pigment rises and then that of the first one. -/
def IsMerge (x y z : ℤ × ℤ) : Prop := y = x + (0, 1) ∧ z = x + (1, 1)

instance (x y z : ℤ × ℤ) : Decidable (IsMerge x y z) := inferInstanceAs (Decidable (_ ∧ _))

/-- The number of merges at a point where three bricks meet. -/
def mergeAt (x y z : ℤ × ℤ) : ℤ := if IsMerge x y z ∨ IsMerge y z x ∨ IsMerge z x y then 1 else 0

/-- A number at each neighbour of a brick whose changes are the parts of the corners in the sum of
the Euler characteristics that a step by `e` and `e'` adds to the two parts of a surface. -/
def partsPotential (e e' g f : ℤ) : ℤ :=
  if e = e' then e * g - f * (1 - g) * (1 + e)
  else if e = 1 then g
  else if e = -1 then -g * (1 + 2 * f)
  else if e' = 1 then 0
  else -2 * g * (1 + f)

/-- The parts of a corner in this sum. -/
theorem cornerEuler_add_cornerEuler : ∀ e ∈ Finset.Icc (-1 : ℤ) 1, ∀ e' ∈ Finset.Icc (-1 : ℤ) 1,
    IsJump e e' → e + e' ≠ 0 →
    ∀ g ∈ Finset.Icc (-1 : ℤ) 1, ∀ f ∈ Finset.Icc (-1 : ℤ) 1, IsJump g f →
    IsJump (g - e) (f - e') →
    ∀ g' ∈ Finset.Icc (-1 : ℤ) 1, ∀ f' ∈ Finset.Icc (-1 : ℤ) 1, IsJump g' f' →
    IsJump (g' - e) (f' - e') → IsJump (g' - g) (f' - f) →
      2 * (cornerEuler g f g' f' 0 0 e e' + cornerEuler g (f + 1) g' (f' + 1) 0 1 e (e' + 1) -
          (mergeAt (e, e') (g, f) (g', f') - mergeAt (0, 0) (g, f) (g', f'))) +
        (if e ≠ 0 ∧ g ≠ g' then 1 else 0) =
          partsPotential e e' g' f' - partsPotential e e' g f := by
  decide +kernel

/-- **The Euler characteristics that a step adds to the two parts** of the surface of the first
pigment: their sum is what it adds to the surface, and to the merges. -/
theorem ringEuler_add_ringEuler {e e' : ℤ} (he : IsJump e e') (h₀ : e + e' ≠ 0)
    {G F : Fin 6 → ℤ} (h₁ : ∀ k, IsJump (G k) (F k)) (h₂ : ∀ k, IsJump (G k - e) (F k - e'))
    (h₃ : ∀ k, IsJump (G k - G (k - 1)) (F k - F (k - 1))) :
    ringEuler G F 0 0 e e' + ringEuler G (fun k => F k + 1) 0 1 e (e' + 1) =
      (if e = 0 then (0 : ℤ) else
        1 - ((Finset.univ.filter fun k => G (k - 1) ≠ G k).card / 2 : ℕ)) +
      ∑ k, (mergeAt (e, e') (G (k - 1), F (k - 1)) (G k, F k) -
        mergeAt (0, 0) (G (k - 1), F (k - 1)) (G k, F k)) := by
  have hmem : ∀ k, G k ∈ Finset.Icc (-1 : ℤ) 1 ∧ F k ∈ Finset.Icc (-1 : ℤ) 1 := fun k =>
    ⟨Finset.mem_Icc.2 (h₁ k).1, Finset.mem_Icc.2 (h₁ k).2.1⟩
  have key := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => cornerEuler_add_cornerEuler e
    (Finset.mem_Icc.2 he.1) e' (Finset.mem_Icc.2 he.2.1) he h₀ _ (hmem (k - 1)).1 _
    (hmem (k - 1)).2 (h₁ _) (h₂ _) _ (hmem k).1 _ (hmem k).2 (h₁ k) (h₂ k) (h₃ k)
  have shift := (Equiv.subRight (1 : Fin 6)).sum_comp fun k => partsPotential e e' (G k) (F k)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Equiv.subRight_apply] at key shift
  rw [shift, sub_self] at key
  have moved : (if IsOddBorder 0 0 e e' then 1 else 0) +
      (if IsOddBorder 0 1 e (e' + 1) then 1 else 0) = if e = 0 then (0 : ℤ) else 1 := by
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, -⟩ := he
    clear * - h₁ h₂ h₃ h₄
    interval_cases e <;> interval_cases e' <;> decide
  have hcard : ∀ (Q : Fin 6 → Prop) [DecidablePred Q],
      (∑ k, if Q k then 1 else 0 : ℤ) = (Finset.univ.filter Q).card := fun Q _ => by simp
  rw [ringEuler_eq_sum, ringEuler_eq_sum, Finset.sum_sub_distrib]
  rw [hcard] at key
  by_cases h : e = 0 <;> simp [h] at key moved ⊢ <;> omega

/-! ### The sign of a pair of heights -/

/-- The heights of two pigments at a brick. -/
def heightsAt (b : Fin 2 → ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (b 0 p, b 1 p)

/-- The merges at the two corners of a brick on its left lower side. -/
def cornerMerges (b : Fin 2 → ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) : ℤ :=
  mergeAt (heightsAt b p) (heightsAt b (p.1 - 1, p.2)) (heightsAt b (p.1, p.2 - 1)) +
    mergeAt (heightsAt b p) (heightsAt b (p.1 - 1, p.2 + 1)) (heightsAt b (p.1 - 1, p.2))

/-- The number of merges of a pair of heights. -/
noncomputable def merges (b : Fin 2 → ℤ × ℤ →₀ ℤ) : ℤ := ∑ᶠ p, cornerMerges b p

/-- Only finitely many corners count. -/
theorem hasFiniteSupport_cornerMerges (b : Fin 2 → ℤ × ℤ →₀ ℤ) :
    (Function.support (cornerMerges b)).Finite := by
  refine Set.Finite.subset (((b 0).support ∪ (b 1).support).biUnion fun p =>
      ({p, (p.1, p.2 + 1), (p.1 + 1, p.2), (p.1 + 1, p.2 - 1)} : Finset (ℤ × ℤ))).finite_toSet ?_
  rintro ⟨i, j⟩ hp
  by_contra hc
  simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_union,
    Finsupp.mem_support_iff, not_exists, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  have key : ∀ q, (i, j) = q ∨ (i, j) = (q.1, q.2 + 1) ∨ (i, j) = (q.1 + 1, q.2) ∨
      (i, j) = (q.1 + 1, q.2 - 1) → heightsAt b q = 0 := fun q hq => by
    have h := hc q
    by_cases hb : b 0 q ≠ 0 ∨ b 1 q ≠ 0
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := h hb
      exact absurd hq (by simp [h₁, h₂, h₃, h₄])
    · obtain ⟨h₀, h₁⟩ := not_or.1 hb
      exact Prod.ext (not_not.1 h₀) (not_not.1 h₁)
  refine hp ?_
  rw [cornerMerges, key _ (by simp), key _ (by simp), key _ (by simp), key _ (by simp)]
  decide

/-- The corner can be read from any of its bricks on. -/
theorem mergeAt_rotate (x y z : ℤ × ℤ) : mergeAt y z x = mergeAt x y z := by
  unfold mergeAt
  exact if_congr (by tauto) rfl rfl

/-- A common shift of the heights. -/
theorem mergeAt_add (x y z c : ℤ × ℤ) : mergeAt (x + c) (y + c) (z + c) = mergeAt x y z := by
  have h : ∀ x y z : ℤ × ℤ, IsMerge (x + c) (y + c) (z + c) ↔ IsMerge x y z := fun x y z => by
    unfold IsMerge
    rw [add_right_comm, add_left_inj, add_right_comm, add_left_inj]
  simp only [mergeAt, h]

/-- A change at one brick is counted at its six corners. -/
theorem merges_sub_merges {a b : Fin 2 → ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ}
    (h : ∀ x, ∀ r ≠ p, a x r = b x r) : merges a - merges b =
      ∑ k, (mergeAt (heightsAt a p) (heightsAt b (hexNeighbour p (k - 1)))
          (heightsAt b (hexNeighbour p k)) -
        mergeAt (heightsAt b p) (heightsAt b (hexNeighbour p (k - 1)))
          (heightsAt b (hexNeighbour p k))) := by
  obtain ⟨i, j⟩ := p
  have hne : ∀ r, r ≠ (i, j) → heightsAt a r = heightsAt b r := fun r hr =>
    Prod.ext (h 0 r hr) (h 1 r hr)
  rw [merges, merges, ← finsum_sub_distrib (hasFiniteSupport_cornerMerges a)
    (hasFiniteSupport_cornerMerges b), finsum_eq_sum_of_support_subset
      (s := {(i, j), (i, j + 1), (i + 1, j), (i + 1, j - 1)})]
  · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_pair (by simp; omega)]
    simp only [cornerMerges, Fin.sum_univ_six, hexNeighbour, Matrix.cons_val,
      show (0 : Fin 6) - 1 = 5 by decide, show (1 : Fin 6) - 1 = 0 by decide,
      show (2 : Fin 6) - 1 = 1 by decide, show (3 : Fin 6) - 1 = 2 by decide,
      show (4 : Fin 6) - 1 = 3 by decide, show (5 : Fin 6) - 1 = 4 by decide, add_sub_cancel_right,
      sub_add_cancel, show j + 1 + 1 = j + 2 by ring, show j - 1 - 1 = j - 2 by ring]
    rw [hne (i, j + 1) (by simp), hne (i + 1, j) (by simp), hne (i + 1, j - 1) (by simp),
      hne (i - 1, j) (by simp), hne (i, j - 1) (by simp), hne (i - 1, j + 1) (by simp),
      hne (i - 1, j + 2) (by simp), hne (i + 1, j - 2) (by simp)]
    have e₁ := fun x => mergeAt_rotate x (heightsAt b (i, j + 1)) (heightsAt b (i - 1, j + 1))
    have e₂ := fun x => mergeAt_rotate x (heightsAt b (i + 1, j)) (heightsAt b (i, j + 1))
    have e₃ := fun x => mergeAt_rotate (heightsAt b (i + 1, j)) x (heightsAt b (i + 1, j - 1))
    have e₄ := fun x => mergeAt_rotate (heightsAt b (i + 1, j - 1)) x (heightsAt b (i, j - 1))
    rw [e₁, e₁, e₂, e₂, ← e₃, ← e₃, ← e₄, ← e₄]
    ring
  · rintro ⟨x, y⟩ hr
    by_contra hS
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq, not_or, not_and] at hS
    refine hr (sub_eq_zero.2 ?_)
    simp only [cornerMerges]
    rw [hne, hne, hne, hne] <;> simp only [ne_eq, Prod.mk.injEq, not_and] <;> omega

/-- The exponent of the sign of a pair of heights by which the weights of steps change if the second
height is shifted by an odd number. -/
noncomputable def oddExponent (b : Fin 2 → ℤ × ℤ →₀ ℤ) : ℤ := turning (b 0) + merges b

variable {H H' : ℤ × ℤ →₀ ℤ} {a b : Fin 2 → ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ} {G : Fin 2 → Fin 6 → ℤ}
  {e : Fin 2 → ℤ}

/-- The exponent changes in a step by the Euler characteristics of the two parts of the surface of
the first pigment. -/
theorem two_dvd_oddExponent (h : ∀ x, ∀ r ≠ p, a x r = b x r)
    (hG : ∀ i k, b i (hexNeighbour p k) = G i k + b i p) (he : ∀ i, a i p = e i + b i p)
    (he₀ : IsJump (e 0) (e 1)) (hne : e 0 + e 1 ≠ 0) (h₁ : ∀ k, IsJump (G 0 k) (G 1 k))
    (h₂ : ∀ k, IsJump (G 0 k - e 0) (G 1 k - e 1))
    (h₃ : ∀ k, IsJump (G 0 k - G 0 (k - 1)) (G 1 k - G 1 (k - 1))) :
    (2 : ℤ) ∣ oddExponent a - oddExponent b - (ringEuler (G 0) (G 1) 0 0 (e 0) (e 1) +
      ringEuler (G 0) (fun k => G 1 k + 1) 0 1 (e 0) (e 1 + 1)) := by
  have hm := merges_sub_merges h
  have hat : ∀ k, heightsAt b (hexNeighbour p k) = (G 0 k, G 1 k) + heightsAt b p := fun k =>
    Prod.ext (hG 0 k) (hG 1 k)
  have hap : heightsAt a p = (e 0, e 1) + heightsAt b p := Prod.ext (he 0) (he 1)
  have hbp : heightsAt b p = (0, 0) + heightsAt b p := (zero_add _).symm
  have hm' : merges a - merges b =
      ∑ k, (mergeAt (e 0, e 1) (G 0 (k - 1), G 1 (k - 1)) (G 0 k, G 1 k) -
        mergeAt (0, 0) (G 0 (k - 1), G 1 (k - 1)) (G 0 k, G 1 k)) := hm.trans <|
    Finset.sum_congr rfl fun k _ => by
      have := mergeAt_add (0, 0) (G 0 (k - 1), G 1 (k - 1)) (G 0 k, G 1 k) (heightsAt b p)
      rw [hat, hat, hap, mergeAt_add, ← this, ← hbp]
  have ht : (2 : ℤ) ∣ turning (a 0) - turning (b 0) - if e 0 = 0 then (0 : ℤ) else
      1 - ((Finset.univ.filter fun k => G 0 (k - 1) ≠ G 0 k).card / 2 : ℕ) := by
    have hleg : ∀ g : ℤ × ℤ →₀ ℤ, (∀ k, g (hexNeighbour p k) = b 0 (hexNeighbour p k)) →
        legCount g p = (Finset.univ.filter fun k => G 0 (k - 1) ≠ G 0 k).card := fun g hg => by
      rw [legCount_eq, Finset.card_filter]
      simp only [hg, hG, add_left_inj, ne_eq]
    have hne' : ∀ k, hexNeighbour p k ≠ p := fun k => by
      fin_cases k <;> simp [hexNeighbour, Prod.ext_iff]
    have hadd : ∀ {f f' : ℤ × ℤ →₀ ℤ} {δ : ℤ}, (∀ q, q ≠ p → f' q = f q) → f' p = f p + δ →
        f' = f + single p δ := fun e₁ e₂ => by
      ext q
      rcases eq_or_ne q p with rfl | hq
      · simp [e₂]
      · simp [e₁ q hq, hq]
    obtain ⟨⟨l, r⟩, -⟩ := he₀
    obtain h0 | h0 | h0 : e 0 = 0 ∨ e 0 = 1 ∨ e 0 = -1 := by omega
    · rw [if_pos h0, hadd (h 0) (δ := 0) (by rw [he, h0]; ring)]
      simp
    · have key := turning_add_one (g := b 0) (p := p) fun k => by
        have := (h₁ k).1
        have := (h₂ k).1
        rw [hG]
        omega
      rw [if_neg (by omega), hadd (h 0) (δ := 1) (by rw [he, h0]; ring), key, hleg _ fun _ => rfl,
        sub_self]
      exact dvd_zero _
    · have key := turning_add_one (g := a 0) (p := p) fun k => by
        have := (h₁ k).1
        have := (h₂ k).1
        rw [h 0 _ (hne' k), hG, he, h0]
        omega
      rw [← hadd (fun q hq => (h 0 q hq).symm) (δ := 1) (by rw [he, h0]; ring),
        hleg _ fun k => h 0 _ (hne' k)] at key
      rw [if_neg (by omega)]
      exact ⟨-(turning (b 0) - turning (a 0)), by rw [← key]; ring⟩
  rw [ringEuler_add_ringEuler he₀ hne h₁ h₂ h₃, oddExponent, oddExponent]
  have : turning (a 0) + merges a - (turning (b 0) + merges b) =
    turning (a 0) - turning (b 0) + (merges a - merges b) := by ring
  rw [this, hm', add_sub_add_right_eq_sub]
  exact ht

open MvPolynomial (X) in
/-- **The weights of steps if the heights of the second pigment are shifted by an odd number**: they
change by the signs of the two pairs. -/
theorem specialValue_stepWeight_add {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K}
    (hφ : φ (X 0) ≠ φ (X 1)) (hb : IsHeightFamily H b) (ha : IsHeightFamily H' a)
    (h : ∀ x, ∀ r ≠ p, a x r = b x r) (he₀ : IsJump (a 0 p - b 0 p) (a 1 p - b 1 p))
    (hne : H' p ≠ H p) {τ : Fin 2 → ℤ × ℤ →₀ ℤ} {d : Fin 2 → ℤ} (hd : Odd (d 1))
    (hτ : ∀ x k, τ x (hexNeighbour p k) = d x) (hτ' : ∀ x, τ x p = d x) :
    specialValue φ (stepWeight p (b + τ) (a + τ)) =
      (-1) ^ (oddExponent a - oddExponent b) * specialValue φ (stepWeight p b a) := by
  obtain ⟨G, hG, h₁, h₃⟩ := hb.exists_ring p
  have hne' : ∀ k, hexNeighbour p k ≠ p := fun k => by
    fin_cases k <;> simp [hexNeighbour, Prod.ext_iff]
  have hak : ∀ i k, a i (hexNeighbour p k) = b i (hexNeighbour p k) := fun i k => h i _ (hne' k)
  obtain ⟨e, he⟩ : ∃ e : Fin 2 → ℤ, ∀ i, a i p = e i + b i p :=
    ⟨fun i => a i p - b i p, fun i => by ring⟩
  have h₂ : ∀ k, IsJump (G 0 k - e 0) (G 1 k - e 1) := fun k => by
    have := ha.isJump (hexSide_hexLeg_bricks p k).1
    rwa [hak, hak, hG, hG, he, he, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub] at this
  have hsum : e 0 + e 1 ≠ 0 := fun h0 => hne <| by
    have h₁ : H' p = a 0 p + a 1 p := by
      simpa [Fin.sum_univ_two] using (DFunLike.congr_fun ha.1 p).symm
    have h₂ : H p = b 0 p + b 1 p := by
      simpa [Fin.sum_univ_two] using (DFunLike.congr_fun hb.1 p).symm
    rw [h₁, h₂, he, he]
    linarith
  rw [he, he, add_sub_cancel_right, add_sub_cancel_right] at he₀
  obtain ⟨n, hn⟩ := two_dvd_oddExponent h hG he he₀ hsum h₁ h₂ h₃
  -- the weight for a second height `s` at the brick, up to an even number
  let E : ℤ → ℤ := fun s => ringTurn (G 0) 0 (e 0) +
    ringEuler (G 0) (fun k => G 1 k + s) 0 s (e 0) (e 1 + s)
  have key : ∀ (b' a' : Fin 2 → ℤ × ℤ →₀ ℤ) (s m : ℤ),
      (∀ i k, a' i (hexNeighbour p k) = b' i (hexNeighbour p k)) →
      (∀ i k, b' i (hexNeighbour p k) = G i k + b' i p) → (∀ i, a' i p = e i + b' i p) →
      b' 1 p = s + 2 * m → specialValue φ (stepWeight p b' a') = (-1) ^ E s *
        (φ (X 0) - φ (X 1)) ^ (-ringTurn (fun k => G 0 k - G 1 k) 0 (e 0 - e 1)) :=
    fun b' a' s m h₁ h₂ h₃ h₄ => by
    rw [Brick.specialValue_stepWeight hφ h₁ (h₂ 0) (F := fun k => G 1 k + s) (d := m)
      (fun k => by rw [h₂, h₄]; ring) (zero_add _).symm h₄ (h₃ 0) (f' := e 1 + s) (by
        rw [h₃, h₄]; ring), ← ringTurn_add (fun k => G 0 k - G 1 k) 0 (e 0 - e 1) (-s)]
    congr 4
    · funext k
      ring
    · ring
  have hE : ∀ s, s = 0 ∨ s = 1 → E (1 - s) = oddExponent a - oddExponent b + E s + 2 *
      -(n + ringEuler (G 0) (fun k => G 1 k + s) 0 s (e 0) (e 1 + s)) := by
    rintro _ (rfl | rfl) <;> simp only [E, sub_zero, sub_self, add_zero] <;> linarith
  obtain ⟨m, hm⟩ := hd
  have hs : b 1 p % 2 = 0 ∨ b 1 p % 2 = 1 := by omega
  rw [key (b + τ) (a + τ) (1 - b 1 p % 2) (b 1 p / 2 + m + b 1 p % 2)
      (fun i k => by simp [hak]) (fun i k => by simp [hG, hτ, hτ', add_assoc])
      (fun i => by simp [he, add_assoc]) (by
        rw [Pi.add_apply, Finsupp.add_apply, hτ', hm]
        omega),
    key b a _ _ hak hG he (Int.emod_add_mul_ediv _ 2).symm, hE _ hs,
    zpow_add₀ (neg_ne_zero.2 one_ne_zero), zpow_add₀ (neg_ne_zero.2 one_ne_zero), zpow_mul]
  simp [mul_assoc]

end GlFoam.Brick
