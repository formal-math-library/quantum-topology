/-
The weights of a membrane and of the membrane back, with two pigments.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickStepValues
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebResidue

/-!
# A membrane and the membrane back

With two pigments a membrane labelled `2` moves both of them, and one labelled `1` that two lines
labelled `1` reach moves the one that the lines tell. Its weight and that of the membrane back
multiply to a sign. It is the same for all families: it counts the arcs of neighbours of the brick
at its height.

* `GlFoam.Brick.IsJump`: the changes of two heights across a line of a web.
* `GlFoam.Brick.exists_back_weight`: **the weights of a membrane and of the membrane back.**
-/

namespace GlFoam.Brick

open Finsupp (single)

/-! ### Round the brick -/

/-- The part of a corner between two neighbours of a brick, with the heights `x`, `y` and `x'`,
`y'`, in the Euler characteristic that a step adds. -/
def cornerEuler (x y x' y' g f g' f' : ℤ) : ℤ :=
  let before := IsOddBorder g f
  let after := fun u v => IsOddBorder g f g' f' ∨ IsOddBorder g' f' u v
  (if (after x y ∨ after x' y') ∧ ¬ (before x y ∨ before x' y' ∨ IsOddBorder x y x' y')
    then 1 else 0) - if after x' y' ∧ ¬ before x' y' then 1 else 0

/-- The Euler characteristic that a step adds, corner by corner. -/
theorem ringEuler_eq_sum (G F : Fin 6 → ℤ) (g f g' f' : ℤ) :
    ringEuler G F g f g' f' = (if IsOddBorder g f g' f' then 1 else 0) +
      ∑ k, cornerEuler (G (k - 1)) (F (k - 1)) (G k) (F k) g f g' f' := by
  simp only [ringEuler, cornerEuler, Finset.card_filter, Finset.sum_sub_distrib, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  ring

/-- The heights of two pigments can change by `x` and `y` across a line of a web: both by at most
one, and not in different directions. -/
def IsJump (x y : ℤ) : Prop := (-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1) ∧ (x + y = 0 → x = 0)

instance (x y : ℤ) : Decidable (IsJump x y) := inferInstanceAs (Decidable (_ ∧ _))

/-- A number at each neighbour of a brick whose changes are, up to multiples of four, the parts of
the corners in the sign of a step and of the step back. -/
def cornerPotential (s e g f : ℤ) : ℤ :=
  if e = 1 then 2 * s * (f + g - f * g) - g else g - f + 2 * s * f * g

/-- The parts of a corner in the sign of a step by `e` and `e'` and of the step back. -/
theorem four_dvd_corner : ∀ s ∈ Finset.Icc (0 : ℤ) 1, ∀ e ∈ Finset.Icc (0 : ℤ) 1,
    ∀ e' ∈ Finset.Icc (0 : ℤ) 1, e + e' ≠ 0 →
    ∀ g ∈ Finset.Icc (-1 : ℤ) 1, ∀ f ∈ Finset.Icc (-1 : ℤ) 1, IsJump g f →
    IsJump (g - e) (f - e') →
    ∀ g' ∈ Finset.Icc (-1 : ℤ) 1, ∀ f' ∈ Finset.Icc (-1 : ℤ) 1, IsJump g' f' →
    IsJump (g' - e) (f' - e') → IsJump (g' - g) (f' - f) → (4 : ℤ) ∣
      2 * (cornerEuler g (f + s) g' (f' + s) 0 s e (e' + s) +
        cornerEuler g (f + s) g' (f' + s) e (e' + s) 0 s -
          if g' + f' = 0 ∧ g + f ≠ 0 then 1 else 0) -
        (if if e = 1 then g ≠ g' else Odd (g' + f' - (g + f)) then 1 else 0) -
          (cornerPotential s e g' f' - cornerPotential s e g f) := by
  decide +kernel

/-- The exponent of the sign of a step and of the step back, from the heights `G` and `F` of two
pigments at the neighbours of the brick and their changes `e` and `e'` at the brick. -/
theorem two_dvd_ring {s e e' : ℤ} (hs : s ∈ Finset.Icc (0 : ℤ) 1) (he : e ∈ Finset.Icc (0 : ℤ) 1)
    (he' : e' ∈ Finset.Icc (0 : ℤ) 1) (h₀ : e + e' ≠ 0) {G F : Fin 6 → ℤ}
    (h₁ : ∀ k, IsJump (G k) (F k)) (h₂ : ∀ k, IsJump (G k - e) (F k - e'))
    (h₃ : ∀ k, IsJump (G k - G (k - 1)) (F k - F (k - 1)))
    (hodd : e = 1 ∨ (Finset.univ.filter fun k =>
      Odd (G k + F k - (G (k - 1) + F (k - 1)))).card = 2) :
    (2 : ℤ) ∣ ringTurn G 0 e + ringEuler G (fun k => F k + s) 0 s e (e' + s) +
      ringEuler G (fun k => F k + s) e (e' + s) 0 s -
        (1 + ∑ k, if G k + F k = 0 ∧ G (k - 1) + F (k - 1) ≠ 0 then 1 else 0) := by
  have hmem : ∀ k, G k ∈ Finset.Icc (-1 : ℤ) 1 ∧ F k ∈ Finset.Icc (-1 : ℤ) 1 := fun k =>
    ⟨Finset.mem_Icc.2 (h₁ k).1, Finset.mem_Icc.2 (h₁ k).2.1⟩
  have key := Finset.dvd_sum fun k (_ : k ∈ Finset.univ) => four_dvd_corner s hs e he e' he' h₀ _
    (hmem (k - 1)).1 _ (hmem (k - 1)).2 (h₁ _) (h₂ _) _ (hmem k).1 _ (hmem k).2 (h₁ k) (h₂ k) (h₃ k)
  have shift := (Equiv.subRight (1 : Fin 6)).sum_comp fun k => cornerPotential s e (G k) (F k)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Equiv.subRight_apply] at key shift
  rw [shift, sub_self, sub_zero] at key
  have moved : IsOddBorder e (e' + s) 0 s ↔ IsOddBorder 0 s e (e' + s) := by
    simp [IsOddBorder, (Finset.mem_Icc.1 he).1.not_gt]
  have hcard : ∀ (Q : Fin 6 → Prop) [DecidablePred Q],
      (∑ k, if Q k then 1 else 0 : ℤ) = (Finset.univ.filter Q).card := fun Q _ => by simp
  rw [ringEuler_eq_sum, ringEuler_eq_sum, ringTurn]
  simp only [moved, hcard, zero_add] at key ⊢
  by_cases h : e = 1
  · simp only [h, if_true] at key ⊢
    split_ifs <;> omega
  · simp only [h, if_false, hodd.resolve_left h] at key ⊢
    split_ifs <;> omega

/-! ### Families -/

variable {H : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ}

/-- The changes of the two heights of a family across a line of a web. -/
theorem IsHeightFamily.isJump {h : Fin 2 → ℤ × ℤ →₀ ℤ} (hh : IsHeightFamily H h) {s : Segment}
    {u v : ℤ × ℤ}
    (hs : (leftBrick s = u ∧ rightBrick s = v) ∨ (leftBrick s = v ∧ rightBrick s = u)) :
    IsJump (h 0 v - h 0 u) (h 1 v - h 1 u) := by
  have h₀ := hh.2 0 s
  have h₁ := hh.2 1 s
  have h₂ := hh.sum_jump s
  rw [Fin.sum_univ_two] at h₂
  unfold IsJump
  rcases Int.sign_trichotomy (jump H s) with e | e | e <;> rw [e] at h₀ h₁ <;>
    rcases hs with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> simp only [jump, e₁, e₂] at h₀ h₁ h₂ <;> omega

variable {b a : Fin 2 → ℤ × ℤ →₀ ℤ} {G : Fin 2 → Fin 6 → ℤ} {e : Fin 2 → ℤ}

/-- The heights of a family at the neighbours of a brick, from those at the brick. -/
theorem IsHeightFamily.exists_ring (hb : IsHeightFamily H b) (p : ℤ × ℤ) :
    ∃ G : Fin 2 → Fin 6 → ℤ, (∀ i k, b i (hexNeighbour p k) = G i k + b i p) ∧
      (∀ k, IsJump (G 0 k) (G 1 k)) ∧ ∀ k, IsJump (G 0 k - G 0 (k - 1)) (G 1 k - G 1 (k - 1)) := by
  refine ⟨fun i k => b i (hexNeighbour p k) - b i p, fun i k => by ring, fun k =>
    hb.isJump (hexSide_hexLeg_bricks p k).1, fun k => ?_⟩
  simpa only [sub_sub_sub_cancel_right] using hb.isJump (hexSide_hexLeg_bricks p k).2

/-- The exponent of the sign of a step and of the step back is that of the ring. -/
theorem two_dvd_stepSign (hak : ∀ i k, a i (hexNeighbour p k) = b i (hexNeighbour p k))
    (hG : ∀ i k, b i (hexNeighbour p k) = G i k + b i p) (he : ∀ i, a i p = e i + b i p)
    (he₀ : ∀ i, 0 ≤ e i) :
    let s := b 1 p % 2
    (2 : ℤ) ∣ stepSign p b a + stepSign p a b - (ringTurn (G 0) 0 (e 0) +
      ringEuler (G 0) (fun k => G 1 k + s) 0 s (e 0) (e 1 + s) +
        ringEuler (G 0) (fun k => G 1 k + s) (e 0) (e 1 + s) 0 s) := by
  intro s
  obtain ⟨d, hd⟩ : ∃ d, b 1 p = s + 2 * d := ⟨b 1 p / 2, (Int.emod_add_mul_ediv _ _).symm⟩
  obtain ⟨c, hc⟩ : ∃ c, b 0 p = 0 + c := ⟨_, (zero_add _).symm⟩
  have hc' : a 0 p = e 0 + c := by rw [he, hc, zero_add]
  have hd' : a 1 p = e 1 + s + 2 * d := by rw [he, hd, add_assoc]
  have hG₀ : ∀ k, b 0 (hexNeighbour p k) = G 0 k + c := fun k => by rw [hG, hc, zero_add]
  have hG₁ : ∀ k, b 1 (hexNeighbour p k) = G 1 k + s + 2 * d := fun k => by
    rw [hG, hd, add_assoc]
  have up : oddStepEuler p (b 0) (b 1) (a 0) (a 1) =
      ringEuler (G 0) (fun k => G 1 k + s) 0 s (e 0) (e 1 + s) := by
    simp only [oddStepEuler_eq_ringEuler (hak 0) (hak 1), hc, hd, hc', hd', hG₀, hG₁, ringEuler_add]
  have down : oddStepEuler p (a 0) (a 1) (b 0) (b 1) =
      ringEuler (G 0) (fun k => G 1 k + s) (e 0) (e 1 + s) 0 s := by
    simp only [oddStepEuler_eq_ringEuler (fun k => (hak 0 k).symm) (fun k => (hak 1 k).symm), hak,
      hc, hd, hc', hd', hG₀, hG₁, ringEuler_add]
  have back : ∀ i, stepTurn p (a i) (b i) = 0 := fun i => if_neg (by
    have := he₀ i
    rw [he]
    omega)
  refine ⟨stepTurn p (b 1) (a 1), ?_⟩
  rw [← stepTurn_eq_ringTurn hG₀ hc hc', ← up, ← down, stepSign, stepSign,
    show pigmentPairs 2 = {(0, 1)} by decide]
  simp only [Finset.sum_singleton, Fin.sum_univ_two, back, Fin.val_zero, Fin.val_one]
  push_cast
  ring

/-- **The weights of a membrane and of the membrane back** multiply to a sign that is the same for
all families, if the membrane is labelled `2`, or it is labelled `1` and two lines labelled `1`
reach its brick. -/
theorem exists_back_weight {m : ℤ} (hm : m = 2 ∨ m = 1 ∧ (Finset.univ.filter fun k : Fin 6 =>
      Odd (H (hexNeighbour p k) - H (hexNeighbour p (k - 1)))).card = 2) :
    ∃ ε : ℤˣ, ∀ (b : HeightFamily H 2) (a : HeightFamily (H + single p m) 2),
      (∀ x, a.1 x = b.1 x + single p (if a.1 x p ≠ b.1 x p then 1 else 0)) →
        stepWeight p b.1 a.1 * stepWeight p a.1 b.1 = ((ε : ℤ) : RatFunInt 2) := by
  let n := ∑ k, if H (hexNeighbour p k) = H p ∧ H (hexNeighbour p (k - 1)) ≠ H p then 1 else 0
  refine ⟨(-1) ^ (1 + n), fun b a h => ?_⟩
  have hne : ∀ k, hexNeighbour p k ≠ p := fun k => by
    fin_cases k <;> simp [hexNeighbour, Prod.ext_iff]
  have hak : ∀ i k, a.1 i (hexNeighbour p k) = b.1 i (hexNeighbour p k) := fun i k => by
    rw [h i]
    simp [hne k]
  have hex : ∀ i, ∃ x ∈ Finset.Icc (0 : ℤ) 1, a.1 i p = x + b.1 i p := fun i => by
    have := congrArg (fun g : ℤ × ℤ →₀ ℤ => g p) (h i)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    exact ⟨_, by split_ifs <;> decide, this.trans (add_comm _ _)⟩
  choose e heI he using hex
  have hI := fun i => Finset.mem_Icc.1 (heI i)
  obtain ⟨G, hG, h₁, h₃⟩ := b.2.exists_ring p
  have h₂ : ∀ k, IsJump (G 0 k - e 0) (G 1 k - e 1) := fun k => by
    have := a.2.isJump (hexSide_hexLeg_bricks p k).1
    rwa [hak, hak, hG, hG, he, he, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub] at this
  have hb : ∀ q, H q = b.1 0 q + b.1 1 q := fun q => by
    simpa [Fin.sum_univ_two] using (DFunLike.congr_fun b.2.1 q).symm
  have hsum : e 0 + e 1 = m := by
    have ha : H p + m = a.1 0 p + a.1 1 p := by
      simpa [Fin.sum_univ_two] using (DFunLike.congr_fun a.2.1 p).symm
    rw [he, he, hb] at ha
    omega
  have hodd : m = 1 → (Finset.univ.filter fun k =>
      Odd (G 0 k + G 1 k - (G 0 (k - 1) + G 1 (k - 1)))).card = 2 := fun hm' => by
    refine (congrArg _ (Finset.filter_congr fun k _ => ?_)).trans (hm.resolve_left (by omega)).2
    rw [hb, hb, hG, hG, hG, hG]
    exact iff_of_eq (congrArg Odd (by ring))
  have hn : ∑ k, (if G 0 k + G 1 k = 0 ∧ G 0 (k - 1) + G 1 (k - 1) ≠ 0 then 1 else 0 : ℤ) = n := by
    have : ∀ k, H (hexNeighbour p k) = H p ↔ G 0 k + G 1 k = 0 := fun k => by
      rw [hb, hb, hG, hG]
      omega
    simp [n, this]
  have flat : ∀ g g' : ℤ × ℤ →₀ ℤ,
      (∀ k, g (hexNeighbour p k) = G 0 k - G 1 k + (b.1 0 p - b.1 1 p)) →
        (g' p = g p + 1 → m = 1) → stepTurn p g g' = 0 := fun g g' hg hm' => by
    rw [stepTurn]
    split_ifs with h
    · have : legCount g p = 2 := by
        rw [legCount_eq, ← Finset.card_filter, ← hodd (hm' h)]
        refine congrArg _ (Finset.filter_congr fun k _ => ?_)
        have := h₃ k
        unfold IsJump at this
        rw [hg, hg, Int.odd_iff]
        omega
      rw [this]
      rfl
    · rfl
  have flat₁ : stepTurn p (b.1 0 - b.1 1) (a.1 0 - a.1 1) = 0 := flat _ _ (fun k => by
    rw [Finsupp.sub_apply, hG, hG]
    ring) fun h' => by
      simp only [Finsupp.sub_apply, he] at h'
      have := hI 0
      have := hI 1
      omega
  have flat₂ : stepTurn p (a.1 0 - a.1 1) (b.1 0 - b.1 1) = 0 := flat _ _ (fun k => by
    rw [Finsupp.sub_apply, hak, hak, hG, hG]
    ring) fun h' => by
      simp only [Finsupp.sub_apply, he] at h'
      have := hI 0
      have := hI 1
      omega
  have key := (two_dvd_stepSign hak hG he fun i => (hI i).1).add (two_dvd_ring
    (s := b.1 1 p % 2) (Finset.mem_Icc.2 (by omega)) (heI 0) (heI 1) (by omega) h₁ h₂ h₃
      (hm.imp (fun _ => by
        have := hI 0
        have := hI 1
        omega) fun h => hodd h.1))
  rw [sub_add_sub_cancel, hn] at key
  obtain ⟨t, ht⟩ := key
  have hexp : stepSign p b.1 a.1 + stepSign p a.1 b.1 = (1 + n : ℕ) + 2 * t := by
    push_cast
    linarith
  rw [stepWeight, stepWeight, signedPower, signedPower, show pigmentPairs 2 = {(0, 1)} by decide,
    Finset.prod_singleton, Finset.prod_singleton, flat₁, flat₂, neg_zero, zpow_zero, mul_one,
    mul_one, ← zpow_add₀ (neg_ne_zero.2 one_ne_zero), hexp, zpow_add₀ (neg_ne_zero.2 one_ne_zero),
    zpow_mul, zpow_natCast]
  simp

end GlFoam.Brick
