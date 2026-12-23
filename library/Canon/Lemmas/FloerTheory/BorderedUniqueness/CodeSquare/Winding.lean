/-
A part of two developments that wind around each other.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.Reflex

/-!
# Two developments that share both sides

When the second development also ends on the far side of the first, their union is an annulus.
The part that splits it the other way winds around: it is cut out in both by the same ranges of
rows, each one shifted by the difference of the two heights against the one before.

## Main statements

* `FloerTheory.BorderedUniqueness.CodeSquare.IsTilePair.not_dvd`: no winding closes up.
* `FloerTheory.BorderedUniqueness.CodeSquare.IsTilePair.exists_part_of_winding`: the other part.
-/

namespace FloerTheory.BorderedUniqueness.CodeSquare

open Finset Function HeegaardFloer FloerAnalysis FloerAnalysis.CodeDarts

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} (hc : IsDartCode edge circ) {x y : Finset (Fin m)}
  {A B : Fin m × ZMod 4 → ℤ} {h : Fin m × ZMod 4} {L n μ L' n' μ' : ℕ}

/-- A part of a domain from `x` with the corners of a change of generator, which holds the
quadrant opposite to `h` and not the one of `h`. -/
structure IsPart (x : Finset (Fin m)) (D : Fin m × ZMod 4 → ℤ) (h : Fin m × ZMod 4)
    (y : Finset (Fin m)) (A : Fin m × ZMod 4 → ℤ) : Prop where
  /-- The new points form a generator. -/
  generator : IsGenerator circ y
  /-- It is constant on circuits. -/
  face : ∀ d, A (faceNext edge d) = A d
  /-- It is not negative. -/
  nonneg : ∀ d, 0 ≤ A d
  /-- It is a part. -/
  le : ∀ d, A d ≤ D d
  /-- Its corners are those of the change. -/
  alt : ∀ p, alternation A p = (if p ∈ y then 1 else 0) - (if p ∈ x then 1 else 0)
  /-- It misses the quadrant. -/
  apply_self : A h = 0
  /-- It holds the opposite quadrant. -/
  apply_rot_rot : A ((codeMap hc).rot ((codeMap hc).rot h)) ≠ 0

/-- The developments of two consecutive domains of index one that meet along a side. -/
structure IsTilePair (x y : Finset (Fin m)) (A B : Fin m × ZMod 4 → ℤ) (h : Fin m × ZMod 4)
    (L n μ L' n' μ' : ℕ) : Prop where
  /-- The first end is on a lower circle. -/
  colour_eq : endColour h = false
  /-- The start is a generator. -/
  fst_generator : IsGenerator circ x
  /-- The middle is a generator. -/
  snd_generator : IsGenerator circ y
  /-- The corners of the first domain. -/
  alt : ∀ p, alternation A p = (if p ∈ y then 1 else 0) - (if p ∈ x then 1 else 0)
  /-- The second domain is not negative. -/
  snd_nonneg : ∀ d, 0 ≤ B d
  /-- The second domain misses the first quadrant. -/
  snd_apply : B h = 0
  /-- The first development. -/
  fst_tile : Tile hc A h L n μ
  /-- The second development starts at the end of the side. -/
  snd_tile : Tile hc B ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h 0 n))) L' n' μ'
  /-- The first ends before the second. -/
  lt : n < n'

/-- A symmetric sum whose middle term is even is even. -/
theorem two_dvd_sum_range {f : ℕ → ℤ} {J : ℕ} (hsym : ∀ k < J, f (J - 1 - k) = f k)
    (hmid : ∀ k, 2 * k + 1 = J → 2 ∣ f k) : 2 ∣ ∑ k ∈ range J, f k := by
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
  rw [Int.cast_sum]
  refine sum_involution (fun k _ => J - 1 - k) (fun k hk => ?_) (fun k hk hne e => hne ?_)
    (fun k hk => ?_) (fun k hk => ?_)
  · rw [hsym k (mem_range.1 hk)]
    exact CharTwo.add_self_eq_zero _
  · have := mem_range.1 hk
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (hmid k (by omega))
  · have := mem_range.1 hk
    exact mem_range.2 (by omega)
  · have := mem_range.1 hk
    omega

/-- Boxes stacked without overlap are counted in a box around them. -/
theorem sum_box_le {H : Type*} [DecidableEq H] (M : DartMap H) (a : H) (L : ℕ) {J lo hi : ℕ}
    {u v : ℕ → ℕ} (hlo : ∀ k < J, lo ≤ u k) (huv : ∀ k < J, u k ≤ v k)
    (hvu : ∀ k, k + 1 < J → v k ≤ u (k + 1)) (hhi : ∀ k < J, v k ≤ hi) (d : H) :
    ∑ k ∈ range J, box M a 0 L (u k) (v k) d ≤ box M a 0 L lo hi d := by
  induction J generalizing hi with
  | zero => simpa using box_nonneg (M := M) (h := a) 0 L lo hi d
  | succ J ih =>
    rw [sum_range_succ]
    have hJ := J.lt_succ_self
    have h₁ := ih (hi := u J) (fun k hk => hlo k (hk.trans hJ)) (fun k hk => huv k (hk.trans hJ))
      (fun k hk => hvu k (hk.trans hJ)) fun k hk => by
        have : ∀ r, k + r < J → v k ≤ u (k + r + 1) := fun r => by
          induction r with
          | zero => exact fun hr => hvu k (by omega)
          | succ r ihr =>
            exact fun hr => ((ihr (by omega)).trans (huv _ (by omega))).trans (hvu _ (by omega))
        obtain ⟨r, rfl⟩ : ∃ r, J = k + r + 1 := ⟨J - k - 1, by omega⟩
        exact this r (by omega)
    calc _ ≤ box M a 0 L lo (u J) d + box M a 0 L (u J) (v J) d := by linarith
      _ = box M a 0 L lo (v J) d := box_add (hlo J hJ) (huv J hJ) d
      _ ≤ _ := box_mono le_rfl le_rfl le_rfl (hhi J hJ) d

/-- Along a row of a development going east repeatedly moves along it. -/
theorem Commutes.iterate_east {H : Type*} {M : DartMap H} {a : H} {L n : ℕ}
    (hcm : Commutes M a L n) {s : ℕ} (hs : s ≤ n) :
    ∀ {i : ℕ}, i ≤ L → M.east^[i] (M.pos a 0 s) = M.pos a i s := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', ih (by omega), hcm i (by omega) s hs]

/-- Going east repeatedly and turning back is undone by as many steps. -/
theorem iterate_east_rot_rot {H : Type*} (M : DartMap H) :
    ∀ (k : ℕ) {p q : H}, M.east^[k] p = q →
      M.east^[k] (M.rot (M.rot q)) = M.rot (M.rot p) := by
  intro k
  induction k with
  | zero => rintro p q rfl; rfl
  | succ k ih =>
    rintro p q rfl
    have e : M.east^[k] (M.east p) = M.east^[k + 1] p := (iterate_succ_apply M.east k p).symm
    rw [iterate_succ_apply', ih e, east_rot_rot rfl]

namespace IsTilePair

variable {hc}

/-- The colour of the first end of the second development. -/
theorem colour_snd (S : IsTilePair hc x y A B h L n μ L' n' μ') :
    endColour ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h 0 n))) = false := by
  show (codeMap hc).colour _ = false
  simp only [DartMap.colour_rot, Bool.not_not, DartMap.colour_pos]
  exact S.colour_eq

/-- The common side, from the second development. -/
theorem vert_left (S : IsTilePair hc x y A B h L n μ L' n' μ') {t : ℕ} (ht : t ≤ n) :
    vert hc ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h 0 n))) 0 t =
      vert hc h 0 (n - t) := by
  have := S.lt
  rw [vert, pos_seam _ _ _ t ht]
  rfl

/-- The far sides of two developments that end at opposite ends agree. -/
theorem pos_right (S : IsTilePair hc x y A B h L n μ L' n' μ')
    (hw : (codeMap hc).pos ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h 0 n))) L' n' =
      (codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h L 0))) {s : ℕ} (hs : s ≤ n) :
    (codeMap hc).pos ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h 0 n))) L' (n' - s) =
      (codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h L s)) := by
  have := S.lt
  induction s with
  | zero => simpa using hw
  | succ s ih =>
    obtain ⟨r, hr⟩ : ∃ r, n' - s = r + 1 := ⟨n' - s - 1, by omega⟩
    have e := ih (by omega)
    rw [hr, DartMap.pos_succ_right] at e
    rw [show n' - (s + 1) = r by omega, DartMap.pos_succ_right]
    exact (codeMap hc).north.injective (e.trans (north_rot_rot _).symm)

/-- The winding does not close up. -/
theorem not_dvd (S : IsTilePair hc x y A B h L n μ L' n' μ')
    (hP : HeegaardFloer.IsDomain edge P A x y)
    (hw : (codeMap hc).pos ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h 0 n))) L' n' =
      (codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h L 0))) {q : ℕ}
    (hq : n = q * (n' - n)) : False := by
  have hlt := S.lt
  have hn := S.fst_tile.height_pos
  set δ := n' - n with hδ
  rcases S.fst_tile.times with hμ | hμ
  · have chain : ∀ t ≤ q, circ (vert hc h 0 (t * δ), false) = circ (vert hc h 0 0, false) := by
      intro t ht
      induction t with
      | zero => rw [zero_mul]
      | succ t ih =>
        have h₁ : (t + 1) * δ ≤ q * δ := Nat.mul_le_mul_right δ ht
        rw [add_mul, one_mul] at h₁ ⊢
        have e₁ := circ_row hc S.colour_eq S.fst_tile.commutes (i := L) (s := t * δ + δ) le_rfl
          (by omega)
        have e₂ : vert hc h L (t * δ + δ) = vert hc
            ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h 0 n))) L' (n' - (t * δ + δ)) := by
          rw [vert, vert, S.pos_right hw (by omega)]
          rfl
        rw [← e₁, e₂, circ_row hc S.colour_snd S.snd_tile.commutes le_rfl (Nat.sub_le _ _),
          S.vert_left (by omega), show n - (n' - (t * δ + δ)) = t * δ by omega, ih (by omega)]
    have hcn := chain q le_rfl
    rw [← hq] at hcn
    obtain ⟨he, -⟩ := (S.fst_tile.corners S.colour_eq hP _).2.2 (Or.inl rfl)
    obtain ⟨hy, -⟩ := (S.fst_tile.corners S.colour_eq hP _).2.2 (Or.inr rfl)
    have e := eq_of_circ_eq S.snd_generator he hy
      (hcn.trans (circ_row hc S.colour_eq S.fst_tile.commutes le_rfl (Nat.zero_le n)).symm)
    rcases S.fst_tile.vert_eq _ _ _ _ (Nat.zero_le L) le_rfl le_rfl (Nat.zero_le n) e with
      w | w <;> omega
  · have step : ∀ t < q, (codeMap hc).east^[L' + L] ((codeMap hc).pos h 0 ((t + 1) * δ)) =
        (codeMap hc).pos h 0 (t * δ) := by
      intro t ht
      have h₁ : (t + 1) * δ ≤ q * δ := Nat.mul_le_mul_right δ ht
      rw [add_mul, one_mul] at h₁ ⊢
      rw [iterate_add_apply, S.fst_tile.commutes.iterate_east (by omega) le_rfl,
        ← (codeMap hc).rot_four ((codeMap hc).pos h L (t * δ + δ)),
        ← S.pos_right hw (by omega),
        iterate_east_rot_rot _ _ (S.snd_tile.commutes.iterate_east (Nat.sub_le _ _) le_rfl),
        pos_seam _ _ _ _ (by omega), (codeMap hc).rot_four,
        show n - (n' - (t * δ + δ)) = t * δ by omega]
    have all : ∀ t ≤ q, (codeMap hc).east^[t * (L' + L)] ((codeMap hc).pos h 0 (t * δ)) = h := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        rw [add_mul t 1 (L' + L), one_mul, iterate_add_apply, step t ht, ih (by omega)]
    have e := all q le_rfl
    rw [← hq] at e
    have e₂ := S.fst_tile.half hμ 0 n (Nat.zero_le L) le_rfl
    rw [Nat.sub_zero, Nat.sub_self] at e₂
    apply DartMap.east_iterate_ne_rot_rot (L + q * (L' + L)) ((codeMap hc).pos h 0 n)
    rw [iterate_add_apply, e, ← e₂]
    exact S.fst_tile.commutes.iterate_east (Nat.zero_le n) le_rfl

/-- **The other part of two developments that share both sides.** -/
theorem exists_part_of_winding (S : IsTilePair hc x y A B h L n μ L' n' μ)
    (hP : HeegaardFloer.IsDomain edge P A x y)
    (hw : (codeMap hc).pos ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h 0 n))) L' n' =
      (codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h L 0))) :
    ∃ y' A', IsPart (circ := circ) hc x (A + B) h y' A' := by
  have hlt := S.lt
  have hn := S.fst_tile.height_pos
  have hL := S.fst_tile.width_pos
  have hL' := S.snd_tile.width_pos
  obtain ⟨δ, rfl⟩ : ∃ δ, n' = n + δ := ⟨n' - n, by omega⟩
  obtain ⟨j, hj₁, hj₂⟩ : ∃ j, j * δ < n ∧ n < (j + 1) * δ := by
    have h₁ := Nat.div_add_mod n δ
    have h₂ := Nat.mod_lt n (show δ > 0 by omega)
    refine ⟨n / δ, ?_, ?_⟩
    · rw [mul_comm]
      by_contra! hge
      exact S.not_dvd hP hw (q := n / δ) (by rw [Nat.add_sub_cancel_left, mul_comm]; omega)
    · rw [add_mul, one_mul, mul_comm]; omega
  rw [add_mul, one_mul] at hj₂
  set g₀ := (codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h 0 n)) with hg₀
  -- the shifted ranges of rows
  set u : ℕ → ℕ := fun k => n - (j - k) * δ with hu
  set v : ℕ → ℕ := fun k => k * δ + δ with hv
  have hk : ∀ k ≤ j, k * δ ≤ j * δ ∧ (j - k) * δ = j * δ - k * δ := fun k hk =>
    ⟨Nat.mul_le_mul_right δ hk, Nat.sub_mul _ _ _⟩
  have hk' : ∀ k < j, k * δ + δ ≤ j * δ ∧ (j - 1 - k) * δ = j * δ - (k * δ + δ) := fun k hk => by
    have := Nat.mul_le_mul_right δ (show k + 1 ≤ j from hk)
    rw [add_mul, one_mul] at this
    refine ⟨this, ?_⟩
    rw [Nat.sub_sub, Nat.sub_mul, add_mul, one_mul, add_comm δ (k * δ)]
  set G : Fin m × ZMod 4 → ℤ := fun d =>
    (∑ k ∈ range (j + 1), box (codeMap hc) g₀ 0 L' (u k) (v k) d) +
      ∑ k ∈ range j, box (codeMap hc) h 0 L (u k) (v k) d with hG
  have G0 : ∀ d, 0 ≤ G d := fun d =>
    add_nonneg (sum_nonneg fun _ _ => box_nonneg ..) (sum_nonneg fun _ _ => box_nonneg ..)
  have hv0 : ∀ k ≤ j, 1 ≤ u k ∧ u k ≤ v k ∧ v k ≤ n + δ := fun k h₁ => by
    obtain ⟨a, b⟩ := hk k h₁
    simp only [hu, hv, b]; omega
  have hnest : ∀ k < j, v k ≤ u (k + 1) := fun k h₁ => by
    obtain ⟨a, b⟩ := hk' k h₁
    simp only [hu, hv, show j - (k + 1) = j - 1 - k by omega, b]; omega
  have hAin : ∀ k < j, v k ≤ n - 1 := fun k h₁ => by
    obtain ⟨a, -⟩ := hk' k h₁
    simp only [hv]; omega
  have GB : ∀ d, ∑ k ∈ range (j + 1), box (codeMap hc) g₀ 0 L' (u k) (v k) d ≤ μ * B d := fun d =>
    (sum_box_le _ _ _ (fun k _ => Nat.zero_le _) (fun k h₁ => (hv0 k (by omega)).2.1)
      (fun k h₁ => hnest k (by omega)) (fun k h₁ => (hv0 k (by omega)).2.2) d).trans
      (S.snd_tile.box_le le_rfl le_rfl d)
  have GA' : ∀ d, ∑ k ∈ range j, box (codeMap hc) h 0 L (u k) (v k) d ≤
      box (codeMap hc) h 0 L 1 (n - 1) d := fun d =>
    sum_box_le _ _ _ (fun k h₁ => (hv0 k h₁.le).1) (fun k h₁ => (hv0 k h₁.le).2.1)
      (fun k h₁ => hnest k (by omega)) (fun k h₁ => hAin k h₁) d
  have GA : ∀ d, ∑ k ∈ range j, box (codeMap hc) h 0 L (u k) (v k) d ≤ μ * A d := fun d =>
    (GA' d).trans (S.fst_tile.box_le le_rfl (Nat.sub_le n 1) d)
  -- the corners
  let Pl : ℕ → Fin m → ℤ := fun k p =>
    (if vert hc g₀ 0 (v k) = p then 1 else 0) - (if vert hc g₀ 0 (u k) = p then 1 else 0)
  let Qr : ℕ → Fin m → ℤ := fun k p =>
    (if vert hc g₀ L' (u k) = p then 1 else 0) - (if vert hc g₀ L' (v k) = p then 1 else 0)
  have left : ∀ k < j, vert hc h 0 (u k) = vert hc g₀ 0 (v (j - 1 - k)) ∧
      vert hc h 0 (v k) = vert hc g₀ 0 (u (j - 1 - k)) := fun k h₁ => by
    obtain ⟨a, b⟩ := hk' k h₁
    obtain ⟨a', b'⟩ := hk k h₁.le
    have c := (hk' (j - 1 - k) (by omega)).1
    simp only [hu, hv, show j - (j - 1 - k) = k + 1 by omega, add_mul, one_mul, b, b'] at c ⊢
    rw [S.vert_left (by omega), S.vert_left (by omega)]
    constructor <;> congr 1 <;> omega
  have right : ∀ k < j, vert hc h L (u k) = vert hc g₀ L' (v (j - k)) ∧
      vert hc h L (v k) = vert hc g₀ L' (u (j - k)) := fun k h₁ => by
    obtain ⟨a, b⟩ := hk' k h₁
    obtain ⟨a', b'⟩ := hk k h₁.le
    have e : ∀ s ≤ n, vert hc g₀ L' (n + δ - s) = vert hc h L s := fun s hs => by
      rw [vert, vert, S.pos_right hw hs]
      rfl
    simp only [hu, hv, show j - (j - k) = k by omega, b']
    constructor
    · rw [← e _ (by omega)]; congr 1; omega
    · rw [← e _ (by omega)]; congr 1; omega
  have altG : ∀ p, alternation G p =
      (if vert hc g₀ 0 (v j) = p then 1 else 0) + (if vert hc g₀ L' (u 0) = p then 1 else 0) -
        (if vert hc g₀ 0 (u j) = p then 1 else 0) -
          (if vert hc g₀ L' (v 0) = p then 1 else 0) := by
    intro p
    have e : alternation G p =
        (∑ k ∈ range (j + 1), alternation (box (codeMap hc) g₀ 0 L' (u k) (v k)) p) +
          ∑ k ∈ range j, alternation (box (codeMap hc) h 0 L (u k) (v k)) p := by
      simp only [alternation, hG, sum_add_distrib, sum_sub_distrib]
      ring
    rw [e, sum_congr rfl fun k h₁ => alternation_box hc S.colour_snd (Nat.zero_le L')
        (hv0 k (Nat.lt_succ_iff.1 (mem_range.1 h₁))).2.1 p,
      sum_congr rfl fun k h₁ => alternation_box hc S.colour_eq (Nat.zero_le L)
        (hv0 k (mem_range.1 h₁).le).2.1 p]
    have e₁ : ∀ k ∈ range j, _ = -(Qr (j - k) p) - Pl (j - 1 - k) p := fun k h₁ => by
      show (if vert hc h L (u k) = p then (1 : ℤ) else 0) - (if vert hc h 0 (u k) = p then 1 else 0) +
        (if vert hc h 0 (v k) = p then 1 else 0) - (if vert hc h L (v k) = p then 1 else 0) = _
      rw [(left k (mem_range.1 h₁)).1, (left k (mem_range.1 h₁)).2,
        (right k (mem_range.1 h₁)).1, (right k (mem_range.1 h₁)).2]
      simp only [Pl, Qr]
      ring
    have e₂ : ∀ k ∈ range (j + 1), _ = Qr k p + Pl k p := fun k _ => by
      show (if vert hc g₀ L' (u k) = p then (1 : ℤ) else 0) -
        (if vert hc g₀ 0 (u k) = p then 1 else 0) + (if vert hc g₀ 0 (v k) = p then 1 else 0) -
          (if vert hc g₀ L' (v k) = p then 1 else 0) = _
      simp only [Pl, Qr]
      ring
    rw [sum_congr rfl e₁, sum_congr rfl e₂, sum_sub_distrib, sum_neg_distrib, sum_add_distrib,
      sum_range_reflect (fun k => Pl k p) j, sum_range_succ (fun k => Pl k p),
      sum_range_succ' (fun k => Qr k p),
      show ∑ k ∈ range j, Qr (j - k) p = ∑ k ∈ range j, Qr (k + 1) p by
        rw [← sum_range_reflect (fun k => Qr (k + 1) p) j]
        exact sum_congr rfl fun k h₁ => by
          rw [show j - 1 - k + 1 = j - k by have := mem_range.1 h₁; omega]]
    simp only [Pl, Qr]
    ring
  -- the circles
  have rowA : ∀ s ≤ n, circ (vert hc h L s, false) = circ (vert hc h 0 s, false) :=
    fun s hs => circ_row hc S.colour_eq S.fst_tile.commutes le_rfl hs
  have rowB : ∀ s ≤ n + δ, circ (vert hc g₀ L' s, false) = circ (vert hc g₀ 0 s, false) :=
    fun s hs => circ_row hc S.colour_snd S.snd_tile.commutes le_rfl hs
  have chainv : ∀ k ≤ j, circ (vert hc g₀ 0 (v k), false) = circ (vert hc g₀ 0 (v 0), false) := by
    intro k h₁
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← rowB _ (hv0 (k + 1) h₁).2.2, show k + 1 = j - (j - (k + 1)) by omega,
        ← (right _ (by omega)).1, rowA _ (by have := hAin (j - (k + 1)) (by omega); have :=
          (hv0 (j - (k + 1)) (by omega)).2.1; omega), (left _ (by omega)).1,
        show j - 1 - (j - (k + 1)) = k by omega]
      exact ih (by omega)
  have chainu : ∀ k ≤ j, circ (vert hc g₀ 0 (u k), false) = circ (vert hc g₀ 0 (u 0), false) := by
    intro k h₁
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← rowB _ (((hv0 (k + 1) h₁).2.1).trans (hv0 (k + 1) h₁).2.2),
        show k + 1 = j - (j - (k + 1)) by omega,
        ← (right _ (by omega)).2, rowA _ (by have := hAin (j - (k + 1)) (by omega); omega),
        (left _ (by omega)).2, show j - 1 - (j - (k + 1)) = k by omega]
      exact ih (by omega)
  have uj : u j = n := by simp [hu]
  have v0 : v 0 = δ := by simp [hv]
  have u0 : u 0 = n - j * δ := by simp [hu]
  have hcor := fun p => (S.fst_tile.corners S.colour_eq hP p).1
  have er : vert hc g₀ 0 (u j) = vert hc h 0 0 := by rw [uj, S.vert_left le_rfl, Nat.sub_self]
  have ex : vert hc g₀ L' (v 0) = vert hc h L n := by
    rw [v0, show δ = n + δ - n by omega, vert, S.pos_right hw le_rfl]
    rfl
  have hru : circ (vert hc g₀ L' (u 0), false) = circ (vert hc h 0 0, false) := by
    rw [rowB _ (((hv0 0 (Nat.zero_le j)).2.1).trans (hv0 0 (Nat.zero_le j)).2.2), ← chainu j le_rfl,
      er]
  have hxv : circ (vert hc g₀ 0 (v j), false) = circ (vert hc h L n, false) := by
    rw [chainv j le_rfl, ← rowB _ (hv0 0 (Nat.zero_le j)).2.2, ex]
  have hcol₁ : circ (vert hc g₀ 0 (v j), true) = circ (vert hc h 0 0, true) := by
    rw [← er, circ_column hc S.colour_snd 0 (v j), circ_column hc S.colour_snd 0 (u j)]
  have hcol₂ : circ (vert hc g₀ L' (u 0), true) = circ (vert hc h L n, true) := by
    rw [← ex, circ_column hc S.colour_snd L' (u 0), circ_column hc S.colour_snd L' (v 0)]
  have hr := ((hcor _).2 (Or.inl rfl)).1
  have hx2 := ((hcor _).2 (Or.inr rfl)).1
  have hface : ∀ d, G (faceNext edge d) = G d := fun d => by
    rw [← codeMap_next hc]
    simp only [hG]
    congr 1
    · exact sum_congr rfl fun k h₁ => box_next S.snd_tile.commutes le_rfl
        (hv0 k (Nat.lt_succ_iff.1 (mem_range.1 h₁))).2.2 d
    · exact sum_congr rfl fun k h₁ => box_next S.fst_tile.commutes le_rfl
        (by have := hAin k (mem_range.1 h₁); omega) d
  have hG₂ : 1 ≤ G ((codeMap hc).rot ((codeMap hc).rot h)) := by
    have e : (codeMap hc).pos g₀ 0 n = (codeMap hc).rot ((codeMap hc).rot h) := by
      rw [pos_seam _ _ _ n le_rfl, Nat.sub_self, DartMap.pos_zero]
    have sq : 1 ≤ square (codeMap hc) g₀ 0 n ((codeMap hc).rot ((codeMap hc).rot h)) := by
      simp only [square, e, if_true]
      split_ifs <;> omega
    refine le_trans (sq.trans ((square_le_box (i₀ := 0) (i₁ := L') (s₀ := u j) (s₁ := v j)
      (mem_Ico.2 ⟨le_rfl, hL'⟩) (mem_Ico.2 ⟨uj.le, by simp only [hv]; omega⟩) _).trans
      (single_le_sum (f := fun k => box (codeMap hc) g₀ 0 L' (u k) (v k) _)
        (fun _ _ => box_nonneg ..) (self_mem_range_succ j)))) ?_
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => box_nonneg ..)
  have hGh : G h = 0 := by
    have hB := GB h
    rw [S.snd_apply, mul_zero] at hB
    have b0 : 0 ≤ ∑ k ∈ range (j + 1), box (codeMap hc) g₀ 0 L' (u k) (v k) h :=
      sum_nonneg fun _ _ => box_nonneg ..
    have hA₁ : A h = 1 := by
      simpa [hL, hn] using (S.fst_tile.values 0 0 (Nat.zero_le L) (Nat.zero_le n)).1
    have a0 : 0 ≤ ∑ k ∈ range j, box (codeMap hc) h 0 L (u k) (v k) h :=
      sum_nonneg fun _ _ => box_nonneg ..
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      simp only [hG, zero_add, range_one, sum_singleton, range_zero, sum_empty, add_zero] at hB b0 ⊢
      omega
    have h2n : 2 ≤ n := by
      have := Nat.le_mul_of_pos_left δ hj
      omega
    have hA := GA' h
    have tot := S.fst_tile.box_eq h
    rw [← box_add (b := n - 1) (Nat.zero_le _) (Nat.sub_le n 1),
      ← box_add (b := 1) (Nat.zero_le _) (show 1 ≤ n - 1 by omega), hA₁] at tot
    have q0 : 1 ≤ box (codeMap hc) h 0 L 0 1 h := by
      refine le_trans ?_ (square_le_box (i := 0) (s := 0) (mem_Ico.2 ⟨le_rfl, hL⟩) (by simp) h)
      simp only [square, DartMap.pos_zero, if_true]
      split_ifs <;> omega
    have qn := box_nonneg (M := codeMap hc) (h := h) 0 L (n - 1) n h
    simp only [hG]
    rcases S.fst_tile.times with hμ | hμ
    · subst hμ; push_cast at tot; omega
    · subst hμ
      push_cast at tot
      have : box (codeMap hc) h 0 L (n - 1) n h = box (codeMap hc) h 0 L 0 1 h := by
        rw [← S.fst_tile.box_mirror (a := 0) (b := 1) (by omega) h, Nat.sub_zero]
      omega
  rcases S.fst_tile.times with hμ | hμ
  · subst hμ
    have hne : vert hc h 0 0 ≠ vert hc h L n := fun e => by
      rcases S.fst_tile.vert_eq _ _ _ _ (Nat.zero_le L) le_rfl (Nat.zero_le n) le_rfl e with
        w | w <;> omega
    obtain ⟨y', hy', key⟩ :=
      exists_exchange_two S.fst_generator hr hx2 hne hcol₁ hcol₂ hxv hru
    refine ⟨y', G, hy', hface, G0, fun d => ?_, fun p => ?_, hGh, by omega⟩
    · have := GA d
      have := GB d
      simp only [hG, Pi.add_apply, Nat.cast_one, one_mul] at *
      omega
    · rw [key, altG, er, ex]
  · subst hμ
    have hx2r : vert hc h L n = vert hc h 0 0 := by
      have e := S.fst_tile.half rfl 0 0 (Nat.zero_le L) (Nat.zero_le n)
      rw [Nat.sub_zero, Nat.sub_zero] at e
      simp only [vert, e]
      rfl
    have hf : vert hc g₀ L' (u 0) = vert hc g₀ 0 (v j) := by
      have e := S.snd_tile.half rfl 0 (v j) (Nat.zero_le L') (hv0 j le_rfl).2.2
      rw [Nat.sub_zero, show n + δ - v j = u 0 by simp only [u0, hv]; omega] at e
      simp only [vert, hg₀, e]
      rfl
    have h2 : ∀ d, 2 ∣ G d := fun d => by
      refine dvd_add (two_dvd_sum_range (fun k h₁ => ?_) (fun k h₁ => ?_))
        (two_dvd_sum_range (fun k h₁ => ?_) fun k h₁ => ?_)
      · obtain ⟨a, b⟩ := hk k (by omega)
        obtain ⟨a', b'⟩ := hk (j - k) (by omega)
        rw [show j - (j - k) = k by omega] at b'
        rw [show j + 1 - 1 - k = j - k by omega,
          ← S.snd_tile.box_mirror (a := u k) (b := v k) (hv0 k (by omega)).2.2 d]
        simp only [hu, hv, show j - (j - k) = k by omega, b]
        congr 1 <;> omega
      · refine S.snd_tile.two_dvd_box ?_ d
        obtain ⟨a, b⟩ := hk k (by omega)
        obtain rfl : j = k + k := by omega
        simp only [hu, hv, b, add_mul] at *
        omega
      · obtain ⟨a, b⟩ := hk k h₁.le
        obtain ⟨a', b'⟩ := hk' k h₁
        have c := hk' (j - 1 - k) (by omega)
        rw [← S.fst_tile.box_mirror (a := u k) (b := v k) (by have := hAin k h₁; omega) d]
        simp only [hu, hv, show j - (j - 1 - k) = k + 1 by omega, add_mul, one_mul, b, b']
        congr 1; omega
      · refine S.fst_tile.two_dvd_box ?_ d
        obtain ⟨a, b⟩ := hk k (by omega)
        obtain rfl : j = k + k + 1 := by omega
        simp only [hu, hv, b, add_mul, one_mul] at *
        omega
    obtain ⟨y', hy', key⟩ :=
      exists_exchange_one (f := vert hc g₀ 0 (v j)) S.fst_generator hr hcol₁
        (by rw [hxv, hx2r])
    refine ⟨y', fun d => G d / 2, hy', fun d => by simp only [hface], fun d => ?_, fun d => ?_,
      fun p => ?_, by simp [hGh], ?_⟩
    · exact Int.ediv_nonneg (G0 d) (by norm_num)
    · obtain ⟨w, hw'⟩ := h2 d
      have := GA d
      have := GB d
      simp only [hG, Pi.add_apply, Nat.cast_ofNat] at *
      omega
    · obtain ⟨c₁, e₁⟩ := h2 (p, 1)
      obtain ⟨c₃, e₃⟩ := h2 (p, 3)
      obtain ⟨c₀, e₀⟩ := h2 (p, 0)
      obtain ⟨c₂, e₂⟩ := h2 (p, 2)
      have e := altG p
      rw [er, ex, hx2r, hf] at e
      have k := key p
      simp only [alternation] at e ⊢
      omega
    · obtain ⟨w, hw'⟩ := h2 ((codeMap hc).rot ((codeMap hc).rot h))
      omega

end IsTilePair

end FloerTheory.BorderedUniqueness.CodeSquare
