import Canon.Lemmas.SpineCalculus.OneLoop.EdgeChains
import Canon.Published2.CuspDevelopment

/-!
# The translation along a cusp loop

A lift of the developed ideal vertices to `ℂ²` gives every truncation triangle of an ideal
triangulation its sides, as complex numbers.  The sum of the sides opposite to the corners that a
cusp loop cuts off is twice the translation of the loop in its developing image.

## Main statements

* `Published2.Links.SpineCalculus.exists_isDevelopment`: every cusp loop has a developing image in
  which the first triangle has the sides of the lift.
* `Published2.Links.SpineCalculus.isTranslation_iff_translation`: in every such developing image
  the loop is the translation by half of the sum of the opposite sides.
-/

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra UpperHalfSpace

namespace Published2.Links.SpineCalculus

open _root_.SpineCalculus _root_.SpineCalculus.OneLoop Published2.CuspDevelopment

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {V : VertexLift T}
  {z : T.Tet → ℂ}

/-- The quotient of two sides at a corner of a truncation triangle of the lift is the parameter of
the edge of the corner. -/
theorem sideVec_eq_edgeParameters (hV : V.HasShape z) (t : T.Tet) (π : Perm (Fin 4))
    (hπ : Perm.sign π = 1) :
    sideVec (V.vec t (π 0)) (V.vec t (π 1)) (V.vec t (π 3)) =
      edgeParameters (z t) (leadingEdge π).parameterIndex *
        sideVec (V.vec t (π 0)) (V.vec t (π 1)) (V.vec t (π 2)) := by
  have hz : z t ≠ 0 ∧ z t ≠ 1 := by
    have h1 := hV t 1
    have h2 := hV t 2
    have n0 := V.pairProd_ne_zero t 0
    have n1 := V.pairProd_ne_zero t 1
    constructor <;> intro h <;> simp_all [sideVector]
  obtain ⟨c, hc, c0, c1, c2, c3, hi⟩ : ∃ c : Perm (Fin 4), Perm.sign c = 1 ∧ c 0 = 0 ∧ c 1 = 2 ∧
      c 2 = 3 ∧ c 3 = 1 ∧ ∀ π : Perm (Fin 4), Perm.sign π = 1 →
        (leadingEdge (π * c)).parameterIndex = (leadingEdge π).parameterIndex + 1 :=
    ⟨swap 1 2 * swap 2 3, by decide +kernel⟩
  have hπc : Perm.sign (π * c) = 1 := by rw [Perm.sign_mul, hπ, hc, one_mul]
  have er := V.brk_mul_brk t (π * c)
  have es := V.brk_mul_brk t (π * c * c)
  rw [Perm.sign_mul _ c, hπc, hc, hi _ hπc, hi π hπ, add_assoc] at es
  rw [hπc, hi π hπ] at er
  simp only [Perm.mul_apply, c0, c1, c2, c3, Units.val_one, Int.cast_one, one_mul] at er es
  have h (i j : Fin 4) (hij : i ≠ j) := V.brk_ne_zero t (π i) (π j) (π.injective.ne hij)
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h03 := h 0 3 (by decide)
  have h12 := h 1 2 (by decide)
  have v1 := hV t ((leadingEdge π).parameterIndex + 1)
  have v2 := hV t ((leadingEdge π).parameterIndex + (1 + 1))
  have n0 := V.pairProd_ne_zero t 0
  have m2 := sideVector_ne_zero hz ((leadingEdge π).parameterIndex + (1 + 1))
  have hz1 : 1 - z t ≠ 0 := sub_ne_zero.2 hz.2.symm
  rw [edgeParameters_eq_neg_div hz, sideVec, sideVec, brk_swap (V.vec t (π 1)) (V.vec t (π 3))]
  rw [← er] at v1
  rw [← es] at v2
  change _ = -(_ / sideVector (z t) ((leadingEdge π).parameterIndex + (1 + 1))) * _
  field_simp
  refine mul_left_cancel₀ n0 ?_
  linear_combination
    brk (V.vec t (π 0)) (V.vec t (π 2)) * brk (V.vec t (π 3)) (V.vec t (π 1)) * v2 -
      brk (V.vec t (π 0)) (V.vec t (π 3)) * brk (V.vec t (π 1)) (V.vec t (π 2)) * v1

/-- The sides of a truncation triangle of the lift add up, also where corners coincide. -/
theorem sideVec_add_sideVec {t : T.Tet} {a b c d : Fin 4} (hb : b ≠ a) (hc : c ≠ a) (hd : d ≠ a) :
    sideVec (V.vec t a) (V.vec t b) (V.vec t c) + sideVec (V.vec t a) (V.vec t c) (V.vec t d) =
      sideVec (V.vec t a) (V.vec t b) (V.vec t d) :=
  sideVec_add (V.brk_ne_zero t a b hb.symm) (V.brk_ne_zero t a c hc.symm)
    (V.brk_ne_zero t a d hd.symm)

/-- A triangle with the sides of the lift has the shape of the truncation triangle. -/
theorem isCuspTriangle_of_sideVec (hV : V.HasShape z) {t : T.Tet} {a : Fin 4} {D : Fin 4 → ℂ}
    (hD : ∀ b c, b ≠ a → c ≠ a → D c - D b = sideVec (V.vec t a) (V.vec t b) (V.vec t c)) :
    IsCuspTriangle (z t) a D where
  injOn b hb c hc h := by
    by_contra hbc
    have := hD b c hb hc
    rw [h, sub_self, sideVec] at this
    exact div_ne_zero (V.brk_ne_zero t b c hbc) (mul_ne_zero (V.brk_ne_zero t a b (Ne.symm hb))
      (V.brk_ne_zero t a c (Ne.symm hc))) this.symm
  side π h0 hπ := by
    subst h0
    have h (i : Fin 4) (hi : i ≠ 0) : π i ≠ π 0 := π.injective.ne hi
    rw [hD _ _ (h 1 (by decide)) (h 3 (by decide)), hD _ _ (h 1 (by decide)) (h 2 (by decide)),
      sideVec_eq_edgeParameters hV t π hπ]

/-- Two triangles of the same shape with one side in common have all sides in common. -/
theorem sub_eq_sub_of_isCuspTriangle {x : ℂ} {a b c : Fin 4} {D E : Fin 4 → ℂ}
    (hD : IsCuspTriangle x a D) (hE : IsCuspTriangle x a E) (hb : b ≠ a) (hc : c ≠ a) (hbc : b ≠ c)
    (h : D c - D b = E c - E b) {i j : Fin 4} (hi : i ≠ a) (hj : j ≠ a) :
    D j - D i = E j - E i := by
  have key : ∀ a b c : Fin 4, b ≠ a → c ≠ a → b ≠ c → ∃ π : Perm (Fin 4), Perm.sign π = 1 ∧
      π 0 = a ∧ (π 1 = b ∧ π 2 = c ∨ π 1 = c ∧ π 2 = b) ∧
        ∀ i, i ≠ a → i = π 1 ∨ i = π 2 ∨ i = π 3 := by
    decide +kernel
  obtain ⟨π, hπ, h0, h12, hall⟩ := key a b c hb hc hbc
  have h2 : D (π 2) - D (π 1) = E (π 2) - E (π 1) := by
    rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · linear_combination -h
  have h3 : D (π 3) - D (π 1) = E (π 3) - E (π 1) := by
    rw [hD.side π h0 hπ, hE.side π h0 hπ, h2]
  have h1 (i : Fin 4) (hi : i ≠ a) : D i - D (π 1) = E i - E (π 1) := by
    rcases hall i hi with rfl | rfl | rfl
    · simp
    · exact h2
    · exact h3
  linear_combination h1 j hj - h1 i hi

/-- The sides of a truncation triangle of the lift agree with those of the next triangle of a
loop. -/
theorem sideVec_step_succ (L : T.CuspLoop) (i : Fin (L.n + 1)) {b c : Fin 4}
    (hb : b ≠ (L.step i).2 3) (hc : c ≠ (L.step i).2 3) :
    sideVec (V.vec (L.step (i + 1)).1 ((L.step (i + 1)).2 0))
        (V.vec (L.step (i + 1)).1 (T.gluingPerm (L.step i).1 ((L.step i).2 3) b))
        (V.vec (L.step (i + 1)).1 (T.gluingPerm (L.step i).1 ((L.step i).2 3) c)) =
      sideVec (V.vec (L.step i).1 ((L.step i).2 0)) (V.vec (L.step i).1 b)
        (V.vec (L.step i).1 c) := by
  have h : (L.step (i + 1)).1 = (T.neighbourSide (L.step i).1 ((L.step i).2 3)).1 :=
    (Prod.ext_iff.1 (L.tet_step_succ i)).1
  rw [h, L.vertex_step_succ i]
  exact V.sideVec_neighbour ((L.step i).2.injective.ne (by decide)) hb hc

/-- The two corners of the side through which a loop leaves a triangle are the two corners of the
side through which it enters the next one. -/
theorem gluingPerm_step (L : T.CuspLoop) (i : Fin (L.n + 1)) :
    let g := T.gluingPerm (L.step i).1 ((L.step i).2 3)
    g ((L.step i).2 1) = (L.step (i + 1)).2 1 ∧ g ((L.step i).2 2) = (L.step (i + 1)).2 3 ∨
      g ((L.step i).2 1) = (L.step (i + 1)).2 3 ∧ g ((L.step i).2 2) = (L.step (i + 1)).2 1 := by
  intro g
  have key : ∀ p q : Perm (Fin 4), q 0 = p 0 → q 2 = p 3 →
      p 1 = q 1 ∧ p 2 = q 3 ∨ p 1 = q 3 ∧ p 2 = q 1 := by
    decide +kernel
  exact key (g * (L.step i).2) _ (L.vertex_step_succ i)
    ((congrArg Prod.snd (L.tet_step_succ i)).trans (T.gluingPerm_apply_self _ _).symm)

/-- **A cusp loop has a developing image** in which the first triangle has the sides of the lift. -/
theorem exists_isDevelopment (hV : V.HasShape z) (L : T.CuspLoop) :
    ∃ D, IsDevelopment z L D ∧ ∀ b c, b ≠ (L.step 0).2 0 → c ≠ (L.step 0).2 0 →
      D 0 c - D 0 b = sideVec (V.vec (L.step 0).1 ((L.step 0).2 0)) (V.vec (L.step 0).1 b)
        (V.vec (L.step 0).1 c) := by
  let s (k : ℕ) := L.step (Fin.ofNat (L.n + 1) k)
  have hs (k : ℕ) : s (k + 1) = L.step (Fin.ofNat (L.n + 1) k + 1) :=
    congrArg L.step (Fin.ext (by simp [Fin.val_add]))
  let S (k : ℕ) (b c : Fin 4) : ℂ :=
    sideVec (V.vec (s k).1 ((s k).2 0)) (V.vec (s k).1 b) (V.vec (s k).1 c)
  let P (k : ℕ) : ℂ := ∑ i ∈ range k,
    S (i + 1) (T.gluingPerm (s i).1 ((s i).2 3) ((s i).2 1)) ((s (i + 1)).2 1)
  let D (k : ℕ) (b : Fin 4) : ℂ := P k + S k ((s k).2 1) b
  have hne (k : ℕ) (i : Fin 4) (hi : i ≠ 0) : (s k).2 i ≠ (s k).2 0 := (s k).2.injective.ne hi
  have hD (k : ℕ) (b c : Fin 4) (hb : b ≠ (s k).2 0) (hc : c ≠ (s k).2 0) :
      D k c - D k b = S k b c := by
    have := sideVec_add_sideVec (V := V) (t := (s k).1) (hne k 1 (by decide)) hb hc
    simp only [D, S]
    linear_combination -this
  refine ⟨D, ⟨fun k => isCuspTriangle_of_sideVec hV (hD k), fun k b hb hb3 => ?_⟩, hD 0⟩
  have hg0 (b : Fin 4) (hb : b ≠ (s k).2 0) :
      T.gluingPerm (s k).1 ((s k).2 3) b ≠ (s (k + 1)).2 0 := by
    rw [hs, L.vertex_step_succ]
    exact (T.gluingPerm _ _).injective.ne hb
  have hstep : S (k + 1) (T.gluingPerm (s k).1 ((s k).2 3) ((s k).2 1))
      (T.gluingPerm (s k).1 ((s k).2 3) b) = S k ((s k).2 1) b := by
    simp only [S, hs]
    exact sideVec_step_succ L _ ((s k).2.injective.ne (by decide)) hb3
  have := sideVec_add_sideVec (V := V) (t := (s (k + 1)).1) (hg0 _ (hne k 1 (by decide)))
    (hne (k + 1) 1 (by decide)) (hg0 b hb)
  change P (k + 1) + S (k + 1) _ _ = P k + S k _ b
  rw [← hstep]
  simp only [P, sum_range_succ, S] at this ⊢
  rw [← this, add_assoc]

/-- **The translation along a cusp loop.** In a developing image whose first triangle has the sides
of the lift, the loop is the translation by `w` exactly if the sum of the sides opposite to its
corners is `2 * w`. -/
theorem isTranslation_iff_translation (hV : V.HasShape z) {L : T.CuspLoop} {D : ℕ → Fin 4 → ℂ}
    (hD : IsDevelopment z L D)
    (h0 : ∀ b c, b ≠ (L.step 0).2 0 → c ≠ (L.step 0).2 0 →
      D 0 c - D 0 b = sideVec (V.vec (L.step 0).1 ((L.step 0).2 0)) (V.vec (L.step 0).1 b)
        (V.vec (L.step 0).1 c)) {w : ℂ} :
    IsTranslation z L D w ↔ V.translation L = 2 * w := by
  let s (k : ℕ) := L.step (Fin.ofNat (L.n + 1) k)
  have hs (k : ℕ) : s (k + 1) = L.step (Fin.ofNat (L.n + 1) k + 1) :=
    congrArg L.step (Fin.ext (by simp [Fin.val_add]))
  have hne (k : ℕ) (i j : Fin 4) (hi : i ≠ j) : (s k).2 i ≠ (s k).2 j := (s k).2.injective.ne hi
  let S (k : ℕ) (b c : Fin 4) : ℂ :=
    sideVec (V.vec (s k).1 ((s k).2 0)) (V.vec (s k).1 b) (V.vec (s k).1 c)
  have hside (k : ℕ) : ∀ b c, b ≠ (s k).2 0 → c ≠ (s k).2 0 → D k c - D k b = S k b c := by
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hg0 (i : Fin 4) (hi : i ≠ 0) :
          T.gluingPerm (s k).1 ((s k).2 3) ((s k).2 i) ≠ (s (k + 1)).2 0 := by
        rw [hs, L.vertex_step_succ]
        exact (T.gluingPerm _ _).injective.ne (hne k i 0 hi)
      have hS (b c : Fin 4) (hb : b ≠ (s (k + 1)).2 0) (hc : c ≠ (s (k + 1)).2 0) :
          S (k + 1) (T.gluingPerm (s k).1 ((s k).2 3) ((s k).2 1)) c -
            S (k + 1) (T.gluingPerm (s k).1 ((s k).2 3) ((s k).2 1)) b = S (k + 1) b c := by
        have := sideVec_add_sideVec (V := V) (t := (s (k + 1)).1) (hg0 1 (by decide)) hb hc
        simp only [S]
        linear_combination -this
      intro b c hb hc
      rw [← hS b c hb hc]
      refine sub_eq_sub_of_isCuspTriangle (hD.isCuspTriangle (k + 1))
        (isCuspTriangle_of_sideVec hV hS) (hg0 1 (by decide)) (hg0 2 (by decide))
        ((T.gluingPerm _ _).injective.ne (hne k 1 2 (by decide))) ?_ hb hc
      rw [hS _ _ (hg0 1 (by decide)) (hg0 2 (by decide)),
        hD.glue k _ (hne k 2 0 (by decide)) (hne k 2 3 (by decide)),
        hD.glue k _ (hne k 1 0 (by decide)) (hne k 1 3 (by decide)),
        ih _ _ (hne k 1 0 (by decide)) (hne k 2 0 (by decide))]
      simp only [S, hs]
      exact (sideVec_step_succ L _ (hne k 1 3 (by decide)) (hne k 2 3 (by decide))).symm
  have hglue (k : ℕ) : D (k + 1) ((s (k + 1)).2 1) + D (k + 1) ((s (k + 1)).2 3) =
      D k ((s k).2 1) + D k ((s k).2 2) := by
    rw [← hD.glue k _ (hne k 1 0 (by decide)) (hne k 1 3 (by decide)),
      ← hD.glue k _ (hne k 2 0 (by decide)) (hne k 2 3 (by decide)), hs]
    rcases gluingPerm_step L (Fin.ofNat (L.n + 1) k) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
    · rw [← h1, ← h2, add_comm]
  have hsum : V.translation L = D (L.n + 1) ((s (L.n + 1)).2 1) + D (L.n + 1) ((s (L.n + 1)).2 3) -
      (D 0 ((s 0).2 1) + D 0 ((s 0).2 3)) := by
    rw [← sum_range_sub fun k => D k ((s k).2 1) + D k ((s k).2 3), sum_range]
    refine sum_congr rfl fun i _ => ?_
    have hi : s i = L.step i := congrArg L.step (Fin.ofNat_val_eq_self i)
    rw [hglue, ← hi]
    change S i _ _ = _
    rw [← hside i _ _ (hne i 3 0 (by decide)) (hne i 2 0 (by decide))]
    ring
  have hturn : s (L.n + 1) = s 0 := congrArg L.step (Fin.ext (by simp))
  rw [hturn] at hsum
  have hall (i b : Fin 4) (hi : i ≠ 0) (hb : b ≠ (s 0).2 0) :
      D (L.n + 1) b - D (L.n + 1) ((s 0).2 i) = D 0 b - D 0 ((s 0).2 i) := by
    rw [hside 0 _ _ (hne 0 i 0 hi) hb, hside (L.n + 1) _ _ (hturn ▸ hne 0 i 0 hi) (hturn ▸ hb)]
    simp only [S, hturn]
  refine ⟨fun h => ?_, fun h => ⟨hD, fun b hb => ?_⟩⟩
  · rw [hsum, h.2 _ (hne 0 1 0 (by decide)), h.2 _ (hne 0 3 0 (by decide))]
    ring
  · linear_combination (hall 1 b (by decide) hb + hall 3 b (by decide) hb + h - hsum) / 2

end Published2.Links.SpineCalculus
