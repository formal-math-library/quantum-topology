/-
Bubble slides through a strand of the same colour in the 2-category of Khovanov and Lauda.
-/
import Canon.Lemmas.KacMoody.Spanning.HalfPitchfork
import Canon.Lemmas.KacMoody.Brundan.Curl

/-!
# Bubble slides through a strand of the same colour

In the 2-category of Khovanov and Lauda, in the operator calculus of
`Canon/Lemmas/KacMoody/CalcU.lean`, a bubble of colour `i` on one side of a strand `E_i` of the
same colour is a combination of dots on the strand and bubbles on its other side. Here `x` is
the dot on the strand, and `[g]⁺`, `[g]⁻` are the clockwise and counterclockwise bubbles of
degree `g`, real or fake.

* `KacMoody.ZbubCW_left_eq_sum`: a clockwise bubble with `m` dots on the left of the strand is
  `∑_{g < K} (K - g) x^(K - 1 - g) ; (E_i [g]⁺)`, with `K = m - ⟨h_i, μ⟩` for the region `μ` on
  the right of the strand.
* `KacMoody.ZbubCCW_right_eq_sum`: a counterclockwise bubble with `m` dots on the right of the
  strand is `∑_{g < K} (K - g) ([g]⁻ E_i) ; x^(K - 1 - g)`, with `K = m + ⟨h_i, μ'⟩` for the
  region `μ'` on the left of the strand.
* `KacMoody.ZbubCW_right_eq`, `KacMoody.ZbubCCW_left_eq`: the converses for the bubbles with
  `m` dots: a clockwise bubble on the right, and a counterclockwise bubble on the left, of the
  strand is `[m + 2] - 2 x [m + 1] + x² [m]` in the bubbles `[b]` with `b` dots on the other
  side.
* `KacMoody.Zlunit_Zcross_Zdots_Zcounit`, `KacMoody.Zunit_Zcross_Zdots_Zlcounit`: the right and
  left curls with dots on their loops.

The proofs decompose `F_i E_i`, respectively `E_i F_i`, next to the bubble, and evaluate the
terms by the zigzag relations, the pitchforks, the curls and the nil Hecke relations.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Q : I → I → MvPolynomial (Fin 2) k} {h : I → X →+ ℤ} {c : X → I → kˣ}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

open Finset in
/-- A sum over a triangle of a function of the second index counts each value `N - g₂`
times. -/
theorem sum_range_sum_range_sub_eq_smul {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℕ → M) :
    ∑ g₁ ∈ range N, ∑ g₂ ∈ range (N - g₁), F g₂ = ∑ g₂ ∈ range N, (N - g₂) • F g₂ := by
  rw [Finset.sum_comm' (s' := fun g₂ => range (N - g₂)) (t' := range N)
    (fun g₁ g₂ => by simp only [mem_range]; omega)]
  exact Finset.sum_congr rfl fun g₂ _ => by rw [sum_const, card_range]

open Finset in
/-- A sum over a triangle of a function of the sum `e` of the two indices counts each value
`e + 1` times. -/
theorem sum_range_succ_sum_range_sub_add {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → M) :
    ∑ s ∈ range (n + 1), ∑ s' ∈ range (n - s), F (s + s') = ∑ e ∈ range n, (e + 1) • F e := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ∀ s ∈ range (n + 1), ∑ s' ∈ range (n + 1 - s), F (s + s') =
        ∑ s' ∈ range (n - s), F (s + s') + F n := by
      intro s hs
      rw [mem_range] at hs
      rw [show n + 1 - s = (n - s) + 1 by omega, sum_range_succ, show s + (n - s) = n by omega]
    rw [sum_range_succ, sum_congr rfl e, sum_add_distrib, ih, sum_const, card_range,
      Nat.sub_self, range_zero, sum_empty, add_zero, sum_range_succ (n := n)]

open Finset in
/-- The three sums of a bubble slide through a strand of the same colour add up to one sum.
Here `d` is the value of the coroot on the region of the bubbles `Bw e n` of degree `n` (with
`e` dots on the strand), and `Br e b` are the bubbles with `b` dots there: zero for
`b < d - 1`, and the bubble of degree `n` for `b = d - 1 + n`. -/
theorem sum_bubbleSlide_eq {M : Type*} [AddCommMonoid M] (d : ℤ) (m : ℕ) (Bw Br : ℕ → ℕ → M)
    (H0 : ∀ e b : ℕ, (b : ℤ) < d - 1 → Br e b = 0)
    (H1 : ∀ e b n : ℕ, (b : ℤ) = d - 1 + n → Br e b = Bw e n) :
    ∑ g ∈ range (-d).toNat, ((-d).toNat - g) • Bw (m + (-d).toNat - 1 - g) g +
        m • ∑ g ∈ range (1 - d).toNat, Bw (m + (1 - d).toNat - 2 - g) g +
        ∑ e ∈ range (m - 1), (e + 1) • Br e (m - 2 - e) =
      ∑ g ∈ range (m - d).toNat, ((m - d).toNat - g) • Bw ((m - d).toNat - 1 - g) g := by
  rcases le_or_gt d 0 with hd | hd
  · -- `d = -N`
    obtain ⟨N, rfl⟩ : ∃ N : ℕ, d = -(N : ℤ) := ⟨(-d).toNat, by omega⟩
    have e1 : (- -(N : ℤ)).toNat = N := by omega
    have e2 : (1 - -(N : ℤ)).toNat = N + 1 := by omega
    have e3 : ((m : ℤ) - -(N : ℤ)).toNat = m + N := by omega
    rw [e1, e2, e3]
    rcases m with _ | m
    · simp
    · have hA : ∑ g ∈ range N, (N - g) • Bw (m + 1 + N - 1 - g) g =
          ∑ g ∈ range N, (N - g) • Bw (m + N - g) g :=
        sum_congr rfl fun g _ => by rw [show m + 1 + N - 1 - g = m + N - g by omega]
      have hB : ∑ g ∈ range (N + 1), Bw (m + 1 + (N + 1) - 2 - g) g =
          ∑ g ∈ range (N + 1), Bw (m + N - g) g :=
        sum_congr rfl fun g _ => by rw [show m + 1 + (N + 1) - 2 - g = m + N - g by omega]
      have hC : ∑ e ∈ range (m + 1 - 1), (e + 1) • Br e (m + 1 - 2 - e) =
          ∑ x ∈ range m, (m - x) • Bw (m + N - (N + 1 + x)) (N + 1 + x) := by
        rw [Nat.add_sub_cancel]
        refine (sum_range_reflect _ m).symm.trans (sum_congr rfl fun j hj => ?_)
        rw [mem_range] at hj
        rw [H1 _ _ (N + 1 + j) (by push_cast; omega), show m - 1 - j + 1 = m - j by omega,
          show m + N - (N + 1 + j) = m - 1 - j by omega]
      have hR : ∑ g ∈ range (m + 1 + N), (m + 1 + N - g) • Bw (m + 1 + N - 1 - g) g =
          ∑ g ∈ range (N + 1), (N + 1 + m - g) • Bw (m + N - g) g +
            ∑ x ∈ range m, (m - x) • Bw (m + N - (N + 1 + x)) (N + 1 + x) := by
        rw [show m + 1 + N = (N + 1) + m by omega, sum_range_add]
        congr 1
        · exact sum_congr rfl fun g _ => by
            rw [show N + 1 + m - 1 - g = m + N - g by omega]
        · exact sum_congr rfl fun x _ => by
            rw [show N + 1 + m - (N + 1 + x) = m - x by omega,
              show N + 1 + m - 1 - (N + 1 + x) = m + N - (N + 1 + x) by omega]
      have hS : ∑ g ∈ range (N + 1), (N + 1 + m - g) • Bw (m + N - g) g =
          ∑ g ∈ range N, (N - g) • Bw (m + N - g) g +
            (m + 1) • ∑ g ∈ range (N + 1), Bw (m + N - g) g := by
        have h1 : ∀ g ∈ range (N + 1), (N + 1 + m - g) • Bw (m + N - g) g =
            (N - g) • Bw (m + N - g) g + (m + 1) • Bw (m + N - g) g := by
          intro g hg
          rw [mem_range] at hg
          rw [← add_smul]
          congr 1
          omega
        rw [sum_congr rfl h1, sum_add_distrib, ← smul_sum, sum_range_succ, Nat.sub_self,
          zero_smul, add_zero]
      rw [hA, hB, hC, hR, hS]
  · -- `d = D + 1`
    obtain ⟨D, rfl⟩ : ∃ D : ℕ, d = (D : ℤ) + 1 := ⟨(d - 1).toNat, by omega⟩
    have e1 : (-((D : ℤ) + 1)).toNat = 0 := by omega
    have e2 : (1 - ((D : ℤ) + 1)).toNat = 0 := by omega
    have e3 : ((m : ℤ) - ((D : ℤ) + 1)).toNat = m - 1 - D := by omega
    rw [e1, e2, e3, range_zero, sum_empty, sum_empty, smul_zero, zero_add, zero_add]
    have hsub : ∑ e ∈ range (m - 1 - D), (e + 1) • Br e (m - 2 - e) =
        ∑ e ∈ range (m - 1), (e + 1) • Br e (m - 2 - e) := by
      refine sum_subset (range_subset_range.2 (Nat.sub_le _ _)) fun e he hne => ?_
      rw [mem_range] at he hne
      rw [H0 _ _ (by omega), smul_zero]
    rw [← hsub]
    refine (sum_range_reflect _ (m - 1 - D)).symm.trans (sum_congr rfl fun g hg => ?_)
    rw [mem_range] at hg
    rw [H1 _ _ g (by omega), show m - 1 - D - 1 - g + 1 = m - 1 - D - g by omega]

/-- A clockwise bubble of a given degree is concentrated in the entries at its word. -/
theorem P_ZcwBub (a : X) (ur ur' : List (Letter I)) (i : I) (n : ℕ) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ v) (f : UFam k α R a) :
    P a ur' w' (ZcwBub h c a ur i n v f) = ZcwBub h c a ur i n v f := by
  have e := (isSpanOp_cwBub (α := α) (R := R) h c a i n).proj ur v f
  rw [P] at e ⊢
  rw [hw]
  simpa using e

/-- A clockwise bubble of a given degree only sees the entries at its word. -/
theorem ZcwBub_P (a : X) (ur ur' : List (Letter I)) (i : I) (n : ℕ) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ v) (f : UFam k α R a) :
    ZcwBub h c a ur i n v (P a ur' w' f) = ZcwBub h c a ur i n v f := by
  have e := (isSpanOp_cwBub (α := α) (R := R) h c a i n).sees ur v f
  rw [P] at e ⊢
  rw [hw]
  simpa using e

/-- A counterclockwise bubble of a given degree is concentrated in the entries at its word. -/
theorem P_ZccwBub (a : X) (ur ur' : List (Letter I)) (i : I) (n : ℕ) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ v) (f : UFam k α R a) :
    P a ur' w' (ZccwBub h c a ur i n v f) = ZccwBub h c a ur i n v f := by
  have e := (isSpanOp_ccwBub (α := α) (R := R) h c a i n).proj ur v f
  rw [P] at e ⊢
  rw [hw]
  simpa using e

/-- A counterclockwise bubble of a given degree only sees the entries at its word. -/
theorem ZccwBub_P (a : X) (ur ur' : List (Letter I)) (i : I) (n : ℕ) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ v) (f : UFam k α R a) :
    ZccwBub h c a ur i n v (P a ur' w' f) = ZccwBub h c a ur i n v f := by
  have e := (isSpanOp_ccwBub (α := α) (R := R) h c a i n).sees ur v f
  rw [P] at e ⊢
  rw [hw]
  simpa using e

/-- The right curl with `t` dots on its loop: the undotted curl with `t` dots on the strand,
minus dotted bubbles on the right of the strand. -/
theorem Zlunit_Zcross_Zdots_Zcounit [HasCoreRel α Q R] [HasLeftRel α h Q c R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) (t : ℕ) (f : UFam k α R a) :
    Zlunit a ((1, i) :: ur) i v (Zcross a ur i i ((-1, i) :: v)
        ((Zdot a ((1, i) :: ur) i ((-1, i) :: v) ^ t) (Zcounit a ((1, i) :: ur) i v f))) =
      -∑ g ∈ Finset.range (1 - h i (wordAct (act α) v a)).toNat,
          (Zdot a ur i v ^ (t + ((1 - h i (wordAct (act α) v a)).toNat - 1 - g)))
            (ZcwBub h c a ((1, i) :: ur) i g v f) -
        ∑ s ∈ Finset.range t,
          (Zdot a ur i v ^ s) (ZbubCW a ((1, i) :: ur) i (t - 1 - s) v f) := by
  have e := Zdots_Zcross a ur i ((-1, i) :: v) t (Zcounit a ((1, i) :: ur) i v f)
  rw [eq_sub_of_add_eq e.symm, map_sub, map_sum, ← swU_dots_lunit_0, Zlunit_Zcross_Zcounit,
    map_neg, map_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [pow_apply_pow]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [P_Zcounit a _ _ _ _ _ (by simp), ← swU_dots_lunit_0, ZbubCW_apply]

/-- A clockwise bubble with `m` dots on the left of a strand `E_i` of its own colour, in terms
of dots on the strand and bubbles on its right: the three sums come from the decomposition of
`F_i E_i`, from the right curl and from the dots passing through the crossing. -/
theorem ZbubCW_left_eq_sum_aux [HasCoreRel α Q R] [HasLeftRel α h Q c R] {i : I}
    (hQ₀ : Q i i = 0) (a : X) (ur : List (Letter I)) (v : List (Letter I)) (m : ℕ)
    (f : UFam k α R a) :
    ZbubCW a ur i m ((1, i) :: v) f =
      ∑ g₁ ∈ Finset.range (-h i (wordAct (act α) v a)).toNat,
        ∑ g₂ ∈ Finset.range ((-h i (wordAct (act α) v a)).toNat - g₁),
          (Zdot a ur i v ^ (m + (-h i (wordAct (act α) v a)).toNat - 1 - g₂))
            (ZcwBub h c a ((1, i) :: ur) i g₂ v f) +
      ∑ s ∈ Finset.range m,
        (∑ g ∈ Finset.range (1 - h i (wordAct (act α) v a)).toNat,
            (Zdot a ur i v ^ (m + (1 - h i (wordAct (act α) v a)).toNat - 2 - g))
              (ZcwBub h c a ((1, i) :: ur) i g v f) +
          ∑ s' ∈ Finset.range (m - 1 - s),
            (Zdot a ur i v ^ (s + s')) (ZbubCW a ((1, i) :: ur) i (m - 2 - (s + s')) v f)) := by
  rw [ZbubCW_apply]
  have hdec := P_add_Zsigma'_Zsigma (h := h) (c := c) a ((1, i) :: ur) i v
    (Zcounit a ur i ((1, i) :: v) f)
  rw [P_Zcounit a _ _ _ _ _ (by simp)] at hdec
  rw [eq_sub_of_add_eq hdec, map_sub, map_sub, map_sum, map_sum]
  -- the part through the two sideways crossings
  have hA : Zlunit a ur i ((1, i) :: v) ((Zdot a ur i ((-1, i) :: (1, i) :: v) ^ m)
      (Zsigma' a ((1, i) :: ur) i i v (Zsigma a ((1, i) :: ur) i i v
        (Zcounit a ur i ((1, i) :: v) f)))) =
      -∑ s ∈ Finset.range m,
        (∑ g ∈ Finset.range (1 - h i (wordAct (act α) v a)).toNat,
            (Zdot a ur i v ^ (m + (1 - h i (wordAct (act α) v a)).toNat - 2 - g))
              (ZcwBub h c a ((1, i) :: ur) i g v f) +
          ∑ s' ∈ Finset.range (m - 1 - s),
            (Zdot a ur i v ^ (s + s')) (ZbubCW a ((1, i) :: ur) i (m - 2 - (s + s')) v f)) := by
    rw [swU_dots_sigma'_0, Zlunit_Zsigma', Zsigma_Zcounit, Zdots_Zcross, map_add, map_add,
      Zcross_Zcross_self hQ₀, map_zero, zero_add, map_sum, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    rw [P_Zcounit a _ _ _ _ _ (by simp), sw_dots_dots_0, sw_dots_counit_0,
      Zlunit_Zcross_Zdots_Zcounit, neg_add, sub_eq_add_neg]
    congr 2
    · refine Finset.sum_congr rfl fun g hg => ?_
      rw [Finset.mem_range] at hg
      rw [← swU_dots_cwBub_0, pow_apply_pow]
      congr 2
      omega
    · refine Finset.sum_congr rfl fun s' hs' => ?_
      rw [Finset.mem_range] at hs'
      rw [← swU_dots_bubCW_0, pow_apply_pow]
      congr 2
      · omega
      · congr 1
        omega
  rw [hA, sub_neg_eq_add]
  congr 1
  refine Finset.sum_congr rfl fun g₁ hg₁ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun g₂ hg₂ => ?_
  rw [Finset.mem_range] at hg₁ hg₂
  rw [sw_dots_dots_1, swU_lunit_dots_0, swU_dots_lcounit_0, Zlunit_Zlcounit,
    ← sw_counit_dots_0, Zunit_Zcounit, ZcwBub_P a _ _ _ _ _ _ (by simp), P_Zdot_pow a _ _ _ _ _ rfl,
    P_ZcwBub a _ _ _ _ _ _ (by simp), ← swU_dots_cwBub_0, pow_apply_pow, pow_apply_pow]
  congr 2
  omega

/-- A sum over a triangle of a function of the sum `e` of the two indices, with the ranges
of a bubble slide. -/
theorem sum_range_sum_range_pred_sub_add {M : Type*} [AddCommMonoid M] (m : ℕ) (F : ℕ → M) :
    ∑ s ∈ Finset.range m, ∑ s' ∈ Finset.range (m - 1 - s), F (s + s') =
      ∑ e ∈ Finset.range (m - 1), (e + 1) • F e := by
  rcases m with _ | n
  · simp
  · simpa only [Nat.add_sub_cancel] using sum_range_succ_sum_range_sub_add n F

/-- **Bubble slide**, same colour, clockwise: a clockwise bubble of colour `i` with `m` dots on
the left of a strand `E_i` is a combination of dots on the strand and clockwise bubbles, real
or fake, on its right. With `d = ⟨h_i, μ⟩` for the region `μ` on the right of the strand and
`K = m - d`, it is `∑_{g < K} (K - g) x^(K - 1 - g) ; (E_i [g]⁺)`, and zero if `K ≤ 0`. -/
theorem ZbubCW_left_eq_sum [HasCoreRel α Q R] [HasLeftRel α h Q c R] {i : I}
    (hQ₀ : Q i i = 0) (a : X) (ur : List (Letter I)) (v : List (Letter I)) (m : ℕ)
    (f : UFam k α R a) :
    ZbubCW a ur i m ((1, i) :: v) f =
      ∑ g ∈ Finset.range ((m : ℤ) - h i (wordAct (act α) v a)).toNat,
        (((m : ℤ) - h i (wordAct (act α) v a)).toNat - g) •
          (Zdot a ur i v ^ (((m : ℤ) - h i (wordAct (act α) v a)).toNat - 1 - g))
            (ZcwBub h c a ((1, i) :: ur) i g v f) := by
  rw [ZbubCW_left_eq_sum_aux hQ₀, sum_range_sum_range_sub_eq_smul, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range,
    sum_range_sum_range_pred_sub_add m (fun e => (Zdot a ur i v ^ e)
      (ZbubCW a ((1, i) :: ur) i (m - 2 - e) v f)), ← add_assoc]
  refine sum_bubbleSlide_eq (h i (wordAct (act α) v a)) m
    (fun e g => (Zdot a ur i v ^ e) (ZcwBub h c a ((1, i) :: ur) i g v f))
    (fun e b => (Zdot a ur i v ^ e) (ZbubCW a ((1, i) :: ur) i b v f))
    (fun e b hb => ?_) (fun e b n hb => ?_)
  · rw [ZbubCW_of_lt a _ i v hb, map_zero]
  · rw [ZcwBub_of_nonneg a _ i n v (by omega)]
    congr 3
    omega

/-- A power of a dot on the second strand passes through a crossing of two strands of the same
colour up to the sum of all ways of distributing one dot less over the two strands:
`x₂^n ; τ = τ ; x₁^n - ∑_{s < n} x₂^s ; x₁^(n-1-s)`. -/
theorem Zdots_Zcross' [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (n : ℕ) (f : UFam k α R a) :
    (Zdot a ((1, i) :: ur) i v ^ n) (Zcross a ur i i v f) =
      Zcross a ur i i v ((Zdot a ur i ((1, i) :: v) ^ n) f) -
        ∑ s ∈ Finset.range n, (Zdot a ((1, i) :: ur) i v ^ s)
          ((Zdot a ur i ((1, i) :: v) ^ (n - 1 - s)) (P a ur ((1, i) :: (1, i) :: v) f)) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have e : ∀ s ∈ Finset.range n, (Zdot a ((1, i) :: ur) i v ^ s)
        ((Zdot a ur i ((1, i) :: v) ^ (n - 1 - s))
          (P a ur ((1, i) :: (1, i) :: v) (Zdot a ur i ((1, i) :: v) f))) =
        (Zdot a ((1, i) :: ur) i v ^ s)
          ((Zdot a ur i ((1, i) :: v) ^ (n + 1 - 1 - s))
            (P a ur ((1, i) :: (1, i) :: v) f)) := by
      intro s hs
      rw [Finset.mem_range] at hs
      rw [show n + 1 - 1 - s = n - 1 - s + 1 by omega, pow_succ, Module.End.mul_apply,
        P_Zdot a _ _ _ _ _ (by simp), Zdot_P a _ _ _ _ _ (by simp)]
    rw [pow_succ, Module.End.mul_apply, Zdot_Zcross', map_sub, ih, Finset.sum_congr rfl e,
      Finset.sum_range_succ, pow_succ, Module.End.mul_apply,
      show n + 1 - 1 - n = 0 by omega, pow_zero, Module.End.one_apply]
    abel

/-- The left curl with `t` dots on its loop: the undotted curl with `t` dots on the strand,
plus dotted bubbles on the left of the strand. -/
theorem Zunit_Zcross_Zdots_Zlcounit [HasCoreRel α Q R] [HasLeftRel α h Q c R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) (t : ℕ) (f : UFam k α R a) :
    Zunit a ur i ((1, i) :: v) (Zcross a ((-1, i) :: ur) i i v
        ((Zdot a ((-1, i) :: ur) i ((1, i) :: v) ^ t) (Zlcounit a ur i ((1, i) :: v) f))) =
      ∑ g ∈ Finset.range (h i (wordAct (act α) ((1, i) :: v) a) + 1).toNat,
          (Zdot a ur i v ^ (t + ((h i (wordAct (act α) ((1, i) :: v) a) + 1).toNat - 1 - g)))
            (ZccwBub h c a ur i g ((1, i) :: v) f) +
        ∑ s ∈ Finset.range t,
          (Zdot a ur i v ^ s) (ZbubCCW a ur i (t - 1 - s) ((1, i) :: v) f) := by
  have e := Zdots_Zcross' a ((-1, i) :: ur) i v t (Zlcounit a ur i ((1, i) :: v) f)
  rw [(sub_eq_iff_eq_add.1 e.symm), map_add, map_sum, sw_unit_dots_0, Zunit_Zcross_Zlcounit,
    map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun g _ => ?_
    rw [swU_ccwBub_dots_0, pow_apply_pow]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [P_Zlcounit a _ _ _ _ _ (by simp), sw_unit_dots_0, ZbubCCW_apply]

/-- A counterclockwise bubble with `m` dots on the right of a strand `E_i` of its own colour, in
terms of dots on the strand and bubbles on its left: the three sums come from the decomposition
of `E_i F_i`, from the left curl and from the dots passing through the crossing. -/
theorem ZbubCCW_right_eq_sum_aux [HasCoreRel α Q R] [HasLeftRel α h Q c R] {i : I}
    (hQ₀ : Q i i = 0) (a : X) (ur : List (Letter I)) (v : List (Letter I)) (m : ℕ)
    (f : UFam k α R a) :
    ZbubCCW a ((1, i) :: ur) i m v f =
      ∑ f₁ ∈ Finset.range (h i (wordAct (act α) ((1, i) :: v) a)).toNat,
        ∑ f₂ ∈ Finset.range ((h i (wordAct (act α) ((1, i) :: v) a)).toNat - f₁),
          (Zdot a ur i v ^ (m + (h i (wordAct (act α) ((1, i) :: v) a)).toNat - 1 - f₂))
            (ZccwBub h c a ur i f₂ ((1, i) :: v) f) +
      ∑ s ∈ Finset.range m,
        (∑ g ∈ Finset.range (h i (wordAct (act α) ((1, i) :: v) a) + 1).toNat,
            (Zdot a ur i v ^ (m + (h i (wordAct (act α) ((1, i) :: v) a) + 1).toNat - 2 - g))
              (ZccwBub h c a ur i g ((1, i) :: v) f) +
          ∑ s' ∈ Finset.range (m - 1 - s),
            (Zdot a ur i v ^ (s + s')) (ZbubCCW a ur i (m - 2 - (s + s')) ((1, i) :: v) f)) := by
  rw [ZbubCCW_apply,
    ← Zunit_P a ((1, i) :: ur) ur i v ((1, i) :: (-1, i) :: (1, i) :: v) (by simp)]
  have hdec := P_add_Zsigma_Zsigma' (h := h) (c := c) a ur i ((1, i) :: v)
    ((Zdot a ((-1, i) :: (1, i) :: ur) i v ^ m) (Zlcounit a ((1, i) :: ur) i v f))
  rw [eq_sub_of_add_eq hdec, map_sub, map_sum]
  -- the part through the two sideways crossings
  have hA : Zunit a ((1, i) :: ur) i v (Zsigma a ur i i ((1, i) :: v)
      (Zsigma' a ur i i ((1, i) :: v)
        ((Zdot a ((-1, i) :: (1, i) :: ur) i v ^ m) (Zlcounit a ((1, i) :: ur) i v f)))) =
      -∑ s ∈ Finset.range m,
        (∑ g ∈ Finset.range (h i (wordAct (act α) ((1, i) :: v) a) + 1).toNat,
            (Zdot a ur i v ^ (m + (h i (wordAct (act α) ((1, i) :: v) a) + 1).toNat - 2 - g))
              (ZccwBub h c a ur i g ((1, i) :: v) f) +
          ∑ s' ∈ Finset.range (m - 1 - s),
            (Zdot a ur i v ^ (s + s'))
              (ZbubCCW a ur i (m - 2 - (s + s')) ((1, i) :: v) f)) := by
    rw [Zunit_Zsigma, swU_sigma'_dots_0, Zsigma'_Zlcounit, Zdots_Zcross', map_sub, map_sub,
      Zcross_Zcross_self hQ₀, map_zero, zero_sub, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    rw [P_Zlcounit a _ _ _ _ _ (by simp), ← sw_dots_dots_0, ← swU_lcounit_dots_0,
      Zunit_Zcross_Zdots_Zlcounit]
    congr 1
    · refine Finset.sum_congr rfl fun g hg => ?_
      rw [Finset.mem_range] at hg
      rw [swU_ccwBub_dots_0, pow_apply_pow]
      congr 2
      omega
    · refine Finset.sum_congr rfl fun s' hs' => ?_
      rw [Finset.mem_range] at hs'
      rw [swU_bubCCW_dots_0, pow_apply_pow]
      congr 2
      · omega
      · congr 1
        omega
  rw [hA, sub_neg_eq_add]
  congr 1
  refine Finset.sum_congr rfl fun f₁ hf₁ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun f₂ hf₂ => ?_
  rw [Finset.mem_range] at hf₁ hf₂
  rw [← sw_dots_unit_0, Zunit_Zcounit, P_ZccwBub a _ _ _ _ _ _ (by simp), sw_dots_dots_1,
    swU_dots_lcounit_0, swU_lunit_dots_0, Zlunit_Zlcounit, swU_ccwBub_dots_0,
    ZccwBub_P a _ _ _ _ _ _ (by simp), swU_ccwBub_dots_0, pow_apply_pow, pow_apply_pow]
  congr 2
  omega

/-- **Bubble slide**, same colour, counterclockwise: a counterclockwise bubble of colour `i`
with `m` dots on the right of a strand `E_i` is a combination of dots on the strand and
counterclockwise bubbles, real or fake, on its left. With `d = ⟨h_i, μ'⟩` for the region `μ'` on
the left of the strand and `K = m + d`, it is `∑_{g < K} (K - g) ([g]⁻ E_i) ; x^(K - 1 - g)`,
and zero if `K ≤ 0`. -/
theorem ZbubCCW_right_eq_sum [HasCoreRel α Q R] [HasLeftRel α h Q c R] {i : I}
    (hQ₀ : Q i i = 0) (a : X) (ur : List (Letter I)) (v : List (Letter I)) (m : ℕ)
    (f : UFam k α R a) :
    ZbubCCW a ((1, i) :: ur) i m v f =
      ∑ g ∈ Finset.range ((m : ℤ) + h i (wordAct (act α) ((1, i) :: v) a)).toNat,
        (((m : ℤ) + h i (wordAct (act α) ((1, i) :: v) a)).toNat - g) •
          (Zdot a ur i v ^ (((m : ℤ) + h i (wordAct (act α) ((1, i) :: v) a)).toNat - 1 - g))
            (ZccwBub h c a ur i g ((1, i) :: v) f) := by
  rw [ZbubCCW_right_eq_sum_aux hQ₀, sum_range_sum_range_sub_eq_smul, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range,
    sum_range_sum_range_pred_sub_add m (fun e => (Zdot a ur i v ^ e)
      (ZbubCCW a ur i (m - 2 - e) ((1, i) :: v) f)), ← add_assoc]
  have H0 : ∀ e b : ℕ, (b : ℤ) < -h i (wordAct (act α) ((1, i) :: v) a) - 1 →
      (Zdot a ur i v ^ e) (ZbubCCW a ur i b ((1, i) :: v) f) = 0 := fun e b hb => by
    rw [ZbubCCW_of_lt a _ i _ hb, map_zero]
  have H1 : ∀ e b n : ℕ, (b : ℤ) = -h i (wordAct (act α) ((1, i) :: v) a) - 1 + n →
      (Zdot a ur i v ^ e) (ZbubCCW a ur i b ((1, i) :: v) f) =
        (Zdot a ur i v ^ e) (ZccwBub h c a ur i n ((1, i) :: v) f) := fun e b n hb => by
    rw [ZccwBub_of_nonneg a _ i n _ (by omega)]
    congr 3
    omega
  have key := sum_bubbleSlide_eq (-h i (wordAct (act α) ((1, i) :: v) a)) m
    (fun e g => (Zdot a ur i v ^ e) (ZccwBub h c a ur i g ((1, i) :: v) f))
    (fun e b => (Zdot a ur i v ^ e) (ZbubCCW a ur i b ((1, i) :: v) f)) H0 H1
  rw [neg_neg, sub_neg_eq_add, sub_neg_eq_add,
    add_comm (1 : ℤ) (h i (wordAct (act α) ((1, i) :: v) a))] at key
  exact key

open Finset in
/-- The sum `∑_{g ≤ N} x^(N - g) (c g)` in terms of the sum with one term less. -/
theorem sum_range_succ_pow_apply {M : Type*} [AddCommGroup M] [Module k M]
    (x : Module.End k M) (c : ℕ → M) (N : ℕ) :
    ∑ g ∈ range (N + 1), (x ^ (N - g)) (c g) =
      x (∑ g ∈ range N, (x ^ (N - 1 - g)) (c g)) + c N := by
  rw [sum_range_succ, Nat.sub_self, pow_zero, Module.End.one_apply, map_sum]
  congr 1
  refine sum_congr rfl fun g hg => ?_
  rw [mem_range] at hg
  rw [show N - g = (N - 1 - g) + 1 by omega, pow_succ', Module.End.mul_apply]

open Finset in
/-- The sum `∑_{g ≤ N} (N + 1 - g) x^(N - g) (c g)` in terms of the sum with one term less. -/
theorem sum_range_succ_smul_pow_apply {M : Type*} [AddCommGroup M] [Module k M]
    (x : Module.End k M) (c : ℕ → M) (N : ℕ) :
    ∑ g ∈ range (N + 1), (N + 1 - g) • (x ^ (N - g)) (c g) =
      x (∑ g ∈ range N, (N - g) • (x ^ (N - 1 - g)) (c g)) +
        ∑ g ∈ range (N + 1), (x ^ (N - g)) (c g) := by
  rw [sum_range_succ, sum_range_succ (fun g => (x ^ (N - g)) (c g)), map_sum, ← add_assoc,
    ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun g hg => ?_
    rw [mem_range] at hg
    have e1 : (x ^ (N - g)) (c g) = x ((x ^ (N - 1 - g)) (c g)) := by
      rw [← Module.End.mul_apply, ← pow_succ']
      congr 2
      omega
    rw [map_nsmul, ← e1, ← succ_nsmul]
    congr 1
    omega
  · simp

open Finset in
/-- The second difference of the sums of a bubble slide through a strand of the same colour:
if `S K = ∑_{g < K} (K - g) x^(K - 1 - g) (c g)`, then
`S (K + 1) - 2 x (S K) + x² (S (K - 1)) = c K`. -/
theorem sum_bubbleSlide_second_diff {M : Type*} [AddCommGroup M] [Module k M]
    (x : Module.End k M) (c : ℕ → M) (K : ℕ) :
    ∑ g ∈ range (K + 1), (K + 1 - g) • (x ^ (K + 1 - 1 - g)) (c g) -
        2 • x (∑ g ∈ range K, (K - g) • (x ^ (K - 1 - g)) (c g)) +
        (x ^ 2) (∑ g ∈ range (K - 1), (K - 1 - g) • (x ^ (K - 1 - 1 - g)) (c g)) = c K := by
  rcases K with _ | N
  · simp
  · simp only [Nat.add_sub_cancel]
    have hA1 := sum_range_succ_smul_pow_apply x c (N + 1)
    have hB := sum_range_succ_pow_apply x c (N + 1)
    have hA0 := sum_range_succ_smul_pow_apply x c N
    simp only [Nat.add_sub_cancel] at hA1 hB
    rw [hA1, hB, hA0]
    simp only [map_add, pow_two, Module.End.mul_apply]
    abel

/-- **Bubble slide**, same colour, clockwise, from the right to the left: a clockwise bubble of
colour `i` with `m` dots on the right of a strand `E_i` is
`[m + 2] - 2 x [m + 1] + x² [m]` in the clockwise bubbles `[b]` with `b` dots on its left. -/
theorem ZbubCW_right_eq [HasCoreRel α Q R] [HasLeftRel α h Q c R] {i : I}
    (hQ₀ : Q i i = 0) (a : X) (ur : List (Letter I)) (v : List (Letter I)) (m : ℕ)
    (f : UFam k α R a) :
    ZbubCW a ((1, i) :: ur) i m v f =
      ZbubCW a ur i (m + 2) ((1, i) :: v) f -
          2 • Zdot a ur i v (ZbubCW a ur i (m + 1) ((1, i) :: v) f) +
        (Zdot a ur i v ^ 2) (ZbubCW a ur i m ((1, i) :: v) f) := by
  rw [ZbubCW_left_eq_sum hQ₀, ZbubCW_left_eq_sum hQ₀, ZbubCW_left_eq_sum hQ₀]
  rcases lt_or_ge ((m : ℤ) - h i (wordAct (act α) v a)) (-1) with hk | hk
  · have e0 : ((m : ℤ) - h i (wordAct (act α) v a)).toNat = 0 := by omega
    have e1 : (((m + 1 : ℕ) : ℤ) - h i (wordAct (act α) v a)).toNat = 0 := by omega
    have e2 : (((m + 2 : ℕ) : ℤ) - h i (wordAct (act α) v a)).toNat = 0 := by omega
    rw [e0, e1, e2, Finset.range_zero, Finset.sum_empty, map_zero, map_zero, smul_zero,
      sub_zero, add_zero]
    exact ZbubCW_of_lt a _ i v (by omega) f
  · obtain ⟨K, hK⟩ : ∃ K : ℕ, (m : ℤ) - h i (wordAct (act α) v a) = (K : ℤ) - 1 :=
      ⟨((m : ℤ) - h i (wordAct (act α) v a) + 1).toNat, by omega⟩
    have e0 : ((m : ℤ) - h i (wordAct (act α) v a)).toNat = K - 1 := by omega
    have e1 : (((m + 1 : ℕ) : ℤ) - h i (wordAct (act α) v a)).toNat = K := by omega
    have e2 : (((m + 2 : ℕ) : ℤ) - h i (wordAct (act α) v a)).toNat = K + 1 := by omega
    rw [e0, e1, e2, sum_bubbleSlide_second_diff (Zdot a ur i v)
      (fun g => ZcwBub h c a ((1, i) :: ur) i g v f) K, ZcwBub_of_nonneg a _ i K v (by omega)]
    congr 2
    omega

/-- **Bubble slide**, same colour, counterclockwise, from the left to the right: a
counterclockwise bubble of colour `i` with `m` dots on the left of a strand `E_i` is
`[m + 2] - 2 x [m + 1] + x² [m]` in the counterclockwise bubbles `[b]` with `b` dots on its
right. -/
theorem ZbubCCW_left_eq [HasCoreRel α Q R] [HasLeftRel α h Q c R] {i : I}
    (hQ₀ : Q i i = 0) (a : X) (ur : List (Letter I)) (v : List (Letter I)) (m : ℕ)
    (f : UFam k α R a) :
    ZbubCCW a ur i m ((1, i) :: v) f =
      ZbubCCW a ((1, i) :: ur) i (m + 2) v f -
          2 • Zdot a ur i v (ZbubCCW a ((1, i) :: ur) i (m + 1) v f) +
        (Zdot a ur i v ^ 2) (ZbubCCW a ((1, i) :: ur) i m v f) := by
  rw [ZbubCCW_right_eq_sum hQ₀, ZbubCCW_right_eq_sum hQ₀, ZbubCCW_right_eq_sum hQ₀]
  rcases lt_or_ge ((m : ℤ) + h i (wordAct (act α) ((1, i) :: v) a)) (-1) with hk | hk
  · have e0 : ((m : ℤ) + h i (wordAct (act α) ((1, i) :: v) a)).toNat = 0 := by omega
    have e1 : (((m + 1 : ℕ) : ℤ) + h i (wordAct (act α) ((1, i) :: v) a)).toNat = 0 := by
      omega
    have e2 : (((m + 2 : ℕ) : ℤ) + h i (wordAct (act α) ((1, i) :: v) a)).toNat = 0 := by
      omega
    rw [e0, e1, e2, Finset.range_zero, Finset.sum_empty, map_zero, map_zero, smul_zero,
      sub_zero, add_zero]
    exact ZbubCCW_of_lt a _ i _ (by omega) f
  · obtain ⟨K, hK⟩ : ∃ K : ℕ,
        (m : ℤ) + h i (wordAct (act α) ((1, i) :: v) a) = (K : ℤ) - 1 :=
      ⟨((m : ℤ) + h i (wordAct (act α) ((1, i) :: v) a) + 1).toNat, by omega⟩
    have e0 : ((m : ℤ) + h i (wordAct (act α) ((1, i) :: v) a)).toNat = K - 1 := by omega
    have e1 : (((m + 1 : ℕ) : ℤ) + h i (wordAct (act α) ((1, i) :: v) a)).toNat = K := by
      omega
    have e2 : (((m + 2 : ℕ) : ℤ) + h i (wordAct (act α) ((1, i) :: v) a)).toNat = K + 1 := by
      omega
    rw [e0, e1, e2, sum_bubbleSlide_second_diff (Zdot a ur i v)
      (fun g => ZccwBub h c a ur i g ((1, i) :: v) f) K,
      ZccwBub_of_nonneg a _ i K _ (by omega)]
    congr 2
    omega

end KacMoody
