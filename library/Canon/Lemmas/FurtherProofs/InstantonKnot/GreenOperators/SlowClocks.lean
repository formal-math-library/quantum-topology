/-
Operators with slow terms and a clock.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SlowTerms

/-!
# Slow terms and clocks

Operators over a line with a further equation, a clock, stay invertible if large terms are added
which move slowly and live off the support of the clock. The bounds do not depend on these terms.

## Main definition

* `FurtherProofs.InstantonKnot.clockOperator R b c`: the operator `1 + b R` with the clock `c R`.

## Main results

* `FurtherProofs.InstantonKnot.timeGreen_eq_comp`: Green operators of a part.
* `FurtherProofs.InstantonKnot.IsSlowTerm.norm_timeDeriv_le`: bounds of solutions.
* `FurtherProofs.InstantonKnot.IsSlowTerm.isInvertible_coprod`: operators with clocks and further
  unknowns.
-/

open scoped Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter MeasureTheory
open FloerAnalysis (fibreMul coeFn_fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- Operators near invertible ones are invertible. -/
theorem isInvertible_of_norm_sub_le {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S T : X →L[ℝ] Z} {C ε : ℝ}
    (hT : T.IsInvertible) (hC : ∀ x, ‖x‖ ≤ C * ‖T x‖) (hC0 : 0 ≤ C)
    (hS : ∀ x, ‖S x - T x‖ ≤ ε * ‖x‖) (hε : 2 * (C * ε) ≤ 1) :
    S.IsInvertible ∧ ∀ x, ‖x‖ ≤ 2 * C * ‖S x‖ := by
  have h1 {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (x : X) : ‖x‖ ≤ 2 * C * ‖(T + z • (S - T)) x‖ := by
    have h2 : ‖T x‖ ≤ ‖(T + z • (S - T)) x‖ + ε * ‖x‖ := by
      have h3 : T x = (T + z • (S - T)) x - z • (S x - T x) := by simp
      refine (congrArg norm h3).trans_le ((norm_sub_le _ _).trans (add_le_add_right ?_ _))
      rw [norm_smul, Real.norm_of_nonneg hz.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz.2).trans (hS x)
    have h3 := (hC x).trans (mul_le_mul_of_nonneg_left h2 hC0)
    have h4 := mul_le_mul_of_nonneg_right hε (norm_nonneg x)
    linarith
  have h2 := MonopoleFloer.isInvertible_add_smul (S := T) (P := S - T) (T := ⊤) (C := 1) (z := 1) hT
    (fun x => by
      rw [Submodule.top_coe, image_univ, hT.surjective.range_eq, closure_univ]
      trivial) (fun z hz x _ => ?_) (by simp)
  · rw [one_smul, add_sub_cancel] at h2
    refine ⟨h2, fun x => ?_⟩
    simpa using h1 (right_mem_Icc.2 zero_le_one) x
  · have h3 := h1 hz x
    rw [one_mul]
    rcases le_or_gt ε 0 with h4 | h4
    · exact ((hS x).trans (mul_nonpos_of_nonpos_of_nonneg h4 (norm_nonneg x))).trans (norm_nonneg _)
    · refine (hS x).trans ((mul_le_mul_of_nonneg_left h3 h4.le).trans ?_)
      have h5 := mul_le_mul_of_nonneg_right hε (norm_nonneg ((T + z • (S - T)) x))
      linarith

variable {H H' F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Green operators of a part** `H'` of the values. -/
theorem timeGreen_eq_comp {G : H →L[ℝ] H} {G' : H' →L[ℝ] H'} (hG : G.toLinearMap.IsSymmetric)
    (hG' : G'.toLinearMap.IsSymmetric) {J : H' →L[ℝ] H} {P : H →L[ℝ] H'} (hP : ∀ x, P (J x) = x)
    (h : ∀ x, G x = J (G' (P x))) (x : SquarePaths H) :
    timeGreen G x = J.compLpL 2 volume (timeGreen G' (P.compLpL 2 volume x)) := by
  have h3 (z : SquarePaths H) :
      G.compLpL 2 volume z = J.compLpL 2 volume (G'.compLpL 2 volume (P.compLpL 2 volume z)) := by
    refine Lp.ext ?_
    filter_upwards [G.coeFn_compLpL (p := 2) z, J.coeFn_compLpL (p := 2)
        (G'.compLpL 2 volume (P.compLpL 2 volume z)),
      G'.coeFn_compLpL (p := 2) (P.compLpL 2 volume z), P.coeFn_compLpL (p := 2) z]
      with t h4 h5 h6 h7
    rw [h4, h5, h6, h7, h]
  have h4 (z : SquarePaths H') : P.compLpL 2 volume (J.compLpL 2 volume z) = z := by
    refine Lp.ext ?_
    filter_upwards [P.coeFn_compLpL (p := 2) (J.compLpL 2 volume z), J.coeFn_compLpL (p := 2) z]
      with t h5 h6
    rw [h5, h6, hP]
  have h1 := (isTimeDeriv_timeGreen hG' (P.compLpL 2 volume x)).compLpL J
  have h2 : G.compLpL 2 volume (x - J.compLpL 2 volume (P.compLpL 2 volume x) +
      J.compLpL 2 volume (staticInverse G' (P.compLpL 2 volume x))) =
        J.compLpL 2 volume (timeGreen G' (P.compLpL 2 volume x)) := by
    rw [h3, map_add, map_sub, h4, h4, sub_self, zero_add, timeGreen_apply hG']
  rw [← h1.timeGreen_eq hG h2]
  congr 1
  rw [map_sub]
  abel

/-- **The operator `1 + b R` with the clock** `c R` as a further equation. -/
def clockOperator (R : SquarePaths H →L[ℝ] SquarePaths H) (b : ℝ →ᵇ H →L[ℝ] H)
    (c : SquarePaths H →L[ℝ] F) : SquarePaths H →L[ℝ] SquarePaths H × F :=
  (greenOperator R b).prod (c ∘L R)

variable {G : H →L[ℝ] H} {G' : H' →L[ℝ] H'} {J : H' →L[ℝ] H} {P : H →L[ℝ] H'}
  {b : ℝ →ᵇ H →L[ℝ] H} {b' : ℝ →ᵇ H' →L[ℝ] H'} {c : SquarePaths H' →L[ℝ] F} {A ε : ℝ}

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  {N : U →L[ℝ] SquarePaths H' × F}

omit [CompleteSpace H] in
/-- Operators with clocks and further unknowns for values in a larger space. -/
private theorem isInvertible_coprod_comp (hA : 1 ≤ A) (hε : 0 ≤ ε) (hAε : 2 * A ^ 2 * ε ≤ 1)
    (hG' : G'.toLinearMap.IsSymmetric) (hG'A : ‖G'‖ ≤ A) (hP : ∀ x, P (J x) = x) (hP1 : ‖P‖ ≤ 1)
    (hJ1 : ‖J‖ ≤ 1) (hb : ∀ t, ‖b t‖ ≤ A) (hb' : ∀ t x, ‖P (b t (J x)) - b' t x‖ ≤ ε * ‖x‖)
    (hN : ‖N‖ ≤ A) (hT : ((clockOperator (timeGreen G') b' c).coprod N).IsInvertible)
    (hTA : ∀ x, ‖x‖ ≤ A * ‖(clockOperator (timeGreen G') b' c).coprod N x‖) :
    let R := J.compLpL 2 volume ∘L timeGreen G' ∘L P.compLpL 2 volume
    let T := (clockOperator R b (c ∘L P.compLpL 2 volume)).coprod
      ((J.compLpL 2 volume).prodMap (.id ℝ F) ∘L N)
    T.IsInvertible ∧ ∀ x, ‖x‖ ≤ 5 * A ^ 3 * ‖T x‖ := by
  intro R T
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hPJ (z : SquarePaths H') : P.compLpL 2 volume (J.compLpL 2 volume z) = z := by
    refine Lp.ext ?_
    filter_upwards [P.coeFn_compLpL (p := 2) (J.compLpL 2 volume z), J.coeFn_compLpL (p := 2) z]
      with t h5 h6
    rw [h5, h6, hP]
  have hR (x : SquarePaths H') : ‖timeGreen G' x‖ ≤ A * ‖x‖ :=
    (norm_timeGreen_apply_le hG' x).trans (mul_le_mul_of_nonneg_right hG'A (norm_nonneg _))
  have hPn (x : SquarePaths H) : ‖P.compLpL 2 volume x‖ ≤ ‖x‖ := by
    simpa using (P.compLpL 2 volume).le_of_opNorm_le ((P.norm_compLpL_le).trans hP1) x
  have hJn (x : SquarePaths H') : ‖J.compLpL 2 volume x‖ ≤ ‖x‖ := by
    simpa using (J.compLpL 2 volume).le_of_opNorm_le ((J.norm_compLpL_le).trans hJ1) x
  let B : SquarePaths H' →L[ℝ] SquarePaths H :=
    fibreMul volume 2 b ∘L J.compLpL 2 volume ∘L timeGreen G'
  let S : SquarePaths H' × U →L[ℝ] SquarePaths H' × F :=
    ((.id ℝ (SquarePaths H') + P.compLpL 2 volume ∘L B).prod (c ∘L timeGreen G')).coprod N
  have hS (x : SquarePaths H' × U) :
      ‖S x - (clockOperator (timeGreen G') b' c).coprod N x‖ ≤ ε * A * ‖x‖ := by
    have h1 : S x - (clockOperator (timeGreen G') b' c).coprod N x = (P.compLpL 2 volume
        (fibreMul volume 2 b (J.compLpL 2 volume (timeGreen G' x.1))) -
          fibreMul volume 2 b' (timeGreen G' x.1), 0) := by
      refine (add_sub_add_right_eq_sub _ _ _).trans (Prod.ext ?_ (sub_self _))
      exact add_sub_add_left_eq_sub _ _ _
    rw [h1, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), mul_assoc]
    refine le_trans (Lp.norm_le_mul_norm_of_ae_le_mul ?_) (mul_le_mul_of_nonneg_left ((hR x.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le x) hA0)) hε)
    set u := timeGreen G' x.1
    filter_upwards [Lp.coeFn_sub (P.compLpL 2 volume (fibreMul volume 2 b (J.compLpL 2 volume u)))
      (fibreMul volume 2 b' u), P.coeFn_compLpL (p := 2) (fibreMul volume 2 b
      (J.compLpL 2 volume u)), coeFn_fibreMul b (J.compLpL 2 volume u), J.coeFn_compLpL (p := 2) u,
      coeFn_fibreMul b' u] with t h2 h3 h4 h5 h6
    rw [h2, Pi.sub_apply, h3, h4, h5, h6]
    exact hb' t (u t)
  obtain ⟨hS1, hS2⟩ := isInvertible_of_norm_sub_le hT hTA hA0 hS (by linarith)
  have hT1 (y : SquarePaths H × U) :
      (T y).1 = y.1 + B (P.compLpL 2 volume y.1) + J.compLpL 2 volume (N y.2).1 := rfl
  have hTS (y : SquarePaths H × U) :
      S (P.compLpL 2 volume y.1, y.2) = (P.compLpL 2 volume (T y).1, (T y).2) := by
    refine Prod.ext ?_ (congrArg (c · + (N y.2).2) (hPJ _).symm)
    rw [hT1, map_add, map_add, hPJ]
    rfl
  let Q : SquarePaths H × F →L[ℝ] SquarePaths H' × U :=
    S.inverse ∘L (P.compLpL 2 volume).prodMap (.id ℝ F)
  refine ⟨.of_inverse (g := (.fst ℝ _ _ - B ∘L .fst ℝ _ _ ∘L Q -
    J.compLpL 2 volume ∘L .fst ℝ _ _ ∘L N ∘L .snd ℝ _ _ ∘L Q).prod (.snd ℝ _ _ ∘L Q))
    ?_ ?_, fun y => ?_⟩
  · refine ContinuousLinearMap.ext fun z => ?_
    set x := Q z with hx
    have h1 : S x = (P.compLpL 2 volume z.1, z.2) := hS1.self_apply_inverse _
    have h2 : P.compLpL 2 volume (z.1 - B x.1 - J.compLpL 2 volume (N x.2).1) = x.1 := by
      rw [map_sub, map_sub, hPJ, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
      exact (congrArg Prod.fst h1).symm.trans (add_right_comm _ _ _)
    change T (z.1 - B x.1 - J.compLpL 2 volume (N x.2).1, x.2) = z
    refine Prod.ext ?_ ?_
    · rw [hT1, h2]
      change z.1 - B x.1 - J.compLpL 2 volume (N x.2).1 + B x.1 + J.compLpL 2 volume (N x.2).1 = z.1
      rw [sub_right_comm, sub_add_cancel, sub_add_cancel]
    · have h3 := congrArg Prod.snd (hTS (z.1 - B x.1 - J.compLpL 2 volume (N x.2).1, x.2))
      rw [h2, h1] at h3
      exact h3.symm
  · refine ContinuousLinearMap.ext fun y => ?_
    have h1 : Q (T y) = (P.compLpL 2 volume y.1, y.2) :=
      (congrArg S.inverse (hTS y).symm).trans (hS1.inverse_apply_self _)
    change ((T y).1 - B (Q (T y)).1 - J.compLpL 2 volume (N (Q (T y)).2).1, (Q (T y)).2) = y
    rw [h1, hT1]
    refine Prod.ext ?_ rfl
    change y.1 + B (P.compLpL 2 volume y.1) + J.compLpL 2 volume (N y.2).1 -
      B (P.compLpL 2 volume y.1) - J.compLpL 2 volume (N y.2).1 = y.1
    abel
  · have h1 : ‖(P.compLpL 2 volume y.1, y.2)‖ ≤ 2 * A * ‖T y‖ := by
      refine (hS2 _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hTS]
      exact max_le_max (hPn _) le_rfl
    have h2 : ‖B (P.compLpL 2 volume y.1)‖ ≤ A * (A * (2 * A * ‖T y‖)) :=
      (norm_fibreMul_le hb _).trans (mul_le_mul_of_nonneg_left ((hJn _).trans ((hR _).trans
        (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans h1) hA0))) hA0)
    have h0 : ‖y.2‖ ≤ 2 * A * ‖T y‖ := (norm_snd_le (P.compLpL 2 volume y.1, y.2)).trans h1
    have h3 : ‖J.compLpL 2 volume (N y.2).1‖ ≤ A * (2 * A * ‖T y‖) := (hJn _).trans
      ((norm_fst_le _).trans (N.le_of_opNorm_le_of_le hN h0))
    have h4 : y.1 = (T y).1 - B (P.compLpL 2 volume y.1) - J.compLpL 2 volume (N y.2).1 := by
      rw [hT1]
      abel
    have h5 : ‖y.1‖ ≤ ‖T y‖ + A * (A * (2 * A * ‖T y‖)) + A * (2 * A * ‖T y‖) := by
      refine (congrArg norm h4).trans_le ((norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (norm_fst_le _) h2)) h3))
    have h6 (n : ℕ) (hn : n ≤ 3) : A ^ n * ‖T y‖ ≤ A ^ 3 * ‖T y‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA hn) (norm_nonneg _)
    have h7 := h6 0 (by norm_num)
    have h8 := h6 1 (by norm_num)
    have h9 := h6 2 (by norm_num)
    have h10 : 0 ≤ A ^ 3 * ‖T y‖ := by positivity
    exact max_le (h5.trans (by linarith)) (h0.trans (by linarith))

omit [CompleteSpace H'] in
/-- **Solutions with slow terms**, in both directions of the time: their derivatives in the time are
bounded, and they are small off the part `H'` of the values. -/
theorem IsSlowTerm.norm_timeDeriv_le {C : ℝ} {w w' : ℝ →ᵇ H →L[ℝ] H}
    (hw : IsSlowTerm G (J ∘L G' ∘L P) C ε w w') (hG : G.toLinearMap.IsSymmetric) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (hA : 0 ≤ A) (hP : ∀ x, P (J x) = x) (hP1 : ‖P‖ ≤ 1) (hJ1 : ‖J‖ ≤ 1)
    (hb : ∀ t, ‖b t‖ ≤ A) {u u' y : SquarePaths H} (hu : IsTimeDeriv u u')
    (hy : G.compLpL 2 volume y = u) {σ : ℝ} (hσ : σ * σ = 1) :
    let f := σ • u' + (y + fibreMul volume 2 (w + b) u)
    ‖u'‖ ≤ ‖f‖ + (A + C) * ‖u‖ ∧ ‖u - J.compLpL 2 volume (P.compLpL 2 volume u)‖ ≤
      ε * (2 * (2 + 2 * A + C)) * (‖f‖ + ‖u‖) := by
  intro f
  have h2 := hw.norm_sq_add_le hG hu hy hσ
  have h3 := hw.norm_sub_compLpL_le hG hC hε hu hy hσ
  have h4 : ‖σ • u' + (y + fibreMul volume 2 w u)‖ ≤ ‖f‖ + A * ‖u‖ := by
    have h5 : σ • u' + (y + fibreMul volume 2 w u) = f - fibreMul volume 2 b u := by
      have h6 : fibreMul volume 2 (w + b) u = fibreMul volume 2 w u + fibreMul volume 2 b u := by
        rw [map_add, add_apply]
      simp only [f, h6]
      abel
    exact (congrArg norm h5).trans_le ((_root_.norm_sub_le _ _).trans
      (add_le_add_right (norm_fibreMul_le hb u) _))
  have hf := norm_nonneg f
  have hu0 := norm_nonneg u
  refine ⟨?_, ?_⟩
  · have h5 : ‖u'‖ ≤ ‖σ • u' + (y + fibreMul volume 2 w u)‖ + C * ‖u‖ := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      have h6 : 0 ≤ ‖σ • u' + (y + fibreMul volume 2 w u)‖ * (C * ‖u‖) := by positivity
      nlinarith [sq_nonneg ‖y + fibreMul volume 2 w u‖, sq_nonneg (C * ‖u‖)]
    linarith
  · set z := y + fibreMul volume 2 w u
    set v := (J ∘L G' ∘L P).compLpL 2 volume z
    have h5 : J.compLpL 2 volume (P.compLpL 2 volume v) = v := by
      refine Lp.ext ?_
      filter_upwards [J.coeFn_compLpL (p := 2) (P.compLpL 2 volume v), P.coeFn_compLpL (p := 2) v,
        (J ∘L G' ∘L P).coeFn_compLpL (p := 2) z] with t h5 h6 h7
      rw [h5, h6, h7]
      exact congrArg J (hP _)
    have h6 : ‖J.compLpL 2 volume (P.compLpL 2 volume (u - v))‖ ≤ ‖u - v‖ := by
      have h7 := (J.compLpL 2 volume).le_of_opNorm_le (J.norm_compLpL_le.trans hJ1)
        (P.compLpL 2 volume (u - v))
      have h8 := (P.compLpL 2 volume).le_of_opNorm_le (P.norm_compLpL_le.trans hP1) (u - v)
      linarith
    have h7 : u - J.compLpL 2 volume (P.compLpL 2 volume u) =
        (u - v) - J.compLpL 2 volume (P.compLpL 2 volume (u - v)) := by
      rw [map_sub, map_sub, h5]
      abel
    rw [h7]
    refine (_root_.norm_sub_le _ _).trans ((add_le_add h3 (h6.trans h3)).trans ?_)
    have h8 : 2 * ‖σ • u' + z‖ + C * ‖u‖ ≤ (2 + 2 * A + C) * (‖f‖ + ‖u‖) := by
      have h9 : 0 ≤ (2 * A + C) * ‖f‖ := by positivity
      linarith
    have h9 := mul_le_mul_of_nonneg_left h8 hε
    linarith

/-- **Operators with clocks, further unknowns and slow terms** are invertible, and their solutions
have bounds which do not depend on the slow terms. -/
theorem IsSlowTerm.isInvertible_coprod {C : ℝ} {w w' : ℝ →ᵇ H →L[ℝ] H}
    (hw : ∀ τ ∈ Icc (0 : ℝ) 1, IsSlowTerm G (J ∘L G' ∘L P) C ε (τ • w) (τ • w'))
    (hG : G.toLinearMap.IsSymmetric) (hG' : G'.toLinearMap.IsSymmetric)
    (hJP : (J ∘L G' ∘L P).toLinearMap.IsSymmetric) (hA : 1 ≤ A) (hε : 0 ≤ ε)
    (hAε : 60 * A ^ 6 * ε ≤ 1) (hC : 0 ≤ C) (hCA : C ≤ A) (hG'A : ‖G'‖ ≤ A)
    (hP : ∀ x, P (J x) = x) (hP1 : ‖P‖ ≤ 1) (hJ1 : ‖J‖ ≤ 1) (hc : ‖c‖ ≤ A) (hb : ∀ t, ‖b t‖ ≤ A)
    (hb' : ∀ t x, ‖P (b t (J x)) - b' t x‖ ≤ ε * ‖x‖) (hN : ‖N‖ ≤ A)
    (hT : ((clockOperator (timeGreen G') b' c).coprod N).IsInvertible)
    (hTA : ∀ x, ‖x‖ ≤ A * ‖(clockOperator (timeGreen G') b' c).coprod N x‖) :
    let T := (clockOperator (timeGreen G) (w + b) (c ∘L P.compLpL 2 volume)).coprod
      ((J.compLpL 2 volume).prodMap (.id ℝ F) ∘L N)
    T.IsInvertible ∧ ∀ x, ‖timeGreen G x.1‖ ≤ 20 * A ^ 4 * ‖T x‖ := by
  intro T
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hA1 (n : ℕ) (hn : n ≤ 6) : A ^ n * ε ≤ 1 / 60 := by
    have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA hn) hε
    linarith
  have hεC : 2 * (ε * C) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hCA hε
    have h2 := hA1 1 (by norm_num)
    linarith
  obtain ⟨h1, h2⟩ := isInvertible_coprod_comp hA hε (by linarith [hA1 2 (by norm_num)]) hG'
    hG'A hP hP1 hJ1 hb hb' hN hT hTA
  have h3 := isInvertible_of_isSlowTerm hG hJP hC hε hεC hw
  have h4 := (one_smul ℝ w ▸ one_smul ℝ w' ▸ hw 1 (by simp) :
    IsSlowTerm G (J ∘L G' ∘L P) C ε w w').norm_sub_timeGreen_le hG hJP hC hε hεC
  set D := greenOperator (timeGreen G) w
  set R' := J.compLpL 2 volume ∘L timeGreen G' ∘L P.compLpL 2 volume
  have h5 : timeGreen (J ∘L G' ∘L P) = R' :=
    ContinuousLinearMap.ext (timeGreen_eq_comp hJP hG' hP fun _ => rfl)
  have h6 : ‖J ∘L G' ∘L P‖ ≤ A := by
    refine (J.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) hJ1).trans ?_)
    exact (G'.opNorm_comp_le _).trans ((mul_le_of_le_one_right (norm_nonneg _) hP1).trans hG'A)
  have h7 (x : SquarePaths H) : ‖timeGreen G x - R' (D x)‖ ≤ 6 * A ^ 2 * ε * ‖D x‖ := by
    rw [← h5]
    refine (h4 x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h8 := mul_le_mul hCA h6 (norm_nonneg _) hA0
    have h9 := one_le_pow₀ hA (n := 2)
    have h10 := mul_le_mul_of_nonneg_left (show 4 + 2 * C * ‖J ∘L G' ∘L P‖ ≤ 6 * A ^ 2 by
      linarith) hε
    linarith
  have hPn (x : SquarePaths H) : ‖P.compLpL 2 volume x‖ ≤ ‖x‖ := by
    simpa using (P.compLpL 2 volume).le_of_opNorm_le ((P.norm_compLpL_le).trans hP1) x
  have h8 (x : SquarePaths H) :
      ‖clockOperator (timeGreen G) (w + b) (c ∘L P.compLpL 2 volume) x -
        clockOperator R' b (c ∘L P.compLpL 2 volume) (D x)‖ ≤ 6 * A ^ 3 * ε * ‖D x‖ := by
    have h9 : clockOperator (timeGreen G) (w + b) (c ∘L P.compLpL 2 volume) x -
        clockOperator R' b (c ∘L P.compLpL 2 volume) (D x) =
          (fibreMul volume 2 b (timeGreen G x - R' (D x)),
            c (P.compLpL 2 volume (timeGreen G x - R' (D x)))) := by
      have h10 : fibreMul volume 2 (w + b) (timeGreen G x) =
          fibreMul volume 2 w (timeGreen G x) + fibreMul volume 2 b (timeGreen G x) := by
        rw [map_add, add_apply]
      refine Prod.ext ?_ ?_
      · change x + fibreMul volume 2 (w + b) (timeGreen G x) -
          (x + fibreMul volume 2 w (timeGreen G x) + fibreMul volume 2 b (R' (D x))) =
            fibreMul volume 2 b (timeGreen G x - R' (D x))
        rw [h10, map_sub (fibreMul volume 2 b)]
        abel
      · exact ((congrArg c (map_sub (P.compLpL 2 volume) _ _)).trans (map_sub c _ _)).symm
    rw [h9]
    have h10 := mul_le_mul_of_nonneg_left (h7 x) hA0
    refine (max_le ((norm_fibreMul_le hb _).trans h10) ((c.le_opNorm _).trans ((mul_le_mul hc
      (hPn _) (norm_nonneg _) hA0).trans h10))).trans_eq (by ring)
  obtain ⟨h9, h10⟩ := isInvertible_of_norm_sub_le (S := T ∘L D.inverse.prodMap (.id ℝ U))
    (ε := 6 * A ^ 3 * ε) h1 h2 (by positivity) (fun y => by
      have h9 := h8 (D.inverse y.1)
      rw [h3.self_apply_inverse] at h9
      refine (congrArg norm (add_sub_add_right_eq_sub _ _ _)).trans_le (h9.trans ?_)
      exact mul_le_mul_of_nonneg_left (norm_fst_le y) (by positivity)) (by linarith)
  have h11 (x : SquarePaths H × U) : (T ∘L D.inverse.prodMap (.id ℝ U)) (D x.1, x.2) = T x :=
    congrArg (fun y => T (y, x.2)) (h3.inverse_apply_self x.1)
  refine ⟨?_, fun x => ?_⟩
  · have h12 : (D.prodMap (.id ℝ U)).IsInvertible := by
      obtain ⟨e, he⟩ := h3
      exact ⟨e.prodCongr (.refl ℝ U), by rw [← he]; rfl⟩
    rw [← show (T ∘L D.inverse.prodMap (.id ℝ U)) ∘L D.prodMap (.id ℝ U) = T from
      ContinuousLinearMap.ext h11]
    exact h9.comp h12
  · have h12 := (norm_fst_le (D x.1, x.2)).trans (h10 (D x.1, x.2))
    rw [h11] at h12
    have h13 := norm_timeGreen_apply_le hJP (D x.1)
    rw [h5] at h13
    have h14 := norm_le_norm_add_norm_sub' (timeGreen G x.1) (R' (D x.1))
    have h15 := mul_le_mul_of_nonneg_right h6 (norm_nonneg (D x.1))
    have h16 : 6 * A ^ 2 * ε * ‖D x.1‖ ≤ A * ‖D x.1‖ :=
      mul_le_mul_of_nonneg_right (by linarith [hA1 2 (by norm_num)]) (norm_nonneg _)
    have h17 := mul_le_mul_of_nonneg_left h12 (show 0 ≤ 2 * A by positivity)
    linarith [h7 x.1]

/-- Operators without further unknowns. -/
theorem isInvertible_coprod_iff {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {T : E →L[ℝ] E'} {N : (Fin 0 → ℝ) →L[ℝ] E'} :
    (T.coprod N).IsInvertible ↔ T.IsInvertible := by
  rw [← ContinuousLinearMap.isInvertible_comp_equiv (e := .prodUnique ℝ E (Fin 0 → ℝ))]
  refine iff_of_eq (congrArg _ (ContinuousLinearMap.ext fun x => ?_))
  refine (congrArg (T x.1 + N ·) (Subsingleton.elim x.2 0)).trans ?_
  rw [map_zero, add_zero]
  rfl

end FurtherProofs.InstantonKnot
