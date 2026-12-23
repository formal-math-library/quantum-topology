/-
The pure braid group and the chord loops of points of a circle.
-/
import Canon.Lemmas.Braid.Magnus.LowerCentral
import Canon.Lemmas.LinkHomotopy.Decide.Standard
import Canon.Lemmas.Links2.Proofs.LinkHomotopy.ChordLoop

/-!
# The pure braid group at the points of a circle

The pure braid group is the fundamental group of the configurations of points of the plane.  When
the points of the line are bent to a circle, its generators `A s t` become the loops in which one
point runs along the chord to another one, once around it and back.

## Main definitions and results

* `bendPath`: the path of configurations from the line to the circle.
* `chordClass`: the class of a loop along a chord.
* `exists_circle_mulEquiv`: the isomorphism.
-/

open Set Function
open scoped unitInterval

noncomputable section

namespace Published2.Links.ChordLoop

variable {n : ℕ} {a b : Fin n}

/-! ### Bending the line to a circle -/

open LinkHomotopy (ratPoint ratPoint_injective norm_ratPoint)

/-- The points `1, 2, …` of the line for `u = 0`, the rational points of the circle for `u = 1`, and
points of circles in between. -/
def bend (u : ℝ) (k : ℕ) : ℂ :=
  unit (u / 2) * (k / (1 - (u * k : ℝ) * Complex.I)) + (1 - u / 2)

theorem one_sub_ne_zero (x : ℝ) : 1 - (x : ℂ) * Complex.I ≠ 0 := fun h => by
  simpa using congrArg Complex.re h

theorem bend_zero (k : ℕ) : bend 0 k = k + 1 := by
  simp [bend, unit_zero]

theorem bend_one (k : ℕ) : bend 1 k = ratPoint k := by
  have h1 : unit (1 / 2) = Complex.I := by
    rw [unit, show (Real.pi : ℂ) * (1 / 2 : ℝ) * Complex.I = Real.pi / 2 * Complex.I by
      push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have h2 : 1 - Complex.I * (k : ℂ) ≠ 0 := mul_comm (k : ℂ) Complex.I ▸ one_sub_ne_zero k
  have h3 : 1 + (k : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : (1 + (k : ℝ) ^ 2) ≠ 0)
  rw [bend, h1, ratPoint, Complex.mk_eq_add_mul_I]
  push_cast
  rw [one_mul, mul_comm (k : ℂ) Complex.I]
  field_simp
  linear_combination 2 * (k : ℂ) ^ 2 * Complex.I_sq

theorem bend_sub (u : ℝ) (j l : ℕ) : bend u l - bend u j = unit (u / 2) * ((l - j) /
    ((1 - (u * l : ℝ) * Complex.I) * (1 - (u * j : ℝ) * Complex.I))) := by
  have h1 := one_sub_ne_zero (u * l)
  have h2 := one_sub_ne_zero (u * j)
  rw [bend, bend, add_sub_add_right_eq_sub, ← mul_sub]
  congr 1
  rw [div_sub_div _ _ h1 h2]
  congr 1
  push_cast
  ring

theorem bend_injective (u : ℝ) : Injective (bend u) := fun j l h => by
  have e := bend_sub u l j
  rw [h, sub_self, eq_comm, mul_eq_zero, div_eq_zero_iff, mul_eq_zero] at e
  rcases e with e | e | e | e
  · exact absurd e (unit_ne_zero _)
  · exact_mod_cast sub_eq_zero.1 e
  · exact absurd e (one_sub_ne_zero _)
  · exact absurd e (one_sub_ne_zero _)

theorem isApart_bend (u : ℝ) {a b : Fin n} (hab : (b : ℕ) = a + 1) :
    IsApart (fun k : Fin n => bend u k) a b := by
  intro l ha hb
  have ha' : (l : ℕ) ≠ a := Fin.val_injective.ne ha
  have hb' : (l : ℕ) ≠ b := Fin.val_injective.ne hb
  set A : ℂ := 1 - (u * (l : ℕ) : ℝ) * Complex.I
  set B : ℂ := 1 - (u * (a : ℕ) : ℝ) * Complex.I with hB
  set C : ℂ := 1 - (u * (b : ℕ) : ℝ) * Complex.I with hC
  have hA0 : A ≠ 0 := one_sub_ne_zero _
  have hB0 : B ≠ 0 := one_sub_ne_zero _
  have hC0 : C ≠ 0 := one_sub_ne_zero _
  set p : ℝ := (l : ℕ) - (a : ℕ)
  set q : ℝ := (l : ℕ) - (b : ℕ)
  have hpq : 0 < p * q := by
    rcases lt_or_gt_of_ne ha' with h | h
    · have h1 : ((l : ℕ) : ℝ) < (a : ℕ) := by exact_mod_cast h
      have h2 : ((l : ℕ) : ℝ) < (b : ℕ) := by exact_mod_cast (by omega : (l : ℕ) < b)
      exact mul_pos_of_neg_of_neg (by simp only [p]; linarith) (by simp only [q]; linarith)
    · have h1 : ((a : ℕ) : ℝ) < (l : ℕ) := by exact_mod_cast h
      have h2 : ((b : ℕ) : ℝ) < (l : ℕ) := by exact_mod_cast (by omega : (b : ℕ) < l)
      exact mul_pos (by simp only [p]; linarith) (by simp only [q]; linarith)
  have ex : bend u l - bend u a = unit (u / 2) * (p / (A * B)) := by
    rw [bend_sub]
    simp [p, A, B]
  have ey : bend u l - bend u b = unit (u / 2) * (q / (A * C)) := by
    rw [bend_sub]
    simp [q, A, C]
  have e1 : (bend u a - bend u b) / 2 = unit (u / 2) * (q * B - p * C) / (2 * (A * B * C)) := by
    rw [show (bend u a - bend u b) / 2 =
      ((bend u l - bend u b) - (bend u l - bend u a)) / 2 by ring, ex, ey]
    field_simp
  have e2 : bend u l - (bend u a + bend u b) / 2 =
      unit (u / 2) * (q * B + p * C) / (2 * (A * B * C)) := by
    rw [show bend u l - (bend u a + bend u b) / 2 =
      ((bend u l - bend u b) + (bend u l - bend u a)) / 2 by ring, ex, ey]
    field_simp
  show ‖(bend u a - bend u b) / 2‖ < ‖bend u l - (bend u a + bend u b) / 2‖
  rw [e1, e2, norm_div, norm_div, norm_mul (unit _), norm_mul (unit _), norm_unit, one_mul, one_mul]
  refine div_lt_div_of_pos_right ?_ (norm_pos_iff.2 (by simp [hA0, hB0, hC0]))
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [hB, hC, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im]
  have h3 : 0 ≤ p * q * (u ^ 2 * (((a : ℕ) : ℝ) * (b : ℕ))) := by positivity
  nlinarith [hpq, h3]

open EraseStrand (loopClass loopClass_trans loopClass_eq_iff)
open ConfigurationSpace (mkMap natTuple)
open FundamentalGroup (fundamentalGroupMulEquivOfPath map_fundamentalGroupMulEquivOfPath
  transport_of_freeHomotopy)
open Braid (BraidGroup PureBraidGroup pureA)

/-- The rational points of the circle as a configuration of points of the plane. -/
def circlePts (n : ℕ) : Conf n :=
  ⟨fun k => ratPoint (k : ℕ), fun _ _ h =>
    Fin.ext (Nat.cast_injective (ratPoint_injective h))⟩

theorem continuous_bend (k : ℕ) : Continuous fun u : ℝ => bend u k := by
  have := continuous_unit
  unfold bend
  refine (Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
    fun u => one_sub_ne_zero _)).add (by fun_prop)

/-- The points on the line move to the rational points of the circle. -/
def bendPath (n : ℕ) : Path (natTuple n) (circlePts n) where
  toContinuousMap := family (fun (u : I) (k : Fin n) => bend u k)
    (fun k => (continuous_bend k).comp continuous_subtype_val)
    fun u => (bend_injective u).comp Fin.val_injective
  source' := family_eq (funext fun k => bend_zero k)
  target' := family_eq (funext fun k => bend_one k)

theorem isApart_circlePts (hab : (b : ℕ) = a + 1) : IsApart (circlePts n).1 a b := by
  have h := isApart_bend 1 hab
  have e : (fun k : Fin n => bend 1 k) = (circlePts n).1 := funext fun k => bend_one k
  rwa [e] at h

theorem ne_of_val_eq (hab : (b : ℕ) = a + 1) : a ≠ b := fun h => by
  rw [h] at hab
  omega

/-- The pure braid group is the fundamental group of the ordered configurations at the rational
points of the circle, and the generators of the braid group are the half turns. -/
theorem exists_circle_hom (n : ℕ) :
    ∃ (φ : BraidGroup n →* (FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ)
        (mkMap n (circlePts n)))ᵐᵒᵖ)
      (ψ : ↥(PureBraidGroup n) →* (FundamentalGroup (Conf n) (circlePts n))ᵐᵒᵖ),
      Bijective ψ ∧ (∀ β, toBraid _ (ψ β) = φ β) ∧
        ∀ (i : Fin (n - 1)) (a b : Fin n) (_ : (a : ℕ) = i) (hb : (b : ℕ) = a + 1),
          φ (BraidGroup.σ i) = loopClass (halfTurn (ne_of_val_eq hb) (isApart_circlePts hb)) := by
  obtain ⟨φ, ψ, -, hψ, hcomp, hhalf⟩ := ConfigurationSpace.exists_pure_hom_bijective_natTuple n
  let κ := bendPath n
  let κ' := κ.map (mkMap n).continuous
  let s := (fundamentalGroupMulEquivOfPath κ).op
  let s' := (fundamentalGroupMulEquivOfPath κ').op
  refine ⟨s'.toMonoidHom.comp φ, s.toMonoidHom.comp ψ, s.bijective.comp hψ, fun β => ?_,
    fun i a b ha hb => ?_⟩
  · show _ = s' (φ β)
    rw [← hcomp]
    exact congrArg MulOpposite.op (map_fundamentalGroupMulEquivOfPath (mkMap n) κ (ψ β).unop)
  · have hab := ne_of_val_eq hb
    let F : C(I × I, UnorderedConfigurationSpace (Fin n) ℂ) := (mkMap n).comp
      (family (fun z : I × I => turn (fun k : Fin n => bend z.1 k) a b z.2)
        (continuous_turn (W := fun (z : I × I) (k : Fin n) => bend z.1 k)
          (θ := fun z : I × I => (z.2 : ℝ))
          (fun k => (continuous_bend k).comp (by fun_prop)) (by fun_prop) a b)
        fun z => turn_injective ((bend_injective z.1).comp Fin.val_injective) hab
          (isApart_bend z.1 hb) _)
    have h0 : ∀ u, F (u, 0) = κ' u := fun u => mkMap_eq 1 (turn_zero ..)
    have h1 : ∀ u, F (u, 1) = κ' u := fun u => mkMap_eq (Equiv.swap a b) (turn_one ..)
    let γ : Path (mkMap n (natTuple n)) (mkMap n (natTuple n)) :=
      ⟨F.comp ⟨fun t => (0, t), by fun_prop⟩, (h0 0).trans κ'.source, (h1 0).trans κ'.source⟩
    have hγ := hhalf i γ fun t => ⟨_, rfl, fun k => ?_⟩
    · show s' (φ (BraidGroup.σ i)) = _
      rw [hγ]
      refine congrArg MulOpposite.op (transport_of_freeHomotopy F
        (fun u => (h0 u).trans (h1 u).symm) γ (halfTurn hab (isApart_circlePts hb)) κ'
        (fun _ => rfl) (fun t => ?_) fun u => (h0 u).symm)
      refine mkMap_eq 1 ?_
      show turn (circlePts n).1 a b t = turn (fun k : Fin n => bend 1 k) a b t
      rw [show (fun k : Fin n => bend 1 k) = (circlePts n).1 from funext fun k => bend_one k]
    · show turn (fun k : Fin n => bend 0 k) a b t k = _
      simp only [turn, bend_zero, ConfigurationSpace.halfTurnPoint, unit, Fin.ext_iff, hb, ha]
      push_cast
      split_ifs
      · ring
      · ring
      · rfl

/-! ### Chord loops at the rational points of the circle -/

/-- A segment in a closed disc meets the points outside the open disc in its ends only. -/
theorem notMem_segment {x y z : ℂ} (hx : ‖x‖ ≤ 1 / 2) (hy : ‖y‖ ≤ 1 / 2) (hz : 1 / 2 ≤ ‖z‖)
    (hzx : z ≠ x) (hzy : z ≠ y) : z ∉ segment ℝ x y := by
  rintro ⟨s, t, hs, ht, hst, rfl⟩
  rcases hs.eq_or_lt with rfl | hs
  · rw [zero_add] at hst
    simp [hst] at hzy
  rcases ht.eq_or_lt with rfl | ht
  · rw [add_zero] at hst
    simp [hst] at hzx
  rcases eq_or_ne x y with rfl | hxy
  · rw [← add_smul, hst, one_smul] at hzx
    exact hzx rfl
  · exact (norm_combo_lt_of_ne hx hy hxy hs ht hst).not_ge hz

theorem sq_norm_turn {x y e : ℂ} (hx : ‖x‖ = 1 / 2) (hy : ‖y‖ = 1 / 2) (he : ‖e‖ = 1) :
    ‖(x + y) / 2 + e * ((x - y) / 2)‖ ^ 2 = (1 / 2) ^ 2 + e.im * (x.re * y.im - x.im * y.re) := by
  have hx' := congrArg (· ^ 2) hx
  have hy' := congrArg (· ^ 2) hy
  have he' := congrArg (· ^ 2) he
  simp only [Complex.sq_norm, Complex.normSq_apply] at hx' hy' he' ⊢
  have h2 : ∀ z : ℂ, (z / 2).re = z.re / 2 ∧ (z / 2).im = z.im / 2 := fun z => by
    constructor <;> simp
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, h2]
  linear_combination (1 / 2 + e.re / 2) * hx' + (1 / 2 - e.re / 2) * hy' +
    ((x.re - y.re) ^ 2 + (x.im - y.im) ^ 2) / 4 * he'

theorem im_unit_nonneg (u : I) : 0 ≤ (unit u).im := by
  rw [unit, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by have := u.2.1; positivity)
    (mul_le_of_le_one_right Real.pi_pos.le u.2.2)

theorem ratPoint_cross_nonneg {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    0 ≤ (ratPoint s).re * (ratPoint t).im - (ratPoint s).im * (ratPoint t).re := by
  have h : (ratPoint s).re * (ratPoint t).im - (ratPoint s).im * (ratPoint t).re =
      (t - s) * (1 + s * t) / (2 * (1 + s ^ 2) * (1 + t ^ 2)) := by
    simp only [ratPoint]
    field_simp
    ring
  rw [h]
  have := hs.trans hst
  have := sub_nonneg.2 hst
  positivity

/-- In the half turn of two neighbours the first one moves outside the circle and the second one
inside. -/
theorem norm_turn_circlePts (hab : (b : ℕ) = a + 1) (u : I) :
    1 / 2 ≤ ‖turn (circlePts n).1 a b u a‖ ∧ ‖turn (circlePts n).1 a b u b‖ ≤ 1 / 2 := by
  have hc : 0 ≤ (unit u).im * _ := mul_nonneg (im_unit_nonneg u)
    (ratPoint_cross_nonneg (s := (a : ℕ)) (t := (b : ℕ)) (Nat.cast_nonneg _)
      (by exact_mod_cast (by omega : (a : ℕ) ≤ b)))
  have e1 := sq_norm_turn (norm_ratPoint (a : ℕ)) (norm_ratPoint (b : ℕ)) (norm_unit u)
  have e2 := sq_norm_turn (norm_ratPoint (b : ℕ)) (norm_ratPoint (a : ℕ)) (norm_unit u)
  constructor
  · rw [turn_left, ← sq_le_sq₀ (by norm_num) (norm_nonneg _)]
    refine le_of_le_of_eq ?_ e1.symm
    linarith
  · rw [turn_right _ (ne_of_val_eq hab), ← sq_le_sq₀ (norm_nonneg _) (by norm_num)]
    refine le_of_eq_of_le (Eq.trans ?_ e2) (by linarith)
    congr 2
    show (ratPoint (a : ℕ) + ratPoint (b : ℕ)) / 2 -
      _ * ((ratPoint (a : ℕ) - ratPoint (b : ℕ)) / 2) = _
    ring

/-- The circles around the rational points of the radius `ε` are small enough for all half turns. -/
structure IsSmall (n : ℕ) (ε : ℝ) : Prop where
  pos : 0 < ε
  le : ε ≤ 1 / 4
  apart : ∀ a b : Fin n, (b : ℕ) = a + 1 → ∀ l, l ≠ a → l ≠ b →
    (1 + 2 * ε) * ‖((circlePts n).1 a - (circlePts n).1 b) / 2‖ <
      ‖(circlePts n).1 l - ((circlePts n).1 a + (circlePts n).1 b) / 2‖
  lt : ∀ i l : Fin n, i ≠ l → ε < ‖(circlePts n).1 i - (circlePts n).1 l‖
  lt_turn : ∀ a b : Fin n, (b : ℕ) = a + 1 → ∀ i l, i ≠ l → ∀ u : I,
    ε < ‖turn (circlePts n).1 a b u i - turn (circlePts n).1 a b u l‖

/-- A continuous positive function on the unit interval has a positive lower bound. -/
theorem eventually_forall_lt {f : I → ℝ} (hf : Continuous f) (h : ∀ u, 0 < f u) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ∀ u, ε < f u := by
  obtain ⟨u₀, -, hu₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
  exact ((eventually_lt_nhds (h u₀)).filter_mono nhdsWithin_le_nhds).mono fun ε hε u =>
    hε.trans_le (hu₀ (mem_univ u))

theorem exists_isSmall (n : ℕ) : ∃ ε, IsSmall n ε := by
  have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ε ≤ 1 / 4 :=
    (eventually_le_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ∀ a b : Fin n, (b : ℕ) = a + 1 →
      ∀ l, l ≠ a → l ≠ b → (1 + 2 * ε) * ‖((circlePts n).1 a - (circlePts n).1 b) / 2‖ <
        ‖(circlePts n).1 l - ((circlePts n).1 a + (circlePts n).1 b) / 2‖ := by
    simp only [Filter.eventually_all]
    intro a b hab l ha hb
    have ht : Filter.Tendsto (fun ε : ℝ => (1 + 2 * ε) *
        ‖((circlePts n).1 a - (circlePts n).1 b) / 2‖) (nhds 0)
        (nhds ‖((circlePts n).1 a - (circlePts n).1 b) / 2‖) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact (ht.eventually (eventually_lt_nhds (isApart_circlePts hab l ha hb))).filter_mono
      nhdsWithin_le_nhds
  have h3 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ∀ i l : Fin n, i ≠ l →
      ε < ‖(circlePts n).1 i - (circlePts n).1 l‖ := by
    simp only [Filter.eventually_all]
    exact fun i l hil => (eventually_lt_nhds (norm_pos_iff.2 (sub_ne_zero.2
      ((circlePts n).2.ne hil)))).filter_mono nhdsWithin_le_nhds
  have h4 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ∀ a b : Fin n, (b : ℕ) = a + 1 →
      ∀ i l, i ≠ l → ∀ u : I,
        ε < ‖turn (circlePts n).1 a b u i - turn (circlePts n).1 a b u l‖ := by
    simp only [Filter.eventually_all]
    intro a b hab i l hil
    have hc := continuous_turn (W := fun _ : I => (circlePts n).1) (θ := fun u : I => (u : ℝ))
      (fun _ => continuous_const) continuous_subtype_val a b
    exact eventually_forall_lt ((hc i).sub (hc l)).norm fun u => norm_pos_iff.2 (sub_ne_zero.2
      ((turn_injective (circlePts n).2 (ne_of_val_eq hab) (isApart_circlePts hab) u).ne hil))
  obtain ⟨ε, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h0⟩⟩ :=
    ((((h1.and h2).and h3).and h4).and eventually_mem_nhdsWithin).exists
  exact ⟨ε, h0, h1, h2, h3, h4⟩

namespace IsSmall

variable {ε : ℝ} (h : IsSmall n ε)
include h

theorem le_one : ε ≤ 1 := h.le.trans (by norm_num)

/-- During the half turn of two neighbours the chords between the second one and the other points
are clear. -/
theorem isClear_turn {j k : Fin n} (hk : (k : ℕ) = j + 1) (ha : a ≠ j) (hb : b ≠ j)
    (hab : a = k ∨ b = k) (u : I) : IsClear (turn (circlePts n).1 j k u) a b ε := by
  have hinj := turn_injective (circlePts n).2 (ne_of_val_eq hk) (isApart_circlePts hk) u
  have hin : ∀ l, l ≠ j → ‖turn (circlePts n).1 j k u l‖ ≤ 1 / 2 := fun l hl => by
    rcases eq_or_ne l k with rfl | hlk
    · exact (norm_turn_circlePts hk u).2
    · rw [turn_of_ne _ _ hl hlk]
      exact (norm_ratPoint _).le
  have hout : ∀ l, l ≠ k → 1 / 2 ≤ ‖turn (circlePts n).1 j k u l‖ := fun l hl => by
    rcases eq_or_ne l j with rfl | hlj
    · exact (norm_turn_circlePts hk u).1
    · rw [turn_of_ne _ _ hlj hl]
      exact (norm_ratPoint _).ge
  refine ⟨fun l hla hlb => notMem_segment (hin a ha) (hin b hb) (hout l ?_) (hinj.ne hla)
    (hinj.ne hlb), fun l hla hlb => lt_of_le_of_lt ?_ (h.lt_turn j k hk l b hlb u)⟩
  · rintro rfl
    rcases hab with rfl | rfl
    exacts [hla rfl, hlb rfl]
  · refine mul_le_of_le_one_right h.pos.le ((norm_sub_le _ _).trans ?_)
    linarith [hin a ha, hin b hb]

theorem isClear (a b : Fin n) : IsClear (circlePts n).1 a b ε :=
  ⟨fun l hla hlb => notMem_segment (norm_ratPoint _).le (norm_ratPoint _).le (norm_ratPoint _).ge
    ((circlePts n).2.ne hla) ((circlePts n).2.ne hlb), fun l _ hlb => by
      refine lt_of_le_of_lt (mul_le_of_le_one_right h.pos.le ((norm_sub_le _ _).trans ?_))
        (h.lt l b hlb)
      exact (add_le_add (norm_ratPoint _).le (norm_ratPoint _).le).trans_eq (by norm_num)⟩

end IsSmall

open scoped Classical in
/-- The class of the loop in which the point `a` runs along the chord around the point `b`. -/
def chordClass {ε : ℝ} (h : IsSmall n ε) (a b : Fin n) :
    (FundamentalGroup (Conf n) (circlePts n))ᵐᵒᵖ :=
  if hab : a ≠ b then loopClass (lassoLoop hab h.pos h.le_one (h.isClear a b)) else 1

theorem chordClass_of_ne {ε : ℝ} (h : IsSmall n ε) (hab : a ≠ b) :
    chordClass h a b = loopClass (lassoLoop hab h.pos h.le_one (h.isClear a b)) :=
  dif_pos hab

theorem turn_comm (w : Fin n → ℂ) (a b : Fin n) (θ : ℝ) : turn w b a θ = turn w a b θ := by
  refine funext fun k => ?_
  rcases eq_or_ne k a with rfl | ha
  · rcases eq_or_ne k b with rfl | hb
    · rfl
    · rw [turn_left, turn_right w hb.symm]; ring
  rcases eq_or_ne k b with rfl | hb
  · rw [turn_left, turn_right w ha.symm]; ring
  · rw [turn_of_ne w θ ha hb, turn_of_ne w θ hb ha]

theorem norm_half_sub_comm (x y : ℂ) : ‖(x - y) / 2‖ = ‖(y - x) / 2‖ := by
  rw [← norm_neg, ← neg_div, neg_sub]

/-- The loop of one of two neighbours around the other is the full turn. -/
theorem toBraid_chordClass_of_val_eq {ε : ℝ} (h : IsSmall n ε) (hb : (b : ℕ) = a + 1) :
    toBraid _ (chordClass h a b) =
        loopClass (halfTurn (ne_of_val_eq hb) (isApart_circlePts hb)) ^ 2 ∧
      toBraid _ (chordClass h b a) =
        loopClass (halfTurn (ne_of_val_eq hb) (isApart_circlePts hb)) ^ 2 := by
  have hab := ne_of_val_eq hb
  have hba : IsApart (circlePts n).1 b a := fun l hlb hla => by
    rw [norm_half_sub_comm, add_comm ((circlePts n).1 b)]
    exact isApart_circlePts hb l hla hlb
  rw [← toBraid_fullTurn, chordClass_of_ne h hab, chordClass_of_ne h hab.symm]
  refine ⟨congrArg _ (loopClass_eq_iff.2 (fullTurn_homotopic_lassoLoop hab _ h.pos h.le_one
    (h.isClear a b) (h.apart a b hb)).symm), ?_⟩
  have e : fullTurn hab (isApart_circlePts hb) = fullTurn hab.symm hba :=
    Path.ext (funext fun t => Subtype.ext (turn_comm ..))
  rw [e]
  refine congrArg _ (loopClass_eq_iff.2 (fullTurn_homotopic_lassoLoop hab.symm _ h.pos h.le_one
    (h.isClear b a) fun l hlb hla => ?_).symm)
  rw [norm_half_sub_comm, add_comm ((circlePts n).1 b)]
  exact h.apart a b hb l hla hlb

/-- The half turn of two neighbours carries the chord loops of the first one to those of the second
one. -/
theorem toBraid_chordClass_succ {ε : ℝ} (h : IsSmall n ε) {j k l : Fin n} (hk : (k : ℕ) = j + 1)
    (hlj : l ≠ j) (hlk : l ≠ k) :
    toBraid _ (chordClass h k l) = loopClass (halfTurn (ne_of_val_eq hk) (isApart_circlePts hk)) *
        toBraid _ (chordClass h j l) *
          (loopClass (halfTurn (ne_of_val_eq hk) (isApart_circlePts hk)))⁻¹ ∧
      toBraid _ (chordClass h l k) = loopClass (halfTurn (ne_of_val_eq hk) (isApart_circlePts hk)) *
        toBraid _ (chordClass h l j) *
          (loopClass (halfTurn (ne_of_val_eq hk) (isApart_circlePts hk)))⁻¹ := by
  have key : ∀ a b : Fin n, a ≠ b → a ≠ j → b ≠ j → a = k ∨ b = k →
      toBraid _ (chordClass h a b) =
        loopClass (halfTurn (ne_of_val_eq hk) (isApart_circlePts hk)) *
          toBraid _ (chordClass h (Equiv.swap j k a) (Equiv.swap j k b)) *
            (loopClass (halfTurn (ne_of_val_eq hk) (isApart_circlePts hk)))⁻¹ :=
    fun a b hab ha hb hk' => by
      rw [chordClass_of_ne h hab, chordClass_of_ne h ((Equiv.swap j k).injective.ne hab)]
      exact toBraid_lassoLoop _ _ hab h.pos h.le_one _ _ (h.isClear_turn hk ha hb hk')
  have hkj := (ne_of_val_eq hk).symm
  have h1 := key k l hlk.symm hkj hlj (Or.inl rfl)
  have h2 := key l k hlk hlj hkj (Or.inr rfl)
  rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hlj hlk] at h1 h2
  exact ⟨h1, h2⟩

/-- **The generators of the pure braid group are the chord loops.** -/
theorem exists_circle_mulEquiv {ε : ℝ} (h : IsSmall n ε) :
    ∃ ψ : ↥(PureBraidGroup n) ≃* (FundamentalGroup (Conf n) (circlePts n))ᵐᵒᵖ,
      ∀ s t, s ≠ t → ψ (pureA s t) = chordClass h s t := by
  obtain ⟨φ, ψ, hψ, hcomp, hσ⟩ := exists_circle_hom n
  have hinj : Injective (toBraid (circlePts n)) := MulOpposite.op_injective.comp
    ((ConfigurationSpace.map_mk_injective _).comp MulOpposite.unop_injective)
  have key : ∀ (m : ℕ) (hm : m < n) (s : Fin n), s < ⟨m, hm⟩ →
      φ (PureBraidGroup.A s ⟨m, hm⟩) = toBraid _ (chordClass h s ⟨m, hm⟩) ∧
        φ (PureBraidGroup.A s ⟨m, hm⟩) = toBraid _ (chordClass h ⟨m, hm⟩ s) := by
    intro m
    induction m with
    | zero => exact fun _ s hs => absurd hs (Nat.not_lt_zero _)
    | succ m ih =>
      intro hm s hs
      have hσm := hσ ⟨m, by omega⟩ ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl rfl
      rcases (Nat.lt_succ_iff.1 hs : (s : ℕ) ≤ m).eq_or_lt with e | hlt
      · obtain rfl : m = s := e.symm
        have hA := PureBraidGroup.A_adjacent (n := n) ⟨s, by omega⟩
        obtain ⟨h1, h2⟩ := toBraid_chordClass_of_val_eq h (a := s) (b := ⟨s + 1, hm⟩) rfl
        rw [hA, map_pow, hσm, h1, h2]
        exact ⟨rfl, rfl⟩
      · have hA := PureBraidGroup.A_succ_right (n := n) (s := s) (t := ⟨m, by omega⟩) hlt hm
        obtain ⟨h1, h2⟩ := toBraid_chordClass_succ h (j := ⟨m, by omega⟩) (k := ⟨m + 1, hm⟩)
          (l := s) rfl (fun e => hlt.ne (congrArg Fin.val e)) hs.ne
        obtain ⟨i1, i2⟩ := ih (by omega) s hlt
        rw [hA, map_mul, map_mul, map_inv, hσm, h1, h2]
        exact ⟨by rw [i1], by rw [i2]⟩
  refine ⟨MulEquiv.ofBijective ψ hψ, fun s t hst => hinj ?_⟩
  rw [MulEquiv.ofBijective_apply, hcomp]
  rcases lt_or_gt_of_ne hst with hlt | hlt
  · exact (key t t.2 s hlt).1
  · show φ (PureBraidGroup.A s t) = _
    rw [PureBraidGroup.A_symm]
    exact (key s s.2 t hlt).2

end Published2.Links.ChordLoop
