/-
Ideal points inside all truncations of a truncated tetrahedron.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Normals
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Realisation
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.OneIdealVertexVolume
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Real.Sign

/-!
# Coordinates of an ideal point and the pieces it cuts

An ideal point `p` is recorded by its pairings `ν t > 0` with the dual vertices of a truncated
tetrahedron, so that `p = ∑ ν i • n i`, and it must lie on no face plane.  Coned from `p`, the four
faces give four tetrahedra with one ideal vertex; their angles are functions of the six angles
and of `ν` alone, and so is the signed sum of their volume expressions.

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.IsIdealPoint`, `exists_isIdealPoint`,
  `exists_isIdealPoint_continuation`.
* `UpperHalfSpace.TruncatedTetrahedron.pieceSum`: the signed sum.
-/

noncomputable section

open Real Matrix Filter
open scoped Topology

namespace UpperHalfSpace.TruncatedTetrahedron

/-- The pairings of an ideal point with the dual vertices: positive, null, off the face planes. -/
def IsIdealPoint (α : Fin 6 → ℝ) (ν : Fin 4 → ℝ) : Prop :=
  (∀ t, 0 < ν t) ∧ ν ⬝ᵥ gramMatrix α *ᵥ ν = 0 ∧ ∀ i, (gramMatrix α *ᵥ ν) i ≠ 0

/-- The pairing of the ideal point with the normal of the face `i`. -/
def idealPairing (α : Fin 6 → ℝ) (ν : Fin 4 → ℝ) (i : Fin 4) : ℝ := -(gramMatrix α *ᵥ ν) i

/-- The multiple of the normal of the face `k` to subtract from that of the face `t` to get the
plane through the ideal point and their common edge. -/
def pieceRatio (α : Fin 6 → ℝ) (ν : Fin 4 → ℝ) (k t : Fin 4) : ℝ :=
  idealPairing α ν t / idealPairing α ν k

/-- Minus the pairing of the planes through the ideal point and the edges `tk` and `uk`. -/
def pieceForm (α : Fin 6 → ℝ) (ν : Fin 4 → ℝ) (k t u : Fin 4) : ℝ :=
  gramMatrix α t u - pieceRatio α ν k u * gramMatrix α t k -
    pieceRatio α ν k t * gramMatrix α k u + pieceRatio α ν k t * pieceRatio α ν k u

/-- The angle of the piece at the face `k` at its `i`-th edge through the ideal point. -/
def pieceAngle (α : Fin 6 → ℝ) (ν : Fin 4 → ℝ) (k : Fin 4) (i : Fin 3) : ℝ :=
  arccos (-pieceForm α ν k (k.succAbove (i + 1)) (k.succAbove (i + 2)) /
    √(pieceForm α ν k (k.succAbove (i + 1)) (k.succAbove (i + 1)) *
      pieceForm α ν k (k.succAbove (i + 2)) (k.succAbove (i + 2))))

/-- The angle of the piece at the face `k` at its `i`-th edge in that face. -/
def pieceBottom (α : Fin 6 → ℝ) (ν : Fin 4 → ℝ) (k : Fin 4) (i : Fin 3) : ℝ :=
  arccos (Real.sign (idealPairing α ν k) *
    (pieceRatio α ν k (k.succAbove i) - gramMatrix α k (k.succAbove i)) /
    √(pieceForm α ν k (k.succAbove i) (k.succAbove i)))

/-- The signed sum of the volume expressions of the four pieces. -/
def pieceSum (α : Fin 6 → ℝ) (ν : Fin 4 → ℝ) : ℝ :=
  ∑ k, Real.sign (idealPairing α ν k) *
    Hyperbolic.oneIdealVertexVolume (pieceAngle α ν k) (pieceBottom α ν k)

/-- The form of the Gram matrix is symmetric. -/
theorem dotProduct_gramMatrix_comm (α : Fin 6 → ℝ) (x y : Fin 4 → ℝ) :
    x ⬝ᵥ gramMatrix α *ᵥ y = y ⬝ᵥ gramMatrix α *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, (gramMatrix_isSymm α).eq, dotProduct_comm]

/-- The quadratic form after moving along a coordinate. -/
theorem dotProduct_add_single (α : Fin 6 → ℝ) (ν : Fin 4 → ℝ) (j : Fin 4) (τ : ℝ) :
    (ν + Pi.single j τ) ⬝ᵥ gramMatrix α *ᵥ (ν + Pi.single j τ) =
      ν ⬝ᵥ gramMatrix α *ᵥ ν + 2 * τ * (gramMatrix α *ᵥ ν) j + τ ^ 2 := by
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
    dotProduct_gramMatrix_comm α ν (Pi.single j τ), single_dotProduct, single_dotProduct]
  have : (gramMatrix α *ᵥ Pi.single j τ) j = τ := by
    simp [mulVec_single, gramMatrix]
  rw [this]; ring

/-- The image of a vector moved along a coordinate. -/
theorem mulVec_add_single (α : Fin 6 → ℝ) (ν : Fin 4 → ℝ) (j i : Fin 4) (τ : ℝ) :
    (gramMatrix α *ᵥ (ν + Pi.single j τ)) i =
      (gramMatrix α *ᵥ ν) i + τ * gramMatrix α i j := by
  simp [mulVec_add, mulVec_single]

/-- The small root moving a vector along a coordinate onto the null cone. -/
def nullShift (σ B q : ℝ) : ℝ := -B + σ * √(B ^ 2 - q)

/-- The null shift solves its quadratic equation. -/
theorem nullShift_root {σ B q : ℝ} (hσ : σ ^ 2 = 1) (h : q ≤ B ^ 2) :
    q + 2 * nullShift σ B q * B + nullShift σ B q ^ 2 = 0 := by
  have := Real.sq_sqrt (sub_nonneg.2 h)
  unfold nullShift
  linear_combination σ ^ 2 * this + (B ^ 2 - q) * hσ

/-- The null shift at zero vanishes when the sign agrees. -/
theorem nullShift_zero {σ B : ℝ} (h : 0 < σ * B) (hσ : σ ^ 2 = 1) : nullShift σ B 0 = 0 := by
  rcases sq_eq_one_iff.1 hσ with rfl | rfl
  · rw [nullShift, sub_zero, Real.sqrt_sq (by linarith)]; ring
  · rw [nullShift, sub_zero, ← neg_sq, Real.sqrt_sq (by linarith)]; ring

/-- An ideal point off the face planes exists. -/
theorem exists_isIdealPoint {α : Fin 6 → ℝ} (h : IsHyperidealAngles α) :
    ∃ ν, IsIdealPoint α ν := by
  have hd := h.det_gramMatrix_neg
  set G := gramMatrix α with hG
  -- a timelike vector with positive coordinates
  set a := fun t => √(-G.adjugate t t) with ha
  have ha0 : ∀ t, 0 < a t := fun t => Real.sqrt_pos.2 (neg_pos.2 (h.adjugate_self_neg t))
  have hadj : ∀ t, G.adjugate t t = -a t ^ 2 := fun t => by
    rw [ha, Real.sq_sqrt (neg_nonneg.2 (h.adjugate_self_neg t).le), neg_neg]
  set v := G.adjugate *ᵥ fun t => (a t)⁻¹ with hv
  have hvpos : ∀ u, 0 < v u := fun u => by
    rw [hv, mulVec, dotProduct, ← Finset.sum_erase_add _ _ (Finset.mem_univ u)]
    have h1 := Finset.card_nsmul_le_sum (Finset.univ.erase u)
      (fun t => G.adjugate u t * (a t)⁻¹) (a u) fun t ht => by
        have htu := Finset.ne_of_mem_erase ht
        rw [← div_eq_mul_inv, le_div_iff₀ (ha0 t)]
        refine le_of_pow_le_pow_left₀ two_ne_zero (h.adjugate_pos htu.symm).le ?_
        rw [mul_pow]
        have := h.mul_self_le_adjugate_sq htu.symm
        rw [hadj, hadj] at this
        linarith
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    have h2 : G.adjugate u u * (a u)⁻¹ = -a u := by
      rw [hadj]; have := ha0 u; field_simp
    push_cast at h1
    linarith [ha0 u]
  have hvG : G *ᵥ v = fun t => G.det * (a t)⁻¹ := by
    rw [hv, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]; rfl
  have hq0 : v ⬝ᵥ G *ᵥ v < 0 := by
    rw [hvG, dotProduct]
    exact Finset.sum_neg (fun t _ => mul_neg_of_pos_of_neg (hvpos t)
      (mul_neg_of_neg_of_pos hd (inv_pos.2 (ha0 t)))) Finset.univ_nonempty
  -- a positive null vector
  obtain ⟨ν₀, hν₀, hnull₀⟩ : ∃ ν, (∀ t, 0 < ν t) ∧ ν ⬝ᵥ G *ᵥ ν = 0 := by
    set B := (G *ᵥ v) 0 with hB
    have hlt : |B| < √(B ^ 2 - v ⬝ᵥ G *ᵥ v) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    refine ⟨v + Pi.single 0 (nullShift 1 B (v ⬝ᵥ G *ᵥ v)), fun t => ?_, ?_⟩
    · rcases eq_or_ne t 0 with rfl | ht
      · have := le_abs_self B
        simp only [Pi.add_apply, Pi.single_eq_same, nullShift]
        linarith [hvpos 0]
      · simpa [ht] using hvpos t
    · rw [dotProduct_add_single]
      exact nullShift_root (one_pow 2) (by nlinarith)
  -- move it off the face planes one at a time
  suffices hind : ∀ m : ℕ, ∀ ν : Fin 4 → ℝ, (∀ t, 0 < ν t) → ν ⬝ᵥ G *ᵥ ν = 0 →
      (Finset.univ.filter fun i => (G *ᵥ ν) i = 0).card ≤ m → ∃ ν, IsIdealPoint α ν from
    hind _ ν₀ hν₀ hnull₀ le_rfl
  intro m
  induction m with
  | zero =>
    intro ν hν hnull hm
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hm
    exact ⟨ν, hν, hnull, fun i => hm (Finset.mem_univ i)⟩
  | succ m ih =>
    intro ν hν hnull hm
    by_cases hz : ∀ i, (G *ᵥ ν) i ≠ 0
    · exact ⟨ν, hν, hnull, hz⟩
    push Not at hz
    obtain ⟨i, hi⟩ := hz
    obtain ⟨j, hj⟩ : ∃ j, (G *ᵥ ν) j ≠ 0 := by
      by_contra! hall
      have : ν = 0 := Matrix.eq_zero_of_mulVec_eq_zero hd.ne (funext hall)
      have := hν 0
      simp [‹ν = 0›] at this
    obtain ⟨σ, hσ, hσB⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 < σ * (G *ᵥ ν) j := by
      rcases hj.lt_or_gt with hj | hj
      exacts [⟨-1, by norm_num, by linarith⟩, ⟨1, one_pow 2, by linarith⟩]
    set g := G i j with hg
    set B : ℝ → ℝ := fun ε => (G *ᵥ ν) j + ε * g with hBdef
    set τ : ℝ → ℝ := fun ε => nullShift σ (B ε) (ε ^ 2) with hτdef
    set w : ℝ → Fin 4 → ℝ := fun ε => ν + Pi.single i ε + Pi.single j (τ ε) with hwdef
    have hB : Continuous B := by fun_prop
    have hτ : Continuous τ := by simp only [hτdef, nullShift]; fun_prop
    have hB0 : B 0 = (G *ᵥ ν) j := by simp [hBdef]
    have hτ0 : τ 0 = 0 := by
      simp only [hτdef, zero_pow two_ne_zero, hB0]
      exact nullShift_zero hσB hσ
    have hs : ∀ i : Fin 4, Continuous fun x : ℝ => (Pi.single i x : Fin 4 → ℝ) :=
      fun i => continuous_single (A := fun _ : Fin 4 => ℝ) i
    have hwc : Continuous w :=
      (continuous_const.add (hs i)).add ((hs j).comp hτ)
    have hw0 : w 0 = ν := by simp [hwdef, hτ0]
    have ev : ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ t, 0 < w ε t) ∧
        (∀ t, (G *ᵥ ν) t ≠ 0 → (G *ᵥ w ε) t ≠ 0) ∧ ε ^ 2 ≤ B ε ^ 2 ∧
        |τ ε| * (1 + g ^ 2) < 2 * |B ε| := by
      refine (eventually_all.2 fun t => ?_).and
        ((eventually_all.2 fun t => ?_).and (Eventually.and ?_ ?_))
      · have := ((continuous_apply t).comp hwc).tendsto 0
        exact this.eventually (eventually_gt_nhds (by simpa [hw0] using hν t))
      · by_cases ht : (G *ᵥ ν) t = 0
        · simp [ht]
        have hc : Continuous fun ε => (G *ᵥ w ε) t :=
          (continuous_apply t).comp (continuous_const.matrix_mulVec hwc)
        exact ((hc.tendsto 0).eventually (eventually_ne_nhds (by simpa [hw0] using ht))).mono
          fun ε h _ => h
      · have hc : Continuous fun ε => B ε ^ 2 - ε ^ 2 := by fun_prop
        have h0 : (0 : ℝ) < B 0 ^ 2 - 0 ^ 2 := by
          rw [hB0]; simpa using pow_two_pos_of_ne_zero hj
        exact ((hc.tendsto 0).eventually (eventually_gt_nhds h0)).mono fun ε h => by linarith
      · have hc : Continuous fun ε => 2 * |B ε| - |τ ε| * (1 + g ^ 2) := by fun_prop
        have h0 : (0 : ℝ) < 2 * |B 0| - |τ 0| * (1 + g ^ 2) := by
          rw [hB0, hτ0]; simpa using abs_pos.2 hj
        exact ((hc.tendsto 0).eventually (eventually_gt_nhds h0)).mono fun ε h => by linarith
    obtain ⟨ε, ⟨hpos, hkeep, hle, hlt⟩, hε⟩ :=
      ((ev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
    have hεne : ε ≠ 0 := hε
    have hroot := nullShift_root hσ hle
    have hGj : (G *ᵥ (ν + Pi.single i ε)) j = B ε := by
      rw [mulVec_add_single]
      simp only [hBdef, hg, (gramMatrix_isSymm α).apply i j, hG]
    have hq : (ν + Pi.single i ε) ⬝ᵥ G *ᵥ (ν + Pi.single i ε) = ε ^ 2 := by
      rw [dotProduct_add_single, hnull, hi]; ring
    refine ih (w ε) hpos ?_ ?_
    · simp only [hwdef]
      rw [dotProduct_add_single, hq, hGj]
      exact hroot
    have hwi : (G *ᵥ w ε) i ≠ 0 := by
      simp only [hwdef]
      rw [mulVec_add_single, mulVec_add_single, hi]
      intro h0
      have hii : gramMatrix α i i = 1 := by simp [gramMatrix]
      rw [hii, zero_add, mul_one] at h0
      replace h0 : ε + τ ε * g = 0 := h0
      have hτne : τ ε ≠ 0 := fun h1 => hεne (by simpa [h1] using h0)
      have h2 : τ ε * (1 + g ^ 2) = -(2 * B ε) := by
        refine mul_left_cancel₀ hτne ?_
        linear_combination hroot - (ε - τ ε * g) * h0
      have h3 := congrArg abs h2
      rw [abs_mul, abs_neg, abs_mul, abs_two,
        abs_of_pos (by positivity : (0 : ℝ) < 1 + g ^ 2)] at h3
      linarith
    refine Nat.lt_succ_iff.1 (lt_of_lt_of_le ?_ hm)
    refine Finset.card_lt_card ⟨fun t ht => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter_univ] at ht ⊢
      exact not_imp_not.1 (hkeep t) ht
    · have := hsub (show i ∈ Finset.univ.filter fun t => (G *ᵥ ν) t = 0 by simpa using hi)
      simp only [Finset.mem_filter_univ] at this
      exact hwi this

/-- An ideal point goes on differentiably along a differentiable family of angles. -/
theorem exists_isIdealPoint_continuation {α : ℝ → Fin 6 → ℝ} {t₀ : ℝ} {ν₀ : Fin 4 → ℝ}
    (hα : ∀ k, DifferentiableAt ℝ (fun s => α s k) t₀) (h : IsIdealPoint (α t₀) ν₀) :
    ∃ ν : ℝ → Fin 4 → ℝ, ν t₀ = ν₀ ∧ (∀ i, DifferentiableAt ℝ (fun s => ν s i) t₀) ∧
      ∀ᶠ s in 𝓝 t₀, IsIdealPoint (α s) (ν s) := by
  obtain ⟨hpos, hnull, hne⟩ := h
  have hG : ∀ i j, DifferentiableAt ℝ (fun s => gramMatrix (α s) i j) t₀ := fun i j => by
    simp only [gramMatrix, of_apply]
    split_ifs
    · fun_prop
    · exact (hα _).cos.neg
  obtain ⟨σ, hσ, hσB⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 < σ * (gramMatrix (α t₀) *ᵥ ν₀) 0 := by
    rcases (hne 0).lt_or_gt with hj | hj
    exacts [⟨-1, by norm_num, by linarith⟩, ⟨1, one_pow 2, by linarith⟩]
  set B := fun s => (gramMatrix (α s) *ᵥ ν₀) 0 with hB
  set q := fun s => ν₀ ⬝ᵥ gramMatrix (α s) *ᵥ ν₀ with hq
  have hBd : DifferentiableAt ℝ B t₀ := by
    simp only [hB, mulVec, dotProduct, Fin.sum_univ_four]; fun_prop
  have hqd : DifferentiableAt ℝ q t₀ := by
    simp only [hq, mulVec, dotProduct, Fin.sum_univ_four]; fun_prop
  have h0 : 0 < B t₀ ^ 2 - q t₀ := by
    simp only [hq, hnull, sub_zero, hB]; exact pow_two_pos_of_ne_zero (hne 0)
  set τ := fun s => nullShift σ (B s) (q s) with hτ
  have hτd : DifferentiableAt ℝ τ t₀ :=
    hBd.neg.add (((hBd.pow 2).sub hqd).sqrt h0.ne' |>.const_mul σ)
  have hτ0 : τ t₀ = 0 := by
    simp only [hτ, hq, hnull]
    exact nullShift_zero hσB hσ
  set ν := fun s => ν₀ + Pi.single 0 (τ s) with hν
  have hνd : ∀ i, DifferentiableAt ℝ (fun s => ν s i) t₀ := fun i => by
    rcases eq_or_ne i 0 with rfl | hi
    · simp only [hν, Pi.add_apply, Pi.single_eq_same]; fun_prop
    · simp only [hν, Pi.add_apply, Pi.single_eq_of_ne hi]; fun_prop
  refine ⟨ν, by simp [hν, hτ0], hνd, ?_⟩
  have e1 : ∀ᶠ s in 𝓝 t₀, ∀ t, 0 < ν s t := eventually_all.2 fun t =>
    (hνd t).continuousAt.eventually (eventually_gt_nhds (by simpa [hν, hτ0] using hpos t))
  have e2 : ∀ᶠ s in 𝓝 t₀, ∀ i, (gramMatrix (α s) *ᵥ ν s) i ≠ 0 := eventually_all.2 fun i => by
    have hc : DifferentiableAt ℝ (fun s => (gramMatrix (α s) *ᵥ ν s) i) t₀ := by
      simp only [mulVec, dotProduct, Fin.sum_univ_four]; fun_prop
    exact hc.continuousAt.eventually (eventually_ne_nhds (by simpa [hν, hτ0] using hne i))
  have e3 : ∀ᶠ s in 𝓝 t₀, q s ≤ B s ^ 2 :=
    (((hBd.pow 2).sub hqd).continuousAt.eventually (eventually_gt_nhds h0)).mono fun s hs => by
      simp only [Pi.sub_apply, Pi.pow_apply] at hs; linarith
  filter_upwards [e1, e2, e3] with s h1 h2 h3
  refine ⟨h1, ?_, h2⟩
  simp only [hν]
  rw [dotProduct_add_single]
  exact nullShift_root hσ h3

section Vectors

variable {α : Fin 6 → ℝ} {ν : Fin 4 → ℝ} {n : Fin 4 → Fin 4 → ℝ}
  (hdet : (gramMatrix α).det ≠ 0)
  (hn : ∀ i j, minkowskiPairing (n i) (n j) = -gramMatrix α i j)
include hn

/-- The pairing of the ideal point with a normal. -/
theorem minkowskiPairing_sum_smul_normal (i : Fin 4) :
    minkowskiPairing (∑ j, ν j • n j) (n i) = idealPairing α ν i := by
  rw [minkowskiPairing_sum_left, idealPairing, mulVec, dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [minkowskiPairing_smul_left, hn, (gramMatrix_isSymm α).apply i j]
  ring

/-- The ideal point is null. -/
theorem minkowskiPairing_sum_smul_self (hν : IsIdealPoint α ν) :
    minkowskiPairing (∑ j, ν j • n j) (∑ j, ν j • n j) = 0 := by
  rw [minkowskiPairing_sum_right]
  simp only [minkowskiPairing_smul_right, minkowskiPairing_sum_smul_normal hn, idealPairing,
    mul_neg, Finset.sum_neg_distrib, neg_eq_zero]
  exact hν.2.1

/-- The normal of the plane through the ideal point and the edge `tk`. -/
theorem minkowskiPairing_pieceNormal (k t u : Fin 4) :
    minkowskiPairing (n t - pieceRatio α ν k t • n k) (n u - pieceRatio α ν k u • n k) =
      -pieceForm α ν k t u := by
  have hk : gramMatrix α k k = 1 := by simp [gramMatrix]
  simp only [minkowskiPairing_sub_left, minkowskiPairing_sub_right, minkowskiPairing_smul_left,
    minkowskiPairing_smul_right, hn, pieceForm, hk]
  ring

/-- The plane through the ideal point and an edge passes through the ideal point. -/
theorem minkowskiPairing_pieceNormal_ideal (hν : IsIdealPoint α ν) (k t : Fin 4) :
    minkowskiPairing (∑ j, ν j • n j) (n t - pieceRatio α ν k t • n k) = 0 := by
  have hk : idealPairing α ν k ≠ 0 := neg_ne_zero.2 (hν.2.2 k)
  rw [minkowskiPairing_sub_right, minkowskiPairing_smul_right, minkowskiPairing_sum_smul_normal hn,
    minkowskiPairing_sum_smul_normal hn, pieceRatio, div_mul_cancel₀ _ hk, sub_self]

include hdet

/-- The pairing of the ideal point with a dual vertex. -/
theorem minkowskiPairing_sum_smul_gramDual (t : Fin 4) :
    minkowskiPairing (∑ j, ν j • n j) (gramDual α n t) = ν t := by
  rw [minkowskiPairing_comm, minkowskiPairing_sum_right]
  simp [minkowskiPairing_smul_right, gramDual_pairing hdet hn]

/-- The plane through the ideal point and an edge is spacelike. -/
theorem pieceForm_self_pos (hν : IsIdealPoint α ν) {k t : Fin 4} (htk : t ≠ k) :
    0 < pieceForm α ν k t t := by
  set p := ∑ j, ν j • n j with hp
  set e := n t - pieceRatio α ν k t • n k with he
  have hpw := minkowskiPairing_sum_smul_gramDual (ν := ν) hdet hn
  have hp0 : p 0 ≠ 0 := fun h0 => by
    have hs := minkowskiPairing_sum_smul_self hn hν
    rw [← hp] at hs hpw
    simp only [minkowskiPairing, h0] at hs
    have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
    have h2 : p 2 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
    have h3 : p 3 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
    have := hν.1 0
    rw [← hpw 0] at this
    simp [minkowskiPairing, h0, h1, h2, h3] at this
  obtain ⟨u, hut, huk⟩ : ∃ u, u ≠ t ∧ u ≠ k := by
    clear htk hpw he
    revert t k
    decide
  set z := e - (e 0 / p 0) • p with hz
  have hpp := minkowskiPairing_sum_smul_self hn hν
  have hpe := minkowskiPairing_pieceNormal_ideal hn hν k t
  rw [← hp] at hpp hpe hpw
  rw [← he] at hpe
  have hzz : minkowskiPairing z z = -pieceForm α ν k t t := by
    have hee : minkowskiPairing e e = -pieceForm α ν k t t :=
      minkowskiPairing_pieceNormal hn k t t
    have aux : ∀ (a : Fin 4 → ℝ) (c : ℝ), minkowskiPairing (a - c • p) (a - c • p) =
        minkowskiPairing a a - 2 * c * minkowskiPairing p a + c ^ 2 * minkowskiPairing p p := by
      intro a c
      simp only [minkowskiPairing, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hz, aux, hee, hpe, hpp]
    ring
  have hz0 : z 0 = 0 := by simp [hz, hp0]
  have hzne : z ≠ 0 := fun h0 => by
    rw [hz, sub_eq_zero] at h0
    have hu : minkowskiPairing e (gramDual α n u) = 0 := by
      rw [minkowskiPairing_comm, he, minkowskiPairing_sub_right, minkowskiPairing_smul_right,
        gramDual_pairing hdet hn, gramDual_pairing hdet hn, if_neg hut, if_neg huk]
      ring
    have ht : minkowskiPairing e (gramDual α n t) = 1 := by
      rw [minkowskiPairing_comm, he, minkowskiPairing_sub_right, minkowskiPairing_smul_right,
        gramDual_pairing hdet hn, gramDual_pairing hdet hn, if_pos rfl, if_neg htk]
      ring
    rw [h0, minkowskiPairing_smul_left, hpw] at hu ht
    rcases mul_eq_zero.1 hu with hu | hu
    · simp [hu] at ht
    · exact (hν.1 u).ne' hu
  have hneg := minkowskiPairing_self_neg hzne (y := ![1, 0, 0, 0])
    (by simp [minkowskiPairing]) (by simp [minkowskiPairing, hz0])
  linarith

end Vectors

end UpperHalfSpace.TruncatedTetrahedron
