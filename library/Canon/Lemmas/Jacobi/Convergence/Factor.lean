/-
The differences of vertices in the coordinates of a sector.
-/
import Canon.Lemmas.Jacobi.Convergence.Chart
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Factorisation of the differences

In the coordinates of a sector the difference of two vertices is a scale times a function that
is continuously differentiable everywhere and, on the configurations of the sector, bounded away
from zero.  So the direction of every edge extends to a bounded set of coordinates.

## Main definitions

* `Jacobi.Convergence.Sector.Region`: the configurations of a sector.

## Main results

* `Jacobi.Convergence.Sector.exists_factor`: the factorisation.
* `Jacobi.Convergence.Sector.exists_coordinates_bound`: the coordinates are bounded.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Jacobi.Convergence

variable {t s : ℕ}

namespace Sector

variable (S : Sector t s) (γ : ℝ → EuclideanSpace ℝ (Fin 3))

/-- The configurations of the sector: the first parameter in one period, every vertex with its
partner a closest pair so far, and the recorded directions and sizes of the differences. -/
structure Region (c : Config t s) : Prop where
  root_angle : ∀ k : Fin (t + s), (k : ℕ) = 0 → S.angle c k ∈ Icc 0 (2 * Real.pi)
  width_pos : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → 0 < S.width γ c k
  face_max : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → ∀ v, S.order k = Sum.inl v →
    ∀ i, |(S.point γ c k - S.point γ c (S.par k)) i| ≤ S.width γ c k
  leg_short : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → (S.order k).isRight = true →
    S.width γ c k ≤ Real.pi
  large_scale : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → (k : ℕ) < S.cut → 4 < S.width γ c k
  small_scale : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → (k : ℕ) = S.cut → S.width γ c k ≤ 4
  nearest : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → ∀ i j, i < j → j ≤ k →
    ‖S.point γ c k - S.point γ c (S.par k)‖ ≤ ‖S.point γ c i - S.point γ c j‖

/-- The coordinates of a configuration of the sector have positive ratios. -/
theorem coordinates_mem_positiveSet (hS : S.Valid) {c : Config t s} (hc : S.Region γ c) :
    S.coordinates γ c ∈ S.positiveSet := by
  intro l hl
  rw [Finset.mem_Ico] at hl
  have hpos : ∀ j, 1 ≤ j → j < t + s → 0 < S.widthAt γ c j := fun j hj hj' => by
    rw [widthAt, dif_pos hj']
    exact hc.width_pos ⟨j, hj'⟩ (by simp; omega)
  have := hS.one_le_cut
  have := S.cut.is_le
  rw [S.ratioAt_coordinates γ c hl.1 hl.2, widthRatio]
  split_ifs
  · exact div_pos (hpos l hl.1 hl.2) (hpos _ (by omega) (by omega))
  · exact hpos l hl.1 hl.2
  · exact inv_pos.2 (hpos l hl.1 hl.2)
  · exact div_pos (hpos _ (by omega) (by omega)) (hpos l hl.1 hl.2)

section Smooth

theorem contDiff_coord (v : Fin t ⊕ Fin s) : ContDiff ℝ 1 fun p : Config t s => S.coord p v := by
  cases v with
  | inl v =>
    exact (EuclideanSpace.proj (𝕜 := ℝ) (S.face v)).contDiff.comp
      ((contDiff_apply ℝ (EuclideanSpace ℝ (Fin 3)) v).comp contDiff_snd)
  | inr l => exact (contDiff_apply ℝ ℝ l).comp contDiff_fst

theorem contDiff_ratioAt (k : ℕ) : ContDiff ℝ 1 fun p : Config t s => S.ratioAt p k := by
  unfold ratioAt
  split
  · exact S.contDiff_coord _
  · exact contDiff_const

theorem contDiff_small (k : ℕ) : ContDiff ℝ 1 fun p : Config t s => S.small p k :=
  contDiff_prod fun l _ => S.contDiff_ratioAt l

theorem contDiff_large (k : ℕ) : ContDiff ℝ 1 fun p : Config t s => S.large p k :=
  contDiff_prod fun l _ => S.contDiff_ratioAt l

theorem contDiff_ratio (i k : ℕ) : ContDiff ℝ 1 fun p : Config t s => S.ratio p i k := by
  unfold ratio
  split_ifs
  · exact contDiff_prod fun l _ => S.contDiff_ratioAt l
  · exact contDiff_prod fun l _ => S.contDiff_ratioAt l
  · exact (S.contDiff_large i).mul (S.contDiff_small k)

theorem contDiff_chartAngle (k : Fin (t + s)) :
    ContDiff ℝ 1 fun p : Config t s => S.chartAngle p k := by
  obtain ⟨n, hn⟩ : ∃ n, n = (k : ℕ) := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    by_cases h : S.par k < k
    · rw [show (fun p => S.chartAngle p k) = fun p => S.chartAngle p (S.par k) +
          S.sign (S.order k) * S.small p k +
          Sum.elim (fun _ => 0) (fun l => (S.period l : ℝ) * (2 * Real.pi)) (S.order k) from
        funext fun p => by rw [chartAngle, dif_pos h]]
      exact ((ih _ (hn ▸ h) _ rfl).add (contDiff_const.mul (S.contDiff_small _))).add
        contDiff_const
    · rw [show (fun p => S.chartAngle p k) = fun p => S.coord p (S.order k) from
        funext fun p => by rw [chartAngle, dif_neg h]]
      exact S.contDiff_coord _

theorem contDiff_direction (v : Fin t) : ContDiff ℝ 1 fun p : Config t s => S.direction p v :=
  ((contDiff_apply ℝ (EuclideanSpace ℝ (Fin 3)) v).comp contDiff_snd).add
    ((contDiff_const.sub (S.contDiff_coord (Sum.inl v))).smul contDiff_const)

theorem differentiableAt_scale (hS : S.Valid) {p : Config t s} (hp : p ∈ S.positiveSet) {k : ℕ}
    (h1 : 1 ≤ k) (hk : k < t + s) : DifferentiableAt ℝ (fun q => S.scale q k) p := by
  have h := (S.scale_pos hp hS h1 hk).ne'
  unfold scale at h ⊢
  split_ifs at h ⊢
  · exact ((S.contDiff_large k).differentiable one_ne_zero p).fun_inv (fun e => h (by simp [e]))
  · exact (S.contDiff_small k).differentiable one_ne_zero p

variable {γ} in
theorem differentiableAt_chart (hγ : ContDiff ℝ ∞ γ) (hS : S.Valid) {p : Config t s}
    (hp : p ∈ S.positiveSet) : DifferentiableAt ℝ (S.chart γ) p := by
  have hU : ∀ k, DifferentiableAt ℝ (fun q => S.chartAngle q k) p := fun k =>
    (S.contDiff_chartAngle k).differentiable one_ne_zero p
  have hP : ∀ (n : ℕ) (k : Fin (t + s)), (k : ℕ) = n →
      DifferentiableAt ℝ (fun q => S.chartPoint γ q k) p := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hk
      cases hv : S.order k with
      | inr l =>
        simp only [S.chartPoint_inr γ hv]
        exact ((hγ.differentiable (by simp)).differentiableAt).comp p (hU k)
      | inl v =>
        have hk0 : (k : ℕ) ≠ 0 := fun h => by simpa [hv] using hS.root k h
        have hlt := hS.par_lt k hk0
        rw [show (fun q => S.chartPoint γ q k) = fun q => S.chartPoint γ q (S.par k) +
            S.scale q k • S.direction q v from
          funext fun q => by rw [chartPoint, dif_pos hlt, hv, Sum.elim_inl]]
        exact (ih _ (hk ▸ hlt) _ rfl).add
          ((S.differentiableAt_scale hS hp (Nat.one_le_iff_ne_zero.2 hk0) k.isLt).smul
            ((S.contDiff_direction v).differentiable one_ne_zero p))
  exact DifferentiableAt.prodMk (differentiableAt_pi.2 fun l => hU _)
    (differentiableAt_pi.2 fun v => hP _ _ rfl)

theorem isOpen_positiveSet : IsOpen S.positiveSet := by
  rw [show S.positiveSet = ⋂ l ∈ Finset.Ico 1 (t + s), {p | 0 < S.ratioAt p l} by
    ext p; simp [positiveSet]]
  exact isOpen_biInter_finset fun l _ =>
    isOpen_lt continuous_const (S.contDiff_ratioAt l).continuous

end Smooth

variable {γ} {a : ℝ}

/-- The size of the difference of a vertex to its partner. -/
theorem width_comparable (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ (2 * Real.pi))
    (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    (hb : ∀ u δ, |δ| ≤ Real.pi → a ≤ ‖chord γ (u, δ)‖ ∧ a * ‖chord γ (u, δ)‖ ≤ 1)
    (hS : S.Valid) {c : Config t s} (hc : S.Region γ c) {k : Fin (t + s)} (hk : (k : ℕ) ≠ 0) :
    a * S.width γ c k ≤ ‖S.point γ c k - S.point γ c (S.par k)‖ ∧
      a * ‖S.point γ c k - S.point γ c (S.par k)‖ ≤ S.width γ c k := by
  have hW := hc.width_pos k hk
  cases hv : S.order k with
  | inl v =>
    have hmax := hc.face_max k hk v hv
    set z := S.point γ c k - S.point γ c (S.par k) with hz
    have h1 : S.width γ c k ≤ ‖z‖ := by
      rw [width, hv, Sum.elim_inl]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, S.abs_sign, one_mul, ← hz, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le z _
    have h2 : ‖z‖ ≤ 2 * S.width γ c k := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_three]
      have h : ∀ i, ‖z i‖ ^ 2 ≤ S.width γ c k ^ 2 := fun i =>
        pow_le_pow_left₀ (norm_nonneg _) (hmax i) 2
      nlinarith [h 0, h 1, h 2]
    exact ⟨(mul_le_of_le_one_left hW.le (by linarith)).trans h1,
      by nlinarith [mul_le_mul_of_nonneg_left h2 ha.le]⟩
  | inr l =>
    obtain ⟨hpr, -⟩ := hS.leg k hk (by simp [hv])
    obtain ⟨l', hl'⟩ := Sum.isRight_iff.1 hpr
    have hle := hc.leg_short k hk (by simp [hv])
    have hu : c.1 l = c.1 l' + S.sign (Sum.inr l) * S.width γ c k +
        (S.period l : ℝ) * (2 * Real.pi) := by
      rw [width, hv, Sum.elim_inr, angle, hl', Sum.elim_inr, ← mul_assoc, S.sign_mul_sign, one_mul]
      ring
    have hz : S.point γ c k - S.point γ c (S.par k) = (S.sign (Sum.inr l) * S.width γ c k) •
        chord γ (c.1 l', S.sign (Sum.inr l) * S.width γ c k) := by
      rw [smul_chord hγ, point, point, hv, hl']
      change γ (c.1 l) - γ (c.1 l') = _
      rw [hu, (hper.int_mul (S.period l)) _]
    have habs : |S.sign (Sum.inr l) * S.width γ c k| = S.width γ c k := by
      rw [abs_mul, S.abs_sign, one_mul, abs_of_pos hW]
    obtain ⟨hlo, hhi⟩ := hb (c.1 l') _ (habs.le.trans hle)
    rw [hz, norm_smul, Real.norm_eq_abs, habs]
    constructor <;> nlinarith

/-- The coordinates of the configurations of a sector are bounded. -/
theorem exists_coordinates_bound (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    (hb : ∀ u δ, |δ| ≤ Real.pi → a ≤ ‖chord γ (u, δ)‖ ∧ a * ‖chord γ (u, δ)‖ ≤ 1)
    (hS : S.Valid) : ∃ B : ℝ, ∀ c, S.Region γ c → ‖S.coordinates γ c‖ ≤ B := by
  set B : ℝ := max (max (a⁻¹ * a⁻¹) 4) (2 * Real.pi) with hB
  refine ⟨2 * B + 2, fun c hc => ?_⟩
  have hB0 : 0 < B := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans (le_max_left _ _))
  have hW : ∀ j, (h1 : 1 ≤ j) → (hj : j < t + s) →
      a * S.widthAt γ c j ≤ ‖S.point γ c ⟨j, hj⟩ - S.point γ c (S.par ⟨j, hj⟩)‖ ∧
        a * ‖S.point γ c ⟨j, hj⟩ - S.point γ c (S.par ⟨j, hj⟩)‖ ≤ S.widthAt γ c j ∧
        0 < S.widthAt γ c j := fun j h1 hj => by
    have hk : ((⟨j, hj⟩ : Fin (t + s)) : ℕ) ≠ 0 := by simp; omega
    rw [widthAt, dif_pos hj]
    exact ⟨(S.width_comparable hγ hper ha ha2 hb hS hc hk).1,
      (S.width_comparable hγ hper ha ha2 hb hS hc hk).2, hc.width_pos _ hk⟩
  -- successive scales do not increase beyond a fixed factor
  have hstep : ∀ j, 1 ≤ j → j + 1 < t + s → S.widthAt γ c (j + 1) / S.widthAt γ c j ≤ B := by
    intro j h1 hj
    obtain ⟨-, hz, hpos⟩ := hW j h1 (by omega)
    obtain ⟨hz', -, -⟩ := hW (j + 1) (by omega) hj
    have hk : ((⟨j, by omega⟩ : Fin (t + s)) : ℕ) ≠ 0 := by simp; omega
    have hnear := hc.nearest ⟨j + 1, hj⟩ (by simp) _ _ (hS.par_lt _ hk)
      (by simp [Fin.le_def] : (⟨j, _⟩ : Fin (t + s)) ≤ ⟨j + 1, hj⟩)
    rw [norm_sub_rev (S.point γ c (S.par ⟨j, _⟩))] at hnear
    rw [div_le_iff₀ hpos]
    have h : a * (a * S.widthAt γ c (j + 1)) ≤ S.widthAt γ c j :=
      (mul_le_mul_of_nonneg_left (hz'.trans hnear) ha.le).trans hz
    have hB' : a⁻¹ * a⁻¹ ≤ B := (le_max_left _ _).trans (le_max_left _ _)
    calc S.widthAt γ c (j + 1) = a⁻¹ * a⁻¹ * (a * (a * S.widthAt γ c (j + 1))) := by
          field_simp
      _ ≤ B * S.widthAt γ c j := mul_le_mul hB' h
          (mul_nonneg ha.le (mul_nonneg ha.le (hW (j + 1) (by omega) hj).2.2.le)) hB0.le
  have hratio : ∀ j, 1 ≤ j → j < t + s →
      0 ≤ S.widthRatio γ c j ∧ S.widthRatio γ c j ≤ B := by
    intro j h1 hj
    have hpos := hS.one_le_cut
    have := S.cut.is_le
    refine ⟨le_of_lt ?_, ?_⟩
    · rw [← S.ratioAt_coordinates γ c h1 hj]
      exact S.coordinates_mem_positiveSet γ hS hc j (Finset.mem_Ico.2 ⟨h1, hj⟩)
    · unfold widthRatio
      split_ifs with h h' h''
      · have := hstep (j - 1) (by omega) (by omega)
        rwa [show j - 1 + 1 = j by omega] at this
      · rw [widthAt, dif_pos hj]
        exact (hc.small_scale _ (by simp; omega) h').trans
          ((le_max_right _ _).trans (le_max_left _ _))
      · have h4 := hc.large_scale ⟨j, hj⟩ (by simp; omega) (by simp; omega)
        rw [widthAt, dif_pos hj]
        exact (inv_le_one_of_one_le₀ (by linarith)).trans
          ((by norm_num : (1 : ℝ) ≤ 4).trans ((le_max_right _ _).trans (le_max_left _ _)))
      · exact hstep j h1 (by omega)
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (by linarith)).2 fun l => ?_,
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun v => ?_⟩
  · have hv : S.order (S.order.symm (Sum.inr l)) = Sum.inr l := Equiv.apply_symm_apply _ _
    simp only [coordinates]
    split_ifs with h0
    · have h := hc.root_angle _ h0
      rw [angle, hv, Sum.elim_inr] at h
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      linarith [h.2, le_max_right (max (a⁻¹ * a⁻¹) 4) (2 * Real.pi)]
    · obtain ⟨h1, h2⟩ := hratio _ (Nat.one_le_iff_ne_zero.2 h0) (Fin.is_lt _)
      rw [Real.norm_eq_abs, abs_of_nonneg h1]
      linarith
  · have hv : S.order (S.order.symm (Sum.inl v)) = Sum.inl v := Equiv.apply_symm_apply _ _
    have hk0 : (S.order.symm (Sum.inl v) : ℕ) ≠ 0 := fun h => by simpa using hS.root _ h
    obtain ⟨h1, h2⟩ := hratio _ (Nat.one_le_iff_ne_zero.2 hk0) (Fin.is_lt _)
    have hWp := hc.width_pos _ hk0
    have hmax := hc.face_max _ hk0 v hv
    simp only [coordinates]
    generalize S.order.symm (Sum.inl v) = k at h1 h2 hWp hmax hk0
    set z := S.point γ c k - S.point γ c (S.par k)
    have hcomp : ∀ i, |(S.width γ c k)⁻¹ * z i| ≤ 1 := fun i => by
      rw [abs_mul, abs_inv, abs_of_pos hWp, inv_mul_le_iff₀ hWp, mul_one]
      exact hmax i
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by linarith)]
    have hi : ∀ i, ‖((S.width γ c k)⁻¹ • z + (S.widthRatio γ c k - (S.width γ c k)⁻¹ *
        z (S.face v)) • EuclideanSpace.single (S.face v) (1 : ℝ)) i‖ ^ 2 ≤ (B + 1) ^ 2 := by
      intro i
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
        smul_eq_mul, Real.norm_eq_abs]
      split_ifs with hi
      · subst hi
        rw [mul_one, add_sub_cancel, abs_of_nonneg h1]
        linarith
      · rw [mul_zero, add_zero]
        linarith [hcomp i]
    rw [Fin.sum_univ_three]
    nlinarith [hi 0, hi 1, hi 2]

/-- **Factorisation.**  The difference of two vertices is a scale times a continuously
differentiable function, bounded below on the sector. -/
theorem exists_factor (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ (2 * Real.pi))
    (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    (hb : ∀ u δ, |δ| ≤ Real.pi → a ≤ ‖chord γ (u, δ)‖ ∧ a * ‖chord γ (u, δ)‖ ≤ 1)
    (hS : S.Valid) (i j : Fin (t + s)) (hij : i ≠ j) :
    ∃ (G : Config t s → EuclideanSpace ℝ (Fin 3)) (σ : Fin (t + s)) (b : ℝ),
      (σ : ℕ) ≠ 0 ∧ σ ≤ max i j ∧ ContDiff ℝ 1 G ∧ 0 < b ∧
      (∀ p ∈ S.positiveSet, S.chartPoint γ p i - S.chartPoint γ p j = S.scale p σ • G p) ∧
      ∀ c, S.Region γ c → b ≤ ‖G (S.coordinates γ c)‖ := by
  obtain ⟨n, hn⟩ : ∃ n, n = ((max i j : Fin (t + s)) : ℕ) := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing i j with
  | _ n ih =>
    wlog hlt : j < i generalizing i j
    · obtain ⟨G, σ, b, h1, h2, h3, h4, h5, h6⟩ := this j i hij.symm (by rw [hn, max_comm])
        (lt_of_le_of_ne (not_lt.1 hlt) hij)
      exact ⟨fun p => -G p, σ, b, h1, by rwa [max_comm], h3.neg, h4,
        fun p hp => by rw [smul_neg, ← h5 p hp, neg_sub], fun c hc => by simpa using h6 c hc⟩
    rw [max_eq_left hlt.le] at hn ⊢
    have hi : (i : ℕ) ≠ 0 := fun h => by simp [Fin.lt_def, h] at hlt
    have hpar := hS.par_lt i hi
    -- the difference to the partner
    obtain ⟨Θ, hΘc, hΘ⟩ : ∃ Θ : Config t s → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 Θ ∧
        ∀ p, S.chartPoint γ p i - S.chartPoint γ p (S.par i) = S.scale p i • Θ p := by
      cases hv : S.order i with
      | inl v =>
        refine ⟨fun p => S.direction p v, S.contDiff_direction v, fun p => ?_⟩
        rw [chartPoint, dif_pos hpar, hv, Sum.elim_inl, add_sub_cancel_left]
      | inr l =>
        obtain ⟨hpr, hcut⟩ := hS.leg i hi (by simp [hv])
        obtain ⟨l', hl'⟩ := Sum.isRight_iff.1 hpr
        refine ⟨fun p => S.sign (Sum.inr l) •
          chord γ (S.chartAngle p (S.par i), S.sign (Sum.inr l) * S.small p i),
          ContDiff.smul (f := fun _ => S.sign (Sum.inr l)) contDiff_const
            ((contDiff_chord hγ).comp (f := fun p =>
              (S.chartAngle p (S.par i), S.sign (Sum.inr l) * S.small p i))
              ((S.contDiff_chartAngle _).prodMk (contDiff_const.mul (S.contDiff_small _)))),
          fun p => ?_⟩
        rw [S.chartPoint_inr γ hv, S.chartPoint_inr γ hl', scale, if_neg (by omega), smul_smul,
          mul_comm (S.small p i), smul_chord hγ]
        conv_lhs => rw [chartAngle, dif_pos hpar, hv, Sum.elim_inr, (hper.int_mul (S.period l)) _]
    have hval : ∀ c, S.Region γ c → ∀ k, S.chartPoint γ (S.coordinates γ c) k = S.point γ c k :=
      fun c hc k => by
        rw [← S.knotPosition_chart, S.chart_coordinates γ hS c hc.width_pos]
        rfl
    have hscale : ∀ c, S.Region γ c → ∀ k : Fin (t + s), (k : ℕ) ≠ 0 →
        S.scale (S.coordinates γ c) k = S.width γ c k := fun c hc k hk => by
      rw [S.scale_coordinates γ c hS hc.width_pos (Nat.one_le_iff_ne_zero.2 hk) k.isLt, widthAt,
        dif_pos k.isLt]
    by_cases hj : S.par i = j
    · subst hj
      refine ⟨Θ, i, a, hi, le_rfl, hΘc, ha, fun p _ => hΘ p, fun c hc => ?_⟩
      have hW := hc.width_pos i hi
      have h := congrArg norm (hΘ (S.coordinates γ c))
      rw [hval c hc, hval c hc, hscale c hc i hi, norm_smul, Real.norm_of_nonneg hW.le] at h
      have h' := (S.width_comparable hγ hper ha ha2 hb hS hc hi).1
      rw [h, mul_comm a] at h'
      exact le_of_mul_le_mul_left h' hW
    · obtain ⟨G, σ, b, hσ0, hσ, hGc, hb0, hG, hGb⟩ := ih _ (by
          rw [hn, Fin.val_fin_lt]; exact max_lt hpar hlt) (S.par i) j hj rfl
      have hσi : (σ : ℕ) ≤ i := (Fin.le_def.1 hσ).trans (Fin.le_def.1 (max_lt hpar hlt).le)
      refine ⟨fun p => S.ratio p σ i • Θ p + G p, σ, b / 2, hσ0,
        hσ.trans (max_lt hpar hlt).le, ((S.contDiff_ratio σ i).smul hΘc).add hGc, half_pos hb0,
        fun p hp => ?_, fun c hc => ?_⟩
      · rw [smul_add, smul_smul, ← S.scale_eq_mul_ratio hp (Nat.one_le_iff_ne_zero.2 hσ0) hσi,
          ← hΘ, ← hG p hp, sub_add_sub_cancel]
      · have hp := S.coordinates_mem_positiveSet γ hS hc
        have hW := hc.width_pos σ hσ0
        have e1 : S.point γ c i - S.point γ c j = S.width γ c σ •
            (S.ratio (S.coordinates γ c) σ i • Θ (S.coordinates γ c) + G (S.coordinates γ c)) := by
          rw [← hscale c hc σ hσ0, smul_add, smul_smul,
            ← S.scale_eq_mul_ratio hp (Nat.one_le_iff_ne_zero.2 hσ0) hσi, ← hΘ, ← hG _ hp,
            sub_add_sub_cancel, hval c hc, hval c hc]
        have e2 : S.point γ c (S.par i) - S.point γ c j =
            S.width γ c σ • G (S.coordinates γ c) := by
          rw [← hscale c hc σ hσ0, ← hG _ hp, hval c hc, hval c hc]
        have h1 := hc.nearest i hi j i hlt le_rfl
        rw [norm_sub_rev (S.point γ c j)] at h1
        have h2 : ‖S.point γ c (S.par i) - S.point γ c j‖ ≤
            ‖S.point γ c i - S.point γ c (S.par i)‖ + ‖S.point γ c i - S.point γ c j‖ := by
          rw [norm_sub_rev (S.point γ c i) (S.point γ c (S.par i))]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        rw [e1, norm_smul, Real.norm_of_nonneg hW.le] at h1 h2
        rw [e2, norm_smul, Real.norm_of_nonneg hW.le] at h2
        have h3 := mul_le_mul_of_nonneg_left (hGb c hc) hW.le
        refine le_of_mul_le_mul_left ?_ hW
        linarith

end Sector

end Jacobi.Convergence
