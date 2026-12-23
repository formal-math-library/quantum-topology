/-
Smooth families of lines in the real plane.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.SmoothClass
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.PositiveModel
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smooth families of flags in rank two

A flag of the plane is a line.  A family of lines that matters on a set `R` only is smooth at a
point when it is spanned on `R` near the point by the first columns of invertible matrices with
smooth entries.  Attracting lines of smooth families of classes are smooth, and so are the
cross-ratios and the frames of smooth lines.

## Main definitions and statements

* `FurtherTheory.Faithful.SmoothFlagAt`: smooth families of flags.
* `FurtherTheory.Faithful.smoothFlagAt_attracting`: the attracting flag.
* `FurtherTheory.Faithful.exists_contDiffAt_edgeCoordinate`: cross-ratios.
* `FurtherTheory.Faithful.smoothClassOn_projFrame`: the frame of three flags.
-/

open Matrix FockGoncharov GarsideBaxter.DonaldsonThomas GarsideBaxter.HigherTeichmuller
open scoped ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Set E} {z : E}

/-- There are invertible matrices with entries smooth at `z` whose flags are `F` at the points of
`R` near `z`. -/
def SmoothFlagAt (R : Set E) (z : E) (F : E → RealFlag 2) : Prop :=
  ∃ G : E → GL (Fin 2) ℝ,
    (∀ i j, ContDiffAt ℝ ∞ (fun y => (G y : Matrix (Fin 2) (Fin 2) ℝ) i j) z) ∧
      ∀ᶠ y in 𝓝[R] z, (G y : RealFlag 2) = F y

/-- A smooth family of classes moves a smooth family of flags smoothly. -/
theorem SmoothClassOn.smul {f : E → PGL(2, ℝ)} {F : E → RealFlag 2} (hf : SmoothClassOn R {z} f)
    (hF : SmoothFlagAt R z F) : SmoothFlagAt R z fun y => f y • F y := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨hA, hf⟩ := hA z rfl
  obtain ⟨G, hG, hF⟩ := hF
  refine ⟨fun y => A y * G y, fun i j => ?_, ?_⟩
  · simp only [Units.val_mul, Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ => (hA i k).mul (hG k j)
  · filter_upwards [hf, hF] with y hfy hFy
    simp only [← hfy, ← hFy]
    rfl

/-- A class with decreasing absolute values in the frame of a line has that line as eigenspace of
the larger eigenvalue. -/
theorem exists_eigenvalues {P : PGL(2, ℝ)} {A : GL (Fin 2) ℝ} {F : RealFlag 2} {d : Fin 2 → ℝ}
    (hF : P • F = ((1 : GL (Fin 2) ℝ) : RealFlag 2))
    (h : IsTriangularClass (P * ProjGenLinGroup.mk A * P⁻¹) d) (hd : StrictAnti fun i => |d i|) :
    ∃ (q : GL (Fin 2) ℝ) (a b : ℝ), (q : RealFlag 2) = F ∧ |b| < |a| ∧ A.1.trace = a + b ∧
      A.1.det = a * b ∧ ∀ i, A.1 i 0 * q.1 0 0 + A.1 i 1 * q.1 1 0 = a * q.1 i 0 := by
  obtain ⟨p, rfl⟩ := ProjGenLinGroup.mk_surjective P
  obtain ⟨B, hB, e, hBd⟩ := h
  rw [← map_inv, ← map_mul, ← map_mul] at e
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 e
  have hC : ∀ i j, (p * A * p⁻¹).1 i j = u * B.1 i j := fun i j => by
    rw [← hu, Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply, mul_diagonal, mul_comm]
  have h10 : (p * A * p⁻¹).1 1 0 = 0 := by
    rw [hC, show B.1 1 0 = 0 from hB (show (0 : Fin 2) < 1 by decide), mul_zero]
  refine ⟨p⁻¹, u * d 0, u * d 1, ?_, ?_, ?_, ?_, fun i => ?_⟩
  · have h1 : ((p⁻¹ : GL (Fin 2) ℝ) : RealFlag 2) =
        (ProjGenLinGroup.mk p)⁻¹ • ((1 : GL (Fin 2) ℝ) : RealFlag 2) := by
      rw [← map_inv]
      exact congrArg _ (mul_one _).symm
    rw [h1, ← hF, inv_smul_smul]
  · rw [abs_mul, abs_mul]
    exact mul_lt_mul_of_pos_left (hd (show (0 : Fin 2) < 1 by decide)) (abs_pos.2 u.ne_zero)
  · have h1 : (p * A * p⁻¹).1.trace = A.1.trace := by
      rw [Units.val_mul, Units.val_mul, trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, Matrix.one_mul]
    rw [← h1, trace_fin_two, hC, hC, hBd, hBd]
  · have h1 : (p * A * p⁻¹).1.det = A.1.det := by
      rw [Units.val_mul, Units.val_mul, det_mul, det_mul, mul_right_comm, ← det_mul,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one, one_mul]
    rw [← h1, det_fin_two, h10, mul_zero, sub_zero, hC, hC, hBd, hBd]
  · have h1 : A * p⁻¹ = p⁻¹ * (p * A * p⁻¹) := by group
    have h2 := congrArg (fun M : GL (Fin 2) ℝ => M.1 i 0) h1
    simp only [Units.val_mul A, Units.val_mul p⁻¹, Matrix.mul_apply, Fin.sum_univ_two] at h2
    rw [h2, h10, mul_zero, add_zero, hC, hBd, mul_comm]

/-- **The attracting line of a smooth family of classes is smooth.** -/
theorem smoothFlagAt_attracting {f : E → PGL(2, ℝ)} (hf : SmoothClassOn R {z} f) (hz : z ∈ R)
    {F : E → RealFlag 2}
    (h : ∀ y ∈ R, ∃ (P : PGL(2, ℝ)) (d : Fin 2 → ℝ),
      P • F y = ((1 : GL (Fin 2) ℝ) : RealFlag 2) ∧ IsTriangularClass (P * f y * P⁻¹) d ∧
        StrictAnti fun i => |d i|) : SmoothFlagAt R z F := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨hA, hf⟩ := hA z rfl
  have key : ∀ y ∈ R, ProjGenLinGroup.mk (A y) = f y → ∃ (q : GL (Fin 2) ℝ) (a b : ℝ),
      (q : RealFlag 2) = F y ∧ |b| < |a| ∧ (A y).1.trace = a + b ∧ (A y).1.det = a * b ∧
        ∀ i, (A y).1 i 0 * q.1 0 0 + (A y).1 i 1 * q.1 1 0 = a * q.1 i 0 := fun y hy hfy => by
    obtain ⟨P, d, hF, hd, hanti⟩ := h y hy
    rw [← hfy] at hd
    exact exists_eigenvalues hF hd hanti
  set τ : E → ℝ := fun y => (A y).1.trace
  set δ : E → ℝ := fun y => (A y).1.det
  have hτ : ContDiffAt ℝ ∞ τ z := by
    simp only [τ, trace_fin_two]
    exact (hA 0 0).add (hA 1 1)
  have hδ : ContDiffAt ℝ ∞ δ z := by
    simp only [δ, det_fin_two]
    exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))
  obtain ⟨q, a, b, -, hab, hta, hda, -⟩ := key z hz (hf.self_of_nhdsWithin hz)
  have hdisc : τ z ^ 2 - 4 * δ z ≠ 0 := by
    simp only [τ, δ]
    rw [hta, hda, show (a + b) ^ 2 - 4 * (a * b) = (a - b) ^ 2 by ring]
    exact pow_ne_zero 2 (sub_ne_zero.2 fun e => hab.ne (by rw [e]))
  obtain ⟨ε, hε, hεz⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * τ z := by
    have h0 : τ z ≠ 0 := fun h0 => hab.ne (by
      rw [show a = -b by linarith [hta.symm.trans h0], abs_neg])
    rcases h0.lt_or_gt with h0 | h0
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  set μ : E → ℝ := fun y => (τ y - ε * √(τ y ^ 2 - 4 * δ y)) / 2
  have hμ : ContDiffAt ℝ ∞ μ z :=
    (hτ.sub (contDiffAt_const.mul (((hτ.pow 2).sub (contDiffAt_const.mul hδ)).sqrt
      hdisc))).div_const 2
  have hμb : ∀ y, 0 < ε * τ y → ∀ a b : ℝ, |b| < |a| → τ y = a + b → δ y = a * b → μ y = b := by
    intro y hy a b hab ht hd
    have h1 : √(τ y ^ 2 - 4 * δ y) = ε * (a - b) := by
      rw [ht, hd, show (a + b) ^ 2 - 4 * (a * b) = (a - b) ^ 2 by ring, Real.sqrt_sq_eq_abs]
      rw [ht] at hy
      rcases hε with rfl | rfl
      · rw [one_mul, abs_of_pos]
        cases abs_cases a <;> cases abs_cases b <;> linarith
      · rw [abs_of_neg]
        · ring
        · cases abs_cases a <;> cases abs_cases b <;> linarith
    simp only [μ]
    rw [h1, ht]
    rcases hε with rfl | rfl <;> ring
  set N : E → Matrix (Fin 2) (Fin 2) ℝ := fun y => (A y).1 - Matrix.scalar (Fin 2) (μ y) with hN
  have hNs : ∀ i j, ContDiffAt ℝ ∞ (fun y => N y i j) z := fun i j => by
    refine (hA i j).sub ?_
    by_cases hij : i = j
    · simpa [hij] using hμ
    · simpa [hij] using contDiffAt_const
  obtain ⟨k, hk⟩ : ∃ k, N z k k ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 := hμb z hεz a b hab hta hda
    have h2 := trace_fin_two (N z)
    rw [hall, hall, hN] at h2
    simp only [trace_sub, hta, h1, scalar_apply, trace_diagonal, Fin.sum_univ_two] at h2
    exact hab.ne (by rw [show a = b by linarith])
  have hkz : ∀ᶠ y in 𝓝 z, N y k k ≠ 0 := (hNs k k).continuousAt.eventually_ne hk
  have hdet : ∀ y, N y k k ≠ 0 →
      (!![N y 0 k, -N y 1 k; N y 1 k, N y 0 k] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
    intro y hy h0
    rw [det_fin_two_of] at h0
    have h1 : N y 0 k * N y 0 k + N y 1 k * N y 1 k = 0 := by linarith
    rw [mul_self_add_mul_self_eq_zero] at h1
    fin_cases k
    exacts [hy h1.1, hy h1.2]
  classical
  refine ⟨fun y => if h : N y k k ≠ 0 then GeneralLinearGroup.mkOfDetNeZero _ (hdet y h) else 1,
    fun i j => ?_, ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq (f := fun y =>
      (!![N y 0 k, -N y 1 k; N y 1 k, N y 0 k] : Matrix (Fin 2) (Fin 2) ℝ) i j) ?_ ?_
    · fin_cases i <;> fin_cases j
      exacts [hNs 0 k, (hNs 1 k).neg, hNs 1 k, hNs 0 k]
    · filter_upwards [hkz] with y hy
      simp only [dif_pos hy]
      rfl
  · filter_upwards [hf, self_mem_nhdsWithin, hkz.filter_mono nhdsWithin_le_nhds,
      ((continuousAt_const.mul hτ.continuousAt).eventually (lt_mem_nhds hεz)).filter_mono
        nhdsWithin_le_nhds] with y hfy hyR hky hεy
    simp only [dif_pos hky]
    obtain ⟨q, a, b, hq, hab, ht, hd, hv⟩ := key y hyR hfy
    have h1 := hμb y hεy a b hab ht hd
    have hNij : N y 0 0 = (A y).1 0 0 - b ∧ N y 0 1 = (A y).1 0 1 ∧ N y 1 0 = (A y).1 1 0 ∧
        N y 1 1 = (A y).1 1 1 - b := by simp [hN, h1]
    obtain ⟨n00, n01, n10, n11⟩ := hNij
    rw [trace_fin_two] at ht
    rw [det_fin_two] at hd
    have hpar : N y 0 k * q.1 1 0 - N y 1 k * q.1 0 0 = 0 := by
      have hab' : a - b ≠ 0 := sub_ne_zero.2 fun e => hab.ne (by rw [e])
      refine (mul_eq_zero.1 ?_).resolve_left hab'
      have h0 := hv 0
      have h1 := hv 1
      fin_cases k
      · simp only [Fin.zero_eta, n00, n10]
        linear_combination ((A y).1 1 0) * h0 - ((A y).1 0 0 - b) * h1 + q.1 1 0 * (hd - b * ht)
      · simp only [Fin.mk_one, n01, n11]
        linear_combination ((A y).1 1 1 - b) * h0 - ((A y).1 0 1) * h1 - q.1 0 0 * (hd - b * ht)
    rw [← hq, QuotientGroup.eq]
    intro i j hij
    obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 0 := by
      revert hij
      revert i j
      decide
    rw [Units.val_mul, Matrix.coe_units_inv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.inv_def,
      Ring.inverse_eq_inv', GeneralLinearGroup.val_mkOfDetNeZero, adjugate_fin_two_of]
    simp only [Matrix.smul_apply, smul_eq_mul, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one]
    linear_combination ((!![N y 0 k, -N y 1 k; N y 1 k, N y 0 k] : Matrix _ _ ℝ).det)⁻¹ * hpar

/-- **Cross-ratios of smooth lines are smooth** where they are not zero. -/
theorem exists_contDiffAt_edgeCoordinate {F : Fin 4 → E → RealFlag 2}
    (hF : ∀ i, SmoothFlagAt R z (F i)) (hz : z ∈ R)
    (h0 : edgeCoordinate (fun i => F i z) 1 ≠ 0) :
    ∃ T : E → ℝ, ContDiffAt ℝ ∞ T z ∧ ∀ᶠ y in 𝓝[R] z, edgeCoordinate (fun i => F i y) 1 = T y := by
  choose G hG hF using hF
  have e : ∀ᶠ y in 𝓝[R] z, edgeCoordinate (fun i => F i y) 1 =
      edgeCoordinate (fun i => (G i y : Flag ℝ 2)) 1 := by
    filter_upwards [Filter.eventually_all.2 hF] with y hy using
      congrArg (edgeCoordinate · 1) (funext fun i => (hy i).symm)
  have hdet : ∀ i j, ContDiffAt ℝ ∞ (fun y => (G i y).1 0 0 * (G j y).1 1 0 -
      (G i y).1 1 0 * (G j y).1 0 0) z := fun i j =>
    ((hG i 0 0).mul (hG j 1 0)).sub ((hG i 1 0).mul (hG j 0 0))
  rw [e.self_of_nhdsWithin hz] at h0
  refine ⟨_, ?_, e⟩
  simp only [edgeCoordinate_two (fun i => G i _)] at h0 ⊢
  exact ((hdet 0 3).mul (hdet 1 2)).div ((hdet 2 3).mul (hdet 0 1)) fun h =>
    h0 (by rw [h, div_zero])

/-- The frame matrix of three lines: its rows vanish on the second and on the first line. -/
theorem frameMatrix_two {K : Type*} [Field K] (g : Fin 3 → Matrix (Fin 2) (Fin 2) K)
    (i j : Fin 2) :
    frameMatrix g i j =
      (-1) ^ (i : ℕ) / (g i.rev.castSucc 0 0 * g 2 1 0 - g i.rev.castSucc 1 0 * g 2 0 0) *
        (g i.rev.castSucc 0 0 * Pi.single (M := fun _ => K) j 1 1 -
          g i.rev.castSucc 1 0 * Pi.single (M := fun _ => K) j 1 0) := by
  have h1 : ∀ g : Matrix (Fin 2) (Fin 2) K, prefixCols g 1 = [fun k => g k 0] := fun _ => rfl
  have h2 : ∀ u v : Fin 2 → K, rowsDet [u, v] = u 0 * v 1 - u 1 * v 0 := fun u v => det_fin_two _
  fin_cases i
  · show (-1) ^ 0 / rowsDet (prefixCols (g 0) 0 ++ (prefixCols (g 1) 1 ++ prefixCols (g 2) 1)) *
      rowsDet (prefixCols (g 0) 0 ++ (prefixCols (g 1) 1 ++ (prefixCols (g 2) 0 ++
        [Pi.single j 1]))) = _
    simp only [h1, prefixCols_zero, List.nil_append, List.cons_append, h2]
    rfl
  · show (-1) ^ 1 / rowsDet (prefixCols (g 0) 1 ++ (prefixCols (g 1) 0 ++ prefixCols (g 2) 1)) *
      rowsDet (prefixCols (g 0) 1 ++ (prefixCols (g 1) 0 ++ (prefixCols (g 2) 0 ++
        [Pi.single j 1]))) = _
    simp only [h1, prefixCols_zero, List.nil_append, List.cons_append, h2]
    rfl

/-- **The frame of three smooth lines is smooth.** -/
theorem smoothClassOn_projFrame {F : Fin 3 → E → RealFlag 2} (hF : ∀ i, SmoothFlagAt R z (F i))
    (hz : z ∈ R) (hgen : ∀ y ∈ R, IsGenericTriple fun i => F i y) :
    SmoothClassOn R {z} fun y => projFrame fun i => F i y := by
  classical
  choose G hG hF using hF
  have e : ∀ᶠ y in 𝓝[R] z, (fun i => F i y) = fun i => (G i y : Flag ℝ 2) := by
    filter_upwards [Filter.eventually_all.2 hF] with y hy using funext fun i => (hy i).symm
  have hgen' : ∀ᶠ y in 𝓝[R] z, IsGenericFrames fun i => (G i y : Matrix (Fin 2) (Fin 2) ℝ) := by
    filter_upwards [e, self_mem_nhdsWithin] with y hy hyR using
      (isGenericFrames_iff fun i => G i y).2 (hy ▸ hgen y hyR)
  have hdet := det_frameMatrix_ne_zero (hgen'.self_of_nhdsWithin hz)
  have hfm : ∀ i j, ContDiffAt ℝ ∞ (fun y =>
      frameMatrix (fun i => (G i y : Matrix (Fin 2) (Fin 2) ℝ)) i j) z := fun i j => by
    simp only [frameMatrix_two]
    refine (contDiffAt_const.div (((hG _ 0 0).mul (hG _ 1 0)).sub ((hG _ 1 0).mul (hG _ 0 0)))
      fun h => ?_).mul (((hG _ 0 0).mul contDiffAt_const).sub ((hG _ 1 0).mul contDiffAt_const))
    refine hdet (det_eq_zero_of_row_eq_zero i fun j => ?_)
    rw [frameMatrix_two, h, div_zero, zero_mul]
  have hdet' : ∀ᶠ y in 𝓝 z,
      (frameMatrix fun i => (G i y : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
    refine ContinuousAt.eventually_ne ?_ hdet
    simp only [det_fin_two]
    exact ((hfm 0 0).continuousAt.mul (hfm 1 1).continuousAt).sub
      ((hfm 0 1).continuousAt.mul (hfm 1 0).continuousAt)
  refine ⟨fun y => if h : (frameMatrix fun i => (G i y : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 then
    GeneralLinearGroup.mkOfDetNeZero _ h else 1, ?_⟩
  rintro _ rfl
  refine ⟨fun i j => (hfm i j).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hdet'] with y hy
    simp only [dif_pos hy]
    rfl
  · filter_upwards [e, hgen'] with y hy hyg
    simp only [dif_pos (det_frameMatrix_ne_zero hyg), hy]
    exact ((projFrame_mk (fun i => G i y) two_pos hyg).trans
      (dif_pos (det_frameMatrix_ne_zero hyg))).symm

end FurtherTheory.Faithful
