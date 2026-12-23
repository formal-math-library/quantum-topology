/-
Boxes of closed curves over the complement of a link, with bounds.
-/
import Canon.Lemmas.InstantonFloer.TangentField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.BoxDensity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.TemperateBound
import Canon.Lemmas.FurtherProofs.SingularForms.Hessian
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.Curves
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Boxes of closed curves

The solid tori of a system of loops over the complement of a link are injective on small balls, and
the densities of the volume there are bounded, with their inverses.  All constants are powers of the
size of the system.

## Main results

* `FurtherProofs.InstantonKnot.LoopSystem.exists_injOn_loop`: small balls.
* `FurtherProofs.InstantonKnot.LoopSystem.exists_density_le`: the densities.
* `FurtherProofs.InstantonKnot.LoopSystem.exists_mfderiv_loop_eq`: the differentials.
-/

open scoped Manifold ContDiff Quaternion NNReal RealInnerProductSpace Matrix Topology
open SingularInstanton Set Manifold MeasureTheory Metric Module

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- There is a basis of the times and the parameters of volume one, with small coordinates. -/
theorem exists_basis_plane : ∃ β : Basis (Fin 3) ℝ (ℝ × Plane),
    volume (parallelepiped β) = 1 ∧ ∀ v i, |β.repr v i| ≤ ‖v‖ := by
  let β := ((Basis.singleton (Fin 1) ℝ).prod
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).reindex finSumFinEquiv
  refine ⟨β, ?_, fun v i => ?_⟩
  · have h0 : (Basis.singleton (Fin 1) ℝ).addHaar = volume := by
      rw [Basis.addHaar_eq_iff]
      have h : (parallelepiped (Basis.singleton (Fin 1) ℝ) : Set ℝ) = Icc 0 1 := by
        rw [parallelepiped_eq_sum_segment]
        simp [segment_eq_Icc, one_nsmul]
      rw [Basis.coe_parallelepiped, h]
      simp
    have h : β.addHaar = volume := by
      rw [Basis.addHaar_reindex, Basis.prod_addHaar, OrthonormalBasis.addHaar_eq_volume, h0]
      rfl
    rw [← h, Basis.addHaar_self]
  · obtain ⟨i | i, rfl⟩ := (finSumFinEquiv (m := 1) (n := 2)).surjective i
    · simpa [β] using norm_fst_le v
    · have h := (PiLp.norm_apply_le v.2 i).trans (norm_snd_le v)
      simpa [β] using h

/-- A matrix which shortens no vector too much has a determinant which is not too small. -/
theorem one_le_mul_abs_det {M : Matrix (Fin 3) (Fin 3) ℝ} {s : ℝ}
    (hM : ∀ (c : Fin 3 → ℝ) i, |c i| ≤ s * √(∑ a, (c ᵥ* M) a ^ 2)) :
    1 ≤ 6 * s ^ 3 * |M.det| := by
  have h0 : M.det ≠ 0 := fun h => by
    obtain ⟨c, hc, h1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
    exact hc (funext fun i => by simpa [h1] using hM c i)
  have h1 (a i : Fin 3) : |M⁻¹ a i| ≤ s := by
    have h2 : M⁻¹ a ᵥ* M = (1 : Matrix (Fin 3) (Fin 3) ℝ) a := by
      rw [← Matrix.nonsing_inv_mul M h0.isUnit]
      rfl
    have h3 := hM (M⁻¹ a) i
    rw [h2] at h3
    simpa [Matrix.one_apply] using h3
  have h2 : |M⁻¹.det| ≤ 6 * s ^ 3 := by
    simpa [Nat.factorial] using Matrix.det_le (abv := AbsoluteValue.abs) h1
  calc 1 = |M⁻¹.det| * |M.det| := by
        rw [← abs_mul, ← Matrix.det_mul, M.nonsing_inv_mul h0.isUnit, Matrix.det_one, abs_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)

/-- The data of a cylinder function along a curve. -/
private abbrev LoopData : Type := ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) × (Fin 3 → Fin 3 → ℝ)

/-- The differentials of the curves in the left-invariant frame. -/
private def velocities (v : Fin 3 → ℝ × Plane) (w : LoopData × (ℝ × Plane →L[ℝ] LoopData)) :
    Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i a => ⟪(w.2 (v i)).1, w.1.1 * imUnit a⟫

private theorem hasTemperateGrowth_det {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : X → Matrix (Fin 3) (Fin 3) ℝ} (h : ∀ i a, Function.HasTemperateGrowth fun x => M x i a) :
    Function.HasTemperateGrowth fun x => (M x).det := by
  simp only [Matrix.det_fin_three]
  fun_prop

private theorem hasTemperateGrowth_density (v : Fin 3 → ℝ × Plane) : Function.HasTemperateGrowth
    fun w => (velocities v w).det ^ 2 * Matrix.det (Matrix.of w.1.2.2) := by
  have hL {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
      [NormedSpace ℝ Y] {f : X → Y} (L : X →L[ℝ] Y) (h : ∀ x, L x = f x) :
      Function.HasTemperateGrowth f := funext h ▸ L.hasTemperateGrowth
  let L := ℝ × Plane →L[ℝ] LoopData
  have h1 : Function.HasTemperateGrowth fun w : LoopData × L => w.1 :=
    hL (.fst ℝ LoopData L) fun _ => rfl
  have h2 (i : Fin 3) : Function.HasTemperateGrowth fun w : LoopData × L => w.2 (v i) :=
    hL ((ContinuousLinearMap.apply ℝ LoopData (v i)).comp (.snd ℝ LoopData L)) fun _ => rfl
  have h3 : Function.HasTemperateGrowth fun w : LoopData => w.1 := hL (.fst ℝ ℍ[ℝ] _) fun _ => rfl
  have h4 (i a : Fin 3) : Function.HasTemperateGrowth fun w : LoopData => w.2.2 i a :=
    hL ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℝ) i).comp
          ((ContinuousLinearMap.snd ℝ (Fin 3 → ℍ[ℝ]) (Fin 3 → Fin 3 → ℝ)).comp
            (.snd ℝ ℍ[ℝ] ((Fin 3 → ℍ[ℝ]) × (Fin 3 → Fin 3 → ℝ)))))) fun _ => rfl
  refine ((hasTemperateGrowth_det fun i a => ?_).fun_pow 2).fun_mul
    (hasTemperateGrowth_det fun i a => h4 i a |>.comp h1)
  exact (innerSL ℝ).bilinear_hasTemperateGrowth (𝕜 := ℝ) (h3.comp (h2 i))
    ((h3.comp h1).fun_mul (.const (imUnit a)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 3} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form}
  {F : QuaternionBundle T} {p : N → ℍ[ℝ]}

/-- The model connection is smooth on the manifold. -/
theorem IsReading.contMDiffAt_model (h : IsReading V G A₀ R F p) {y : N} (hy : p y ∈ V)
    (a : Fin 3) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => A₀ a (p z)) y := by
  obtain ⟨k, hk, h1⟩ := h.exists_gauge hy
  have hs := (T.isOpen_source k).mem_nhds hk
  have h2 (i : Fin 3) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (F.potential k i) y := by
    refine ((F.contMDiffOn_potential k i).contMDiffAt hs).congr_of_eventuallyEq ?_
    filter_upwards [hs] with z hz
    simp [(h1 z hz).2.1, Matrix.one_apply]
  refine (contMDiffAt_finsetSum (t := Finset.univ) fun i _ => (contMDiffAt_finsetSum
    (t := Finset.univ) fun d _ => (h.contMDiffAt_comp (h.smoothOn_gram a d) hy).mul
      (h.contMDiffAt_comp (h.smoothOn i d) hy)).smul (h2 i)).congr_of_eventuallyEq ?_
  filter_upwards [hs] with z hz
  obtain ⟨hz, -, -, h3⟩ := h1 z hz
  have h4 := sum_smul_sum_smul (G (p z) * (R (p z)).transpose) (R (p z)) (fun a => A₀ a (p z)) a
  have h5 := h.mul_mul_transpose hz
  rw [Matrix.mul_assoc, mul_eq_one_comm] at h5
  simp only [h5, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, ← h3] at h4
  exact h4.symm

/-- The differential of the projection to the sphere, in the left-invariant frame. -/
theorem IsReading.mfderiv_eq_sum (h : IsReading V G A₀ R F p) {y : N} (hy : p y ∈ V)
    {X : TangentSpace I y} {v : ℍ[ℝ]} (hv : mfderiv I 𝓘(ℝ, ℍ[ℝ]) p y X = v) :
    v = ∑ a, (∑ i, T.coeff i y X * R (p y) i a) • (p y * imUnit a) := by
  rw [← hv]
  conv_lhs => rw [← T.sum_coeff_smul y X]
  refine (map_sum (mfderiv I 𝓘(ℝ, ℍ[ℝ]) p y) _ _).trans ((Finset.sum_congr rfl fun i _ =>
    (map_smul (mfderiv I 𝓘(ℝ, ℍ[ℝ]) p y) _ _).trans
      (congrArg (fun v : ℍ[ℝ] => T.coeff i y X • v) (h.mfderiv_frame i hy))).trans ?_)
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

/-- The length of a combination of the left-invariant frame. -/
theorem norm_sum_smul_mul_imUnit_sq {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (c : Fin 3 → ℝ) :
    ‖∑ a, c a • (q * imUnit a)‖ ^ 2 = ∑ a, c a ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [real_inner_smul_right, inner_sum_smul_mul_imUnit hq, sq]

/-- The length of a tangent vector, in the left-invariant frame. -/
theorem IsReading.sum_gram (h : IsReading V G A₀ R F p) {x : ℍ[ℝ]} (hx : x ∈ V) (c : Fin 3 → ℝ) :
    ∑ a, ∑ b, (∑ i, c i * R x i a) * G x a b * ∑ i, c i * R x i b = ∑ i, c i ^ 2 := by
  have h1 : (c ᵥ* R x) ⬝ᵥ (G x *ᵥ (c ᵥ* R x)) = c ⬝ᵥ c := by
    rw [← Matrix.mulVec_transpose (R x) c, Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h.mul_mul_transpose hx,
      Matrix.one_mulVec]
  simpa [dotProduct, Matrix.mulVec, Matrix.vecMul, Finset.mul_sum, mul_assoc, sq] using h1

namespace LoopSystem

variable {ι : Type} {S : LoopSystem F ι} {j : ι}

/-- The data along the loops are smooth. -/
theorem contDiff_data (h : IsReading V G A₀ R F p) (hS : ∀ z, p (S.loop j z) ∈ V) :
    ContDiff ℝ ∞ fun z => (p (S.loop j z), fun a => A₀ a (p (S.loop j z)),
      fun a b => G (p (S.loop j z)) a b) := by
  have hl := S.contMDiff_loop j
  refine (h.contMDiff.comp hl).contDiff.prodMk (.prodMk (contDiff_pi.2 fun a => ?_)
    (contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_))
  · exact ContMDiff.contDiff fun z => (h.contMDiffAt_model (hS z) a).comp z (hl z)
  · exact ContMDiff.contDiff fun z =>
      (h.contMDiffAt_comp (h.smoothOn_gram a b) (hS z)).comp z (hl z)

/-- The derivatives of the loops. -/
theorem HasSize.norm_iteratedFDeriv_le {m : ℕ} {s : ℝ≥0} (hS : S.HasSize V G A₀ p m s)
    (h : IsReading V G A₀ R F p) (j : ι) {i : ℕ} (hi : i ≤ m) {z : ℝ × Plane} (hz : ‖z.2‖ < 1) :
    ‖iteratedFDeriv ℝ i (fun z => p (S.loop j z)) z‖ ≤ s := by
  obtain ⟨r, hr, -⟩ := hS.exists_isStandard
  have h1 := (ContinuousLinearMap.fst ℝ ℍ[ℝ] ((Fin 3 → ℍ[ℝ]) ×
    (Fin 3 → Fin 3 → ℝ))).norm_iteratedFDeriv_comp_left (x := z) (n := i)
      (contDiff_data h (hr.mem j)).contDiffAt (mod_cast le_top)
  refine h1.trans ((mul_le_of_le_one_left (norm_nonneg _)
    (ContinuousLinearMap.norm_fst_le ..)).trans (hS.curve j i hi z hz))

/-- **Small balls.** -/
theorem exists_injOn_loop (h : IsReading V G A₀ R F p) : ∃ (C : ℝ≥0) (n : ℕ), ∀ {ι : Type}
    (S : LoopSystem F ι) (s : ℝ≥0), S.HasSize V G A₀ p 2 s → ∀ (j : ι) (c : ℝ × Plane) (δ : ℝ≥0),
      C * s ^ n * δ ≤ 1 → InjOn (S.loop j) (ball c δ ∩ {z | ‖z.2‖ < 1}) := by
  refine ⟨3, 2, fun S s hS j c δ hδ z hz z' hz' hzz => ?_⟩
  have hU : Convex ℝ (ball c δ ∩ {z : ℝ × Plane | ‖z.2‖ < 1}) :=
    (convex_ball c δ).inter fun x hx y hy a b ha hb hab => mem_ball_zero_iff.1
      (convex_ball (0 : Plane) 1 (mem_ball_zero_iff.2 hx) (mem_ball_zero_iff.2 hy) ha hb hab)
  have hq : ContDiff ℝ ∞ fun z => p (S.loop j z) := (h.contMDiff.comp (S.contMDiff_loop j)).contDiff
  have h1 (w : ℝ × Plane) (hw : w ∈ ball c δ ∩ {z : ℝ × Plane | ‖z.2‖ < 1}) :
      ‖fderiv ℝ (fun z => p (S.loop j z)) w - fderiv ℝ (fun z => p (S.loop j z)) z'‖ ≤
        s * (2 * δ) := by
    refine (hU.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ fun z => p (S.loop j z))
      (C := s) (fun x _ => ((hq.fderiv_right (m := ∞) (by simp)).differentiable
        (by simp) x)) (fun x hx => ?_) hz' hw).trans (mul_le_mul_of_nonneg_left ?_ s.coe_nonneg)
    · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact hS.norm_iteratedFDeriv_le h j le_rfl hx.2
    · rw [← dist_eq_norm]
      linarith [dist_triangle_right w z' c, mem_ball.1 hw.1, mem_ball.1 hz'.1]
  have h2 := hU.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := fun z => p (S.loop j z))
    (fun x _ => hq.differentiable (by simp) x) h1 hz' hz
  have h3 := hS.norm_le j z' (z - z') hz'.2
  simp only [hzz, sub_self, zero_sub, norm_neg] at h2
  have h4 : 3 * (s : ℝ) ^ 2 * δ ≤ 1 := by exact_mod_cast hδ
  have h5 : ‖z - z'‖ ≤ 2 / 3 * ‖z - z'‖ := by
    refine h3.trans ((mul_le_mul_of_nonneg_left h2 s.coe_nonneg).trans ?_)
    have h6 := mul_le_mul_of_nonneg_right h4 (norm_nonneg (z - z'))
    linarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

/-- The velocities on the sphere. -/
private theorem fderiv_loop (h : IsReading V G A₀ R F p) {z : ℝ × Plane}
    (hz : p (S.loop j z) ∈ V) (v : ℝ × Plane) : fderiv ℝ (fun z => p (S.loop j z)) z v =
      ∑ a, (∑ i, T.coeff i (S.loop j z) (mfderiv 𝓘(ℝ, ℝ × Plane) I (S.loop j) z v) *
        R (p (S.loop j z)) i a) • (p (S.loop j z) * imUnit a) := by
  refine h.mfderiv_eq_sum hz ?_
  have h1 := mfderiv_comp z (h.contMDiff.mdifferentiableAt (by simp) (x := S.loop j z))
    ((S.contMDiff_loop j).mdifferentiableAt (by simp))
  rw [← mfderiv_eq_fderiv]
  exact (congrArg (fun L => L v) h1).symm

/-- The components of the velocities on the sphere. -/
private theorem inner_fderiv_loop (h : IsReading V G A₀ R F p) {z : ℝ × Plane}
    (hz : p (S.loop j z) ∈ V) (v : ℝ × Plane) (a : Fin 3) :
    ⟪fderiv ℝ (fun z => p (S.loop j z)) z v, p (S.loop j z) * imUnit a⟫ =
      ∑ i, T.coeff i (S.loop j z) (mfderiv 𝓘(ℝ, ℝ × Plane) I (S.loop j) z v) *
        R (p (S.loop j z)) i a := by
  rw [fderiv_loop h hz, inner_sum_smul_mul_imUnit (h.norm_eq_one _)]

/-- **The differentials** of the loops in the orthonormal frame. -/
theorem exists_mfderiv_loop_eq (h : IsReading V G A₀ R F p) : ∃ (C : ℝ≥0) (n : ℕ),
    ∀ {ι : Type} (S : LoopSystem F ι) (s : ℝ≥0), S.HasSize V G A₀ p 1 s →
      ∀ (j : ι) (z v : ℝ × Plane), ‖z.2‖ ≤ 1 → ∃ c : Fin 3 → ℝ,
        mfderiv 𝓘(ℝ, ℝ × Plane) I (S.loop j) z v = ∑ i, c i • T.frame i (S.loop j z) ∧
          ∀ i, |c i| ≤ C * s ^ n * ‖v‖ := by
  refine ⟨3, 2, fun S s hS j z v hz => ⟨_, (T.sum_coeff_smul _ _).symm, fun i => ?_⟩⟩
  obtain ⟨r, hr, -⟩ := hS.exists_isStandard
  have hd := contDiff_data h (hr.mem j)
  have hs : (1 : ℝ) ≤ s := hS.one_le
  -- the square of the length of the velocity
  let ξ (z : ℝ × Plane) (a : Fin 3) : ℝ :=
    ⟪fderiv ℝ (fun z => p (S.loop j z)) z v, p (S.loop j z) * imUnit a⟫
  have h1 (z : ℝ × Plane) : ∑ a, ∑ b, ξ z a * G (p (S.loop j z)) a b * ξ z b =
      ∑ i, T.coeff i (S.loop j z) (mfderiv 𝓘(ℝ, ℝ × Plane) I (S.loop j) z v) ^ 2 := by
    simp only [ξ, inner_fderiv_loop h (hr.mem j z)]
    exact h.sum_gram (hr.mem j z) _
  have h2 : Continuous fun z => ∑ a, ∑ b, ξ z a * G (p (S.loop j z)) a b * ξ z b := by
    have h3 : Continuous fun z => p (S.loop j z) := hd.continuous.fst
    have h4 (a b : Fin 3) : Continuous fun z => G (p (S.loop j z)) a b :=
      (continuous_apply b).comp ((continuous_apply a).comp hd.continuous.snd.snd)
    have h5 (a : Fin 3) : Continuous fun z => ξ z a :=
      ((hd.fst.continuous_fderiv (by simp)).clm_apply continuous_const).inner
        (h3.mul continuous_const)
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((h5 a).mul (h4 a b)).mul (h5 b)
  have h3 : closure {z : ℝ × Plane | ‖z.2‖ < 1} ⊆
      {z | ∑ a, ∑ b, ξ z a * G (p (S.loop j z)) a b * ξ z b ≤ (3 * s ^ 2 * ‖v‖) ^ 2} := by
    refine closure_minimal (fun z hz => ?_) (isClosed_le h2 continuous_const)
    have h3 (a : Fin 3) : |ξ z a| ≤ s * ‖v‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_mul, norm_imUnit, h.norm_eq_one, one_mul, mul_one]
      refine ((fderiv ℝ (fun z => p (S.loop j z)) z).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
      rw [← norm_iteratedFDeriv_one]
      exact hS.norm_iteratedFDeriv_le h j le_rfl hz
    have h4 (a b : Fin 3) : |G (p (S.loop j z)) a b| ≤ s := by
      have h5 := norm_iteratedFDeriv_zero.symm.trans_le (hS.curve j 0 (Nat.zero_le 1) z hz)
      exact (((norm_le_pi_norm (G (p (S.loop j z)) a) b).trans
        (norm_le_pi_norm (fun a b => G (p (S.loop j z)) a b) a)).trans
          ((norm_snd_le (fun a => A₀ a (p (S.loop j z)), fun a b => G (p (S.loop j z)) a b)).trans
            (norm_snd_le (p (S.loop j z), _)))).trans h5
    have h5 (a b : Fin 3) : ξ z a * G (p (S.loop j z)) a b * ξ z b ≤ s ^ 4 * ‖v‖ ^ 2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      calc _ ≤ s * ‖v‖ * s * (s * ‖v‖) := by
            gcongr
            exacts [h3 a, h4 a b, h3 b]
        _ = s ^ 3 * ‖v‖ ^ 2 := by ring
        _ ≤ _ := by
          gcongr
          norm_num
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h5 a b).trans (le_of_eq ?_)
    simp
    ring
  have h4 : z ∈ closure {z : ℝ × Plane | ‖z.2‖ < 1} := by
    have h5 : {z : ℝ × Plane | ‖z.2‖ < 1} = univ ×ˢ ball 0 1 := by
      ext z
      simp
    rw [h5, closure_prod_eq, closure_univ, closure_ball _ one_ne_zero]
    exact ⟨mem_univ _, mem_closedBall_zero_iff.2 hz⟩
  have h5 := h3 h4
  rw [mem_ofPred_eq, h1] at h5
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  exact (Finset.single_le_sum (f := fun i => T.coeff i (S.loop j z) _ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h5

/-- The data along the loops, with their differentials. -/
private def jet (S : LoopSystem F ι) (G : Gram) (A₀ : Form) (p : N → ℍ[ℝ]) (j : ι)
    (z : ℝ × Plane) : LoopData × (ℝ × Plane →L[ℝ] LoopData) :=
  ((p (S.loop j z), fun a => A₀ a (p (S.loop j z)), fun a b => G (p (S.loop j z)) a b),
    fderiv ℝ (fun z => ((p (S.loop j z), fun a => A₀ a (p (S.loop j z)),
      fun a b => G (p (S.loop j z)) a b) : LoopData)) z)

section

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [BoundarylessManifold I N]

/-- **The densities** of the volume in a box. -/
theorem exists_density_le (h : IsReading V G A₀ R F p) (m : ℕ) : ∃ (C : ℝ≥0) (n : ℕ),
    ∀ {ι : Type} (S : LoopSystem F ι) (s : ℝ≥0), S.HasSize V G A₀ p (m + 1) s →
      ∀ (j : ι) (b : Box T (S.loop j)), ∀ z ∈ b.map.source, ‖z.2‖ < 1 →
        (∀ i ≤ m, ‖iteratedFDeriv ℝ i b.density z‖₊ ≤ C * s ^ n) ∧
          1 ≤ C * s ^ n * b.density z := by
  obtain ⟨β, hβ, hβv⟩ := exists_basis_plane
  obtain ⟨C, n, hC⟩ := exists_norm_iteratedFDeriv_temperate_le (X := ℝ × Plane)
    (hasTemperateGrowth_density β) m
  obtain ⟨C', hC'⟩ := exists_norm_iteratedFDeriv_sqrt_le (X := ℝ × Plane) m
  refine ⟨(C' + 1) * (C + 36) ^ (2 * m + 1), (n + 7) * (2 * m + 1), fun S s hS j b z hz hz1 => ?_⟩
  obtain ⟨r, hr, -⟩ := hS.exists_isStandard
  have hd := contDiff_data h (hr.mem j)
  have hJ : ContDiff ℝ ∞ (jet S G A₀ p j) := hd.prodMk (hd.fderiv_right (by simp))
  have hJs (i : ℕ) (hi : i ≤ m) : ‖iteratedFDeriv ℝ i (jet S G A₀ p j) z‖ ≤ s := by
    have h1 := iteratedFDeriv_prodMk (i := i) (n := ∞) (x := z) hd.contDiffAt
      (hd.fderiv_right (m := ∞) (by simp)).contDiffAt (mod_cast le_top)
    refine (congrArg norm h1).trans_le ?_
    rw [ContinuousMultilinearMap.opNorm_prod, norm_iteratedFDeriv_fderiv]
    exact max_le (hS.curve j i (by lia) z hz1) (hS.curve j (i + 1) (by lia) z hz1)
  set P : ℝ × Plane → ℝ := fun y => (velocities β (jet S G A₀ p j y)).det ^ 2 *
    Matrix.det (Matrix.of (jet S G A₀ p j y).1.2.2)
  have hP : ContDiff ℝ ∞ P := (hasTemperateGrowth_density β).1.comp hJ
  let c (y : ℝ × Plane) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i l =>
    T.coeff l (S.loop j y) (mfderiv 𝓘(ℝ, ℝ × Plane) I (S.loop j) y (β i))
  have hv (y : ℝ × Plane) : velocities β (jet S G A₀ p j y) = c y * R (p (S.loop j y)) := by
    ext i a
    rw [Matrix.mul_apply]
    refine Eq.trans ?_ (inner_fderiv_loop h (hr.mem j y) (β i) a)
    have h1 := fderiv.fst (hd.differentiable (by simp) y)
    exact congrArg (fun L => ⟪L (β i), p (S.loop j y) * imUnit a⟫) h1.symm
  have hPc (y : ℝ × Plane) : P y = (c y).det ^ 2 := by
    have h1 := congrArg Matrix.det (h.mul_mul_transpose (hr.mem j y))
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    have h2 : Matrix.of (jet S G A₀ p j y).1.2.2 = G (p (S.loop j y)) := rfl
    simp only [P, hv, Matrix.det_mul, h2]
    linear_combination (c y).det ^ 2 * h1
  have : (volume : Measure (ℝ × Plane)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hb (y : ℝ × Plane) (hy : y ∈ b.map.source) : b.density y = √(P y) := by
    rw [hPc, Real.sqrt_sq_eq_abs]
    exact b.density_eq (S.contMDiff_loop j) β hβ hy fun i => (T.sum_coeff_smul _ _).symm
  have hPz : 1 ≤ 36 * (s : ℝ) ^ 7 * P z := by
    have h1 : 1 ≤ 6 * (s : ℝ) ^ 3 * |(velocities β (jet S G A₀ p j z)).det| := by
      refine one_le_mul_abs_det fun c i => ?_
      have h2 : c i = β.repr (∑ i, c i • β i) i := by rw [β.repr_sum_self]
      rw [h2]
      refine (hβv _ i).trans ((hS.norm_le j z _ hz1).trans
        (mul_le_mul_of_nonneg_left (le_of_eq ?_) s.coe_nonneg))
      rw [← Real.sqrt_sq (norm_nonneg _), fderiv_loop h (hr.mem j z),
        norm_sum_smul_mul_imUnit_sq (h.norm_eq_one _)]
      refine congrArg _ (Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) ?_)
      rw [← inner_fderiv_loop h (hr.mem j z), map_sum, sum_inner, hv, Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, real_inner_smul_left, inner_fderiv_loop h (hr.mem j z), Matrix.mul_apply]
      rfl
    have h2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1 (n := 2)) (hS.one_le_det j z hz1)
    have h3 : P z = (velocities β (jet S G A₀ p j z)).det ^ 2 * (G (p (S.loop j z))).det := rfl
    refine h2.trans_eq ?_
    rw [mul_pow, sq_abs, h3]
    ring
  set B : ℝ≥0 := (C + 36) * s ^ (n + 7)
  have hs (k : ℕ) : 1 ≤ s ^ k := one_le_pow₀ hS.one_le
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (le_add_left (by norm_num)) (hs _)
  have hB1 : C * s ^ n ≤ B := mul_le_mul' le_self_add (pow_le_pow_right₀ hS.one_le (by lia))
  have hB2 : 1 ≤ B * P z := by
    have h1 : 36 * s ^ 7 ≤ B := mul_le_mul' le_add_self (pow_le_pow_right₀ hS.one_le (by lia))
    have h2 : 0 ≤ P z := hPc z ▸ sq_nonneg _
    exact hPz.trans (mul_le_mul_of_nonneg_right (mod_cast h1) h2)
  have hD : (C' + 1) * (C + 36) ^ (2 * m + 1) * s ^ ((n + 7) * (2 * m + 1)) =
      (C' + 1) * B ^ (2 * m + 1) := by
    rw [mul_assoc, pow_mul, ← mul_pow]
  refine ⟨fun i hi => ?_, ?_⟩
  · have h1 : b.density =ᶠ[𝓝 z] fun y => √(P y) := by
      filter_upwards [b.map.open_source.mem_nhds hz] with y hy using hb y hy
    have h2 := hC' P hP z B hB hB2
      (fun i hi => (hC _ hJ z s hS.one_le hJs i hi).trans (mod_cast hB1)) i hi
    rw [hD, (h1.iteratedFDeriv ℝ i).eq_of_nhds]
    exact (show _ ≤ C' * B ^ (2 * m + 1) from mod_cast h2).trans (mul_le_mul' le_self_add le_rfl)
  · have h1 : 1 ≤ B * √(P z) := by
      rw [← Real.sqrt_sq B.coe_nonneg, ← Real.sqrt_mul (sq_nonneg _), sq, mul_assoc]
      exact Real.one_le_sqrt.2 (one_le_mul_of_one_le_of_one_le (mod_cast hB) hB2)
    have h2 : B ≤ (C' + 1) * B ^ (2 * m + 1) :=
      (le_self_pow₀ hB (by lia)).trans (le_mul_of_one_le_left' le_add_self)
    rw [← NNReal.coe_pow, ← NNReal.coe_mul, hD, hb z hz]
    exact h1.trans (mul_le_mul_of_nonneg_right (mod_cast h2) (Real.sqrt_nonneg _))

end

end LoopSystem

end FurtherProofs.InstantonKnot
