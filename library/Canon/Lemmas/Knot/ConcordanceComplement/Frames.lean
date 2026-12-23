/-
Normal frames along the cylinders of a concordance.
-/
import Canon.Lemmas.Analysis.NormalPairExtension
import Canon.Lemmas.Knot.ConcordanceComplement.Cylinders
import Canon.Lemmas.Knot.TubeFrame
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Order.IntermediateValue

/-!
# Normal frames along the cylinders of a concordance

A frame across the lower curves extends along the cylinders of a concordance to a pair of normal
fields that are cones at both ends. Together with the position vector and the velocity of the
curves it orients `ℝ⁴` in the same way at both ends: the determinant of the tangent and normal
vectors of a cylinder never vanishes, and at the two ends the derivative in the second variable
is the position vector.

## Main results

* `Knot.ConcordanceCylinders.exists_normalFrames`: the extended frames.
-/

open scoped ContDiff RealInnerProductSpace
open Set Filter

namespace Knot

/-- The determinant of four vectors of `ℝ⁴`. -/
noncomputable def det₄ (v₀ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (Matrix.of fun (a b : Fin 4) => (![v₀, v₁, v₂, v₃] a) b).det

/-- The determinant of four vectors, scaled. -/
theorem det₄_smul (c₀ c₁ c₂ c₃ : ℝ) (v₀ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 4)) :
    det₄ (c₀ • v₀) (c₁ • v₁) (c₂ • v₂) (c₃ • v₃) = c₀ * c₁ * c₂ * c₃ * det₄ v₀ v₁ v₂ v₃ := by
  simp only [det₄, Tube.det_rows, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The determinant is unchanged when combinations of the first two vectors are subtracted from
the last two. -/
theorem det₄_sub (a b c d : ℝ) (v₀ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 4)) :
    det₄ v₀ v₁ (v₂ - a • v₀ - b • v₁) (v₃ - c • v₀ - d • v₁) = det₄ v₀ v₁ v₂ v₃ := by
  simp only [det₄, Tube.det_rows, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Two independent vectors orthogonal to two independent vectors complete them to a basis. -/
theorem det₄_ne_zero {v₀ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 4)} (h : PairPerp.Indep v₀ v₁)
    (h' : PairPerp.Indep v₂ v₃) (h₀₂ : ⟪v₀, v₂⟫ = 0) (h₀₃ : ⟪v₀, v₃⟫ = 0) (h₁₂ : ⟪v₁, v₂⟫ = 0)
    (h₁₃ : ⟪v₁, v₃⟫ = 0) : det₄ v₀ v₁ v₂ v₃ ≠ 0 := by
  intro hdet
  obtain ⟨c, hc, hcM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  have hsum : (c 0 • v₀ + c 1 • v₁) + (c 2 • v₂ + c 3 • v₃) = 0 := by
    ext j
    have hj := congrFun hcM j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
      Pi.zero_apply] at hj
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    rw [← add_assoc]
    exact hj
  have h0 : c 0 • v₀ + c 1 • v₁ = 0 := by
    have h2 := congrArg (fun e => ⟪c 0 • v₀ + c 1 • v₁, e⟫) hsum
    simp only [inner_zero_right, inner_add_right (c 0 • v₀ + c 1 • v₁) (c 0 • v₀ + c 1 • v₁)] at h2
    have h3 : ⟪c 0 • v₀ + c 1 • v₁, c 2 • v₂ + c 3 • v₃⟫ = 0 := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h₀₂, h₀₃, h₁₂, h₁₃, mul_zero, add_zero]
    rw [h3, add_zero] at h2
    exact inner_self_eq_zero.1 h2
  obtain ⟨e0, e1⟩ := h _ _ h0
  rw [h0, zero_add] at hsum
  obtain ⟨e2, e3⟩ := h' _ _ hsum
  exact hc (funext fun j => by fin_cases j <;> assumption)

/-- Projecting away from the first two vectors does not change the determinant. -/
theorem det₄_proj (x y v w : EuclideanSpace ℝ (Fin 4)) :
    det₄ x y (PairPerp.proj x y v) (PairPerp.proj x y w) = det₄ x y v w :=
  det₄_sub _ _ _ _ _ _ _ _

namespace ConcordanceCylinders

variable {m : ℕ} {p q : Fin m → ℝ → EuclideanSpace ℝ (Fin 4)} (C : ConcordanceCylinders p q)

include C in
/-- The lower curves are smooth. -/
theorem contDiff_bottom (i : Fin m) : ContDiff ℝ ∞ (p i) := by
  have : p i = fun t => C.toFun i (t, 0) := funext fun t => by
    rw [C.apply_of_lt i t 0 C.ε_pos, Real.exp_zero, one_smul]
  rw [this]
  exact (C.contDiff i).comp (contDiff_id.prodMk contDiff_const)

include C in
/-- The upper curves are smooth. -/
theorem contDiff_top (i : Fin m) : ContDiff ℝ ∞ (q i) := by
  have : q i = fun t => (Real.exp 1)⁻¹ • C.toFun i (t, 1) := funext fun t => by
    rw [C.apply_of_gt i t 1 (by linarith [C.ε_pos]), inv_smul_smul₀ (Real.exp_pos 1).ne']
  rw [this]
  exact ((C.contDiff i).comp (contDiff_id.prodMk contDiff_const)).const_smul _

/-- Where a map of the plane is a cone over a curve, its derivative in the second variable is the
map and that in the first variable is the cone over the velocity. -/
theorem fderiv_of_eventuallyEq_cone {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)}
    {c : ℝ → EuclideanSpace ℝ (Fin 4)} (hc : Differentiable ℝ c) {t u : ℝ}
    (h : ∀ᶠ z in nhds (t, u), G z = Real.exp z.2 • c z.1) :
    fderiv ℝ G (t, u) (1, 0) = Real.exp u • deriv c t ∧
      fderiv ℝ G (t, u) (0, 1) = Real.exp u • c t := by
  have h1 : HasFDerivAt ((fun z : ℝ × ℝ => Real.exp z.2) • fun z : ℝ × ℝ => c z.1) _ (t, u) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (t, u))).exp.smul
      ((hc t).hasFDerivAt.comp (t, u) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)
  have h2 : G =ᶠ[nhds (t, u)] (fun z : ℝ × ℝ => Real.exp z.2) • fun z : ℝ × ℝ => c z.1 := h
  rw [h2.fderiv_eq, h1.fderiv]
  constructor
  · simp [fderiv_eq_smul_deriv]
  · simp

/-- The derivatives at the lower end. -/
theorem fderiv_bottom (i : Fin m) {t u : ℝ} (hu : u ≤ 0) :
    fderiv ℝ (C.toFun i) (t, u) (1, 0) = Real.exp u • deriv (p i) t ∧
      fderiv ℝ (C.toFun i) (t, u) (0, 1) = C.toFun i (t, u) := by
  rw [C.apply_of_lt i t u (hu.trans_lt C.ε_pos)]
  refine fderiv_of_eventuallyEq_cone ((C.contDiff_bottom i).differentiable (by simp)) ?_
  filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
    (show (t, u).2 < C.ε from hu.trans_lt C.ε_pos)] with z hz
  exact C.apply_of_lt i z.1 z.2 hz

/-- The derivatives at the upper end. -/
theorem fderiv_top (i : Fin m) {t u : ℝ} (hu : 1 ≤ u) :
    fderiv ℝ (C.toFun i) (t, u) (1, 0) = Real.exp u • deriv (q i) t ∧
      fderiv ℝ (C.toFun i) (t, u) (0, 1) = C.toFun i (t, u) := by
  have h1 : 1 - C.ε < u := by linarith [C.ε_pos]
  rw [C.apply_of_gt i t u h1]
  refine fderiv_of_eventuallyEq_cone ((C.contDiff_top i).differentiable (by simp)) ?_
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
    (show 1 - C.ε < (t, u).2 from h1)] with z hz
  exact C.apply_of_gt i z.1 z.2 hz

/-- The cylinders miss the origin. -/
theorem ne_zero (i : Fin m) (z : ℝ × ℝ) : C.toFun i z ≠ 0 := by
  obtain ⟨t, u⟩ := z
  rcases le_or_gt u 0 with hu | hu
  · rw [C.apply_of_lt i t u (hu.trans_lt C.ε_pos), smul_ne_zero_iff]
    exact ⟨(Real.exp_pos u).ne', fun h => by simpa [h] using C.norm_bottom i t⟩
  rcases lt_or_ge u 1 with hu' | hu'
  · intro h
    have := (C.norm_mem i t u hu hu').1
    rw [h, norm_zero] at this
    linarith
  · rw [C.apply_of_gt i t u (by linarith [C.ε_pos]), smul_ne_zero_iff]
    exact ⟨(Real.exp_pos u).ne', fun h => by simpa [h] using C.norm_top i t⟩

/-- **Normal frames along the cylinders.** A frame across the lower curves with positive
determinant gives normal fields of bounded relative length along the cylinders that are cones at
both ends and positive there. -/
theorem exists_normalFrames {a₀ b₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin 4)}
    (ha : ∀ i, ContDiff ℝ ∞ (a₀ i)) (hb : ∀ i, ContDiff ℝ ∞ (b₀ i))
    (hap : ∀ i t, a₀ i (t + 2 * Real.pi) = a₀ i t) (hbp : ∀ i t, b₀ i (t + 2 * Real.pi) = b₀ i t)
    (hdet : ∀ i t, 0 < det₄ (p i t) (deriv (p i) t) (a₀ i t) (b₀ i t)) :
    ∃ A B : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 4),
      (∀ i, Continuous (A i) ∧ Continuous (B i)) ∧
      (∀ i t u, A i (t + 2 * Real.pi, u) = A i (t, u) ∧ B i (t + 2 * Real.pi, u) = B i (t, u)) ∧
      (∀ i x v, ⟪A i x, fderiv ℝ (C.toFun i) x v⟫ = 0 ∧
        ⟪B i x, fderiv ℝ (C.toFun i) x v⟫ = 0) ∧
      (∀ i x, PairPerp.Indep (A i x) (B i x)) ∧
      (∀ i t u, u ≤ 0 → A i (t, u) = Real.exp u • A i (t, 0) ∧
        B i (t, u) = Real.exp u • B i (t, 0)) ∧
      (∀ i t u, 1 ≤ u → A i (t, u) = Real.exp (u - 1) • A i (t, 1) ∧
        B i (t, u) = Real.exp (u - 1) • B i (t, 1)) ∧
      (∀ i, ∀ u : ℝ, u = 0 ∨ u = 1 → ContDiff ℝ ∞ (fun t => A i (t, u)) ∧
        ContDiff ℝ ∞ (fun t => B i (t, u)) ∧
        ∀ t, 0 < det₄ (C.toFun i (t, u)) (fderiv ℝ (C.toFun i) (t, u) (1, 0)) (A i (t, u))
          (B i (t, u))) ∧
      ∃ K : ℝ, ∀ i x, ‖A i x‖ + ‖B i x‖ ≤ K * ‖C.toFun i x‖ := by
  let X : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 4) :=
    fun i z => fderiv ℝ (C.toFun i) z (0, 1)
  let Y : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 4) :=
    fun i z => fderiv ℝ (C.toFun i) z (1, 0)
  have hcd : ∀ i (e : ℝ × ℝ), ContDiff ℝ ∞ fun z => fderiv ℝ (C.toFun i) z e := fun i e =>
    ((C.contDiff i).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hind : ∀ i z, PairPerp.Indep (X i z) (Y i z) := fun i z a b h => by
    have h1 : fderiv ℝ (C.toFun i) z (b, a) = 0 := by
      rw [show ((b, a) : ℝ × ℝ) = a • (0, 1) + b • (1, 0) by simp, map_add, map_smul, map_smul]
      exact h
    have h2 := C.injective_fderiv i z (h1.trans (map_zero _).symm)
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h2
    exact ⟨h2.2, h2.1⟩
  have hper : ∀ i (e : ℝ × ℝ) t u, fderiv ℝ (C.toFun i) (t + 2 * Real.pi, u) e =
      fderiv ℝ (C.toFun i) (t, u) e := by
    intro i e t u
    have h1 : (fun z : ℝ × ℝ => C.toFun i (z + (2 * Real.pi, 0))) = C.toFun i := funext fun z => by
      rw [show z + (2 * Real.pi, 0) = (z.1 + 2 * Real.pi, z.2) from Prod.ext rfl (add_zero z.2)]
      exact C.periodic i z.1 z.2
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := C.toFun i) (x := (t, u))
      ((2 * Real.pi, 0) : ℝ × ℝ)
    rw [h1] at h2
    rw [h2]
    simp
  have hbot : ∀ i t u, u ≤ 0 → X i (t, u) = Real.exp u • X i (t, 0) ∧
      Y i (t, u) = Real.exp u • Y i (t, 0) := by
    intro i t u hu
    simp only [X, Y, C.fderiv_bottom i hu, C.fderiv_bottom i le_rfl, Real.exp_zero, one_smul,
      C.apply_of_lt i t u (hu.trans_lt C.ε_pos), C.apply_of_lt i t 0 C.ε_pos, and_self]
  have htop : ∀ i t u, 1 ≤ u → X i (t, u) = Real.exp (u - 1) • X i (t, 1) ∧
      Y i (t, u) = Real.exp (u - 1) • Y i (t, 1) := by
    intro i t u hu
    have he : Real.exp u = Real.exp (u - 1) * Real.exp 1 := by
      rw [← Real.exp_add, sub_add_cancel]
    simp only [X, Y, C.fderiv_top i hu, C.fderiv_top i le_rfl, smul_smul, ← he,
      C.apply_of_gt i t u (by linarith [C.ε_pos]),
      C.apply_of_gt i t 1 (by linarith [C.ε_pos]), and_self]
  have hX0 : ∀ i t, X i (t, 0) = p i t := fun i t => by
    simp only [X, C.fderiv_bottom i le_rfl, C.apply_of_lt i t 0 C.ε_pos, Real.exp_zero, one_smul]
  have hY0 : ∀ i t, Y i (t, 0) = deriv (p i) t := fun i t => by
    simp only [Y, C.fderiv_bottom i le_rfl, Real.exp_zero, one_smul]
  have hline : ∀ u : ℝ, ContDiff ℝ ∞ fun t : ℝ => (t, u) := fun u =>
    contDiff_id.prodMk (contDiff_const (c := u))
  have hext : ∀ i, ∃ a b : ℝ × ℝ → EuclideanSpace ℝ (Fin 4), Continuous a ∧ Continuous b ∧
      (∀ u, ContDiff ℝ ∞ fun t => a (t, u)) ∧ (∀ u, ContDiff ℝ ∞ fun t => b (t, u)) ∧
      (∀ t u, a (t + 2 * Real.pi, u) = a (t, u)) ∧ (∀ t u, b (t + 2 * Real.pi, u) = b (t, u)) ∧
      (∀ z, ⟪X i z, a z⟫ = 0 ∧ ⟪Y i z, a z⟫ = 0) ∧ (∀ z, ⟪X i z, b z⟫ = 0 ∧ ⟪Y i z, b z⟫ = 0) ∧
      (∀ z, PairPerp.Indep (a z) (b z)) ∧
      (∀ t u, u ≤ 0 → a (t, u) = PairPerp.proj (X i (t, 0)) (Y i (t, 0)) (a₀ i t) ∧
        b (t, u) = PairPerp.proj (X i (t, 0)) (Y i (t, 0)) (b₀ i t)) ∧
      ∀ t u, 1 ≤ u → a (t, u) = a (t, 1) ∧ b (t, u) = b (t, 1) := by
    intro i
    refine PairPerp.exists_extension (hcd i _) (hcd i _) (hind i) (fun t u => hper i _ t u)
      (fun t u => hper i _ t u) (fun t u v hu h1 h2 => ?_) (fun t u v hu h1 h2 => ?_)
      (PairPerp.contDiff_proj ((hcd i _).comp (hline 0)) ((hcd i _).comp (hline 0)) (ha i)
        fun _ => hind i _)
      (PairPerp.contDiff_proj ((hcd i _).comp (hline 0)) ((hcd i _).comp (hline 0)) (hb i)
        fun _ => hind i _)
      (fun t => by simp only [X, Y, hper, hap])
      (fun t => by simp only [X, Y, hper, hbp])
      (fun t => PairPerp.inner_left_proj (hind i _) _)
      (fun t => PairPerp.inner_right_proj (hind i _) _)
      (fun t => PairPerp.inner_left_proj (hind i _) _)
      (fun t => PairPerp.inner_right_proj (hind i _) _) fun t α β h => ?_
    · change ⟪X i (t, u), v⟫ = 0 ∧ ⟪Y i (t, u), v⟫ = 0
      rw [(hbot i t u hu).1, (hbot i t u hu).2, real_inner_smul_left, real_inner_smul_left, h1, h2,
        mul_zero]
      exact ⟨rfl, rfl⟩
    · change ⟪X i (t, u), v⟫ = 0 ∧ ⟪Y i (t, u), v⟫ = 0
      rw [(htop i t u hu).1, (htop i t u hu).2, real_inner_smul_left, real_inner_smul_left, h1, h2,
        mul_zero]
      exact ⟨rfl, rfl⟩
    · -- the projected frame is still independent
      have hd := hdet i t
      rw [← hX0, ← hY0, ← det₄_proj] at hd
      by_contra hne
      refine hd.ne' ?_
      refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨![0, 0, α, β], fun hz => hne
        ⟨congrFun hz 2, congrFun hz 3⟩, funext fun j => ?_⟩
      have hj := congrArg (fun e : EuclideanSpace ℝ (Fin 4) => e j) h
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_four, X, Y] using hj
  choose a b hac hbc has hbs hape hbpe han hbn hi hl hh using hext
  let A : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun i z => ‖C.toFun i z‖ • a i z
  let B : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun i z => ‖C.toFun i z‖ • b i z
  have hGn : ∀ i z, 0 < ‖C.toFun i z‖ := fun i z => norm_pos_iff.2 (C.ne_zero i z)
  have hnb : ∀ i t u, u ≤ 0 → ‖C.toFun i (t, u)‖ = Real.exp u := fun i t u hu => by
    rw [C.apply_of_lt i t u (hu.trans_lt C.ε_pos), norm_smul, C.norm_bottom, mul_one,
      Real.norm_of_nonneg (Real.exp_pos u).le]
  have hnt : ∀ i t u, 1 ≤ u → ‖C.toFun i (t, u)‖ = Real.exp u := fun i t u hu => by
    rw [C.apply_of_gt i t u (by linarith [C.ε_pos]), norm_smul, C.norm_top, mul_one,
      Real.norm_of_nonneg (Real.exp_pos u).le]
  refine ⟨A, B, fun i => ⟨((C.contDiff i).continuous.norm).smul (hac i),
    ((C.contDiff i).continuous.norm).smul (hbc i)⟩, fun i t u => ?_, fun i z v => ?_,
    fun i z α β h => ?_, fun i t u hu => ?_, fun i t u hu => ?_, fun i u hu => ?_, ?_⟩
  · simp only [A, B, C.periodic, hape, hbpe, and_self]
  · have hv : fderiv ℝ (C.toFun i) z v = v.2 • X i z + v.1 • Y i z := by
      simp only [X, Y, ← map_smul, ← map_add]
      exact congrArg _ (by simp)
    constructor
    · rw [hv]
      simp only [A, inner_add_right, real_inner_smul_right,
        real_inner_comm (X i z), real_inner_comm (Y i z), han i z, mul_zero, add_zero]
    · rw [hv]
      simp only [B, inner_add_right, real_inner_smul_right,
        real_inner_comm (X i z), real_inner_comm (Y i z), hbn i z, mul_zero, add_zero]
  · simp only [A, B, smul_smul] at h
    obtain ⟨h1, h2⟩ := hi i z _ _ h
    exact ⟨(mul_eq_zero.1 h1).resolve_right (hGn i z).ne',
      (mul_eq_zero.1 h2).resolve_right (hGn i z).ne'⟩
  · simp only [A, B, hnb i t u hu, hnb i t 0 le_rfl, Real.exp_zero, one_smul, hl i t u hu,
      hl i t 0 le_rfl, and_self]
  · simp only [A, B, hnt i t u hu, hnt i t 1 le_rfl, hh i t u hu, smul_smul, ← Real.exp_add,
      sub_add_cancel, and_self]
  · let D : ℝ × ℝ → ℝ := fun z => det₄ (X i z) (Y i z) (a i z) (b i z)
    have hDc : Continuous D := by
      have := (hcd i (0, 1)).continuous
      have := (hcd i (1, 0)).continuous
      have := hac i
      have := hbc i
      simp only [D, X, Y, det₄]
      refine Continuous.matrix_det (continuous_matrix fun r c => ?_)
      fin_cases r <;> simp <;> fun_prop
    have hD0 : ∀ z, D z ≠ 0 := fun z => det₄_ne_zero (hind i z) (hi i z) (han i z).1 (hbn i z).1
      (han i z).2 (hbn i z).2
    have hpos : ∀ z, 0 < D z := fun z => by
      have h0 : 0 < D (0, 0) := by
        simp only [D, hl i 0 0 le_rfl]
        rw [det₄_proj, hX0, hY0]
        exact hdet i 0
      by_contra hneg
      obtain ⟨x, hx⟩ := intermediate_value_univ z (0, 0) hDc ⟨not_lt.1 hneg, h0.le⟩
      exact hD0 x hx
    have hCu : ∀ t, ‖C.toFun i (t, u)‖ = Real.exp u := fun t => by
      rcases hu with rfl | rfl
      exacts [hnb i t _ le_rfl, hnt i t _ le_rfl]
    have hXu : ∀ t, X i (t, u) = C.toFun i (t, u) := fun t => by
      rcases hu with rfl | rfl
      exacts [(C.fderiv_bottom i le_rfl).2, (C.fderiv_top i le_rfl).2]
    refine ⟨?_, ?_, fun t => ?_⟩
    · simp only [A, hCu]
      exact (has i u).const_smul _
    · simp only [B, hCu]
      exact (hbs i u).const_smul _
    · rw [← hXu, ← one_smul ℝ (X i (t, u)), ← one_smul ℝ (fderiv ℝ (C.toFun i) (t, u) (1, 0))]
      simp only [A, B, det₄_smul, one_mul, hCu]
      exact mul_pos (mul_pos (Real.exp_pos u) (Real.exp_pos u)) (hpos (t, u))
  · -- relative lengths are bounded
    have hbdd : ∀ i, ∃ K, ∀ z, ‖a i z‖ + ‖b i z‖ ≤ K := by
      intro i
      obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1)
        (((hac i).norm.add (hbc i).norm).continuousOn)
      refine ⟨K, fun ⟨t, u⟩ => ?_⟩
      have hp2 := Real.two_pi_pos
      obtain ⟨s, hs, hst⟩ := ((show Function.Periodic
        (fun s => ‖a i (s, u)‖ + ‖b i (s, u)‖) (2 * Real.pi) from fun s => by
          simp only [hape, hbpe]).exists_mem_Ico₀ hp2 t)
      have key : ∀ u' ∈ Icc (0 : ℝ) 1, ‖a i (s, u')‖ + ‖b i (s, u')‖ ≤ K := fun u' hu' =>
        (le_abs_self _).trans (hK (s, u') ⟨⟨hs.1, hs.2.le⟩, hu'⟩)
      rw [hst]
      rcases le_total u 0 with h | h
      · rw [(hl i s u h).1, (hl i s u h).2, ← (hl i s 0 le_rfl).1, ← (hl i s 0 le_rfl).2]
        exact key 0 ⟨le_rfl, zero_le_one⟩
      rcases le_total u 1 with h' | h'
      · exact key u ⟨h, h'⟩
      · rw [(hh i s u h').1, (hh i s u h').2]
        exact key 1 ⟨zero_le_one, le_rfl⟩
    choose K hK using hbdd
    refine ⟨∑ i, |K i|, fun i z => ?_⟩
    have h1 := (hK i z).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (K j)) (Finset.mem_univ i)))
    simp only [A, B, norm_smul, norm_norm]
    nlinarith [mul_le_mul_of_nonneg_left h1 (hGn i z).le]

end ConcordanceCylinders

end Knot
