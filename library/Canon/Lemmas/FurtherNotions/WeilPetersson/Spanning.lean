/-
Twist vectors span the directions of the lambda lengths, up to the rescaling of horocycles.
-/
import Canon.Lemmas.Teichmuller.Penner.LambdaAnalytic
import Canon.Lemmas.Teichmuller.Penner.WPGauge
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Twist vectors span

In the logarithms of the lambda lengths of an ideal triangulation, a direction along which the
length of every closed geodesic is stationary only rescales the horocycles: the two parabolic
deck transformations `a` and `b` at the ends of an edge give the hyperbolic `a b⁻¹`, whose trace is
`2 + h h' λ²`.  Such a direction lies in the kernel of the two-form of the triangulation.  As the
two-form pairs the twist vector of a closed geodesic with the derivative of its length, every
direction is a combination of twist vectors and a direction in the kernel.

## Main statements

* `FurtherNotions.WeilPetersson.exists_ends_of_stationary`: the directions that keep all lengths.
* `FurtherNotions.WeilPetersson.exists_eq_sum_twist_add`: the decomposition.
* `FurtherNotions.WeilPetersson.IsTwist.fderiv_axisLength`: lengths along a twist.
* `FurtherNotions.WeilPetersson.IsTwist.sideForm_eq_fderiv`: the two-form on a twist vector.
-/

namespace FurtherNotions.WeilPetersson

open Matrix FareySet FareySet.IdealTriangulation FareySet.Developing Teichmuller Teichmuller.Penner
open scoped ContDiff

section Parabolic

/-- The matrix of `z ↦ det (v, z) v`. -/
def nilpotent (v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(v 0 * v 1), v 0 ^ 2; -(v 1 ^ 2), v 0 * v 1]

/-- The matrix kills its vector. -/
theorem nilpotent_mulVec (v z : Fin 2 → ℝ) : nilpotent v *ᵥ z = det (of ![v, z]) • v := by
  funext i
  fin_cases i <;> simp [nilpotent, det_pair, mulVec_pair] <;> ring

/-- A unimodular matrix that fixes a vector up to sign. -/
theorem eq_smul_one_add_nilpotent {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det = 1)
    {v w : Fin 2 → ℝ} (h : det (of ![v, w]) ≠ 0) {s q : ℝ} (hs : s * s = 1) (hv : M *ᵥ v = s • v)
    (hq : q * det (of ![v, w]) ^ 2 = -(s * det (of ![w, M *ᵥ w]))) :
    M = s • (1 + q • nilpotent v) := by
  refine eq_of_mulVec_pair h ?_ ?_
  · rw [hv, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, nilpotent_mulVec]
    simp [det_pair, mul_comm]
  · have h1 := det_mulVec_pair M v w
    rw [hv, hM, one_mul] at h1
    rw [smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, nilpotent_mulVec]
    generalize M *ᵥ w = z at h1 hq ⊢
    simp only [det_pair, Pi.smul_apply, smul_eq_mul] at h h1 hq ⊢
    funext i
    refine mul_left_cancel₀ h ?_
    fin_cases i
    · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.zero_eta]
      linear_combination (-(s * v 0)) * hq + (w 0 * s) * h1 +
        (v 0 * (w 0 * z 1 - w 1 * z 0) - w 0 * (v 0 * z 1 - v 1 * z 0)) * hs
    · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.mk_one]
      linear_combination (-(s * v 1)) * hq + (w 1 * s) * h1 +
        (v 1 * (w 0 * z 1 - w 1 * z 0) - w 1 * (v 0 * z 1 - v 1 * z 0)) * hs

/-- The trace of a parabolic matrix times the inverse of another. -/
theorem trace_mul_adjugate_parabolic (v w : Fin 2 → ℝ) (s t q r : ℝ) :
    Matrix.trace (s • (1 + q • nilpotent v) * (t • (1 + r • nilpotent w)).adjugate) =
      s * t * (2 + q * r * det (of ![v, w]) ^ 2) := by
  simp [Matrix.trace_fin_two, Matrix.adjugate_fin_two, nilpotent, det_pair, Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

end Parabolic

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : FareySet.IdealTriangulation G p cusp ι}
  {B : BaseFace T}

section Kernel

variable {F : Type*} [Fintype F] {side : F → Fin 3 → ι}

/-- **Rescaling the horocycles is in the kernel of the two-form.** -/
theorem sideForm_eq_zero_of_ends {K : Type*} [Field K] [CharZero K]
    (hlo : LiesOver G T.label side)
    (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b) {n : ι → K} {r : C → K}
    (hr : ∀ a b i, T.label s(a, b) = some i → n i = r a + r b) (w : ι → K) :
    sideForm side n w = 0 := by
  classical
  have := T.isFareyAction
  obtain ⟨π, h1, h2, h3, h4⟩ := hlo
  let F' : F × Fin 3 → K := fun s => w (side s.1 s.2) *
    (n (side s.1 (s.2 + 1)) - n (side s.1 (s.2 + 2)))
  have hsum : sideForm side n w = -∑ s, F' s := by
    rw [← sum_cyclic_eq_sum_sides (fun s : F × Fin 3 => side s.1 s.2) w n, sideForm,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  -- the value at a corner
  have hF : ∀ v x y i, IsCorner T.label v x y → T.label s(v, x) = some i →
      F' (π (v, x, y)) = w i * (r x - r v) := by
    intro v x y i hc hi
    have hrot3 : ∀ j : Fin 3, j + 1 + 1 = j + 2 := by decide
    have l0 := h1 _ _ _ hc
    have l1 := h1 _ _ _ hc.rotate
    have l2 := h1 _ _ _ hc.rotate.rotate
    rw [h2 _ _ _ hc] at l1
    rw [h2 _ _ _ hc.rotate, h2 _ _ _ hc] at l2
    simp only [hrot3] at l1 l2
    have e0 : i = side (π (v, x, y)).1 (π (v, x, y)).2 := Option.some_injective _ (hi.symm.trans l0)
    simp only [F']
    rw [← e0, hr _ _ _ l1, hr _ _ _ l2]
    ring
  -- the face on the other side
  have hother : ∀ v x y, IsCorner T.label v x y → ∃ z, IsCorner T.label x v z := by
    intro v x y hc
    obtain ⟨c, hc'⟩ := hin _ _ hc.2.1
    obtain ⟨z, hz, e1, e2⟩ := T.exists_face hc.2.1 hc'
    exact ⟨z, sbtw_cyclic_right hz, T.isEdge_comm.1 hc.2.1, e1, e2⟩
  choose v x y hc hπ using h3
  choose z hz using fun s => hother _ _ _ (hc s)
  let τ : F × Fin 3 → F × Fin 3 := fun s => π (x s, v s, z s)
  have hτ : ∀ a b c d, IsCorner T.label a b c → IsCorner T.label b a d →
      τ (π (a, b, c)) = π (b, a, d) := by
    intro a b c d h h'
    obtain ⟨g, hg⟩ := (h4 _ _ _ _ _ _ (hc _) h).1 (hπ (π (a, b, c)))
    simp only [Prod.smul_mk, Prod.mk.injEq] at hg
    refine (h4 _ _ _ _ _ _ (hz _) h').2 ⟨g, ?_⟩
    have hz' : IsCorner T.label (g • x (π (a, b, c))) (g • v (π (a, b, c)))
        (g • z (π (a, b, c))) :=
      (isCorner_smul_iff (fun g x y => T.label_smul_mk g x y) g).2 (hz _)
    rw [hg.1, hg.2.1] at hz'
    simp only [Prod.smul_mk, Prod.mk.injEq]
    exact ⟨hg.2.1, hg.1, T.face_unique (sbtw_cyclic_left hz'.1) (sbtw_cyclic_left h'.1)
      hz'.2.2.1 hz'.2.2.2 h'.2.2.1 h'.2.2.2⟩
  have hinv : Function.Involutive τ := fun s => by
    conv_rhs => rw [← hπ s]
    exact hτ _ _ _ _ (hz s) (hc s)
  have hneg : ∀ s, F' (τ s) = -F' s := fun s => by
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (hc s).2.1
    have e := hF _ _ _ i (hc s) hi
    rw [hπ] at e
    rw [e, hF _ _ _ i (hz s) (by rw [Sym2.eq_swap]; exact hi)]
    ring
  have h0 : ∑ s, F' s = -∑ s, F' s := by
    conv_lhs => rw [← Equiv.sum_comp hinv.toPerm F']
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => hneg s
  rw [hsum, neg_eq_zero]
  exact self_eq_neg.1 h0

end Kernel

variable [Fintype ι] {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
  (hdet : ∀ g y, (ρ g y).det = 1) (hsm : ∀ g i j, ContDiff ℝ ∞ fun y => ρ g y i j)
  (hsgn : ∀ g c, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ y, logVec T B y (g • c) = s • (ρ g y *ᵥ logVec T B y c))

include hdet hsm hsgn in
/-- **The parabolic deck transformation at a cusp.** -/
theorem exists_parabolic_holonomy {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar} {g₀ k₀ : ℕ}
    (hS : Surface.IsPuncturedSurface j g₀ k₀) (c : C) :
    ∃ (a : G) (s : ℝ) (q : (ι → ℝ) → ℝ), s * s = 1 ∧ ContDiff ℝ ∞ q ∧ (∀ y, 0 < q y) ∧
      ∀ y, ρ a y = s • (1 + q y • nilpotent (logVec T B y c)) := by
  obtain ⟨-, e1, -, -⟩ := B.2
  replace e1 : T.IsEdge s(B.1.1, B.1.2.1) := e1
  obtain ⟨d, hd⟩ : ∃ d, c ≠ d := by
    by_cases hc : B.1.1 = c
    · exact ⟨B.1.2.1, fun e => e1.ne (hc.trans e)⟩
    · exact ⟨B.1.1, Ne.symm hc⟩
  obtain ⟨a, -, ha, had⟩ := exists_stabilizer_forwards hS T hd
  have hac : a • c = c := by
    rw [← MulAction.mem_stabilizer_iff, ha]
    exact Subgroup.mem_zpowers a
  obtain ⟨s, hs, hsc⟩ := hsgn a c
  obtain ⟨t, ht, htd⟩ := hsgn a d
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have htt : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
  have hv : ∀ y, ρ a y *ᵥ logVec T B y c = s • logVec T B y c := fun y => by
    have h := hsc y
    rw [hac] at h
    conv_rhs => rw [h, smul_smul, hss, one_smul]
  have hD : ∀ y, det (of ![logVec T B y c, logVec T B y d]) ≠ 0 := fun y => det_logVec_ne_zero y hd
  refine ⟨a, s, fun y => -(s * det (of ![logVec T B y d, ρ a y *ᵥ logVec T B y d])) /
    det (of ![logVec T B y c, logVec T B y d]) ^ 2, hss, ?_, fun y => ?_, fun y => ?_⟩
  · have hu := fun c j => contDiff_logVec (T := T) (B := B) c j
    simp only [det_pair, mulVec_pair] at hD ⊢
    refine ContDiff.div ?_ ?_ fun y => pow_ne_zero 2 (hD y)
    · have := hsm a
      fun_prop
    · fun_prop
  · have hpos := det_logVec_pos (T := T) (B := B) y had
    have h1 := det_mulVec_pair (ρ a y) (logVec T B y c) (logVec T B y d)
    rw [hv, hdet, one_mul] at h1
    have hD' := hD y
    rw [htd] at hpos
    rw [det_smul_left, det_smul_right] at hpos
    beta_reduce
    generalize ρ a y *ᵥ logVec T B y d = z at hpos h1 ⊢
    rw [det_smul_left] at h1
    refine div_pos (pos_of_mul_pos_left ?_ (sq_nonneg (det (of ![logVec T B y c, logVec T B y d]))))
      (by positivity)
    refine lt_of_lt_of_eq hpos ?_
    simp only [det_pair] at h1 ⊢
    generalize logVec T B y c = u at h1 ⊢
    generalize logVec T B y d = w at h1 ⊢
    linear_combination ((u 0 * w 1 - u 1 * w 0) * (w 0 * z 1 - w 1 * z 0) *
      (u 0 * z 1 - u 1 * z 0)) * (hss - htt) - (u 0 * w 1 - u 1 * w 0) *
      (w 0 * z 1 - w 1 * z 0) * s * h1
  · refine eq_smul_one_add_nilpotent (hdet a y) (hD y) hss (hv y) ?_
    exact div_mul_cancel₀ _ (pow_ne_zero 2 (hD y))

include hdet hsm hsgn in
/-- **A direction that keeps all lengths rescales the horocycles.**  The product of the parabolic
deck transformations at the two ends of an edge, the second inverted, has trace `2 + h h' λ²`. -/
theorem exists_ends_of_stationary {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar} {g₀ k₀ : ℕ}
    (hS : Surface.IsPuncturedSurface j g₀ k₀) (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b)
    {y n : ι → ℝ} (hn : ∀ g, (∀ y, 2 < |ρ g y 0 0 + ρ g y 1 1|) →
      fderiv ℝ (axisLength ρ g) y n = 0) :
    ∃ r : C → ℝ, ∀ a b i, T.label s(a, b) = some i → n i = r a + r b := by
  choose a s q hs hq hq0 hρ using exists_parabolic_holonomy hdet hsm hsgn hS
  refine ⟨fun c => -(fderiv ℝ (fun y => Real.log (q c y)) y n) / 2, fun c d i hi => ?_⟩
  have hcd : c ≠ d := (T.isEdge_of_label_eq_some hi).ne
  set g := a c * (a d)⁻¹ with hg
  have hlam : ∀ y : ι → ℝ, det (of ![logVec T B y c, logVec T B y d]) ^ 2 = Real.exp (2 * y i) := by
    intro y
    rw [two_mul, Real.exp_add, ← log_abs_det_logVec (B := B) hin y hi,
      Real.exp_log (abs_pos.2 (det_logVec_ne_zero y hcd)), abs_mul_abs_self, sq]
  have htr : ∀ y : ι → ℝ, |ρ g y 0 0 + ρ g y 1 1| = 2 + q c y * q d y * Real.exp (2 * y i) := by
    intro y
    have h1 : ρ g y = ρ (a c) y * (ρ (a d) y).adjugate ∨
        ρ g y = -(ρ (a c) y * (ρ (a d) y).adjugate) := by
      have h := holonomy_mul hsgn g (a d) y
      rw [hg, inv_mul_cancel_right, ← hg] at h
      have hcancel : ρ g y * ρ (a d) y * (ρ (a d) y).adjugate = ρ g y := by
        rw [Matrix.mul_assoc, Matrix.mul_adjugate, hdet, one_smul, Matrix.mul_one]
      rcases h with h | h <;> rw [h]
      · exact Or.inl hcancel.symm
      · right
        rw [Matrix.neg_mul, neg_neg, hcancel]
    have h2 := trace_mul_adjugate_parabolic (logVec T B y c) (logVec T B y d) (s c) (s d) (q c y)
      (q d y)
    rw [← hρ, ← hρ, hlam, Matrix.trace_fin_two] at h2
    have hpos : 0 < q c y * q d y * Real.exp (2 * y i) :=
      mul_pos (mul_pos (hq0 c y) (hq0 d y)) (Real.exp_pos _)
    have h3 : |s c * s d| = 1 := by
      rw [abs_mul]
      rcases mul_self_eq_one_iff.1 (hs c) with h | h <;>
        rcases mul_self_eq_one_iff.1 (hs d) with h' | h' <;> simp [h, h']
    rcases h1 with h1 | h1 <;> rw [h1]
    · rw [h2, abs_mul, h3, one_mul, abs_of_pos (by linarith)]
    · rw [Matrix.neg_apply, Matrix.neg_apply, ← neg_add, abs_neg, h2, abs_mul, h3, one_mul,
        abs_of_pos (by linarith)]
  have hpos : ∀ y : ι → ℝ, 0 < q c y * q d y * Real.exp (2 * y i) := fun y =>
    mul_pos (mul_pos (hq0 c y) (hq0 d y)) (Real.exp_pos _)
  have hyp : ∀ y : ι → ℝ, 2 < |ρ g y 0 0 + ρ g y 1 1| := fun y => by
    rw [htr]
    linarith [hpos y]
  have hL := hasDerivAt_line (contDiff_axisLength hsm hyp) y n
  rw [hn g hyp] at hL
  have hlog : ∀ y : ι → ℝ, Real.log (2 * Real.cosh (axisLength ρ g y / 2) - 2) =
      Real.log (q c y) + Real.log (q d y) + 2 * y i := fun y => by
    rw [axisLength, mul_div_cancel_left₀ _ two_ne_zero,
      Real.cosh_arcosh (by linarith [hyp y]), htr,
      show 2 * ((2 + q c y * q d y * Real.exp (2 * y i)) / 2) - 2 =
        q c y * q d y * Real.exp (2 * y i) by ring,
      Real.log_mul (mul_pos (hq0 c y) (hq0 d y)).ne' (Real.exp_pos _).ne',
      Real.log_mul (hq0 c y).ne' (hq0 d y).ne', Real.log_exp]
  have h1 : HasDerivAt (fun t : ℝ => Real.log (q c (y + t • n)) + Real.log (q d (y + t • n)) +
      2 * (y + t • n) i) 0 0 := by
    have hne : 2 * Real.cosh (axisLength ρ g (y + (0 : ℝ) • n) / 2) - 2 ≠ 0 := by
      rw [axisLength, mul_div_cancel_left₀ _ two_ne_zero,
        Real.cosh_arcosh (by linarith [hyp (y + (0 : ℝ) • n)])]
      linarith [hyp (y + (0 : ℝ) • n)]
    have h := ((((Real.hasDerivAt_cosh _).comp (0 : ℝ) (hL.div_const 2)).const_mul 2).sub_const
      2).log hne
    simp only [zero_div, mul_zero] at h
    exact h.congr_of_eventuallyEq (.of_forall fun t => (hlog _).symm)
  have h2 := ((hasDerivAt_line ((hq c).log fun y => (hq0 c y).ne') y n).add
    (hasDerivAt_line ((hq d).log fun y => (hq0 d y).ne') y n)).add
    ((((hasDerivAt_id (0 : ℝ)).mul_const (n i)).const_add (y i)).const_mul 2)
  have h3 := h1.unique h2
  simp only at h3 ⊢
  linarith

/-- `X` is the twist vector of `g` at `y`: the variation of the logarithms of the lambda lengths by
the infinitesimal twist along the translates of the axis of `g`. -/
def IsTwist (T : FareySet.IdealTriangulation G p cusp ι) (B : BaseFace T)
    (ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (g : G) (y X : ι → ℝ) : Prop :=
  ∀ b, IsEdgeVariation T (logVec T B y)
    (fun c => shift (axisAt ρ g y) (axisSide T B ρ g) b c *ᵥ logVec T B y c) X

omit [Fintype ι] in
/-- There is at most one twist vector. -/
theorem IsTwist.unique {g : G} {y X X' : ι → ℝ} (h : IsTwist T B ρ g y X)
    (h' : IsTwist T B ρ g y X') : X = X' := by
  funext i
  obtain ⟨s, hs⟩ := T.exists_label_eq i
  induction s using Sym2.ind with
  | _ a b => rw [h a a b i hs, h' a a b i hs]

variable {F : Type*} [Fintype F] {side : F → Fin 3 → ι}

/-- The two-form as a bilinear map. -/
noncomputable def sideBilin (side : F → Fin 3 → ι) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (sideForm side)
    (fun u v w => by
      simp only [sideForm, ← Finset.sum_add_distrib, Pi.add_apply]
      exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => by ring)
    (fun t v w => by
      simp only [sideForm, Finset.mul_sum, smul_eq_mul, Pi.smul_apply]
      exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => by ring)
    (fun u v w => by
      simp only [sideForm, ← Finset.sum_add_distrib, Pi.add_apply]
      exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => by ring)
    (fun t v w => by
      simp only [sideForm, Finset.mul_sum, smul_eq_mul, Pi.smul_apply]
      exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => by ring)

omit [Fintype ι] in
/-- The two-form is alternating. -/
theorem sideForm_swap (side : F → Fin 3 → ι) (v w : ι → ℝ) :
    sideForm side v w = -sideForm side w v := by
  simp only [sideForm, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => by ring

include hdet hsm hsgn in
/-- **Twist vectors span**, up to directions that keep all lengths and lie in the kernel of the
two-form. -/
theorem exists_eq_sum_twist_add {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar} {g₀ k₀ : ℕ}
    (hS : Surface.IsPuncturedSurface j g₀ k₀) (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b)
    (hlo : LiesOver G T.label side) (y v : ι → ℝ) :
    ∃ (m : ℕ) (g : Fin m → G) (t : Fin m → ℝ) (X : Fin m → ι → ℝ) (n : ι → ℝ),
      (∀ k, (∀ y, 2 < |ρ (g k) y 0 0 + ρ (g k) y 1 1|) ∧ IsTwist T B ρ (g k) y (X k)) ∧
      v = ∑ k, t k • X k + n ∧
      (∀ g, (∀ y, 2 < |ρ g y 0 0 + ρ g y 1 1|) → fderiv ℝ (axisLength ρ g) y n = 0) ∧
      ∀ w, sideForm side n w = 0 := by
  classical
  let R : Set (ι → ℝ) := {X | ∃ g, (∀ y, 2 < |ρ g y 0 0 + ρ g y 1 1|) ∧ IsTwist T B ρ g y X}
  have hpair : ∀ g, (∀ y, 2 < |ρ g y 0 0 + ρ g y 1 1|) → ∃ X, IsTwist T B ρ g y X ∧
      ∀ w, sideForm side X w = fderiv ℝ (axisLength ρ g) y w / 2 := fun g hyp => by
    obtain ⟨X, -, -, -, hX, hX'⟩ := exists_twistField hdet hsm hsgn hyp hin hlo
    exact ⟨X y, hX y, hX' y⟩
  have htop : Submodule.span ℝ R ⊔ LinearMap.ker (sideBilin side) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    obtain ⟨F', hF'⟩ : f ∈ LinearMap.range (sideBilin side).dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      exact fun w hw => hle (Submodule.mem_sup_right hw)
    obtain ⟨n, rfl⟩ := (Module.evalEquiv ℝ (ι → ℝ)).surjective F'
    have hfn : ∀ w, f w = sideForm side w n := fun w => by
      rw [← hF']
      rfl
    obtain ⟨r, hr⟩ := exists_ends_of_stationary (y := y) (n := n) hdet hsm hsgn hS hin
      fun g hyp => by
        obtain ⟨X, hX, hXw⟩ := hpair g hyp
        have h0 : f X = 0 := hle (Submodule.mem_sup_left (Submodule.subset_span ⟨g, hyp, hX⟩))
        rw [hfn, hXw] at h0
        linarith
    refine hf (LinearMap.ext fun w => ?_)
    rw [hfn, sideForm_swap, sideForm_eq_zero_of_ends hlo hin hr, neg_zero, LinearMap.zero_apply]
  obtain ⟨u, hu, n, hn, rfl⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : v ∈ _)
  obtain ⟨m, t, X, rfl⟩ := Submodule.mem_span_set'.1 hu
  choose g hg hX using fun k => (X k).2
  have hn' : ∀ w, sideForm side n w = 0 := fun w => LinearMap.congr_fun (LinearMap.mem_ker.1 hn) w
  refine ⟨m, g, t, fun k => X k, n, fun k => ⟨hg k, hX k⟩, rfl, fun g hyp => ?_, hn'⟩
  obtain ⟨X, -, hXw⟩ := hpair g hyp
  have h := hXw n
  rw [sideForm_swap, hn', neg_zero] at h
  linarith

include hdet hsm hsgn in
/-- **The length of one closed geodesic along the twist of another.**  It changes by the shift
between a cusp and its translate, against the generator of the axis. -/
theorem IsTwist.fderiv_axisLength (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b) {g h : G}
    (hg : ∀ y, 2 < |ρ g y 0 0 + ρ g y 1 1|) (hh : ∀ y, 2 < |ρ h y 0 0 + ρ h y 1 1|)
    {y X : ι → ℝ} (hX : IsTwist T B ρ h y X) (b : C) :
    fderiv ℝ (axisLength ρ g) y X = 2 * Matrix.trace (axisMat (ρ g y) *
      shift (axisAt ρ h y) (axisSide T B ρ h) b (g • b)) := by
  obtain ⟨W, -, -, hρ⟩ := fderiv_logVec_eq hdet hsm hsgn hh hin (hX b)
  obtain ⟨ε, c, s, hε, hs, hsc, hcs, -, hdec⟩ := exists_hyperbolic_decomp (hdet g y) (hg y)
  set A := axisMat (ρ g y)
  set S' := shift (axisAt ρ h y) (axisSide T B ρ h) b (g • b)
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hM : ρ g y = ε • (c • 1 + (2 * s) • A) := by rw [← hdec, smul_smul, hεε, one_smul]
  have hA := axisMat_trace (ρ g y)
  have hS0 : Matrix.trace S' = 0 := by
    rw [Matrix.trace_fin_two]
    exact shift_trace _ _ (fun k => (axisAt_trace_det hdet hh y k).1) b _
  -- the trace and its derivative
  have htr : ρ g y 0 0 + ρ g y 1 1 = ε * (2 * c) := by
    rw [← Matrix.trace_fin_two, hM, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_one, Matrix.trace_fin_two A, hA]
    simp [mul_comm]
  have hder : fderiv ℝ (fun y => ρ g y 0 0) y X + fderiv ℝ (fun y => ρ g y 1 1) y X =
      ε * (2 * s * Matrix.trace (A * S')) := by
    have h1 := congrArg Matrix.trace (hρ g)
    rw [Matrix.trace_fin_two, Matrix.trace_sub, Matrix.add_mul, Matrix.trace_add,
      Matrix.trace_mul_comm W, add_sub_cancel_right, hM, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, hS0, Matrix.trace_mul_comm S'] at h1
    simpa using h1
  -- the length
  have hcosh : ∀ y, 2 * Real.cosh (axisLength ρ g y / 2) = |ρ g y 0 0 + ρ g y 1 1| := fun y => by
    rw [axisLength, mul_div_cancel_left₀ _ two_ne_zero, Real.cosh_arcosh (by linarith [hg y])]
    ring
  have hc : Real.cosh (axisLength ρ g y / 2) = c := by
    have h := hcosh y
    rw [htr, abs_mul, (by rcases hε with rfl | rfl <;> simp : |ε| = 1), one_mul,
      abs_of_pos (by linarith)] at h
    linarith
  have hsinh : Real.sinh (axisLength ρ g y / 2) = s := by
    have hpos : 0 < Real.sinh (axisLength ρ g y / 2) := by
      rw [Real.sinh_pos_iff, axisLength, mul_div_cancel_left₀ _ two_ne_zero]
      exact Real.arcosh_pos (by linarith [hg y])
    have h := Real.cosh_sq_sub_sinh_sq (axisLength ρ g y / 2)
    rw [hc] at h
    nlinarith
  have hL := hasDerivAt_line (contDiff_axisLength hsm hg) y X
  have h1 := ((hasDerivAt_line (hsm g 0 0) y X).add (hasDerivAt_line (hsm g 1 1) y X)).pow 2
  have h2 := (((Real.hasDerivAt_cosh _).comp (0 : ℝ) (hL.div_const 2)).const_mul 2).pow 2
  have h3 := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun t => by
    simp only [Pi.pow_apply, Function.comp_apply, Pi.add_apply]
    rw [hcosh, sq_abs]))
  simp only [zero_smul, add_zero, Pi.add_apply, hder, htr, hc, hsinh, Function.comp_apply] at h3
  refine mul_left_cancel₀ (mul_pos (hs.trans hsc) hs).ne' ?_
  push_cast at h3
  linear_combination (-(1 / 4) : ℝ) * h3 + 2 * c * s * Matrix.trace (A * S') * hεε

include hdet hsm hsgn in
/-- **The two-form pairs a twist vector with the derivative of the length.** -/
theorem IsTwist.sideForm_eq_fderiv (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b)
    (hlo : LiesOver G T.label side) {g : G} (hg : ∀ y, 2 < |ρ g y 0 0 + ρ g y 1 1|) {y X : ι → ℝ}
    (hX : IsTwist T B ρ g y X) (w : ι → ℝ) :
    sideForm side X w = fderiv ℝ (axisLength ρ g) y w / 2 := by
  obtain ⟨X', -, -, -, hX', h⟩ := exists_twistField hdet hsm hsgn hg hin hlo
  rw [hX.unique (hX' y), h]

end FurtherNotions.WeilPetersson
