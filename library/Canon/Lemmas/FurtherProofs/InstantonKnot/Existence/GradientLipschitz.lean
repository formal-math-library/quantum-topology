/-
The gradient of a perturbation is Lipschitz in the square mean.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.IntertwinerBounds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.GradientSymmetric

/-!
# The gradient of a perturbation is Lipschitz

The gradient is Lipschitz in the uniform norm, since it is bounded on bounded families.  Its
derivatives are symmetric, so Krein's lemma gives the same bound in the square mean.

## Main results

* `FurtherProofs.InstantonKnot.exists_isFrameBound_gradient_sub`: the bound in the uniform norm.
* `FurtherProofs.InstantonKnot.norm_apply_le_of_isFrameBound`: Krein's lemma for one-forms.
* `FurtherProofs.InstantonKnot.exists_norm_gradientForm_sub_le`: the bound in the square mean.
-/

open Filter InstantonWeb GaugeAnalysis
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {g : BifoldMetric A}
  {s : Finset (Patch A)}

/-- Every one-form is bounded. -/
theorem exists_isFrameBound (s : Finset (Patch A)) {b : FrameOneForm A} (hb : P.IsOneForm b) :
    ∃ N, 0 ≤ N ∧ IsFrameBound s b N := by
  have h : ∀ (a : Patch A) μ, ∃ C, ∀ x ∈ closure (cube 3 (1 / 2)), ‖b a.index (a.toFun x) μ‖ ≤ C :=
    fun a μ => (Patch.isCompact_closure_cube (1 / 2)).exists_bound_of_continuousOn
      ((hb.1 a.index μ).continuousOn.comp
        (a.contDiffOn_toFun.continuousOn.mono (closure_halfCube_subset a))
          fun x hx => (a.mapsTo (closure_halfCube_subset a hx)).1)
  choose C hC using h
  refine ⟨∑ a ∈ s, ∑ μ, |C a μ|, by positivity, fun a ha x hx μ => (hC a μ x hx).trans
    ((le_abs_self _).trans ((Finset.single_le_sum (f := fun μ => |C a μ|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ μ)).trans (Finset.single_le_sum
        (f := fun a => ∑ μ, |C a μ|) (fun a _ => by positivity) ha)))⟩

/-- Bounds of the components bound the components on the patches. -/
theorem exists_isPatchBound (s : Finset (Patch A)) : ∃ D, 0 ≤ D ∧ ∀ (b : FrameOneForm A) (N : ℝ),
    0 ≤ N → IsFrameBound s b N → IsPatchBound s b (D * N) := by
  choose D hD using fun a : Patch A =>
    (Patch.isCompact_closure_cube (1 / 2)).exists_bound_of_continuousOn
      ((a.contDiffOn_toFun.continuousOn_fderiv_of_isOpen a.isOpen_source (by simp)).mono
        (closure_halfCube_subset a))
  refine ⟨3 * ∑ a ∈ s, |D a|, by positivity, fun b N hN hb a ha x hx μ => ?_⟩
  have hx' := subset_closure hx
  rw [Patch.pullForm, formPotential_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ((∑ a ∈ s, |D a|) * N)
    fun ν _ => ?_).trans_eq (by simp [mul_assoc]))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul ((abs_apply_single_le _ μ ν).trans ((hD a x hx').trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun a => |D a|) (fun _ _ => abs_nonneg _) ha))))
    (hb a ha x hx' ν) (norm_nonneg _) (by positivity)

variable [IsManifold (𝓡 3) ∞ M] (hs : ∀ p : M, ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2))

include hs

/-- **The gradient is Lipschitz in the uniform norm.** -/
theorem exists_isFrameBound_gradient_sub [T2Space M] {U w : Set M} (π : Perturbation A U w)
    (L : SpinLift P (U \ (∅ ∪ w))) : ∃ K, 0 ≤ K ∧ ∀ B B' N, P.IsConnection B → P.IsConnection B' →
      0 ≤ N → IsFrameBound s (B' - B) N →
        IsFrameBound s (π.gradient g L B' - π.gradient g L B) (K * N) := by
  by_contra! h
  choose B B' N hB hB' hN hb hn using fun n : ℕ => h n n.cast_nonneg
  simp only [IsFrameBound, not_forall, not_le] at hn
  choose a ha x hx μ hlt using hn
  set δ : ℕ → ℝ := fun n => ‖(π.gradient g L (B' n) - π.gradient g L (B n)) (a n).index
    ((a n).toFun (x n)) (μ n)‖
  have hδ : ∀ n, 0 < δ n := fun n => (mul_nonneg n.cast_nonneg (hN n)).trans_lt (hlt n)
  obtain ⟨D, hD0, hD⟩ := exists_isPatchBound s
  have hcov : ∀ p : M, p ∉ (∅ : Set M) → ∃ a ∈ (s : Set (Patch A)), p ∈ a.point '' cube 3 (1 / 2) :=
    fun p _ => hs p
  have hbd := isBoundedFamily_gradient_sub (s := (s : Set (Patch A))) hs g π (fun _ => P)
    (fun _ => L) B B' (fun n => n / δ n) hB hB' fun c hc ν r hr => by
      obtain ⟨K, hK0, hK⟩ := exists_bound_pull hcov P c hr
      refine .of_norm_le (isOpen_cube r) (fun n => (((c.contDiffOn_pullForm (hB' n) ν).sub
        (c.contDiffOn_pullForm (hB n) ν)).const_smul _).mono (c.cube_subset hr.le)) (C := K * D)
        fun n y hy => ?_
      have h1 := hK (B' n - B n) _ (isOneForm_sub (hB' n) (hB n)) (mul_nonneg hD0 (hN n))
        (hD _ _ (hN n) (hb n)) y hy ν
      rw [Patch.pullForm_sub] at h1
      have h2 : n / δ n * N n ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one (hδ n)]
        exact (hlt n).le
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg n.cast_nonneg (hδ n).le)]
      refine (mul_le_mul_of_nonneg_left h1 (div_nonneg n.cast_nonneg (hδ n).le)).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hK0 hD0)]
  have hC : ∀ c ∈ s, ∀ l, ∃ C, ∀ n : ℕ, ∀ y ∈ cube 3 (3 / 4), ‖((n : ℝ) / δ n) •
      (π.gradient g L (B' n) c.index (c.toFun y) l -
        π.gradient g L (B n) c.index (c.toFun y) l)‖ ≤ C := fun c hc l =>
    let ⟨C, _, hC⟩ := (hbd c hc l (3 / 4) (by norm_num)).exists_norm_le
    ⟨C, hC⟩
  choose! C hC using hC
  obtain ⟨n, hn⟩ := exists_nat_gt (∑ c ∈ s, ∑ l, |C c l|)
  have h1 := hC (a n) (ha n) (μ n) n (x n) (closure_cube_subset (by norm_num) (hx n))
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg n.cast_nonneg (hδ n).le)] at h1
  have h2 : (n : ℝ) ≤ C (a n) (μ n) := by
    refine le_of_eq_of_le ?_ h1
    exact (div_mul_cancel₀ _ (hδ n).ne').symm
  exact hn.not_ge (h2.trans ((le_abs_self _).trans ((Finset.single_le_sum
    (f := fun l => |C (a n) l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)).trans
      (Finset.single_le_sum (f := fun c => ∑ l, |C c l|) (fun _ _ => by positivity) (ha n)))))

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- **Krein's lemma for one-forms.**  A symmetric operator that is bounded in the uniform norm is
bounded by the same constant in the square mean. -/
theorem norm_apply_le_of_isFrameBound {T : OneFormSpace g P →ₗ[ℝ] OneFormSpace g P}
    (hT : T.IsSymmetric) {K : ℝ} (hK : 0 ≤ K) (h : ∀ (b : OneFormSpace g P) N, 0 ≤ N →
      IsFrameBound s b.form N → IsFrameBound s (T b).form (K * N)) (b : OneFormSpace g P) :
    ‖T b‖ ≤ K * ‖b‖ := by
  obtain ⟨C, -, hC⟩ := exists_norm_le (g := g) (P := P) hs
  obtain ⟨N, hN, hb⟩ := exists_isFrameBound s b.isOneForm
  refine norm_apply_le_of_norm_pow_le hT (C := C * N) hK fun n => ?_
  have hn : IsFrameBound s ((T ^ n) b).form (K ^ n * N) := by
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc]
      exact h _ _ (by positivity) ih
  exact (hC _ _ (by positivity) hn).trans_eq (by ring)

/-- **The gradient of a perturbation is Lipschitz in the square mean.** -/
theorem exists_norm_gradientForm_sub_le {U w : Set M} (π : Perturbation A U w)
    (L : SpinLift P (U \ (∅ ∪ w))) : ∃ K, 0 ≤ K ∧ ∀ B B' (hB : P.IsConnection B)
      (hB' : P.IsConnection B'), ‖gradientForm g π L hB' - gradientForm g π L hB‖ ≤
        K * ‖OneFormSpace.mk g (B' - B) (isOneForm_sub hB' hB)‖ := by
  obtain ⟨K, hK, hlip⟩ := exists_isFrameBound_gradient_sub (g := g) hs π L
  -- the derivatives are bounded
  have hder : ∀ B (hB : P.IsConnection B) b, ‖gradientOperator g π L hB b‖ ≤ K * ‖b‖ :=
    fun B hB => norm_apply_le_of_isFrameBound hs (isSymmetric_gradientOperator π L hB) hK
      fun b N hN hb a ha x hx μ => norm_deriv_le_of_lip' (by positivity)
        (Eventually.of_forall fun r => by
          have h := hlip B (B + r • b.form) (|r| * N) hB (isConnection_line hB b.isOneForm r)
            (by positivity) (fun a ha x hx μ => by
              simpa [norm_smul] using mul_le_mul_of_nonneg_left (hb a ha x hx μ) (abs_nonneg r))
            a ha x hx μ
          simpa [mul_assoc, mul_comm N] using h)
  refine ⟨K, hK, fun B B' hB hB' => ?_⟩
  set b := OneFormSpace.mk g (B' - B) (isOneForm_sub hB' hB)
  have hline := isConnection_line hB b.isOneForm
  obtain ⟨D, -, hD, hg⟩ := exists_hasDerivAt_gradientForm (g := g) π L hline
    (isSmoothFormFamily_line hB b.isOneForm) 1
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun r : ℝ => gradientForm g π L (hline r)) (f' := D) (C := K * ‖b‖)
    (fun r _ => by simpa using (hD 0 r).hasDerivWithinAt) fun r _ => by
      rw [show D r = gradientOperator g π L (hline r) b from
        OneFormSpace.ext (hg r b.form fun s => by simp [add_smul, add_assoc])]
      exact hder _ _ b
  have e0 : gradientForm g π L (hline 0) = gradientForm g π L hB := OneFormSpace.ext (by
    simp [gradientForm])
  have e1 : gradientForm g π L (hline 1) = gradientForm g π L hB' := OneFormSpace.ext (by
    simp [gradientForm, b])
  rwa [e0, e1] at h

end FurtherProofs.InstantonKnot
