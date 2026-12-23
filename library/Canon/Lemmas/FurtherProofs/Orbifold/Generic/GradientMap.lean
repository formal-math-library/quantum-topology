/-
The gradients of the series of slice terms as bounded linear maps.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SliceLipschitz
import Canon.Lemmas.FurtherProofs.SingularCube.PairTerms
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# The gradients of series of slice terms

Let the series of the slice terms `P k` with summable coefficients and weights be slice terms.  Then
their gradients at a connection over a closed slice are a bounded linear map from the summable
sequences to the smooth pairs, which is Lipschitz in the connection for the norm of `L²`.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.exists_gradientMap`
-/

open scoped Manifold Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

open SingularCube (SumSpace)

/-- Series with summable coefficients are bounded linear maps, if all of them converge. -/
private theorem exists_clm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ℕ → ℝ}
    {v : ℕ → Y} {f : SumSpace → Y} (hf : ∀ x, HasSum (fun k => (x k / r k) • v k) (f x)) :
    ∃ g : SumSpace →L[ℝ] Y, ∀ x, g x = f x := by
  refine ⟨continuousLinearMapOfTendsto (l := atTop) (fun n : ℕ => ∑ k ∈ Finset.range n,
    (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 k).smulRight ((r k)⁻¹ • v k)) (f := f)
      (tendsto_pi_nhds.2 fun x => (hf x).tendsto_sum_nat.congr fun n => ?_), fun x => rfl⟩
  rw [sum_apply]
  exact Finset.sum_congr rfl fun k _ => by
    rw [ContinuousLinearMap.smulRight_apply, smul_smul, div_eq_mul_inv]
    rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {P : ℕ → SliceTerm F} {w : ℕ → ℝ≥0} {D : ℝ≥0}

/-- **The gradients of the series** of slice terms. -/
theorem exists_gradientMap (h : ∀ x : SumSpace, ‖x‖₊ ≤ 1 → ∃ S : SliceTerm F,
      S.majorant.bound ≤ D ∧ ∀ B, F.IsConnection B → ∀ y,
        HasSum (fun k => (x k / (w k : ℝ)) • (P k).toFun B y) (S.toFun B y)) :
    ∃ V : {A : SmoothSection F.forms // F.IsConnection A} →
        SumSpace →L[ℝ] SmoothSection F.imaginaryPairs,
      (∀ A x (S : SliceTerm F), (∀ y, HasSum (fun k => (x k / (w k : ℝ)) • (P k).toFun A.1 y)
        (S.toFun A.1 y)) → V A x = S.gradientPair A.2) ∧
      ∀ A B, ‖V B - V A‖ ≤ D * ‖B.1 - A.1‖ := by
  -- every sequence has a sum
  have h1 (x : SumSpace) : ∃ S : SliceTerm F, ∀ B, F.IsConnection B → ∀ y,
      HasSum (fun k => (x k / (w k : ℝ)) • (P k).toFun B y) (S.toFun B y) := by
    rcases eq_or_ne x 0 with rfl | hx
    · obtain ⟨S, -, hS⟩ := h 0 (by simp)
      exact ⟨S, hS⟩
    obtain ⟨S, -, hS⟩ := h (‖x‖⁻¹ • x) (norm_smul_inv_norm (𝕜 := ℝ) hx).le
    refine ⟨‖x‖ • S, fun B hB y => ((hS B hB y).const_smul ‖x‖).congr_fun fun k => ?_⟩
    rw [smul_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← mul_div_assoc,
      mul_inv_cancel_left₀ (norm_ne_zero_iff.2 hx)]
  choose S hS using h1
  -- the values are bounded linear maps
  have h2 (p : {B // F.IsConnection B} × N) := exists_clm fun x => hS x p.1 p.1.2 p.2
  choose g hg using h2
  obtain ⟨K, hK⟩ := banach_steinhaus (g := g) fun x =>
    ⟨(S x).bound, fun p => by rw [hg]; exact enorm_le_coe.1 ((S x).enorm_le p.2 p.1.2)⟩
  -- the gradient of a term is determined by its values
  have h3 {A : SmoothSection F.forms} (hA : F.IsConnection A) {u : SmoothSection F.imaginaryPairs}
      {R : SliceTerm F} (h1 : ∀ y, (u y).1.fst = 0) (h2 : ∀ y, (u y).1.snd = R.toFun A y) :
      u = R.gradientPair hA :=
    DFunLike.ext _ _ fun y => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (h1 y) (h2 y)))
  let V (A : {A : SmoothSection F.forms // F.IsConnection A}) :
      SumSpace →ₗ[ℝ] SmoothSection F.imaginaryPairs :=
    { toFun := fun x => (S x).gradientPair A.2
      map_add' := fun x y => (h3 A.2 (fun p => add_zero _) fun p => by
        have := (g (⟨A.1, A.2⟩, p)).map_add x y
        rw [hg, hg, hg] at this
        exact this.symm).symm
      map_smul' := fun c x => (h3 A.2 (fun p => smul_zero _) fun p => by
        have := (g (⟨A.1, A.2⟩, p)).map_smul c x
        rw [hg, hg] at this
        exact this.symm).symm }
  have h4 (A : {A : SmoothSection F.forms // F.IsConnection A}) (x : SumSpace) :
      ‖V A x‖ ≤ √(T.volume.real univ) * |K| * ‖x‖ := by
    rw [mul_assoc]
    refine SmoothSection.norm_le _ (by positivity) fun p => ?_
    have h5 : ‖V A x p‖ = ‖g (⟨A.1, A.2⟩, p) x‖ := by
      rw [hg]
      exact WithLp.norm_toLp_snd 2 _ _ _
    exact h5.trans_le ((g _).le_of_opNorm_le ((hK _).trans (le_abs_self K)) x)
  have h5 {A : {A : SmoothSection F.forms // F.IsConnection A}} {x : SumSpace} {R : SliceTerm F}
      (hR : ∀ y, HasSum (fun k => (x k / (w k : ℝ)) • (P k).toFun A.1 y) (R.toFun A.1 y)) :
      V A x = R.gradientPair A.2 :=
    h3 A.2 (fun _ => rfl) fun y => (hS x A.1 A.2 y).unique (hR y)
  refine ⟨fun A => (V A).mkContinuous _ (h4 A), fun A x R hR => h5 hR, fun A B =>
    ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun x hx => ?_⟩
  obtain ⟨R, hR, hx⟩ := h x hx.le
  have h6 : V B x - V A x = R.gradientPair B.2 - R.gradientPair A.2 := by
    rw [h5 (hx A.1 A.2), h5 (hx B.1 B.2)]
  exact (congrArg norm h6).trans_le ((R.norm_gradientPair_sub_le_mul A.2 B.2).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hR) (norm_nonneg _)))

end FurtherProofs.Orbifold.SliceTerm
