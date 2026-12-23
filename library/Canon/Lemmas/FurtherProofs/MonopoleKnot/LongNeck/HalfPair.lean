/-
Monopoles on a four-manifold with a long neck, seen on one half.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Equation

/-!
# Pairs on one half of a manifold with a long neck

A section over a manifold with a long neck is a section over each half, if it is changed near the
far end of the neck.  Elsewhere the Seiberg-Witten equations on the half are those on the manifold.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.exists_isSmooth_left`: sections over the half.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsHalf.equation_eq`: the equations there.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (neckLeft contDiff_neckLeft neckLeft_eq_zero neckLeft_eq_one)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n}
  {T'' : MetricFrame I'' R n} {s : L → ℝ} {s' : R → ℝ} {r b : ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {u : M → V}

/-- **Sections over one half**: a smooth section over the manifold, up to a time before the end of
the neck. -/
theorem LongNeck.exists_isSmooth_left (X : LongNeck T' s T'' s' T r)
    (hF : F'.IsIdentification F X.left) (hu : F.IsSmooth u) (hb : b < 2 * r) :
    ∃ v : L → V, F'.IsSmooth v ∧ ∀ x, s x ≤ b → v x = u (X.left x) := by
  have hr := X.pos
  have hc : b / r - 1 < 1 := by
    rw [sub_lt_iff_lt_add, one_add_one_eq_two, div_lt_iff₀ hr]
    exact hb
  set c := b / r - 1
  set d := (1 - c) / 2 with hd
  have hd0 : 0 < d := by linarith
  let p (t : ℝ) : ℝ := neckLeft ((t - (c + d / 2)) / d)
  have hp : ContDiff ℝ ∞ p :=
    contDiff_neckLeft.comp ((contDiff_id.sub contDiff_const).div_const d)
  have h := X.isNeckHalf_left.isSharedCutoff X.isNeckTime_left X.isNeckTime hr hp
    (fun _ => Real.abs_cos_le_one _) (show c + d < 1 by linarith) (fun t ht => neckLeft_eq_zero (by
      rw [div_le_div_iff₀ two_pos hd0]
      linarith)) (D := neckSlope / d) fun t => by
        have h1 : HasDerivAt p (deriv neckLeft ((t - (c + d / 2)) / d) * (1 / d)) t :=
          (((contDiff_neckLeft.differentiable (by simp)).differentiableAt.hasDerivAt).comp t
            (((hasDerivAt_id t).sub_const _).div_const d))
        rw [h1.deriv, abs_mul, abs_of_pos (one_div_pos.2 hd0), mul_one_div]
        exact div_le_div_of_nonneg_right (abs_deriv_neckLeft_le _) hd0.le
  refine ⟨_, h.isSmooth_smul_comp hF hu, fun x hx => ?_⟩
  have h1 : p (s x / r - 1) = 1 := neckLeft_eq_one (by
    have h2 : s x / r - 1 ≤ c := sub_le_sub_right (div_le_div_of_nonneg_right hx hr.le) 1
    rw [div_le_div_iff₀ hd0 two_pos]
    linarith)
  rw [h1, one_smul]

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4}
  {S : SpincBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] [BoundarylessManifold I' L] {T' : MetricFrame I' L 4}
  {S' : SpincBundle T'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R 4} {s : L → ℝ} {s' : R → ℝ} {r R₀ b : ℝ}
  {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] {P : S.Family Λ} {P' : S'.Family Λ'} {f : Λ → Λ'}

/-- **The equations on one half** are those on the manifold. -/
theorem SpincBundle.Family.IsHalf.equation_eq {X : LongNeck T' s T'' s' T r}
    (h : P.IsHalf P' X.left s r R₀ f) (hp : S'.plus.IsIdentification S.plus X.left)
    {u : M → PairSpace} (hu : S.pairs.IsSmooth u) {v : L → PairSpace} (hb₀ : R₀ ≤ b)
    (hb : b ≤ 2 * r) (hvu : ∀ x, s x < b → v x = u (X.left x)) (l : Λ) {x : L} (hx : s x < b) :
    S'.theory.equation (P'.metric (f l)) v x + P'.term (f l) v x =
      S.theory.equation (P.metric l) u (X.left x) + P.term l u (X.left x) := by
  have hx' : {y | s y < b} ∈ 𝓝 x :=
    (isOpen_lt X.isNeckTime_left.contMDiff.continuous continuous_const).mem_nhds hx
  have hxj : x ∈ X.left.source := X.isNeckHalf_left.source_eq ▸ hx.trans_le hb
  rw [h.term_eq l hb₀ hb hvu x hx, ← theory_equation_comp hp hxj (G' := P'.metric (f l)) (by
    filter_upwards [hx'] with y hy using h.metric_eq l y (lt_of_lt_of_le hy hb)) hu]
  refine congrArg (· + _) (equation_congr ?_)
  filter_upwards [hx'] with y hy
  rw [stretchPair, stretchPair, Function.comp_apply, hvu y hy]
  refine congrArg (fun a : PiLp 2 fun _ : Fin 4 => ℝ => WithLp.toLp 2 (a, _)) (PiLp.ext fun i => ?_)
  simp only [MetricFrame.Stretch.components_apply, hvu y hy, Function.comp_apply]

end FurtherProofs.MonopoleKnot
