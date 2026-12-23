/-
Pairs of a form and a spinor with the connection given by a form.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Twist
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Detection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.Distance

/-!
# Pairs with another connection

The covariant derivatives of a pair for the connection which it gives are those of a section of a
metric bundle, that of the pairs with another connection.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.charged`: the bundle of pairs with the connection given
  by a form.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.gradient_charged`,
  `FurtherProofs.MonopoleKnot.SpincBundle.forms_gradient_charged`: its covariant derivatives.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

theorem inner_unitPair (p q : PairSpace) : ⟪unitPair p, q⟫ + ⟪p, unitPair q⟫ = 0 := by
  have h : ⟪unitPair p, q⟫ + ⟪p, unitPair q⟫ = ⟪(0 : PiLp 2 fun _ : Fin 4 => ℝ), q.fst⟫ +
      ⟪phase Complex.I p.snd, q.snd⟫ + (⟪p.fst, (0 : PiLp 2 fun _ : Fin 4 => ℝ)⟫ +
        ⟪p.snd, phase Complex.I q.snd⟫) := rfl
  rw [h, inner_zero_left, inner_zero_right, zero_add, zero_add, inner_phase_I]

theorem norm_unitPair_le (p : PairSpace) : ‖unitPair p‖ ≤ ‖p‖ := by
  have h : ‖unitPair p‖ = ‖phase Complex.I p.snd‖ := norm_toLp_snd 2 _ _ _
  rw [h, norm_phase, Complex.norm_I, mul_one]
  exact norm_snd_le _ p

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} (S : SpincBundle T)
  {a : M → PiLp 2 fun _ : Fin 4 => ℝ} (ha : (MetricBundle.trivial T ℝ).forms.IsSmooth a)
  {f : M → PairSpace} {x : M}

section Twist

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {b : Fin 4 → M → V →ₗ[ℝ] V}

omit [CompleteSpace E] in
private theorem isSmooth_twist_iff (hb : F.IsSkewForm b) {g : M → V} :
    (F.twist hb).IsSmooth g ↔ F.IsSmooth g := Iff.rfl

private theorem isSmooth_forms_twist_iff [FiniteDimensional ℝ V] (hb : F.IsSkewForm b)
    {c : M → PiLp 2 fun _ : Fin 4 => V} :
    (F.twist hb).forms.IsSmooth c ↔ F.forms.IsSmooth c := Iff.rfl

end Twist

namespace SpincBundle

theorem isParallel_unitPair : IsParallel S.pairs S.pairs unitPair where
  turn {k x} hk p := ofLp_injective 2 (Prod.ext
    ((MetricBundle.trivial T ℝ).forms.turn k x).map_zero (S.isParallel_plus.turn hk p.snd))
  form {k x} hk i p := ofLp_injective 2 (Prod.ext
    ((MetricBundle.trivial T ℝ).forms.form k i x).map_zero (S.isParallel_plus.form hk i p.snd))

/-- The bundle of pairs with the connection given by a form. -/
def charged : MetricBundle T PairSpace :=
  S.pairs.twist (MetricBundle.isSkewForm_smul S.isParallel_unitPair inner_unitPair ha)

theorem gradient_charged (f : M → PairSpace) :
    (S.charged ha).gradient f = chargedGradient S.pairs unitPair a f := by
  funext x
  ext i : 1
  exact MetricBundle.deriv_twist _ i f x

theorem forms_gradient_charged (c : M → PiLp 2 fun _ : Fin 4 => PairSpace) :
    (S.charged ha).forms.gradient c = chargedGradient S.pairs.forms (mapForm 4 unitPair) a c := by
  funext x
  ext i : 1
  exact MetricBundle.forms_deriv_twist_eq _ i c x

variable {S}

theorem isSmooth_charged (hf : S.pairs.IsSmooth f) : (S.charged ha).IsSmooth f :=
  (isSmooth_twist_iff (F := S.pairs) _).2 hf

theorem isSmooth_forms_charged {c : M → PiLp 2 fun _ : Fin 4 => PairSpace}
    (hc : S.pairs.forms.IsSmooth c) : (S.charged ha).forms.IsSmooth c :=
  (isSmooth_forms_twist_iff (F := S.pairs) _).2 hc

include ha in
theorem isSmooth_chargedGradient [FiniteDimensional ℝ E] (hf : S.pairs.IsSmooth f) :
    S.pairs.forms.IsSmooth (chargedGradient S.pairs unitPair a f) := by
  have h := MetricBundle.isSmooth_gradient (isSmooth_charged ha hf)
  rw [gradient_charged] at h
  exact (isSmooth_forms_twist_iff (F := S.pairs) _).1 h

end SpincBundle

end FurtherProofs.MonopoleKnot
