/-
The area form of the periods on the connections of the circle bundle on the torus.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.TwoFormExact
import Canon.Lemmas.FurtherTheory.ChernSimons.TorusModuli.Moduli
import Canon.Lemmas.FurtherTheorems.ChernSimonsMomentMap.CircleTorus

/-!
# The area form of the periods

On the variations `a`, `b` of the connections of the circle bundle on the torus let `p(a)`, `p(b)`
be the periods. The form `2 p(a) ∧ p(b)` vanishes on the exact variations. On closed variations it
is the negative of the form `-2 ∫ ⟨a ∧ b⟩` at the level one, so the sum of the two is degenerate
there.

## Main definitions and results

* `FurtherTheorems.ChernSimonsMomentMap.periodForm`: the form.
* `FurtherTheorems.ChernSimonsMomentMap.periodForm_of_isExactVariation`
* `FurtherTheorems.ChernSimonsMomentMap.add_periodForm_of_closed`
* `FurtherTheorems.ChernSimonsMomentMap.varPeriods_one_eq_zero`: families with an integral period.
-/

open Bundle Set ChernSimons ChernSimons.CircleTorus
open FurtherTheory.ChernSimons.TorusModuli
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ChernSimonsMomentMap

attribute [local instance] torusAction

/-- A space with a nondegenerate form that vanishes on the image of a surjective map is zero. -/
theorem subsingleton_of_form_eq_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : F [⋀^Fin 2]→L[ℝ] ℝ} (hC : ∀ v, (∀ u, C ![v, u] = 0) → v = 0) {D : F → F}
    (hD : Function.Surjective D) (h : ∀ x y, C ![D x, D y] = 0) : Subsingleton F := by
  have h0 : ∀ v : F, v = 0 := fun v => hC v fun u => by
    obtain ⟨x, rfl⟩ := hD v
    obtain ⟨y, rfl⟩ := hD u
    exact h x y
  exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

/-- The form `2 p(a) ∧ p(b)` of the periods. -/
def periodForm : torusBundle.Variation →ₗ[ℝ] torusBundle.Variation →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun a b => 2 * (varPeriods a 0 * varPeriods b 1 - varPeriods a 1 * varPeriods b 0))
    (fun a a' b => by simp only [map_add, PiLp.add_apply]; ring)
    (fun r a b => by simp only [map_smul, PiLp.smul_apply, smul_eq_mul]; ring)
    (fun a b b' => by simp only [map_add, PiLp.add_apply]; ring)
    (fun r a b => by simp only [map_smul, PiLp.smul_apply, smul_eq_mul]; ring)

/-- The periods of an exact variation are zero. -/
theorem varPeriods_of_isExactVariation {A : torusBundle.Connection} {a : torusBundle.Variation}
    (h : torusBundle.IsExactVariation A a) : varPeriods a = 0 := by
  obtain ⟨f, hf, hper⟩ := exists_potential h
  refine PiLp.ext fun i => ?_
  have e : f (axis i) = f 0 := hper _ _ (by
    have := Manifold.FlatTorus.proj_add_single_one (0 : Plane) i
    rwa [zero_add] at this)
  exact (period_eq_of_hasFDerivAt (contDiff_varCoeff a).continuous hf i).trans (by simp [e])

/-- The form vanishes on exact variations. -/
theorem periodForm_of_isExactVariation {A : torusBundle.Connection} {a : torusBundle.Variation}
    (h : torusBundle.IsExactVariation A a) (b : torusBundle.Variation) : periodForm a b = 0 := by
  show 2 * (varPeriods a 0 * varPeriods b 1 - varPeriods a 1 * varPeriods b 0) = 0
  simp [varPeriods_of_isExactVariation h]

/-- Closed variations with the same periods differ by an exact one. -/
theorem isExactVariation_sub {A : torusBundle.Connection} {a c : torusBundle.Variation}
    (ha : a.1 ∈ torusBundle.bundle.flatTangentSpace (𝓡 1) torusBundle.IQ torusBundle.isSmooth A.1)
    (hc : c.1 ∈ torusBundle.bundle.flatTangentSpace (𝓡 1) torusBundle.IQ torusBundle.isSmooth A.1)
    (h : varPeriods a = varPeriods c) : torusBundle.IsExactVariation A (a - c) :=
  (varPeriods_eq_zero_iff
    (FurtherTheory.ChernSimons.sub_mem_flatTangentSpace (a := a) (b := c) ha hc)).1
      (by rw [map_sub, h, sub_self])

/-- The variations of the translates by constant forms are closed and have any given periods. -/
theorem exists_closed_varPeriods (A : torusBundle.Connection) (x : Plane) :
    ∃ c : torusBundle.Variation, c = x 0 • axisVariation 0 + x 1 • axisVariation 1 ∧
      c.1 ∈ torusBundle.bundle.flatTangentSpace (𝓡 1) torusBundle.IQ torusBundle.isSmooth A.1 ∧
      varPeriods c = x := by
  obtain ⟨c, hc⟩ : ∃ c, c = x 0 • axisVariation 0 + x 1 • axisVariation 1 := ⟨_, rfl⟩
  have hv : torusBundle.HasVariation model 0 x c := hc ▸ hasVariation_model 0 x
  refine ⟨c, hc, ⟨c.2, fun q u v => ?_⟩, ?_⟩
  · have h := (FurtherTheory.ChernSimons.mem_flatTangentSpace_of_hasVariation isSmoothFamily_model
      model_mem_flatConnections hv).2 q u v
    simp only [PrincipalBundle.covariantExtDerivOneForm, CircleLevel.lie_eq_zero] at h ⊢
    exact h
  · rw [hc, map_add, map_smul, map_smul, varPeriods_axisVariation, varPeriods_axisVariation]
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [axis]

/-- On closed variations the sum with the form `-2 ∫ ⟨a ∧ b⟩` of the level one is zero. -/
theorem add_periodForm_of_closed {w : torusBundle.Variation →ₗ[ℝ] torusBundle.Variation →ₗ[ℝ] ℝ}
    (hw : IsAtiyahBottForm torusBundle CircleLevel.levelForm w) {A : torusBundle.Connection}
    {a b : torusBundle.Variation}
    (ha : a.1 ∈ torusBundle.bundle.flatTangentSpace (𝓡 1) torusBundle.IQ torusBundle.isSmooth A.1)
    (hb : b.1 ∈ torusBundle.bundle.flatTangentSpace (𝓡 1) torusBundle.IQ torusBundle.isSmooth A.1) :
    (w + periodForm) a b = 0 := by
  have h3 := fun x y => atiyahBottForm_model hw x y
  obtain ⟨w, rfl⟩ : ∃ w', w = -w' := ⟨-w, (neg_neg w).symm⟩
  have hea := exists_closed_varPeriods A (varPeriods a)
  obtain ⟨a', ha', hma, hpa⟩ := hea
  have heb := exists_closed_varPeriods A (varPeriods b)
  obtain ⟨b', hb', hmb, hpb⟩ := heb
  have h1 : w a b = w a' b := sub_eq_zero.1 <| (w.map_sub₂ a a' b).symm.trans
    (hw.eq_zero_of_isExactVariation (isExactVariation_sub ha hma hpa.symm) hb).1
  have h2 : w a' b = w a' b' := sub_eq_zero.1 <| ((w a').map_sub b b').symm.trans
    (hw.eq_zero_of_isExactVariation (isExactVariation_sub hb hmb hpb.symm) hma).2
  have h4 : -w a b = -2 * (varPeriods a 0 * varPeriods b 1 - varPeriods a 1 * varPeriods b 0) :=
    (congrArg Neg.neg (h1.trans h2)).trans
      ((congrArg₂ (fun x y => (-w) x y) ha' hb').trans (h3 (varPeriods a) (varPeriods b)))
  have key : ∀ x y : ℝ, x = -2 * y → x + 2 * y = 0 := fun x y h => by rw [h]; ring
  exact key _ _ h4

/-- In a smooth family of connections with an integral second period the second period of every
variation is zero. -/
theorem varPeriods_one_eq_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {γ : V → torusBundle.Connection} (hγ : torusBundle.IsSmoothFamily γ)
    (h : ∀ v, ∃ n : ℤ, periods (γ v) 1 = n) {v x : V} {a : torusBundle.Variation}
    (ha : torusBundle.HasVariation γ v x a) : varPeriods a 1 = 0 := by
  have hc : torusBundle.IsSmoothFamily fun t : ℝ => γ (v + t • x) :=
    hγ.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hp : Continuous fun t : ℝ => periods (γ (v + t • x)) 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp
      (contDiff_periods hc).continuous
  have h0 : HasDerivAt (fun t : ℝ => periods (γ (v + t • x)) 1) 0 0 := by
    refine (hasDerivAt_const _ (periods (γ (v + (0 : ℝ) • x)) 1)).congr_of_eventuallyEq ?_
    filter_upwards [hp.continuousAt (Metric.ball_mem_nhds _ one_pos)] with t ht
    obtain ⟨m, hm⟩ := h (v + t • x)
    obtain ⟨l, hl⟩ := h (v + (0 : ℝ) • x)
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq, hm, hl] at ht
    have e : |m - l| < 1 := by exact_mod_cast ht
    rw [hm, hl, sub_eq_zero.1 (Int.abs_lt_one_iff.1 e)]
  rw [← fderiv_periods hc (a := a) fun q u => by simpa using ha q u]
  exact ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp (0 : ℝ)
    ((contDiff_periods hc).differentiable (by simp) 0).hasFDerivAt).hasDerivAt.unique h0

end FurtherTheorems.ChernSimonsMomentMap
