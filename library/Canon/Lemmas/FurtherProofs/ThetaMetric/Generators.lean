/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StatementNotions.ChernForm.ComplexStructure
import Canon.Lemmas.StatementNotions.ChernForm.MetricOperations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Chern forms from the lengths of generators

A Hermitian metric on a line bundle is given by the lengths of generators on a covering, so it has a
Chern form as soon as these lengths have one curvature.  A line bundle with a power isomorphic to a
power of another line bundle has the root of its metric.

## Main results

* `ThetaMetric.hasChernForm_of_generators`: a metric from the lengths of generators.
* `ThetaMetric.hasChernForm_of_tensorPower_iso`: roots of metrics.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.ValuedPoints StatementNotions
open StatementNotions.SchemePoints
open scoped Manifold ContDiff Topology

namespace ThetaMetric

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  {J : ∀ y : M, TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y}
  {w : (y : M) → TangentSpace 𝓘(ℝ, F) y [⋀^Fin 2]→L[ℝ] ℝ}
  {X : Over (Spec (CommRingCat.of ℂ))} {j : M → analyticPoints X} {L L' : X.left.Modules}

/-- The complex structure is differentiable in charts. -/
theorem differentiableAt_endomorphismInChart (hJ : IsComplexStructure 𝓘(ℝ, F) j J) (x : M) :
    DifferentiableAt ℝ (endomorphismInChart J x) (extChartAt 𝓘(ℝ, F) x x) := by
  have h := hJ.contDiffWithinAt_inChart x
  rw [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at h
  exact h.differentiableAt (by simp)

/-- **A metric from the lengths of generators.** -/
theorem hasChernForm_of_generators (hL : L.IsInvertible) (hJ : IsComplexStructure 𝓘(ℝ, F) j J)
    {ι : Type} {W : ι → X.left.Opens} {s : ∀ i, Γ(L, W i)} (hs : ∀ i, IsGenerator L (s i))
    (hW : ∀ y, ∃ i, y ∈ pointsOver j (W i)) {a : ι → M → ℝ}
    (ha : ∀ i k (O : X.left.Opens) (hi : O ≤ W i) (hk : O ≤ W k) (f : Γ(X.left, O)),
      f • L.res hi (s i) = L.res hk (s k) → ∀ y ∈ pointsOver j O,
        a k y = ‖regularFunction j f y‖ ^ 2 * a i y)
    (ha₀ : ∀ i, ∀ y ∈ pointsOver j (W i), 0 < a i y ∧ ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (a i) y ∧
      w y = (4 * Real.pi)⁻¹ • Manifold.extDeriv 𝓘(ℝ, F)
        (twistedDifferential J fun z => Real.log (a i z)) y) :
    HasChernForm 𝓘(ℝ, F) j L w := by
  obtain ⟨h, hh⟩ := exists_metric (j := j) s hs hW a
    fun i k O hi hk f hf y hy => ha k i O hk hi f hf y hy
  have hreg : ∀ {W : X.left.Opens} (f : Γ(X.left, W)) (x : M), j x ∈ pointsIn W →
      ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ (fun y => evalOrZero f (j y)) x := fun f x hx =>
    hJ.contMDiffAt f hx
  refine ⟨hL, J, hJ, h, ⟨fun hW' t f x hx => metric_smul_res hs hh hW hW' t f x hx, fun t ht =>
    ⟨fun x hx => (contMDiffAt_metric hs hh hJ.1.continuous hreg hW
      (fun i y hy => (ha₀ i y hy).2.1) ht x hx).contMDiffWithinAt, fun x hx =>
        metric_pos hs hh hW (fun i y hy => (ha₀ i y hy).1) ht x hx⟩⟩, fun t ht x hx => ?_⟩
  obtain ⟨i, hi⟩ := hW x
  refine (ha₀ i x hi).2.2.trans (congrArg _ ?_)
  exact (extDeriv_log_metric hs hh hJ.1.continuous hreg (fun f x hx => (hJ.2.1 f).2 x hx)
    (fun i y hy => (ha₀ i y hy).1) (fun i y hy => (ha₀ i y hy).2.1) ht hx hi
    (differentiableAt_endomorphismInChart hJ x)).symm

/-- The factor between two generators has no zero. -/
theorem evalOrZero_ne_zero_of_isGenerator {W : X.left.Opens} {s t : Γ(L, W)} (hs : IsGenerator L s)
    (ht : IsGenerator L t) {f : Γ(X.left, W)} (hf : f • s = t) {p : analyticPoints X}
    (hp : p ∈ pointsIn W) : evalOrZero f p ≠ 0 := fun h0 => by
  obtain ⟨g, hg⟩ := (ht W le_rfl).2 s
  rw [res_self, ← hf] at hg
  dsimp only at hg
  rw [smul_smul] at hg
  have h1 : g * f = 1 := (hs W le_rfl).1 (by dsimp only; rw [res_self, hg, one_smul])
  have h2 := congrArg (fun f => evalOrZero f p) h1
  rw [evalOrZero_mul _ _ hp, h0, mul_zero, evalOrZero_of_mem _ hp, map_one] at h2
  exact one_ne_zero h2.symm

/-- An isomorphism takes generators to generators. -/
theorem isGenerator_app (φ : L ≅ L') {W : X.left.Opens} {s : Γ(L, W)} (hs : IsGenerator L s) :
    IsGenerator L' (φ.hom.app W s) := fun V hV => by
  have : IsIso (φ.hom.app V) := Scheme.Modules.Hom.isIso_iff_isIso_app.1 inferInstance V
  convert (ConcreteCategory.bijective_of_isIso (φ.hom.app V)).comp (hs V hV) using 1
  funext r
  exact (congrArg (r • ·) (res_app φ.hom hV s)).trans (φ.hom.app_smul r _).symm

/-- **Roots of metrics.** -/
theorem hasChernForm_of_tensorPower_iso (h : HasChernForm 𝓘(ℝ, F) j L w) (hL' : L'.IsInvertible)
    {a b : ℕ} (hb : 0 < b) (i : tensorPower L' b ≅ tensorPower L a) :
    HasChernForm 𝓘(ℝ, F) j L' fun y => ((a : ℝ) / b) • w y := by
  obtain ⟨hL, J, hJ, h, hh, hw⟩ := h
  have hex : ∀ x : M, ∃ (W : X.left.Opens) (t : Γ(L', W)) (s : Γ(L, W)) (f : Γ(X.left, W)),
      IsGenerator L' t ∧ IsGenerator L s ∧ j x ∈ pointsIn W ∧
        f • powSection s a = i.hom.app W (powSection t b) := fun x => by
    obtain ⟨W, s, hs, hW⟩ := exists_isGenerator_pointsIn hL' (j x)
    obtain ⟨W', s', hs', hW'⟩ := exists_isGenerator_pointsIn hL (j x)
    obtain ⟨f, hf⟩ := ((hs'.res inf_le_right).powSection a (W ⊓ W') le_rfl).2
      (i.hom.app _ (powSection (L'.res inf_le_left s) b))
    rw [res_self] at hf
    refine ⟨W ⊓ W', L'.res inf_le_left s, L.res inf_le_right s', f, hs.res _, hs'.res _, ?_, hf⟩
    rw [pointsIn_inf]
    exact ⟨hW, hW'⟩
  choose W t s f ht hs hW hf using hex
  have hpow : ∀ x, IsGenerator _ (powSection (s x) a) := fun x => (hs x).powSection a
  have hf0 : ∀ x y, j y ∈ pointsIn (W x) → evalOrZero (f x) (j y) ≠ 0 := fun x y hy =>
    evalOrZero_ne_zero_of_isGenerator (hpow x) (isGenerator_app i ((ht x).powSection b)) (hf x) hy
  refine hasChernForm_of_generators hL' hJ ht (fun y => ⟨y, hW y⟩)
    (a := fun x y => (‖evalOrZero (f x) (j y)‖ ^ 2 * h (s x) y ^ a) ^ (1 / b : ℝ))
    (fun x x' O hx hx' g hg y hy => ?_) fun x y hy => ?_
  · obtain ⟨u, hu⟩ := (hs x O hx).2 (L.res hx' (s x'))
    dsimp only at hu
    have h1 : g ^ b * X.left.presheaf.map (homOfLE hx).op (f x) =
        X.left.presheaf.map (homOfLE hx').op (f x') * u ^ a := by
      refine (hpow x O hx).1 ?_
      dsimp only
      rw [mul_smul, mul_smul, ← res_smul, hf, res_powSection, ← powSection_smul, hu,
        ← res_powSection, ← res_smul, hf, res_app, res_app, res_powSection, res_powSection, ← hg,
        powSection_smul, Hom.app_smul]
    have h2 : ‖evalOrZero g (j y)‖ ^ b * ‖evalOrZero (f x) (j y)‖ =
        ‖evalOrZero (f x') (j y)‖ * ‖evalOrZero u (j y)‖ ^ a := by
      have h := congrArg (fun f => ‖evalOrZero f (j y)‖) h1
      dsimp only at h
      rwa [evalOrZero_mul _ _ hy, evalOrZero_mul _ _ hy, evalOrZero_res _ _ hy,
        evalOrZero_res _ _ hy, norm_mul, norm_mul, evalOrZero_of_mem (_ ^ b) hy,
        evalOrZero_of_mem (_ ^ a) hy, map_pow, map_pow, norm_pow, norm_pow,
        ← evalOrZero_of_mem _ hy, ← evalOrZero_of_mem _ hy] at h
    have h3 : h (s x') y = ‖evalOrZero u (j y)‖ ^ 2 * h (s x) y := by
      have h4 := hh.1 hx' (s x') 1 y hy
      rw [one_smul, ← hu, hh.1 hx (s x) u y hy, regularFunction, regularFunction,
        evalOrZero_of_mem 1 hy, map_one, norm_one, one_pow, one_mul] at h4
      exact h4.symm
    have h5 : ‖evalOrZero (f x') (j y)‖ ^ 2 * h (s x') y ^ a =
        (‖evalOrZero g (j y)‖ ^ 2) ^ b * (‖evalOrZero (f x) (j y)‖ ^ 2 * h (s x) y ^ a) := by
      rw [h3]
      linear_combination (-h (s x) y ^ a * (‖evalOrZero g (j y)‖ ^ b * ‖evalOrZero (f x) (j y)‖ +
        ‖evalOrZero (f x') (j y)‖ * ‖evalOrZero u (j y)‖ ^ a)) * h2
    have h6 : 0 < h (s x) y := (hh.2 (s x) (hs x)).2 y (pointsIn_mono hx hy)
    refine (congrArg (· ^ (1 / b : ℝ)) h5).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), one_div,
      Real.pow_rpow_inv_natCast (by positivity) hb.ne']
    rfl
  · have hWx : ∀ᶠ z in 𝓝 y, j z ∈ pointsIn (W x) := (hJ.isOpen_pointsOver (W x)).mem_nhds hy
    have hpos : ∀ z, j z ∈ pointsIn (W x) → 0 < ‖evalOrZero (f x) (j z)‖ ^ 2 * h (s x) z ^ a :=
      fun z hz => by
        have h1 := (hh.2 (s x) (hs x)).2 z hz
        have h2 := hf0 x z hz
        positivity
    have hs1 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (h (s x)) y :=
      ((hh.2 (s x) (hs x)).1 y hy).contMDiffAt hWx
    have hs2 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (fun z => ‖evalOrZero (f x) (j z)‖ ^ 2) y :=
      (contDiff_norm_sq ℝ).contDiffAt.contMDiffAt.comp y (hJ.contMDiffAt (f x) hy)
    have hlog : ∀ {u : M → ℝ}, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ u y → 0 < u y →
        ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) 2 (fun z => Real.log (u z)) y := fun hu hu0 =>
      (((Real.contDiffAt_log (n := ∞)).2 hu0.ne').contMDiffAt.comp y hu).of_le ENat.LEInfty.out
    refine ⟨Real.rpow_pos_of_pos (hpos y hy) _, ?_, ?_⟩
    · have h1 : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ => (r.1 * r.2 ^ a) ^ (1 / b : ℝ))
          (‖evalOrZero (f x) (j y)‖ ^ 2, h (s x) y) :=
        ContDiffAt.rpow_const_of_ne (contDiffAt_fst.mul (contDiffAt_snd.pow a)) (hpos y hy).ne'
      exact h1.contMDiffAt.comp y (hs2.prodMk_space hs1)
    · have h1 : (fun z => Real.log ((‖evalOrZero (f x) (j z)‖ ^ 2 * h (s x) z ^ a) ^ (1 / b : ℝ)))
          =ᶠ[𝓝 y] fun z => (1 / b : ℝ) * ((fun z => Real.log (‖evalOrZero (f x) (j z)‖ ^ 2)) +
            fun z => a * Real.log (h (s x) z)) z := by
        filter_upwards [hWx] with z hz
        have h2 := hf0 x z hz
        have h3 := (hh.2 (s x) (hs x)).2 z hz
        rw [Real.log_rpow (hpos z hz), Real.log_mul (by positivity) (by positivity),
          Real.log_pow (h (s x) z)]
        rfl
      have h2 := hlog hs2 (by have := hf0 x y hy; positivity)
      have h3 := hlog hs1 ((hh.2 (s x) (hs x)).2 y hy)
      have h4 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) 2 (fun z => a * Real.log (h (s x) z)) y :=
        (contDiff_const.mul contDiff_id :
          ContDiff ℝ 2 fun r : ℝ => a * r).contDiffAt.contMDiffAt.comp y h3
      have h5 := extDeriv_twistedDifferential_log_norm_sq (J := J)
        (F := fun z => evalOrZero (f x) (j z)) ((hJ.contMDiffAt (f x) hy).of_le ENat.LEInfty.out)
        (hf0 x y hy) (hWx.mono fun z hz => (hJ.2.1 (f x)).2 z hz)
      rw [extDeriv_twistedDifferential_congr J h1,
        extDeriv_twistedDifferential_const_mul J _ (h2.add h4),
        extDeriv_twistedDifferential_add J h2 h4 (differentiableAt_endomorphismInChart hJ y),
        extDeriv_twistedDifferential_const_mul J _ h3, h5, zero_add, hw (s x) (hs x) y hy]
      rw [smul_smul, smul_smul, smul_smul]
      congr 1
      ring

end ThetaMetric
