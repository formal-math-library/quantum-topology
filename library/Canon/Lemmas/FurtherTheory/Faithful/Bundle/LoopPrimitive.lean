/-
A one-form for families of loops with a parameter.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.LoopForm
import Mathlib.Topology.Algebra.Algebra.Equiv

/-!
# The one-form of a family of loops

Let a family of loops in a Banach algebra with a parameter `s` in the unit interval start, at
`s = 0`, at the inverse values of the relator of a surface group under a path of homomorphisms.
The pairing of the logarithmic derivatives of the loops at `s = 1` differs from the two-forms of the
relator at the ends of the path by the exterior derivative of an explicit one-form.

## Main definitions and results

* `FurtherTheory.Faithful.loopPrimitive`: the one-form.
* `FurtherTheory.Faithful.fderiv_loopPrimitive_sub`: its exterior derivative.
* `FurtherTheory.Faithful.loopPrimitive_comp`, `FurtherTheory.Faithful.loopPrimitive_map`: change of
  the parameters and automorphisms of the algebra.
* `FurtherTheory.Faithful.contDiffAt_loopPrimitive`: it is smooth.
* `FurtherTheory.Faithful.isLinearMap_loopPrimitive`: it is linear in the vector.
-/

open Filter MeasureTheory Set FlatConnection
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

section Smooth

variable {𝔸 E P F : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] {φ a b c : E → P} {y : E}
  (hφ : ContDiffAt ℝ ∞ φ y) (ha : ContDiffAt ℝ ∞ a y) {τ : 𝔸 →L[ℝ] ℝ}

include hφ ha

/-- The variation depends smoothly on the point and the vector. -/
theorem contDiffAt_variation [Group F] {ρ : P → F →* 𝔸}
    (hρ : ∀ w, ContDiffAt ℝ ∞ (fun z => ρ z w) (φ y)) (w : F) :
    ContDiffAt ℝ ∞ (fun x => variation ρ (φ x) (a x) w) y :=
  ((((hρ w).fderiv_right (by simp)).comp y hφ).clm_apply ha).mul ((hρ w⁻¹).comp y hφ)

/-- The logarithmic derivative depends smoothly on the point and the vector. -/
theorem contDiffAt_logForm_apply [HasSummableGeomSeries 𝔸] {G : P → 𝔸}
    (hG : ContDiffAt ℝ ∞ G (φ y)) (hu : IsUnit (G (φ y))) :
    ContDiffAt ℝ ∞ (fun x => logForm G (φ x) (a x)) y :=
  ((ContDiffAt.ringInverse' hG hu).comp y hφ).mul
    (((hG.fderiv_right (by simp)).comp y hφ).clm_apply ha)

variable (hb : ContDiffAt ℝ ∞ b y) (hc : ContDiffAt ℝ ∞ c y)

include hb

/-- The two-form of a word depends smoothly on the point and the vectors. -/
theorem contDiffAt_wordForm_apply {S : Type*} {ρ : P → FreeGroup S →* 𝔸}
    (hρ : ∀ w, ContDiffAt ℝ ∞ (fun z => ρ z w) (φ y)) (L : List (S × Bool)) :
    ContDiffAt ℝ ∞ (fun x => wordForm τ ρ L (φ x) (a x) (b x)) y := by
  have h1 := fun w => contDiffAt_variation hφ ha hρ w
  have h2 := fun w => contDiffAt_variation hφ hb hρ w
  exact ContDiffAt.sum fun l _ => (τ.contDiff.contDiffAt.comp y ((h1 _).mul (h2 _))).sub
    (τ.contDiff.contDiffAt.comp y ((h2 _).mul (h1 _)))

include hc

/-- The cubic form of a family depends smoothly on the point and the vectors. -/
theorem contDiffAt_logCubic_apply [HasSummableGeomSeries 𝔸] {G : P → 𝔸}
    (hG : ContDiffAt ℝ ∞ G (φ y)) (hu : IsUnit (G (φ y))) :
    ContDiffAt ℝ ∞ (fun x => logCubic τ G (φ x) (a x) (b x) (c x)) y := by
  have h1 := contDiffAt_logForm_apply hφ ha hG hu
  have h2 := contDiffAt_logForm_apply hφ hb hG hu
  have h3 := contDiffAt_logForm_apply hφ hc hG hu
  exact (τ.contDiff.contDiffAt.comp y ((h1.mul h2).mul h3)).sub
    (τ.contDiff.contDiffAt.comp y ((h2.mul h1).mul h3))

end Smooth

variable {g : ℕ} {𝔸 P : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [HasSummableGeomSeries 𝔸]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The loops at the end of a family of loops with a parameter in the unit interval. -/
def endLoop (G : (P × ℝ) × ℝ → 𝔸) (z : P × ℝ) : 𝔸 := G ((z.1, 1), z.2)

/-- The one-form of a family of loops with a parameter, that starts at the values of a family of
homomorphisms from a free group. -/
def loopPrimitive (τ : 𝔸 →L[ℝ] ℝ) (ρ : P × ℝ → FreeGroup (Fin g × Fin 2) →* 𝔸)
    (G : (P × ℝ) × ℝ → 𝔸) (x v : P) : ℝ :=
  (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      logCubic τ G ((x, s), t) ((v, 0), 0) (0, 1) ((0, 1), 0)) +
    (∫ t in (0 : ℝ)..1, wordForm τ ρ (surfaceWord g) (x, t) (v, 0) (0, 1)) -
      ∫ t in (0 : ℝ)..1, τ (logForm (endLoop G) (x, t) (0, 1) * logForm (endLoop G) (x, t) (v, 0))

omit [HasSummableGeomSeries 𝔸] in
/-- The logarithmic derivative of a family composed with a map of the parameters. -/
theorem logForm_comp {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P]
    [NormedSpace ℝ P] {G : P → 𝔸} {f : E → P} {f' : E →L[ℝ] P} {x : E}
    (hG : DifferentiableAt ℝ G (f x)) (hf : HasFDerivAt f f' x) (v : E) :
    logForm (fun y => G (f y)) x v = logForm G (f x) (f' v) := by
  have h : fderiv ℝ (fun y => G (f y)) x = _ := (hG.hasFDerivAt.comp x hf).fderiv
  rw [logForm, logForm, h]
  rfl

omit [HasSummableGeomSeries 𝔸] in
/-- The variation of a family of homomorphisms composed with a map of the parameters. -/
theorem variation_comp {E P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Group F] {ρ : P → F →* 𝔸} {f : E → P}
    {f' : E →L[ℝ] P} {x : E} {w : F} (hρ : DifferentiableAt ℝ (fun z => ρ z w) (f x))
    (hf : HasFDerivAt f f' x) (v : E) :
    variation (fun y => ρ (f y)) x v w = variation ρ (f x) (f' v) w := by
  have h : fderiv ℝ (fun y => ρ (f y) w) x = _ := (hρ.hasFDerivAt.comp x hf).fderiv
  rw [variation, variation, h]
  rfl

omit [HasSummableGeomSeries 𝔸] in
/-- The logarithmic derivative of the loops at the end of a family. -/
theorem logForm_endLoop {G : (P × ℝ) × ℝ → 𝔸} {p : P} {t : ℝ}
    (hG : DifferentiableAt ℝ G ((p, 1), t)) (v : P) (r : ℝ) :
    logForm (endLoop G) (p, t) (v, r) = logForm G ((p, 1), t) ((v, 0), r) :=
  logForm_comp (f := fun z : P × ℝ => ((z.1, (1 : ℝ)), z.2)) hG
    ((hasFDerivAt_fst.prodMk (hasFDerivAt_const _ _)).prodMk hasFDerivAt_snd) (v, r)

omit [HasSummableGeomSeries 𝔸] in
/-- The one-form of a family of loops composed with a map of the parameters. -/
theorem loopPrimitive_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : 𝔸 →L[ℝ] ℝ} {ρ : P × ℝ → FreeGroup (Fin g × Fin 2) →* 𝔸} {G : (P × ℝ) × ℝ → 𝔸} {f : E → P}
    {x : E} (hf : DifferentiableAt ℝ f x)
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ G ((f x, s), t))
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, DifferentiableAt ℝ (fun z => ρ z w) (f x, t)) (v : E) :
    loopPrimitive τ (fun z => ρ (f z.1, z.2)) (fun z => G ((f z.1.1, z.1.2), z.2)) x v =
      loopPrimitive τ ρ G (f x) (fderiv ℝ f x v) := by
  have h2 : ∀ t : ℝ, HasFDerivAt (fun z : E × ℝ => (f z.1, z.2)) _ (x, t) := fun t =>
    (HasFDerivAt.comp (g := f) (x, t) hf.hasFDerivAt hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have h3 : ∀ s t : ℝ, HasFDerivAt (fun z : (E × ℝ) × ℝ => ((f z.1.1, z.1.2), z.2)) _ ((x, s), t) :=
    fun s t => (HasFDerivAt.comp (g := fun z : E × ℝ => (f z.1, z.2)) ((x, s), t) (h2 s)
      hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have e1 := fun s hs t ht a => logForm_comp (f := fun z : (E × ℝ) × ℝ => ((f z.1.1, z.1.2), z.2))
    (hG s hs t ht) (h3 s t) a
  have e2 := fun t ht w a => variation_comp (f := fun z : E × ℝ => (f z.1, z.2))
    (hρ t ht w) (h2 t) a
  have e3 := fun t ht a => logForm_comp (G := endLoop G) (f := fun z : E × ℝ => (f z.1, z.2))
    (x := (x, t)) (DifferentiableAt.comp (f := fun z : P × ℝ => ((z.1, (1 : ℝ)), z.2)) (f x, t)
      (hG 1 (by simp) t ht) (by fun_prop)) (h2 t) a
  unfold loopPrimitive
  congr 1
  · congr 1
    · refine intervalIntegral.integral_congr fun s hs =>
        intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at hs ht
      simp only [logCubic, e1 s hs t ht]
      simp
      rfl
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      simp only [wordForm, e2 t ht]
      simp
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have e4 : (endLoop fun z : (E × ℝ) × ℝ => G ((f z.1.1, z.1.2), z.2)) =
      fun z : E × ℝ => endLoop G (f z.1, z.2) := rfl
    simp only [e4, e3 t ht]
    simp

omit [HasSummableGeomSeries 𝔸] in
/-- The one-form of a family of loops is invariant under the automorphisms of the algebra that
preserve the trace. -/
theorem loopPrimitive_map {τ : 𝔸 →L[ℝ] ℝ} (φ : 𝔸 ≃A[ℝ] 𝔸) (hφ : ∀ a, τ (φ a) = τ a)
    {ρ ρ' : P × ℝ → FreeGroup (Fin g × Fin 2) →* 𝔸} {G G' : (P × ℝ) × ℝ → 𝔸}
    (hG : ∀ z, G' z = φ (G z)) (hρ : ∀ z w, ρ' z w = φ (ρ z w)) (x v : P) :
    loopPrimitive τ ρ' G' x v = loopPrimitive τ ρ G x v := by
  have h1 : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G G' : E → 𝔸},
      (∀ z, G' z = φ (G z)) → ∀ z a, logForm G' z a = φ (logForm G z a) := by
    intro E _ _ G G' h z a
    have h' : fderiv ℝ G' z = _ := (congrArg (fun f => fderiv ℝ f z) (funext h)).trans
      (φ.toContinuousLinearEquiv.comp_fderiv (f := G) (x := z))
    rw [logForm, logForm, h', h, ← map_ringInverse, map_mul]
    rfl
  have h2 : ∀ z a w, variation ρ' z a w = φ (variation ρ z a w) := by
    intro z a w
    have h' : fderiv ℝ (fun z => ρ' z w) z = _ := (congrArg (fun f => fderiv ℝ f z)
      (funext fun z => hρ z w)).trans
        (φ.toContinuousLinearEquiv.comp_fderiv (f := fun z => ρ z w) (x := z))
    rw [variation, variation, h', hρ, map_mul]
    rfl
  have h3 : ∀ z, endLoop G' z = φ (endLoop G z) := fun z => hG _
  simp only [loopPrimitive, logCubic, cubicForm, wordForm, h1 hG, h2, h1 h3, ← map_mul, hφ]

/-- The one-form of a family of loops is smooth. -/
theorem contDiffAt_loopPrimitive {τ : 𝔸 →L[ℝ] ℝ} {ρ : P × ℝ → FreeGroup (Fin g × Fin 2) →* 𝔸}
    {G : (P × ℝ) × ℝ → 𝔸} {x : P}
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ G ((x, s), t) ∧ IsUnit (G ((x, s), t)))
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, ContDiffAt ℝ ∞ (fun z => ρ z w) (x, t)) (v : P) :
    ContDiffAt ℝ ∞ (fun z : P × P => loopPrimitive τ ρ G z.1 z.2) (x, v) := by
  refine (ContDiffAt.add ?_ ?_).sub ?_
  · refine contDiffAt_integral (f := fun z : (P × P) × ℝ => ∫ t in (0 : ℝ)..1,
      logCubic τ G ((z.1.1, z.2), t) ((z.1.2, 0), 0) (0, 1) ((0, 1), 0)) fun s hs =>
        contDiffAt_integral (f := fun z : ((P × P) × ℝ) × ℝ => logCubic τ G ((z.1.1.1, z.1.2), z.2)
          ((z.1.1.2, 0), 0) (0, 1) ((0, 1), 0)) fun t ht => ?_
    exact contDiffAt_logCubic_apply (φ := fun z : ((P × P) × ℝ) × ℝ => ((z.1.1.1, z.1.2), z.2))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (hG s hs t ht).1 (hG s hs t ht).2
  · refine contDiffAt_integral (f := fun z : (P × P) × ℝ =>
      wordForm τ ρ (surfaceWord g) (z.1.1, z.2) (z.1.2, 0) (0, 1)) fun t ht => ?_
    exact contDiffAt_wordForm_apply (φ := fun z : (P × P) × ℝ => (z.1.1, z.2)) (by fun_prop)
      (by fun_prop) (by fun_prop) (hρ t ht) _
  · have hE : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (endLoop G) (x, t) := fun t ht =>
      (hG 1 (by simp) t ht).1.comp (f := fun z : P × ℝ => ((z.1, (1 : ℝ)), z.2)) (x, t)
        (by fun_prop)
    refine contDiffAt_integral (f := fun z : (P × P) × ℝ =>
      τ (logForm (endLoop G) (z.1.1, z.2) (0, 1) * logForm (endLoop G) (z.1.1, z.2) (z.1.2, 0)))
        fun t ht => τ.contDiff.contDiffAt.comp _ (ContDiffAt.mul ?_ ?_)
    · exact contDiffAt_logForm_apply (φ := fun z : (P × P) × ℝ => (z.1.1, z.2)) (by fun_prop)
        (by fun_prop) (hE t ht) (hG 1 (by simp) t ht).2
    · exact contDiffAt_logForm_apply (φ := fun z : (P × P) × ℝ => (z.1.1, z.2)) (by fun_prop)
        (by fun_prop) (hE t ht) (hG 1 (by simp) t ht).2

/-- The one-form of a family of loops is linear in the vector. -/
theorem isLinearMap_loopPrimitive {τ : 𝔸 →L[ℝ] ℝ} {ρ : P × ℝ → FreeGroup (Fin g × Fin 2) →* 𝔸}
    {G : (P × ℝ) × ℝ → 𝔸} {x : P}
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ G ((x, s), t) ∧ IsUnit (G ((x, s), t)))
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, ContDiffAt ℝ ∞ (fun z => ρ z w) (x, t)) :
    IsLinearMap ℝ (loopPrimitive τ ρ G x) := by
  have hE : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (endLoop G) (x, t) := fun t ht =>
    (hG 1 (by simp) t ht).1.comp (f := fun z : P × ℝ => ((z.1, (1 : ℝ)), z.2)) (x, t) (by fun_prop)
  have a1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : P, IntervalIntegrable (fun t =>
      logCubic τ G ((x, s), t) ((v, 0), 0) (0, 1) ((0, 1), 0)) volume 0 1 := fun s hs v =>
    intervalIntegrable_of_contDiffAt fun t ht => contDiffAt_logCubic (hG s hs t ht).1
      (hG s hs t ht).2 _ _ _
  have a2 : ∀ v : P, IntervalIntegrable (fun s => ∫ t in (0 : ℝ)..1,
      logCubic τ G ((x, s), t) ((v, 0), 0) (0, 1) ((0, 1), 0)) volume 0 1 := fun v =>
    intervalIntegrable_of_contDiffAt (f := fun z : P × ℝ => ∫ t in (0 : ℝ)..1,
      logCubic τ G (z, t) ((v, 0), 0) (0, 1) ((0, 1), 0)) fun s hs =>
        contDiffAt_integral fun t ht =>
          contDiffAt_logCubic (hG s hs t ht).1 (hG s hs t ht).2 _ _ _
  have a3 : ∀ v : P, IntervalIntegrable (fun t =>
      wordForm τ ρ (surfaceWord g) (x, t) (v, 0) (0, 1)) volume 0 1 := fun v =>
    intervalIntegrable_of_contDiffAt fun t ht =>
      contDiffAt_wordForm_apply contDiffAt_id contDiffAt_const contDiffAt_const (hρ t ht) _
  have a4 : ∀ v : P, IntervalIntegrable (fun t =>
      τ (logForm (endLoop G) (x, t) (0, 1) * logForm (endLoop G) (x, t) (v, 0))) volume 0 1 :=
    fun v => intervalIntegrable_of_contDiffAt fun t ht => τ.contDiff.contDiffAt.comp (x, t)
      ((contDiffAt_logForm (hE t ht) (hG 1 (by simp) t ht).2 _).mul
        (contDiffAt_logForm (hE t ht) (hG 1 (by simp) t ht).2 _))
  have l1 : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : E → 𝔸) (z a b : E),
      logForm G z (a + b) = logForm G z a + logForm G z b := fun G z a b => by
    rw [logForm, logForm, logForm, map_add, mul_add]
  have l2 : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : E → 𝔸) (z a : E) (r : ℝ),
      logForm G z (r • a) = r • logForm G z a := fun G z a r => by
    rw [logForm, logForm, map_smul, mul_smul_comm]
  have l3 : ∀ z a b w, variation ρ z (a + b) w = variation ρ z a w + variation ρ z b w :=
    fun z a b w => by rw [variation, variation, variation, map_add, add_mul]
  have l4 : ∀ z a (r : ℝ) w, variation ρ z (r • a) w = r • variation ρ z a w := fun z a r w => by
    rw [variation, variation, map_smul, smul_mul_assoc]
  constructor
  · intro v w
    have e1 : ((v + w, (0 : ℝ)), (0 : ℝ)) = ((v, 0), 0) + ((w, 0), 0) := by simp
    have e2 : ((v + w, (0 : ℝ))) = (v, 0) + (w, 0) := by simp
    have b1 : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        logCubic τ G ((x, s), t) ((v + w, 0), 0) (0, 1) ((0, 1), 0) =
        (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          logCubic τ G ((x, s), t) ((v, 0), 0) (0, 1) ((0, 1), 0)) +
        ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          logCubic τ G ((x, s), t) ((w, 0), 0) (0, 1) ((0, 1), 0) := by
      rw [← intervalIntegral.integral_add (a2 v) (a2 w)]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le zero_le_one] at hs
      rw [← intervalIntegral.integral_add (a1 s hs v) (a1 s hs w)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [logCubic, logCubic, logCubic, e1, l1]
      simp only [cubicForm, add_mul, mul_add, map_add]
      ring
    have b2 : ∀ z, wordForm τ ρ (surfaceWord g) z (v + w, 0) (0, 1) =
        wordForm τ ρ (surfaceWord g) z (v, 0) (0, 1) +
          wordForm τ ρ (surfaceWord g) z (w, 0) (0, 1) := fun z => by
      simp only [wordForm, ← Finset.sum_add_distrib, e2, l3, add_mul, mul_add, map_add]
      exact Finset.sum_congr rfl fun l _ => by ring
    have b3 : ∀ z, logForm (endLoop G) z (v + w, 0) =
        logForm (endLoop G) z (v, 0) + logForm (endLoop G) z (w, 0) := fun z => by rw [e2, l1]
    simp only [loopPrimitive, b1, b2, b3, mul_add, map_add]
    rw [intervalIntegral.integral_add (a3 v) (a3 w), intervalIntegral.integral_add (a4 v) (a4 w)]
    ring
  · intro r v
    have e1 : ((r • v, (0 : ℝ)), (0 : ℝ)) = r • ((v, 0), 0) := by simp
    have e2 : (r • v, (0 : ℝ)) = r • (v, 0) := by simp
    have b1 : ∀ z, logCubic τ G z ((r • v, 0), 0) (0, 1) ((0, 1), 0) =
        r * logCubic τ G z ((v, 0), 0) (0, 1) ((0, 1), 0) := fun z => by
      rw [logCubic, logCubic, e1, l2]
      simp only [cubicForm, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
      ring
    have b2 : ∀ z, wordForm τ ρ (surfaceWord g) z (r • v, 0) (0, 1) =
        r * wordForm τ ρ (surfaceWord g) z (v, 0) (0, 1) := fun z => by
      simp only [wordForm, Finset.mul_sum, e2, l4, smul_mul_assoc, mul_smul_comm, map_smul,
        smul_eq_mul, mul_sub]
    have b3 : ∀ z, logForm (endLoop G) z (r • v, 0) = r • logForm (endLoop G) z (v, 0) :=
      fun z => by rw [e2, l2]
    simp only [loopPrimitive, b1, b2, b3, mul_smul_comm, map_smul,
      intervalIntegral.integral_const_mul, smul_eq_mul]
    ring

section

variable {τ : 𝔸 →L[ℝ] ℝ} (hτ : ∀ a b, τ (a * b) = τ (b * a))

omit [HasSummableGeomSeries 𝔸] in
/-- The two-form of a word is alternating. -/
theorem wordForm_swap {S P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (ρ : P → FreeGroup S →* 𝔸) (L : List (S × Bool)) (p v w : P) :
    wordForm τ ρ L p v w = -wordForm τ ρ L p w v := by
  simp [wordForm]

include hτ in
omit [HasSummableGeomSeries 𝔸] in
/-- The exterior derivative of the integral of the two-form of the relator along a path of
homomorphisms. -/
theorem fderiv_wordForm_sub {ρ : P × ℝ → FreeGroup (Fin g × Fin 2) →* 𝔸} {p : P}
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, ContDiffAt ℝ ∞ (fun z => ρ z w) (p, t)) (v w : P) :
    fderiv ℝ (fun q => ∫ t in (0 : ℝ)..1, wordForm τ ρ (surfaceWord g) (q, t) (w, 0) (0, 1)) p v -
      fderiv ℝ (fun q => ∫ t in (0 : ℝ)..1, wordForm τ ρ (surfaceWord g) (q, t) (v, 0) (0, 1)) p w =
      -(∫ t in (0 : ℝ)..1,
        variationCubic τ ρ (FreeGroup.mk (surfaceWord g)) (p, t) (v, 0) (w, 0) (0, 1)) +
        (wordForm τ ρ (surfaceWord g) (p, 0) (v, 0) (w, 0) -
          wordForm τ ρ (surfaceWord g) (p, 1) (v, 0) (w, 0)) := by
  have hW : ∀ a b, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun z => wordForm τ ρ (surfaceWord g) z a b) (p, t) := fun a b t ht =>
    contDiffAt_wordForm_apply contDiffAt_id contDiffAt_const contDiffAt_const (hρ t ht) _
  have h1 := integral_fderiv_snd (f := fun z => wordForm τ ρ (surfaceWord g) z (v, 0) (w, 0))
    (p := p) fun t ht => (hW _ _ t ht).of_le (by simp)
  have hI := fun a b c => intervalIntegrable_of_contDiffAt fun t ht =>
    contDiffAt_fderiv_apply (hW a b t ht) c
  have h2 : ∀ v w : P, fderiv ℝ (fun q => ∫ t in (0 : ℝ)..1,
      wordForm τ ρ (surfaceWord g) (q, t) (w, 0) (0, 1)) p v = _ := fun v w =>
    fderiv_integral (fun t ht => (hW _ _ t ht).of_le (by simp)) v
  rw [h2, h2, ← intervalIntegral.integral_sub (hI _ _ _) (hI _ _ _),
    ← neg_sub (wordForm _ _ _ _ _ _), ← h1, ← intervalIntegral.integral_neg, ← sub_eq_add_neg,
    ← intervalIntegral.integral_sub]
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have h := cyclic_fderiv_wordForm_surfaceWord hτ (fun w => (hρ t ht w).of_le
      (WithTop.coe_le_coe.2 le_top)) (v, 0) (w, 0) (0, 1)
    have h3 : fderiv ℝ (fun z => wordForm τ ρ (surfaceWord g) z (0, 1) (v, 0)) (p, t) (w, 0) =
        -fderiv ℝ (fun z => wordForm τ ρ (surfaceWord g) z (v, 0) (0, 1)) (p, t) (w, 0) := by
      rw [← neg_apply, ← fderiv_fun_neg]
      exact congrArg (fun f => fderiv ℝ f (p, t) (w, 0)) (funext fun z => wordForm_swap ρ _ z _ _)
    rw [h3] at h
    linarith
  · exact (intervalIntegrable_of_contDiffAt (f := fun z => variationCubic τ ρ
      (FreeGroup.mk (surfaceWord g)) z (v, 0) (w, 0) (0, 1)) fun t ht => by
        have h := fun a => contDiffAt_variation (φ := fun z => z) (a := fun _ => a) contDiffAt_id
          contDiffAt_const (hρ t ht) (FreeGroup.mk (surfaceWord g))
        exact (τ.contDiff.contDiffAt.comp (p, t) (((h _).mul (h _)).mul (h _))).sub
          (τ.contDiff.contDiffAt.comp (p, t) (((h _).mul (h _)).mul (h _)))).neg
  · exact hI _ _ _

include hτ in
/-- **The exterior derivative of the one-form** of a family of loops. -/
theorem fderiv_loopPrimitive_sub {ρ : P × ℝ → FreeGroup (Fin g × Fin 2) →* 𝔸}
    {G : (P × ℝ) × ℝ → 𝔸} {p : P}
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ G ((p, s), t) ∧ IsUnit (G ((p, s), t)))
    (hper : ∀ᶠ q in 𝓝 p, ∀ s, G ((q, s), 1) = G ((q, s), 0))
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, ContDiffAt ℝ ∞ (fun z => ρ z w) (p, t)) (v w : P)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, logCubic τ G ((p, 0), t) ((v, 0), 0) ((w, 0), 0) (0, 1) =
      -variationCubic τ ρ (FreeGroup.mk (surfaceWord g)) (p, t) (v, 0) (w, 0) (0, 1)) :
    fderiv ℝ (fun q => loopPrimitive τ ρ G q w) p v -
        fderiv ℝ (fun q => loopPrimitive τ ρ G q v) p w =
      2 * (∫ t in (0 : ℝ)..1, τ (logForm (endLoop G) (p, t) (v, 0) *
          fderiv ℝ (fun z => logForm (endLoop G) z (w, 0)) (p, t) (0, 1))) +
        (wordForm τ ρ (surfaceWord g) (p, 0) (v, 0) (w, 0) -
          wordForm τ ρ (surfaceWord g) (p, 1) (v, 0) (w, 0)) := by
  have hE : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (endLoop G) (p, t) ∧ IsUnit (endLoop G (p, t)) :=
    fun t ht => ⟨(hG 1 (by simp) t ht).1.comp (f := fun z : P × ℝ => ((z.1, (1 : ℝ)), z.2)) (p, t)
      ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd), (hG 1 (by simp) t ht).2⟩
  have hper' : ∀ᶠ q in 𝓝 p, endLoop G (q, 1) = endLoop G (q, 0) := hper.mono fun q hq => hq 1
  have e1 := fderiv_logCubic_sub hτ hG hper v w
  have e2 := fderiv_wordForm_sub hτ hρ v w
  have e3 := fderiv_logForm_mul_sub hτ hE hper' v w
  have d1 : ∀ w : P, DifferentiableAt ℝ (fun q => ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      logCubic τ G ((q, s), t) ((w, 0), 0) (0, 1) ((0, 1), 0)) p := fun w =>
    (contDiffAt_integral (f := fun z : P × ℝ => ∫ t in (0 : ℝ)..1,
      logCubic τ G (z, t) ((w, 0), 0) (0, 1) ((0, 1), 0)) fun s hs =>
        contDiffAt_integral fun t ht => contDiffAt_logCubic (hG s hs t ht).1 (hG s hs t ht).2
          _ _ _).differentiableAt (by simp)
  have d2 : ∀ w : P, DifferentiableAt ℝ (fun q => ∫ t in (0 : ℝ)..1,
      wordForm τ ρ (surfaceWord g) (q, t) (w, 0) (0, 1)) p := fun w =>
    (contDiffAt_integral fun t ht => contDiffAt_wordForm_apply contDiffAt_id contDiffAt_const
      contDiffAt_const (hρ t ht) _).differentiableAt (by simp)
  have d3 : ∀ w : P, DifferentiableAt ℝ (fun q => ∫ t in (0 : ℝ)..1,
      τ (logForm (endLoop G) (q, t) (0, 1) * logForm (endLoop G) (q, t) (w, 0))) p := fun w =>
    (contDiffAt_integral fun t ht => τ.contDiff.contDiffAt.comp (p, t)
      ((contDiffAt_logForm (hE t ht).1 (hE t ht).2 _).mul
        (contDiffAt_logForm (hE t ht).1 (hE t ht).2 _))).differentiableAt (by simp)
  have h : ∀ v w : P, fderiv ℝ (fun q => loopPrimitive τ ρ G q w) p v = _ := fun v w =>
    congrArg (fun L : P →L[ℝ] ℝ => L v)
      (((d1 w).hasFDerivAt.add (d2 w).hasFDerivAt).sub (d3 w).hasFDerivAt).fderiv
  have hc : ∫ t in (0 : ℝ)..1, logCubic τ (endLoop G) (p, t) (v, 0) (w, 0) (0, 1) =
      ∫ t in (0 : ℝ)..1, logCubic τ G ((p, 1), t) ((v, 0), 0) ((w, 0), 0) (0, 1) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have := logForm_endLoop ((hG 1 (by simp) t ht).1.differentiableAt (by simp))
    simp only [logCubic, this]
    rfl
  have hc' : ∫ t in (0 : ℝ)..1, logCubic τ G ((p, 0), t) ((v, 0), 0) ((w, 0), 0) (0, 1) =
      -∫ t in (0 : ℝ)..1,
        variationCubic τ ρ (FreeGroup.mk (surfaceWord g)) (p, t) (v, 0) (w, 0) (0, 1) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact h0 t ht
  rw [h, h]
  simp only [sub_apply, add_apply]
  rw [hc] at e3
  rw [hc'] at e1
  linarith

end

end FurtherTheory.Faithful
