/-
Gauge transformations keep the distance of pairs of a form and a spinor.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.Charged

/-!
# The distance and gauge transformations

A gauge transformation acts on the covariant derivatives of a pair by an isometry and a shift which
does not depend on the pair.  So it keeps the distance.

## Main definition

* `FurtherProofs.MonopoleKnot.phasePair`: the complex numbers act on pairs.

## Main results

* `FurtherProofs.MonopoleKnot.chargedGradient_gauge`: gauge transformations of covariant
  derivatives.
* `FurtherProofs.MonopoleKnot.SpincBundle.distance_gauge`: the distance.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- A pair with its first and second derivatives at a point. -/
private abbrev PairJet : Type :=
  WithLp 2 (PairSpace × WithLp 2 ((PiLp 2 fun _ : Fin 4 => PairSpace) ×
    PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => PairSpace))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {R : ℂ →ₗ[ℝ] V →ₗ[ℝ] V} {a : M → PiLp 2 fun _ : Fin 4 => ℝ} {f c : M → V} {g : M → ℂ}
  {x : M}

/-- **Gauge transformations of covariant derivatives**, if the complex numbers act on the values by
`R`.  The imaginary unit has to act on the section `c` by zero. -/
theorem chargedGradient_gauge (hR : IsParallelPairing (MetricBundle.trivial T ℂ) F F R)
    (hm : ∀ z w p, R (z * w) p = R z (R w p)) (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x)
    (h1 : ∀ᶠ y in 𝓝 x, ‖g y‖ = 1) (hf : F.IsDiffAt f x) (hc : F.IsDiffAt c x)
    (h0 : R Complex.I (c x) = 0) :
    chargedGradient F (R Complex.I) (fun y => a y - gaugeForm T g y)
      (fun y => f y + R (g y - 1) (f y) - c y) x = chargedGradient F (R Complex.I) a f x +
        mapForm 4 (R (g x - 1)) (chargedGradient F (R Complex.I) a f x) - F.gradient c x := by
  have hg' : (MetricBundle.trivial T ℂ).IsDiffAt (fun y => g y - 1) x :=
    MetricBundle.isDiffAt_trivial.2 (hg.sub mdifferentiableAt_const)
  have h2 := hR.isDiffAt hg' hf
  ext i : 1
  have h3 : frameDeriv T.frame i (fun y => g y - 1) x = gaugeForm T g x i • (Complex.I * g x) := by
    have h := MetricBundle.deriv_sub (i := i) (MetricBundle.isDiffAt_trivial (T := T).2 hg)
      (MetricBundle.isDiffAt_trivial.2 (mdifferentiableAt_const (c := (1 : ℂ))))
    rwa [MetricBundle.deriv_trivial, MetricBundle.deriv_trivial, MetricBundle.deriv_trivial,
      frameDeriv_fun_const, sub_zero, frameDeriv_eq_gaugeForm_smul hg h1] at h
  have h4 : R (Complex.I * (g x - 1)) (f x) = R (Complex.I * g x) (f x) - R Complex.I (f x) := by
    rw [mul_sub, mul_one, map_sub, LinearMap.sub_apply]
  have h5 : F.deriv i (fun y => f y + R (g y - 1) (f y) - c y) x +
      (a x i - gaugeForm T g x i) • R Complex.I (f x + R (g x - 1) (f x) - c x) =
        F.deriv i f x + a x i • R Complex.I (f x) +
          R (g x - 1) (F.deriv i f x + a x i • R Complex.I (f x)) - F.deriv i c x := by
    rw [MetricBundle.deriv_sub (hf.add h2) hc, MetricBundle.deriv_add hf h2, hR.deriv hg' hf,
      MetricBundle.deriv_trivial, h3, map_smul, LinearMap.smul_apply, map_sub (R Complex.I), h0,
      sub_zero, map_add, map_add, map_smul, ← hm, ← hm, mul_comm (g x - 1), h4]
    module
  exact h5

/-- The complex numbers act on the spinor of a pair. -/
def phasePair : ℂ →ₗ[ℝ] PairSpace →ₗ[ℝ] PairSpace :=
  LinearMap.mk₂ ℝ (fun z p => toLp 2 (0, phase z p.snd))
    (fun _ _ _ => ofLp_injective 2 (Prod.ext (add_zero _).symm (LinearMap.map_add₂ _ _ _ _)))
    (fun c _ _ => ofLp_injective 2 (Prod.ext (smul_zero c).symm (LinearMap.map_smul₂ _ _ _ _)))
    (fun _ _ _ => ofLp_injective 2 (Prod.ext (add_zero _).symm (map_add _ _ _)))
    fun c _ _ => ofLp_injective 2 (Prod.ext (smul_zero c).symm (map_smul _ _ _))

private theorem phasePair_mul (z w : ℂ) (p : PairSpace) :
    phasePair (z * w) p = phasePair z (phasePair w p) :=
  ofLp_injective 2 (Prod.ext rfl (phase_mul z w p.snd))

theorem add_phasePair (z : ℂ) (p : PairSpace) :
    p + phasePair (z - 1) p = toLp 2 (p.fst, phase z p.snd) := by
  refine ofLp_injective 2 (Prod.ext (add_zero _) ?_)
  have h : p.snd + phase (z - 1) p.snd = phase z p.snd := by
    rw [map_sub, LinearMap.sub_apply, phase_one, add_sub_cancel]
  exact h

/-- This action is parallel if the action on the spinors is. -/
theorem isParallelPairing_phasePair {B : MetricBundle T (PiLp 2 fun _ : Fin 4 => ℝ)}
    {B' : MetricBundle T ℍ[ℝ]} (h : IsParallelPairing (MetricBundle.trivial T ℂ) B' B' phase) :
    IsParallelPairing (MetricBundle.trivial T ℂ) (B.prod B') (B.prod B') phasePair where
  turn {k x} hk z p := ofLp_injective 2 (Prod.ext (B.turn k x).map_zero (h.turn hk z p.snd))
  form {k x} hk i z p := ofLp_injective 2 (Prod.ext
    ((B.form k i x).map_zero.trans (add_zero 0).symm) (h.form hk i z p.snd))

namespace SpincBundle

variable [CompleteSpace E] {S : SpincBundle T} {u v : M → PairSpace}

private theorem toLp_eq_sub {A B C : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedAddCommGroup C] {a a₁ a₂ : A} {b b₁ b₂ : B} {c c₁ c₂ : C} (ha : a = a₁ - a₂)
    (hb : b = b₁ - b₂) (hc : c = c₁ - c₂) : (toLp 2 (a, toLp 2 (b, c)) : WithLp 2 (A × _)) =
      toLp 2 (a₁, toLp 2 (b₁, c₁)) - toLp 2 (a₂, toLp 2 (b₂, c₂)) := by
  rw [ha, hb, hc]
  rfl

/-- The action of a gauge transformation on the derivatives of pairs. -/
private def phaseJet (z : ℂ) (J : PairJet) : PairJet :=
  let R : PairSpace →ₗ[ℝ] PairSpace := LinearMap.id + phasePair (z - 1)
  toLp 2 (R J.fst, toLp 2 (mapForm 4 R J.snd.fst, mapForm 4 (mapForm 4 R) J.snd.snd))

private theorem norm_phaseJet_sub {z : ℂ} (hz : ‖z‖ = 1) (J K : PairJet) :
    ‖phaseJet z J - phaseJet z K‖ = ‖J - K‖ := by
  have h (p : PairSpace) :
      ‖(LinearMap.id + phasePair (z - 1) : PairSpace →ₗ[ℝ] PairSpace) p‖ = ‖p‖ := by
    refine (congrArg _ (add_phasePair z p)).trans ?_
    have h1 : ‖(toLp 2 (p.fst, phase z p.snd) : PairSpace)‖ ^ 2 =
        ‖p.fst‖ ^ 2 + ‖phase z p.snd‖ ^ 2 := prod_norm_sq_eq_of_L2 _
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h1, norm_phase, hz, mul_one,
      prod_norm_sq_eq_of_L2]
  have h1 : phaseJet z J - phaseJet z K = phaseJet z (J - K) :=
    ofLp_injective 2 (Prod.ext (map_sub _ _ _).symm
      (ofLp_injective 2 (Prod.ext (map_sub _ _ _).symm (map_sub _ _ _).symm)))
  rw [h1, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), prod_norm_sq_eq_of_L2,
    prod_norm_sq_eq_of_L2 (J - K), prod_norm_sq_eq_of_L2 (J - K).snd]
  simp only [phaseJet, toLp_fst, toLp_snd, prod_norm_sq_eq_of_L2, h, PiLp.norm_sq_eq_of_L2,
    mapForm_apply]

variable [FiniteDimensional ℝ E]

/-- **Gauge transformations of the derivatives of pairs.**  The shift does not depend on the
pair. -/
private theorem exists_covariantJet_gauge (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ x, ‖g x‖ = 1)
    (x : M) : ∃ K, ∀ u, S.pairs.IsSmooth u →
      S.covariantJet (gauge T g u) x = phaseJet (g x) (S.covariantJet u x) - K := by
  set c : M → PairSpace := fun y => toLp 2 (gaugeForm T g y, 0)
  have hc : S.pairs.IsSmooth c :=
    MetricBundle.isSmooth_prod.2 ⟨isSmooth_gaugeForm hg h1, MetricBundle.isSmooth_zero⟩
  have h0 (y : M) : unitPair (c y) = 0 := ofLp_injective 2 (Prod.ext rfl (map_zero _))
  have h0' (y : M) : mapForm 4 unitPair (S.pairs.gradient c y) = 0 := by
    ext i : 1
    have h := S.isParallel_unitPair.deriv (hc.isDiffAt y) i
    simp only [h0] at h
    exact h.symm.trans (MetricBundle.deriv_eq_zero_of_notMem_tsupport i (by simp [tsupport]))
  have hR : IsParallelPairing (MetricBundle.trivial T ℂ) S.pairs S.pairs phasePair :=
    isParallelPairing_phasePair S.isParallelPairing_phase
  have hgd (y : M) : MDifferentiableAt I 𝓘(ℝ, ℂ) g y := hg.mdifferentiableAt (by simp)
  have h1' (y : M) : ∀ᶠ z in 𝓝 y, ‖g z‖ = 1 := Filter.Eventually.of_forall h1
  refine ⟨toLp 2 (c x, toLp 2 (S.pairs.gradient c x,
    S.pairs.forms.gradient (S.pairs.gradient c) x)), fun u hu => ?_⟩
  have h2 : gauge T g u = fun y => u y + phasePair (g y - 1) (u y) - c y := funext fun y => by
    rw [add_phasePair]
    exact ofLp_injective 2 (Prod.ext rfl (sub_zero _).symm)
  set a : M → PiLp 2 fun _ : Fin 4 => ℝ := fun y => (u y).fst
  set D := chargedGradient S.pairs unitPair a u
  have hD : S.pairs.forms.IsSmooth D :=
    isSmooth_chargedGradient (MetricBundle.isSmooth_prod.1 hu).1 hu
  have h3 : chargedGradient S.pairs unitPair (fun y => a y - gaugeForm T g y) (gauge T g u) =
      fun y => D y + mapForm 4 (phasePair (g y - 1)) (D y) - S.pairs.gradient c y := by
    funext y
    rw [h2]
    exact chargedGradient_gauge hR phasePair_mul (hgd y) (h1' y) (hu.isDiffAt y) (hc.isDiffAt y)
      (h0 y)
  have h4 := chargedGradient_gauge (a := a) hR.forms (fun z w p => PiLp.ext fun i =>
    phasePair_mul z w (p i)) (hgd x) (h1' x) (hD.isDiffAt x)
      ((MetricBundle.isSmooth_gradient hc).isDiffAt x) (h0' x)
  have h5 : S.covariantJet (gauge T g u) x = toLp 2 (gauge T g u x, toLp 2
    (chargedGradient S.pairs unitPair (fun y => a y - gaugeForm T g y) (gauge T g u) x,
      chargedGradient S.pairs.forms (mapForm 4 unitPair) (fun y => a y - gaugeForm T g y)
        (chargedGradient S.pairs unitPair (fun y => a y - gaugeForm T g y) (gauge T g u)) x)) := rfl
  rw [h5, h3]
  exact toLp_eq_sub (congrFun h2 x) rfl h4

/-- **Gauge transformations keep the distance.** -/
theorem distance_gauge [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    (hu : S.pairs.IsSmooth u) (hv : S.pairs.IsSmooth v) (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g)
    (h1 : ∀ x, ‖g x‖ = 1) : S.distance (gauge T g u) (gauge T g v) = S.distance u v := by
  refine eLpNorm_congr_norm_ae (ae_of_all _ fun x => ?_)
  obtain ⟨K, hK⟩ := exists_covariantJet_gauge (S := S) hg h1 x
  rw [hK u hu, hK v hv, sub_sub_sub_cancel_right, norm_phaseJet_sub (h1 x)]

end SpincBundle

end FurtherProofs.MonopoleKnot
