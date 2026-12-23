/-
The cokernel vanishes on odd tori with small curvature.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.FlatRegularity
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.HarmonicPair
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.LoopGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneCokernel

/-!
# The cokernel on odd tori

On a four-manifold which is locally the product of a surface and a flat plane, let a torus in the
directions of the plane be given over which a bundle is odd, and on which an anti-self-dual
connection has small curvature.  Then the elements of the cokernel of the deformation operator are
zero on the torus, since two of their components are parallel and the other two are a harmonic pair.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.norm_curvatureAlong`: the curvature along a torus.
* `FurtherProofs.InstantonKnot.MetricFrame.HasPlaneFactor.eq_zero_of_isOddTorus`: the cokernel.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace IsExhaustion)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame.HasPlaneFactor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {T : MetricFrame I M 4} {κ : M → ℝ} (hT : T.HasPlaneFactor κ)
include hT

/-- The curvature along the plane is continuous. -/
theorem continuous_norm_curvature {F : QuaternionBundle T} {A : M → FormSpace}
    (hA : F.IsConnection A) : Continuous fun x => ‖F.curvature A 2 3 x‖ :=
  (((hT.isParallelVector (j := 3) (by decide)).isParallel_proj F.toMetricBundle).isSmooth
    (((hT.isParallelVector (j := 2) le_rfl).isParallel_proj F.forms).isSmooth
      (QuaternionBundle.isSmooth_curvatureForm hA.1))).continuous_norm

/-- The gradient of a function on the surface is parallel along the plane. -/
private theorem deriv_gradient_eq_zero {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hu0 : ∀ j : Fin 4, 2 ≤ j → ∀ x, frameDeriv T.frame j u x = 0) {j : Fin 4} (hj : 2 ≤ j)
    (x : M) :
    (MetricBundle.trivial T ℝ).forms.deriv j ((MetricBundle.trivial T ℝ).gradient u) x = 0 := by
  ext i
  have h1 : (MetricBundle.trivial T ℝ).forms.deriv i ((MetricBundle.trivial T ℝ).gradient u) x j =
      0 := by
    have h2 := ((hT.isParallelVector hj).isParallel_proj (MetricBundle.trivial T ℝ)).deriv
      ((MetricBundle.isSmooth_gradient (MetricBundle.isSmooth_trivial.2 hu)).isDiffAt x) i
    refine h2.symm.trans ?_
    have h3 : (fun y => PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) j
        ((MetricBundle.trivial T ℝ).gradient u y)) = fun _ => 0 :=
      funext fun y => (MetricBundle.deriv_trivial j u y).trans (hu0 j hj y)
    rw [h3, MetricBundle.deriv_trivial, frameDeriv_fun_const]
  exact (sub_eq_zero.1 (MetricBundle.extDeriv_gradient_trivial (hu x) i j)).symm.trans h1

/-- The bilinear map which makes a section of a vector on the surface and a value. -/
private def planeSection (j : Fin 4) : (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) →ₗ[ℝ]
    (PiLp 2 fun _ : Fin 4 => ℝ) →ₗ[ℝ] ℍ[ℝ] :=
  ((mapForm 4 ∘ₗ (LinearMap.lsmul ℝ (PiLp 2 fun _ : Fin 4 => ℍ[ℝ])).flip).compr₂
    (symbolMap fun i => -ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i)).toLinearMap).compr₂
      (PiLp.projₗ 2 (fun _ : Fin 4 => ℍ[ℝ]) j)

omit hT in
private theorem planeSection_apply (p : FormSpace) {c : PiLp 2 fun _ : Fin 4 => ℝ} (h2 : c 2 = 0)
    (h3 : c 3 = 0) : planeSection 2 p c = -(c 0 • p 2 + c 1 • p 3) ∧
      planeSection 3 p c = -(c 0 • p 3 - c 1 • p 2) := by
  have h1 (j : Fin 4) : planeSection j p c = -(c 0 • p j) + c 1 • valueSymbol ℍ[ℝ] 1 p j := by
    have h4 : ContinuousLinearMap.adjoint (.id ℝ FormSpace) p = p := by
      rw [ContinuousLinearMap.adjoint_id]
      rfl
    have h5 : ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] 1) p = -valueSymbol ℍ[ℝ] 1 p :=
      congrArg (fun L : FormSpace →L[ℝ] FormSpace => L p) (adjoint_valueSymbol_succ 0)
    simp [planeSection, Fin.sum_univ_four, h2, h3, h4, h5, add_comm]
  constructor <;> simp [h1, valueSymbol_apply, symbolMatrix, Fin.sum_univ_succ] <;> abel

omit [BoundarylessManifold I M] in
private theorem isParallelPairing_planeSection (F : MetricBundle T ℍ[ℝ]) {j : Fin 4} (hj : 2 ≤ j) :
    IsParallelPairing F.values (MetricBundle.trivial T ℝ).forms F (planeSection j) :=
  ((hT.isParallelVector hj).isParallel_proj F).comp_pairing
    ((isParallelSymbol_iff.1 F.isParallelSymbol_valueSymbol.adjoint).comp_pairing
      F.values.isParallelPairing_smul.flip.forms)

omit hT [BoundarylessManifold I M] in
/-- The curvature along a torus in the directions of the plane. -/
theorem _root_.FurtherProofs.InstantonKnot.QuaternionBundle.norm_curvatureAlong
    {F : QuaternionBundle T} (A : M → FormSpace) {φ : ℝ × ℝ → M} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hφa : ∀ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I φ z (1, 0) = a • T.frame 2 (φ z))
    (hφb : ∀ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I φ z (0, 1) = b • T.frame 3 (φ z)) (z : ℝ × ℝ) :
    ‖F.curvatureAlong A φ z (1, 0) (0, 1)‖ = a * b * ‖F.curvature A 2 3 (φ z)‖ := by
  rw [QuaternionBundle.curvatureAlong, hφa, hφb, map_smul, map_smul, T.value_frame, T.value_frame]
  simp [norm_smul, abs_of_pos ha, abs_of_pos hb, QuaternionBundle.curvatureForm_apply]
  ring

omit hT in
/-- Harmonic pairs along the plane vanish on odd tori with small curvature. -/
private theorem eq_zero_of_pair {F : QuaternionBundle T} {A : M → FormSpace}
    (hA : F.IsConnection A) {φ : ℝ × ℝ → M} (hφ : F.IsOddTorus φ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hφa : ∀ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I φ z (1, 0) = a • T.frame 2 (φ z))
    (hφb : ∀ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I φ z (0, 1) = b • T.frame 3 (φ z))
    (hF : 100 * (a ^ 2 + b ^ 2) ^ 2 * ∫ z in Icc 0 1, ‖F.curvature A 2 3 (φ z)‖ ^ 2 < 1)
    {f g : M → ℍ[ℝ]} (hf : F.IsSmooth f) (hg : F.IsSmooth g) (hf0 : ∀ x, (f x).re = 0)
    (hg0 : ∀ x, (g x).re = 0) (h1 : ∀ x, F.covForm A f x 2 = -F.covForm A g x 3)
    (h2 : ∀ x, F.covForm A f x 3 = F.covForm A g x 2) {z : ℝ × ℝ} (hz : z ∈ Icc 0 1) :
    f (φ z) = 0 ∧ g (φ z) = 0 := by
  have h3 (f : M → ℍ[ℝ]) (z : ℝ × ℝ) :
      F.covAlong A f φ z (1, 0) = a • F.covForm A f (φ z) 2 := by
    rw [QuaternionBundle.covAlong, hφa, map_smul, T.value_frame]
  have h4 (f : M → ℍ[ℝ]) (z : ℝ × ℝ) :
      F.covAlong A f φ z (0, 1) = b • F.covForm A f (φ z) 3 := by
    rw [QuaternionBundle.covAlong, hφb, map_smul, T.value_frame]
  refine hφ.eq_zero_of_pair hA hf hf0 hg hg0 (r := b / a) (by positivity) (fun z => ?_)
    (fun z => ?_) ?_ hz
  · rw [h3, h4, h1, smul_smul, div_mul_cancel₀ _ ha.ne', smul_neg]
  · rw [h3, h4, h2, smul_smul, div_mul_cancel₀ _ ha.ne']
  · simp only [QuaternionBundle.norm_curvatureAlong A ha hb hφa hφb, mul_pow]
    rw [integral_const_mul]
    refine lt_of_eq_of_lt ?_ hF
    field_simp
    ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {F : QuaternionBundle T} {A w : M → FormSpace}

/-- **Elements of the cokernel vanish on odd tori** in the directions of the plane, if the curvature
is small there, and if some function of the surface has a derivative which is not zero. -/
theorem eq_zero_of_isOddTorus (hw : F.values.IsSmooth w) (hre : ∀ x i, (w x i).re = 0)
    (hA : F.IsSolution 0 A) (h0 : ∀ x, ∑ i, (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i))
      ((F.recentre hA.isConnection.1).values.deriv i w x) = 0) {τ : M → ℝ}
    (hτ : IsExhaustion T.frame τ) (hw2 : MemLp w 2 T.volume) {φ : ℝ × ℝ → M}
    (hφ : F.IsOddTorus φ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hφa : ∀ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I φ z (1, 0) = a • T.frame 2 (φ z))
    (hφb : ∀ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I φ z (0, 1) = b • T.frame 3 (φ z))
    (hF : 100 * (a ^ 2 + b ^ 2) ^ 2 * ∫ z in Icc 0 1, ‖F.curvature A 2 3 (φ z)‖ ^ 2 < 1)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hu0 : ∀ j : Fin 4, 2 ≤ j → ∀ x, frameDeriv T.frame j u x = 0) {z : ℝ × ℝ} (hz : z ∈ Icc 0 1)
    (huz : mfderiv I 𝓘(ℝ) u (φ z) ≠ 0) : w (φ z) = 0 := by
  set G := F.recentre hA.isConnection.1
  set c := (MetricBundle.trivial T ℝ).gradient u
  have hc : (MetricBundle.trivial T ℝ).forms.IsSmooth c :=
    MetricBundle.isSmooth_gradient (MetricBundle.isSmooth_trivial.2 hu)
  have hcj (j : Fin 4) (hj : 2 ≤ j) (x : M) : c x j = 0 :=
    (MetricBundle.deriv_trivial j u x).trans (hu0 j hj x)
  have hpar (i : Fin 4) (x : M) : G.values.deriv i w x 0 = 0 ∧ G.values.deriv i w x 1 = 0 :=
    hT.deriv_apply_eq_zero hw hA h0 hτ hw2 i x
  have hpair (x : M) : G.values.deriv 2 w x 2 = -G.values.deriv 3 w x 3 ∧
      G.values.deriv 3 w x 2 = G.values.deriv 2 w x 3 := hT.deriv_two_eq hw hA h0 hτ hw2 x
  have hcov (f : M → ℍ[ℝ]) (x : M) (i : Fin 4) : F.covForm A f x i = G.deriv i f x :=
    (QuaternionBundle.deriv_recentre hA.isConnection.1 i f x).symm
  -- the parallel components
  have hL0 : IsParallel G.values G.toMetricBundle (PiLp.projₗ 2 (fun _ : Fin 4 => ℍ[ℝ]) 0) :=
    G.isParallel_values_proj
  have hL1 := hT.isParallel_values_proj_one G.toMetricBundle
  have hd0 (i : Fin 4) (x : M) : F.covForm A (fun x => w x 0) x i = 0 :=
    (hcov _ x i).trans ((hL0.deriv (hw.isDiffAt x) i).trans (hpar i x).1)
  have hd1 (i : Fin 4) (x : M) : F.covForm A (fun x => w x 1) x i = 0 :=
    (hcov _ x i).trans ((hL1.deriv (hw.isDiffAt x) i).trans (hpar i x).2)
  have h1 := eq_zero_of_pair hA.isConnection hφ ha hb hφa hφb hF
    (f := fun x => w x 0) (g := fun x => w x 1) (hL0.isSmooth hw) (hL1.isSmooth hw)
    (fun x => hre x 0) (fun x => hre x 1) (fun x => by rw [hd0, hd1, neg_zero])
    (fun x => by rw [hd0, hd1]) hz
  -- the harmonic pair
  have hs (j : Fin 4) (hj : 2 ≤ j) := hT.isParallelPairing_planeSection G.toMetricBundle hj
  have hd (j : Fin 4) (hj : 2 ≤ j) (i : Fin 4) (hi : 2 ≤ i) (x : M) :
      F.covForm A (fun x => planeSection j (w x) (c x)) x i =
        planeSection j (G.values.deriv i w x) (c x) := by
    refine (hcov _ x i).trans (((hs j hj).deriv (hw.isDiffAt x) (hc.isDiffAt x) i).trans ?_)
    rw [hT.deriv_gradient_eq_zero hu hu0 hi, map_zero, add_zero]
  have hap (x : M) (p : FormSpace) := planeSection_apply p (hcj 2 le_rfl x) (hcj 3 (by decide) x)
  have h2 := eq_zero_of_pair hA.isConnection hφ ha hb hφa hφb hF
    (f := fun x => planeSection 2 (w x) (c x)) (g := fun x => planeSection 3 (w x) (c x))
    ((hs 2 le_rfl).isSmooth hw hc) ((hs 3 (by decide)).isSmooth hw hc)
    (fun x => by simp [(hap x _).1, hre]) (fun x => by simp [(hap x _).2, hre])
    (fun x => ?_) (fun x => ?_) hz
  · rw [(hap _ _).1, (hap _ _).2, neg_eq_zero, neg_eq_zero] at h2
    have h3 : c (φ z) 0 ^ 2 + c (φ z) 1 ^ 2 ≠ 0 := fun h3 => huz <| ContinuousLinearMap.ext
      fun v => by
        have h4 (i : Fin 4) : mfderiv I 𝓘(ℝ) u (φ z) (T.frame i (φ z)) = 0 := by
          refine (MetricBundle.deriv_trivial (T := T) i u (φ z)).symm.trans ?_
          show c (φ z) i = 0
          fin_cases i
          · show c (φ z) 0 = 0
            nlinarith [sq_nonneg (c (φ z) 0), sq_nonneg (c (φ z) 1)]
          · show c (φ z) 1 = 0
            nlinarith [sq_nonneg (c (φ z) 0), sq_nonneg (c (φ z) 1)]
          · exact hcj 2 le_rfl _
          · exact hcj 3 (by decide) _
        rw [← T.sum_coeff_smul (φ z) v, map_sum]
        exact Finset.sum_eq_zero fun i _ => by rw [map_smul, h4, smul_zero]
    have h4 : (c (φ z) 0 ^ 2 + c (φ z) 1 ^ 2) • w (φ z) 2 = 0 := by
      have h5 : (c (φ z) 0 ^ 2 + c (φ z) 1 ^ 2) • w (φ z) 2 =
        c (φ z) 0 • (c (φ z) 0 • w (φ z) 2 + c (φ z) 1 • w (φ z) 3) -
          c (φ z) 1 • (c (φ z) 0 • w (φ z) 3 - c (φ z) 1 • w (φ z) 2) := by module
      rw [h5, h2.1, h2.2, smul_zero, smul_zero, sub_zero]
    have h5 : (c (φ z) 0 ^ 2 + c (φ z) 1 ^ 2) • w (φ z) 3 = 0 := by
      have h5 : (c (φ z) 0 ^ 2 + c (φ z) 1 ^ 2) • w (φ z) 3 =
        c (φ z) 1 • (c (φ z) 0 • w (φ z) 2 + c (φ z) 1 • w (φ z) 3) +
          c (φ z) 0 • (c (φ z) 0 • w (φ z) 3 - c (φ z) 1 • w (φ z) 2) := by module
      rw [h5, h2.1, h2.2, smul_zero, smul_zero, add_zero]
    ext k : 1
    fin_cases k
    exacts [h1.1, h1.2, (smul_eq_zero.1 h4).resolve_left h3, (smul_eq_zero.1 h5).resolve_left h3]
  · rw [hd 2 le_rfl 2 le_rfl, hd 3 (by decide) 3 (by decide), (hap x _).1, (hap x _).2,
      (hpair x).1, (hpair x).2]
    module
  · rw [hd 2 le_rfl 3 (by decide), hd 3 (by decide) 2 le_rfl, (hap x _).1, (hap x _).2,
      (hpair x).1, (hpair x).2]
    module

end FurtherProofs.InstantonKnot.MetricFrame.HasPlaneFactor
