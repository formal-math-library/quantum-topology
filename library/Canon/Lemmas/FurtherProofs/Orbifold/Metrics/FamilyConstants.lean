/-
The constants of the estimates near a connection over an orbifold for the metrics of a smooth
family.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Energy
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.IdentifiedBound
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Equation
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.FamilySpaces
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.SliceZero
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Nearby

/-!
# Constants of the estimates for the metrics of a family, over an orbifold

Let the metrics of a smooth family be equal to the given one off a compact set.  The estimates near
a connection use a bound of the curvature of the bundle of one-forms, the inequality of Sobolev and
the inequality of Poincaré.  For parameters near a given one they hold with one constant.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isSliceBound`: the constants exist.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSliceBound.exists_eventually_stretch`: the
  constants for the metrics of a family.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal Quaternion
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open InstantonKnot (toForm)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [I.Boundaryless] {T : MetricFrame I X 4} {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {G : P → T.Stretch} {F : QuaternionBundle T} {A : X → FormSpace}

/-- Covariant derivatives for two metrics. -/
theorem covForm_components (G : T.Stretch) (φ : X → ℍ[ℝ]) :
    (F.stretch G).covForm (G.components A) φ = G.components (F.covForm A φ) := by
  funext x
  ext i : 1
  have h2 : (F.stretch G).deriv i φ x = G.components (F.gradient φ) x i :=
    congrArg (fun a : FormSpace => a i) (congrFun (F.gradient_stretch G φ) x)
  rw [covForm_apply, h2]
  simp only [G.components_apply, covForm_apply, smul_add, Finset.sum_add_distrib, Ring.lie_def,
    Finset.sum_mul, Finset.mul_sum, smul_sub, Finset.sum_sub_distrib, mul_smul_comm, smul_mul_assoc]
  rfl

/-- The self-dual curvature at a point where the metrics agree. -/
theorem selfDualCurvature_components {G : T.Stretch} {x : X} (hA : F.forms.IsSmoothAt A x)
    (h : G.toFun x = 1) (i : Fin 3) :
    (F.stretch G).selfDualCurvature (G.components A) i x = F.selfDualCurvature A i x := by
  have h1 (j k : Fin 4) : (F.stretch G).curvature (G.components A) j k x =
      F.curvature A j k x := by
    rw [F.curvature_stretch G hA, h]
    simp [PropertyP.rotated, Matrix.one_apply]
  exact congrArg₂ (· + ·) (h1 _ _) (h1 _ _)

/-- The norms of covariant derivatives for two metrics. -/
theorem eLpNorm_covForm_le_of_stretch [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
    [BorelSpace X] {G : T.Stretch} {B : ℝ≥0}
    (h : MetricBundle.IsJetField (F.stretch G).forms F.forms (G.inv.componentMap ℍ[ℝ]) B)
    (φ : X → ℍ[ℝ]) : eLpNorm (F.covForm A φ) 2 T.volume ≤
      B * (B * eLpNorm ((F.stretch G).covForm (G.components A) φ) 2 (T.stretch G).volume) := by
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    (g := (F.stretch G).covForm (G.components A) φ) (c := B) (ae_of_all _ fun x => ?_) 2).trans ?_
  · have h1 : F.covForm A φ x =
        G.inv.componentMap ℍ[ℝ] x ((F.stretch G).covForm (G.components A) φ x) := by
      rw [G.inv.componentMap_apply, covForm_components, G.components_inv]
    rw [h1]
    exact (G.inv.componentMap ℍ[ℝ] x).le_of_opNorm_le (h.norm_le x) _
  · rw [ENNReal.smul_def, smul_eq_mul]
    exact mul_le_mul_right (PropertyP.eLpNorm_le_mul_of_le_smul h.volume_le h.one_le one_le_two _) _

/-- **Bounded connections with a gap** have constants of the estimates if the equation for another
metric is bounded. -/
theorem exists_isSliceBound [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
    {G : T.Stretch} {K : Set X} (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) (hA : F.theory.IsField A) {N L : ℝ}
    (hN : F.imaginaryForms.IsCurvatureBound N) {S C : ℝ≥0} (hS : F.imaginaryForms.IsEmbedded S)
    (hC : F.HasGap A C) (hL : ∀ x, ‖F.theory.equation G A x‖ ≤ L) : ∃ C, F.IsSliceBound A C := by
  obtain ⟨R, hR⟩ := hA.2
  obtain ⟨L', hL'⟩ := hK.exists_bound_of_continuousOn
    (F.isSmooth_selfDualCurvature hA.1.1).continuous_norm.continuousOn
  have h1 (i : Fin 3) (x : X) : ‖F.selfDualCurvature A i x‖ ≤ max L' L := by
    by_cases hx : x ∈ K
    · exact ((PiLp.norm_apply_le (PropertyP.selfDualForm (F.selfDualCurvature A) x) i.succ).trans
        ((Real.le_norm_self _).trans (hL' x hx))).trans (le_max_left _ _)
    · rw [← selfDualCurvature_components (hA.1.1.isSmoothAt x) (h x hx)]
      exact ((PiLp.norm_apply_le (F.theory.equation G A x) i.succ).trans (hL x)).trans
        (le_max_right _ _)
  exact (Perturbation.exists_isSliceBound (P := 0) hN hS R (max L' L) C).imp fun _ h =>
    (h A hR h1 hC).toIsSliceBound

variable (hG : MetricFrame.IsSmoothFamily G) {K : Set X} (hK : IsCompact K)
  (h : ∀ s, ∀ x ∉ K, (G s).toFun x = 1) (s₀ : P) [T2Space X]
include hG hK h

/-- The curvature of the bundle of one-forms. -/
private theorem exists_isCurvatureBound {N : ℝ} (hN : F.imaginaryForms.IsCurvatureBound N) :
    ∃ N', ∀ᶠ s in 𝓝 s₀, (F.stretch (G s)).imaginaryForms.IsCurvatureBound N' := by
  obtain ⟨L, hL, -, hKL⟩ := exists_isCompact_cover (I := I) hK isOpen_univ (subset_univ K)
  obtain ⟨C, hC⟩ := ((InstantonKnot.MetricFrame.IsSmoothFamily.isFamily_stretch hG
    F.toMetricBundle.cover).forms hG).exists_norm_curvatureMap_le hG hL s₀
  refine ⟨max N C, hC.mono fun s hs => ⟨hN.nonneg.trans (le_max_left _ _), fun u hu i j x => ?_⟩⟩
  by_cases hx : x ∈ K
  · obtain ⟨y, hy, rfl⟩ := hKL hx
    have h1 := (isParallel_toForm (F := F.stretch (G s))).curvatureMap i j y (u (proj y))
    have h2 : ‖(F.stretch (G s)).forms.cover.curvatureMap i j y‖ ≤ C :=
      hs y (interior_subset hy) i j
    rw [MetricBundle.extDeriv_gradient (hu.isSmoothAt _), MetricBundle.curvatureMap_proj,
      ← toForm.norm_map, ← toForm.norm_map (u (proj y))]
    refine (congrArg norm h1.symm).trans_le ?_
    exact ContinuousLinearMap.le_of_opNorm_le _ (h2.trans (le_max_right N C)) _
  · have h1 : F.imaginaryForms.IsIdentification (F.stretch (G s)).imaginaryForms
        (OpenPartialHomeomorph.ofSet Kᶜ hK.isClosed.isOpen_compl) :=
      (F.toMetricBundle.isIdentification_stretch hK.isClosed.isOpen_compl (h s)).forms.restrict
        (F.stretch (G s)).isInvariant_imaginary.forms F.isInvariant_imaginary.forms
    exact (h1.norm_extDeriv_le hN hu i j hx).trans (by gcongr; exact le_max_left _ _)

omit [T2Space X] in
/-- The self-dual curvature. -/
private theorem exists_norm_selfDualCurvature_le (hA : F.IsConnection A) {L : ℝ}
    (hL : ∀ i x, ‖F.selfDualCurvature A i x‖ ≤ L) : ∃ L', ∀ᶠ s in 𝓝 s₀, ∀ i x,
      ‖(F.stretch (G s)).selfDualCurvature ((G s).components A) i x‖ ≤ L' := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    (continuous_energyDensity ((F.isConnection_components (G s₀)).2 hA)).continuousOn
  refine ⟨max L (4 * √R), (hG.eventually_norm_curvature_sub_le (F := F) hK s₀ one_pos).mono
    fun s hs i x => ?_⟩
  by_cases hx : x ∈ K
  · have h1 (j k : Fin 4) : ‖(F.stretch (G s)).curvature ((G s).components A) j k x‖ ≤ 2 * √R := by
      have h2 := hs x hx A (hA.1.isSmoothAt x) j k
      have h3 := (F.stretch (G s₀)).norm_curvature_le_sqrt ((G s₀).components A) j k x
      have h4 := Real.sqrt_le_sqrt ((Real.le_norm_self _).trans (hR x hx))
      have h5 := norm_le_norm_add_norm_sub
        ((F.stretch (G s₀)).curvature ((G s₀).components A) j k x)
        ((F.stretch (G s)).curvature ((G s).components A) j k x)
      rw [norm_sub_rev] at h5
      linarith
    refine le_trans ((norm_add_le _ _).trans (add_le_add (h1 _ _) (h1 _ _))) ?_
    exact (by ring : 2 * √R + 2 * √R = 4 * √R).trans_le (le_max_right _ _)
  · rw [selfDualCurvature_components (hA.1.isSmoothAt x) (h s x hx)]
    exact (hL i x).trans (le_max_left _ _)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]

/-- **The constants of the estimates** for the metrics of a smooth family. -/
theorem IsSliceBound.exists_eventually_stretch {C : ℝ≥0} (hC : F.IsSliceBound A C)
    (hA : F.IsConnection A) :
    ∃ C', ∀ᶠ s in 𝓝 s₀, (F.stretch (G s)).IsSliceBound ((G s).components A) C' := by
  obtain ⟨N, hN⟩ := exists_isCurvatureBound hG hK h s₀ hC.isCurvatureBound
  obtain ⟨L, hL⟩ := exists_norm_selfDualCurvature_le hG hK h s₀ hA hC.curvature_le
  obtain ⟨B, hB⟩ := MetricBundle.exists_eventually_isJetField_forms hG hK h s₀ F.toMetricBundle
  obtain ⟨D, d1, d2, d3, d4, d5⟩ : ∃ D : ℝ≥0, N.toNNReal ≤ D ∧ L.toNNReal ≤ D ∧ B * C ≤ D ∧
      B * (B * (C * (4 * B ^ 2))) ≤ D ∧ B * (C * (B * B)) ≤ D :=
    ⟨max (max (max N.toNNReal L.toNNReal) (B * C)) (max (B * (B * (C * (4 * B ^ 2))))
      (B * (C * (B * B)))), by simp⟩
  refine ⟨D, (hN.and (hL.and hB)).mono fun s ⟨h1, h2, h3, h4⟩ => ?_⟩
  have hgap : (F.stretch (G s)).HasPrimitives ((G s).components A) (B * (C * (B * B))) :=
      fun φ hφ => by
    obtain ⟨ψ, hψ, h5, h6⟩ := hC.hasPrimitives φ ⟨hφ.isSmooth, hφ.hasCompactSupport, hφ.re_eq_zero⟩
    refine ⟨ψ, ⟨hψ.isSmooth, hψ.hasCompactSupport, hψ.re_eq_zero⟩, by
      rw [covForm_components, covForm_components, h5], ?_⟩
    refine (PropertyP.eLpNorm_le_mul_of_le_smul h3.volume_le h3.one_le one_le_two _).trans
      ((mul_le_mul_right (h6.trans (mul_le_mul_right (eLpNorm_covForm_le_of_stretch h4 φ) _))
        _).trans_eq ?_)
    push_cast
    ring
  have hemb := (h3.imaginaryForms (F := F) (F' := F.stretch (G s)) (G s).toForm_formMap).isEmbedded
    (h4.imaginaryForms (F := F.stretch (G s)) (F' := F) (G s).inv.toForm_formMap)
      (G s).formMap_inv_formMap (G s).formMap_formMap_inv hC.isEmbedded
  exact
    { isCurvatureBound := ⟨D.coe_nonneg, fun u hu i j x => (h1.norm_extDeriv_le u hu i j x).trans
        (mul_le_mul_of_nonneg_right ((Real.le_coe_toNNReal N).trans d1) (norm_nonneg _))⟩
      isEmbedded := fun J => (hemb J).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 d4) _)
      norm_le := fun x => by
        rw [← (G s).componentMap_apply]
        refine (((G s).componentMap ℍ[ℝ] x).le_of_opNorm_le (h3.norm_le x) _).trans ?_
        exact (mul_le_mul_of_nonneg_left (hC.norm_le x) B.coe_nonneg).trans d3
      curvature_le := fun i x => (h2 i x).trans ((Real.le_coe_toNNReal L).trans d2)
      hasPrimitives := hgap.mono d5 }

end FurtherProofs.Orbifold.QuaternionBundle
