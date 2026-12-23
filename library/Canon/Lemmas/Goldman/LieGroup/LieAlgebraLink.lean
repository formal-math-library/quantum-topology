import Canon.Lemmas.Goldman.LieGroup.LogDerivative
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Analysis.RCLike.Basic

/-!
# The chart calculus and the Lie algebra of a Lie group

The adjoint action read in the chart at the identity is the derivative of conjugation, and the
structure form is minus the bracket of the Lie algebra of the group.

## Main results

* `LieGroup.ChartCalculus.mfderiv_conj_eq_chartAd`: the derivative of conjugation at the identity.
* `LieGroup.ChartCalculus.mfderiv_eq_logDeriv`: the derivative of a translated map.
* `LieGroup.ChartCalculus.bracket_eq_neg_structureForm`: the bracket of the Lie algebra.
-/

open Set Filter Function VectorField
open scoped Manifold ContDiff Topology

noncomputable section

namespace LieGroup.ChartCalculus

/-- The derivative at one of the inverse in a normed algebra. -/
private theorem hasFDerivAt_inverse_one {𝕜 R : Type*} [NontriviallyNormedField 𝕜] [NormedRing R]
    [NormedAlgebra 𝕜 R] [HasSummableGeomSeries R] :
    HasFDerivAt (Ring.inverse : R → R) (-ContinuousLinearMap.id 𝕜 R) 1 :=
  (hasFDerivAt_ringInverse (𝕜 := 𝕜) (1 : Rˣ)).congr_fderiv (by ext; simp)

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]

omit [Group G] in
/-- The derivative of a map from a normed space is that of the map read in the chart at its
value. -/
theorem mfderiv_eq_fderiv_chart {f : P → G} {p : P} {y : G}
    (hf : MDifferentiableAt 𝓘(𝕜, P) I f p) (hy : f p = y) :
    @id (P →L[𝕜] E) (mfderiv 𝓘(𝕜, P) I f p) = fderiv 𝕜 (fun q => extChartAt I y (f q)) p := by
  subst hy
  simp [mfderiv, hf, writtenInExtChartAt, comp_def]
  rfl

variable [I.Boundaryless]

/-- The derivative at the identity of a map to `G` is that of the map read in the chart. -/
theorem mfderiv_one_eq_fderiv_chart {f : G → G} (hf : MDifferentiableAt I I f 1) (hy : f 1 = 1) :
    @id (E →L[𝕜] E) (mfderiv I I f 1) =
      fderiv 𝕜 (fun a => chart I G (f (param I G a))) (origin I G) := by
  simp [mfderiv, hf, writtenInExtChartAt, hy, comp_def, I.range_eq_univ]
  rfl

variable [LieGroup I ∞ G]

/-- The derivative at the identity of conjugation by `g` is the adjoint action in the chart. -/
theorem mfderiv_conj_eq_chartAd (g : G) :
    @id (E →L[𝕜] E) (mfderiv I I (fun h => g * h * g⁻¹) 1) = chartAd I g :=
  mfderiv_one_eq_fderiv_chart I
    (((contMDiffAt_const.mul contMDiffAt_id).mul contMDiffAt_const).mdifferentiableAt
      (n := ∞) (by simp)) (by simp)

omit [I.Boundaryless] in
/-- The derivative of a map followed by the translation that carries its value to the identity is
its logarithmic derivative. -/
theorem mfderiv_eq_logDeriv {x : P → G} {p : P} (hx : ContMDiffAt 𝓘(𝕜, P) I ∞ x p) :
    @id (P →L[𝕜] E) (mfderiv 𝓘(𝕜, P) I (fun q => (x p)⁻¹ * x q) p) = logDeriv I x p :=
  mfderiv_eq_fderiv_chart I
    ((contMDiffAt_const.mul hx).mdifferentiableAt (by simp)) (inv_mul_cancel _)

/-- The invariant vector field of `v`, read in the chart at the identity, is sent to `v` by the
logarithmic derivative of the inverse chart. -/
theorem chartLogDeriv_mpullback (v : E) {a : E} (ha : a ∈ (extChartAt I (1 : G)).target) :
    chartLogDeriv I G a
      (@id E (mpullback 𝓘(𝕜, E) I (param I G) (mulInvariantVectorField (I := I) (G := G) v) a)) =
        v := by
  set g := param I G a
  have hL : ∀ z : G, MDifferentiableAt I I (fun h => g⁻¹ * h) z := fun z =>
    (contMDiffAt_const.mul contMDiffAt_id).mdifferentiableAt (n := ∞) (by simp)
  have hR : MDifferentiableAt I I (fun h => g * h) 1 :=
    (contMDiffAt_const.mul contMDiffAt_id).mdifferentiableAt (n := ∞) (by simp)
  have hs : MDifferentiableAt 𝓘(𝕜, E) I (param I G) a :=
    (contMDiffAt_param I ha).mdifferentiableAt (by simp)
  have hi : (mfderiv 𝓘(𝕜, E) I (param I G) a).IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := I) ha
    rwa [I.range_eq_univ, mfderivWithin_univ] at h
  rw [chartLogDeriv, ← mfderiv_eq_logDeriv I (contMDiffAt_param I ha)]
  have hc := mfderiv_comp (I' := I) a (hL (param I G a)) hs
  have hinv := mfderiv_comp (I' := I) (1 : G) (hL (g * 1)) hR
  have he : (fun h => g⁻¹ * h) ∘ (fun h => g * h) = id := funext fun h => inv_mul_cancel_left g h
  rw [he, mfderiv_id] at hinv
  have h1 : g * 1 = g := mul_one g
  generalize g * 1 = g' at hinv h1
  subst h1
  show mfderiv 𝓘(𝕜, E) I ((fun h => g⁻¹ * h) ∘ param I G) a _ = v
  rw [hc]
  show mfderiv I I (fun h => g⁻¹ * h) g
    (mfderiv 𝓘(𝕜, E) I (param I G) a ((mfderiv 𝓘(𝕜, E) I (param I G) a).inverse _)) = v
  rw [hi.self_apply_inverse]
  exact (DFunLike.congr_fun hinv v).symm

variable [CompleteSpace E]

/-- The bracket of the Lie algebra is minus the structure form. -/
theorem bracket_eq_neg_structureForm (v w : GroupLieAlgebra I G) :
    ⁅v, w⁆ = -structureForm I G v w := by
  let W : E → E → E := fun u a =>
    mpullback 𝓘(𝕜, E) I (param I G) (mulInvariantVectorField (I := I) (G := G) u) a
  have hs := mem_extChartAt_target (I := I) (1 : G)
  have hK : DifferentiableAt 𝕜 (chartLogDeriv I G) (origin I G) :=
    (contDiffAt_logDeriv I (contMDiffAt_param I hs)).differentiableAt (by simp)
  have hW : ∀ u, W u =ᶠ[𝓝 (origin I G)] fun a => (chartLogDeriv I G a).inverse u := fun u => by
    have hinv : ∀ᶠ a in 𝓝 (origin I G),
        chartLogDeriv I G a ∈ range ((↑) : (E ≃L[𝕜] E) → E →L[𝕜] E) :=
      hK.continuousAt.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds
        ⟨ContinuousLinearEquiv.refl 𝕜 E, (chartLogDeriv_origin I G).symm⟩)
    filter_upwards [(isOpen_extChartAt_target (1 : G)).mem_nhds hs, hinv] with a ha ⟨e, he⟩
    rw [← he, ContinuousLinearMap.inverse_equiv]
    refine (e.eq_symm_apply).2 ?_
    show (e : E →L[𝕜] E) (W u a) = u
    rw [he]
    exact chartLogDeriv_mpullback I u ha
  have hinv : HasFDerivAt (ContinuousLinearMap.inverse : (E →L[𝕜] E) → E →L[𝕜] E)
      (-ContinuousLinearMap.id 𝕜 (E →L[𝕜] E)) (chartLogDeriv I G (origin I G)) := by
    rw [chartLogDeriv_origin, ← ContinuousLinearMap.ringInverse_eq_inverse]
    exact hasFDerivAt_inverse_one
  have hd : ∀ u z, fderiv 𝕜 (W u) (origin I G) z =
      -fderiv 𝕜 (chartLogDeriv I G) (origin I G) z u := fun u z => by
    have h := (((hinv.comp (origin I G) hK.hasFDerivAt).clm_apply
      (hasFDerivAt_const u (origin I G)))).fderiv
    simp only [comp_def] at h
    rw [(hW u).fderiv_eq, h]
    simp
  have h0 : ∀ u, W u (origin I G) = u := fun u => by
    have h := chartLogDeriv_mpullback I u hs
    rwa [chartLogDeriv_origin] at h
  rw [GroupLieAlgebra.bracket_def, ← mlieBracketWithin_univ, mlieBracketWithin_apply,
    mfderiv_extChartAt_self]
  simp only [I.range_eq_univ, preimage_univ, inter_univ, mpullbackWithin_univ]
  show (ContinuousLinearMap.id 𝕜 E).inverse
    (lieBracketWithin 𝕜 (W v) (W w) univ (origin I G)) = _
  have key : ∀ a b : E, lieBracket 𝕜 (W a) (W b) (origin I G) = -structureForm I G a b :=
    fun a b => by simp [lieBracket, hd, h0, structureForm]; abel
  rw [ContinuousLinearMap.inverse_id, lieBracketWithin_univ]
  exact key v w

end LieGroup.ChartCalculus
