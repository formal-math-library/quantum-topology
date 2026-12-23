/-
Thin circles of the torus on sewn surfaces are joined with the lower circle.
-/
import Canon.Lemmas.FloerAnalysis.ISO.StepIsotopy
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.TorusBlend
import Canon.Lemmas.FurtherProofs.NeckTriangles.ThinCircle
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Proofs.ModelSystems

/-!
# Thin circles move to the lower circle

The thin circles of the torus are graphs over the lower circle with small heights.  When the height
goes to zero they move to it, off the disc by which the torus is sewn to a surface.

## Main results

* `FurtherProofs.NeckTriangles.systemsJoined_thinLower`.
-/

open Set Metric Function
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Stab RibbonDiagrams
open HeegaardFloer (AngleTorus)

/-- The thin circles do not cut the torus. -/
theorem isTorusCircle_thinLower {h : ℝ} (hh : |h| ≤ 1) : IsTorusCircle (thinLower h) where
  notMem := thinLower_notMem_torusCoord_source hh
  injective _ _ h := congrArg Prod.fst h
  contMDiff := contMDiff_thinLower h
  velocity_ne_zero s h0 := by
    rw [velocity_thinLower] at h0
    simpa using congrArg Complex.re h0
  isPreconnected_compl := isPreconnected_compl_thinLower h

/-- The thin circles move smoothly. -/
theorem contMDiff_thinLower_family {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Circle => thinLower (τ p.1) p.2 := by
  have hφ : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (q.2 : ℂ) + ((τ q.1 * thinHeight q.2 : ℝ) : ℂ) * Complex.I - (π + π * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).add ((Complex.ofRealCLM.contDiff.comp
      ((hτ.comp contDiff_fst).mul (contDiff_thinHeight.comp contDiff_snd))).mul
        contDiff_const)).sub contDiff_const
  have he : (fun q : ℝ × ℝ => thinLower (τ q.1) (Circle.exp q.2)) =
      fun q => PairBlend.centredProj (q.2 + ((τ q.1 * thinHeight q.2 : ℝ) : ℂ) * Complex.I -
        (π + π * Complex.I)) := funext fun q => by
    rw [PairBlend.centredProj, sub_add_cancel, thinLower_exp]
  have := Isotopy.contMDiff_circleDescent_family
    (c := fun q => thinLower (τ q.1) (Circle.exp q.2))
    (he ▸ PairBlend.contMDiff_centredProj.comp hφ.contMDiff) fun t θ => by simp [Circle.exp_add]
  exact this.congr fun p => (congrFun (Manifold.circleDescent_comp_exp _) p.2).symm

/-- **On the sewn surface** the thin circles are joined with the lower circle of the torus. -/
theorem systemsJoined_thinLower {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
    (hk : D.k = 1) (hc : (c.coord 0).target = ball 0 4)
    (hw : Disjoint (range D.w) (c.coord 0).source) {γ : Fin D.d → Circle → D.Surface}
    (hγ : IsSystem (range D.w ∪ (c.coord 0).source) γ) {h : ℝ} (hh : |h| ≤ 1) :
    SystemsJoined (oldMap c '' range D.w) (modelCircles D c γ torusLower)
      (modelCircles D c γ (thinLower h)) := by
  have hle : ∀ t, |Real.smoothTransition t * h| ≤ 1 := fun t => by
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact mul_le_one₀ (Real.smoothTransition.le_one t) (abs_nonneg _) hh
  have hsys : ∀ t, IsSystem (oldMap c '' range D.w)
      (modelCircles D c γ (thinLower (Real.smoothTransition t * h))) := fun t =>
    isSystem_modelCircles hk hc (isTorusCircle_thinLower (hle t)) hw hγ
  have h0 := hsys 0
  have h1 := hsys 1
  have e : thinLower 0 = torusLower := funext fun t => by
    rw [thinLower, zero_mul, Circle.exp_zero]
    rfl
  rw [Real.smoothTransition.zero, zero_mul, e] at h0
  rw [Real.smoothTransition.one, one_mul] at h1
  refine .single ⟨h0, h1, .inl ⟨fun i p =>
    modelCircles D c γ (thinLower (Real.smoothTransition p.1 * h)) i p.2, fun i => ?_, ?_, ?_,
    fun t _ => ⟨fun i => ⟨(hsys t).isSmoothEmbedding i, (hsys t).disjoint_avoid i⟩,
      (hsys t).disjoint⟩⟩⟩
  · induction i using Fin.lastCases with
    | last =>
      simp only [modelCircles, Fin.snoc_last]
      refine (contMDiffOn_real (contMDiffOn_newMap c).1).comp_contMDiff
        (contMDiff_thinLower_family (Real.smoothTransition.contDiff.mul contDiff_const))
          fun p => ?_
      rw [newMap_source c hc]
      exact notMem_small_disc torusCoordinates (thinLower_notMem_torusCoord_source (hle p.1) p.2)
    | cast i =>
      have := ((hsys 0).isSmoothEmbedding i.castSucc).contMDiff
      simp only [modelCircles, Fin.snoc_castSucc] at this ⊢
      exact this.comp contMDiff_snd
  · simp only [Real.smoothTransition.zero, zero_mul, e]
    rfl
  · simp only [Real.smoothTransition.one, one_mul]
    rfl

end FurtherProofs.NeckTriangles
