/-
The standard surface as a model of two-sided surfaces of three-space.
-/
import Canon.Lemmas.Knot.ChartNormal
import Canon.Lemmas.Knot.FibreSequence
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.Surface.StandardSmooth

/-!
# The standard surface as a two-sided surface of three-space

The standard closed surface `Surface.standard g` is a regular level set in `ℝ³`. So each of its
relatively open subsets is a smooth surface near each of its points, and the normalised gradient
of its equation is a continuous field of unit normals. A Seifert surface without its knot is
homeomorphic to a relatively open subset of a standard surface, the complement of a closed disc.

## Main statements

* `Knot.isSurfaceAt_standard_inter`: relatively open subsets of the standard surface are smooth
  surfaces.
* `Knot.exists_isUnitNormal_standard`: the standard surface has a continuous field of unit
  normals.
* `Knot.IsSeifertSurface.exists_homeomorph_standard_inter`: a Seifert surface without its knot is
  homeomorphic to a relatively open subset of a standard surface.
-/

open scoped Manifold ContDiff
open Set Topology

namespace Knot

/-- A relatively open subset of the standard surface of genus `g` is a smooth surface of `ℝ³`
near each of its points: the standard surface is a regular level set. -/
theorem isSurfaceAt_standard_inter (g : ℕ) {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ Surface.standard g ∩ O) :
    IsSurfaceAt (Surface.standard g ∩ O) p := by
  refine isSurfaceAt_of_levelSet hO hp.2 (f := Surface.StandardModel.defect g)
    (Surface.contDiff_defect g).contMDiff.contMDiffOn ?_ ?_
  · rw [mfderiv_eq_fderiv]
    exact (Surface.isRegularLevelSet_standard g).fderiv_ne_zero p hp.1
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq, (Surface.isRegularLevelSet_standard g).mem_iff]
    tauto

/-- The standard surface of genus `g` has a continuous field of unit normals: the normalised
gradient of its equation. -/
theorem exists_isUnitNormal_standard (g : ℕ) :
    ∃ N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsUnitNormal (Surface.standard g) N := by
  set n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
      (fderiv ℝ (Surface.StandardModel.defect g) q) with hn
  have hcont : Continuous n :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
      ((Surface.contDiff_defect g).continuous_fderiv (by simp))
  have hne : ∀ q ∈ Surface.standard g, n q ≠ 0 := by
    intro q hq h0
    apply (Surface.isRegularLevelSet_standard g).fderiv_ne_zero q hq
    ext v
    have h1 : fderiv ℝ (Surface.StandardModel.defect g) q v = inner ℝ (n q) v := by
      rw [hn, InnerProductSpace.toDual_symm_apply]
    rw [h1, h0, inner_zero_left]
    rfl
  refine ⟨fun q => ‖n q‖⁻¹ • n q, ?_, ?_, ?_⟩
  · intro q hq
    have h1 : ContinuousAt (fun q => ‖n q‖⁻¹ • n q) q :=
      (hcont.continuousAt.norm.inv₀ (norm_ne_zero_iff.2 (hne q hq))).smul hcont.continuousAt
    exact h1.continuousWithinAt
  · intro q hq
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne q hq))]
  · intro γ w hγ hw
    have hdiff : HasFDerivAt (Surface.StandardModel.defect g)
        (fderiv ℝ (Surface.StandardModel.defect g) (γ 0)) (γ 0) :=
      ((Surface.contDiff_defect g).differentiable (by simp) (γ 0)).hasFDerivAt
    have h1 : HasDerivWithinAt (fun s => Surface.StandardModel.defect g (γ s))
        (fderiv ℝ (Surface.StandardModel.defect g) (γ 0) w) (Ici 0) 0 :=
      hdiff.comp_hasDerivWithinAt 0 hw
    have h2 : HasDerivWithinAt (fun s => Surface.StandardModel.defect g (γ s)) 0 (Ici 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : ℝ)).congr (fun s hs => ?_) ?_
      · exact ((Surface.isRegularLevelSet_standard g).mem_iff _).1 (hγ s hs)
      · exact ((Surface.isRegularLevelSet_standard g).mem_iff _).1 (hγ 0 le_rfl)
    have h3 : fderiv ℝ (Surface.StandardModel.defect g) (γ 0) w = 0 :=
      (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h1 h2
    have h4 : inner ℝ (n (γ 0)) w = 0 := by
      rw [hn, InnerProductSpace.toDual_symm_apply]
      exact h3
    change inner ℝ (‖n (γ 0)‖⁻¹ • n (γ 0)) w = 0
    rw [real_inner_smul_left, h4, mul_zero]

/-- A Seifert surface without its knot is homeomorphic to a relatively open subset of a standard
surface: the complement of the image of a closed disc. -/
theorem IsSeifertSurface.exists_homeomorph_standard_inter
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsSeifertSurface K F) :
    ∃ (g : ℕ) (O : Set (EuclideanSpace ℝ (Fin 3))), IsOpen O ∧
      Nonempty (↥(F \ K.carrier) ≃ₜ ↥(Surface.standard g ∩ O)) := by
  obtain ⟨g, D, hD, -, ⟨Φ⟩⟩ := h.exists_homeomorph_diff
  set C : Set (EuclideanSpace ℝ (Fin 3)) :=
    Subtype.val '' (D '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) with hC
  have hCc : IsCompact C :=
    ((isCompact_closedBall 0 1).image hD.continuous).image continuous_subtype_val
  have hmem : ∀ z : Surface.standard g,
      (z : EuclideanSpace ℝ (Fin 3)) ∈ C ↔ z ∈ D '' Metric.closedBall 0 1 := by
    intro z
    constructor
    · rintro ⟨z', hz', hzz'⟩
      rwa [← Subtype.ext hzz']
    · exact fun hz => ⟨z, hz, rfl⟩
  refine ⟨g, Cᶜ, hCc.isClosed.isOpen_compl, ⟨Φ.trans
    { toFun := fun z => ⟨(z : Surface.standard g), (z : Surface.standard g).2,
        fun hz => z.2 ((hmem _).1 hz)⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, fun hy => y.2.2 ((hmem ⟨y.1, y.2.1⟩).2 hy)⟩
      left_inv := fun z => rfl
      right_inv := fun y => rfl
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }⟩⟩

end Knot
