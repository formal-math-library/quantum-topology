/-
The ends of connections in the direction of the coordinate of the covering.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoordPullback
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoordSection
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverEnds

/-!
# Uniform ends in the direction of the coordinate

Near an ordinary point the function `x` is a coordinate of the covering of the curve of genus two.
A connection on the product of the plane and the covering is flat at both ends.  After a gauge
transformation its components in the direction of the coordinate are exponentially small at both
ends, uniformly near the point.

## Main results

* `FurtherProofs.PropertyP.fderiv_comp_section`: derivatives in the direction of the coordinate.
* `FurtherProofs.PropertyP.IsCoverField.exists_hasEnds_coord`: the components of the connection.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold Filter
open FloerAnalysis.Diag.Hyperelliptic
open Complex (I)

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- The components in the frame of the vectors in the coordinates are continuous. -/
theorem continuousAt_coordVector (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) {p : curveRoots.Cover}
    (hp : curveRoots.proj p ∈ ordinary 2) (v : ℂ × ℂ) :
    ContinuousAt (fun p => coordVector n u p v) p := by
  have : IsManifold 𝓘(ℂ) ω curveRoots.Cover :=
    RootData.isLocalHomeomorph_proj.isManifold_pullbackChartedSpace 𝓘(ℂ) ω
  have hX (k : Fin 3) : ContinuousAt (frameDeriv (curveRoots.liftFrame u) k coverCoord) p :=
    (InstantonKnot.mdifferentiableAt_frameDeriv ((hn.liftFrame curveRoots).contMDiff_tangent k p)
      ((contMDiffAt_restrictScalars (contMDiffAt_coverCoord hp.1)).of_le
        ENat.LEInfty.out)).continuousAt
  refine continuousAt_pi.2 (Fin.cases continuousAt_const fun k => (continuousAt_const.mul
    ((hn.liftFrame curveRoots).contMDiff_normal k).continuous.continuousAt).add ?_)
  refine (continuousAt_const.div (tendsto_finsetSum _ fun j _ =>
    Complex.continuous_normSq.continuousAt.comp (hX j)) ?_).mul
      (Complex.continuous_re.continuousAt.comp (continuousAt_const.mul
        (Complex.continuous_conj.continuousAt.comp (hX k))))
  exact sum_normSq_ne_zero (frameDeriv_ne_zero (hn.liftFrame curveRoots)
    (mdifferentiableAt_coverCoord hp.1) (mfderiv_coverCoord_ne_zero hp))

section Coordinates

variable (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r)
  {D : Set ℂ} (hD : IsOpen D) {ψ : ℂ → curveRoots.Cover} (hψ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ D)

include hn hu hD hψ in
/-- **The derivatives in the direction of the coordinate**, in the frame of the covering. -/
theorem fderiv_comp_section
    (hψ' : ∀ ξ ∈ D, curveRoots.proj (ψ ξ) ∈ ordinary 2 ∧ coverCoord (ψ ξ) = ξ) {ξ : ℂ} (hξ : ξ ∈ D)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℂ × curveRoots.Cover → V} {z : ℂ}
    (hf : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, V) f (z, ψ ξ)) (v : ℂ) :
    fderiv ℝ (fun ξ => f (z, ψ ξ)) ξ v =
      ∑ k, coordVector n u (ψ ξ) (0, v) k • frameDeriv (coverFrame n u) k f (z, ψ ξ) := by
  have h1 := ((contMDiffOn_prodMap_section hψ).contMDiffAt ((isOpen_univ.prod hD).mem_nhds
    (x := (z, ξ)) ⟨mem_univ _, hξ⟩)).mdifferentiableAt (by simp)
  have h2 := (hasMFDerivAt_iff_hasFDerivAt.1 (hf.hasMFDerivAt.comp (z, ξ) h1.hasMFDerivAt)).comp ξ
    (hasFDerivAt_prodMk_right z ξ)
  refine (congrArg (fun B : ℂ →L[ℝ] V => B v) h2.fderiv).trans ?_
  refine (congrArg (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, V) f (z, ψ ξ))
    (mfderiv_prodMap_section hn hu hD hψ hψ' hξ z (0, v))).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => map_smul _ _ _

variable {a : Fin 2 → ℤˣ} {A : Fin 4 → ℂ × curveRoots.Cover → ℍ[ℝ]}
  {w : ℂ × curveRoots.Cover → FormSpace}

include hu hD hψ in
variable {hn} in
/-- **The ends of the connection in the direction of the coordinate** are uniform near every
ordinary point. -/
theorem IsCoverField.exists_hasEnds_coord (h : IsCoverField hn a A w) {K δ : ℝ}
    (hA : HasFlatEnds n u a K δ A) (hδ : 0 < δ) {k : ℍ[ℝ]} {g : ℂ × curveRoots.Cover → ℍ[ℝ]}
    {U : Set curveRoots.Cover} (hg : IsLineGauge a k g U)
    (hψU : ∀ ξ ∈ D, ψ ξ ∈ U ∧ curveRoots.proj (ψ ξ) ∈ ordinary 2 ∧ coverCoord (ψ ξ) = ξ) {ξ₀ : ℂ}
    (hξ₀ : ξ₀ ∈ D) : ∃ C, ∀ᶠ ξ in 𝓝 ξ₀, HasEnds C δ (fun z => gaugedPart (fun ξ => g (z, ψ ξ))
        (fun ξ => coordRe u (fun k => A k.succ (z, ψ ξ)) (ψ ξ)) 1 ξ) 0 0 ∧
      HasEnds C δ (fun z => gaugedPart (fun ξ => g (z, ψ ξ))
        (fun ξ => -coordIm u (fun k => A k.succ (z, ψ ξ)) (ψ ξ)) I ξ) 0 0 := by
  have hψ₀ : ContinuousAt ψ ξ₀ := (hψ.contMDiffAt (hD.mem_nhds hξ₀)).continuousAt
  obtain ⟨hU, hp, -⟩ := hψU ξ₀ hξ₀
  let W (p : curveRoots.Cover) := (coordVector n u p (0, 1), coordVector n u p (0, I))
  have hW : ContinuousAt W (ψ ξ₀) :=
    (continuousAt_coordVector hn hp _).prodMk (continuousAt_coordVector hn hp _)
  obtain ⟨C, hC⟩ := h.exists_forall_hasEnds hA hδ hg hU (‖W (ψ ξ₀)‖ + 1)
  refine ⟨C, ?_⟩
  filter_upwards [hψ₀.eventually (hC.and (hW.norm.eventually_lt_const (lt_add_one _))),
    hD.mem_nhds hξ₀] with ξ h1 hξ
  have hψ' : ∀ ξ ∈ D, curveRoots.proj (ψ ξ) ∈ ordinary 2 ∧ coverCoord (ψ ξ) = ξ :=
    fun ξ hξ => (hψU ξ hξ).2
  have h2 (v : ℂ) (hv : ‖coordVector n u (ψ ξ) (0, v)‖ ≤ ‖W (ψ ξ)‖) :
      HasEnds C δ (fun z => (g (z, ψ ξ) * formPullback (isLocalFrameOn_coverFrame hn)
        (Prod.map id ψ) A (z, ξ) (0, v) - fderiv ℝ (fun ξ => g (z, ψ ξ)) ξ v) *
          (g (z, ψ ξ))⁻¹) 0 0 := by
    convert h1.1 (coordVector n u (ψ ξ) (0, v))
      (fun i => (norm_le_pi_norm _ i).trans (hv.trans h1.2.le)) using 2 with z
    rw [formPullback_prodMap_section hn hu hD hψ hψ' hξ, fderiv_comp_section hn hu hD hψ hψ'
      hξ ((hg.contMDiffOn.contMDiffAt ((isOpen_univ.prod hg.isOpen).mem_nhds
        ⟨mem_univ _, (hψU ξ hξ).1⟩)).mdifferentiableAt (by simp)), Finset.mul_sum]
    simp only [smul_sub, Finset.sum_sub_distrib, mul_smul_comm]
  have h3 (z : ℂ) :=
    formPullback_section_snd hn hu hD hψ hψ' hξ (A := A) (z := z) fun k => h.re_eq k _
  constructor
  · simpa only [gaugedPart, (h3 _).1] using h2 1 (norm_fst_le (W (ψ ξ)))
  · simpa only [gaugedPart, (h3 _).2] using h2 I (norm_snd_le (W (ψ ξ)))

end Coordinates

end FurtherProofs.PropertyP
