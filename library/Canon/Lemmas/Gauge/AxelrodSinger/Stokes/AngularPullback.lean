/-
The angular form of family data under linear changes of the variables.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.FamilyInterface
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.BoundaryValueAngular
import Canon.Lemmas.Manifold3.KKT.Transport.Propagator

/-!
# The angular form of family data

The framed direction of a path of framings is smooth in the parameter, the place and the vector,
and so is the one-form of the data in polar coordinates.  The angular form of a direction and a
one-form commutes with linear changes of the variables where both are smooth and the direction
does not vanish.

## Main results

* `Gauge.AxelrodSinger.IsFamilyData.contDiffAt_framedDirection`
* `Gauge.AxelrodSinger.IsFamilyData.contDiffAt_familyConnection`
* `Gauge.AxelrodSinger.angularForm_compLinear`
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

section Angular

variable {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- **The angular form commutes with a linear change of the variables.** -/
theorem angularForm_compLinear {G : P → EuclideanSpace ℝ (Fin 3)}
    {α : P → P →L[ℝ] EuclideanSpace ℝ (Fin 3)} (ψ : W →L[ℝ] P) {w : W}
    (hG : ContDiffAt ℝ ∞ G (ψ w)) (hα : ContDiffAt ℝ ∞ α (ψ w)) (h0 : G (ψ w) ≠ 0) :
    angularForm (fun v => G (ψ v)) (fun v => (α (ψ v)).comp ψ) w =
      (angularForm G α (ψ w)).compContinuousLinearMap ψ := by
  have h := angularForm_comp ψ.contDiff.contDiffAt hG hα h0
  simpa only [ContinuousLinearMap.fderiv, Function.comp_def] using h

end Angular

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}

/-- **The framed direction of family data is smooth**, the parameter included. -/
theorem IsFamilyData.contDiffAt_framedDirection (h : IsFamilyData o τ α) (x₀ : M)
    {w : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hw : w.2.1 ∈ (extChartAt (𝓡 3) x₀).target) :
    ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      Manifold.framedDirection x₀ (τ q.1) q.2) w := by
  classical
  set φ := extChartAt (𝓡 3) x₀ with hφ
  set c : Fin 3 → ℝ × E3 → E3 := fun i z =>
    tangentCoordChange (𝓡 3) (φ.symm z.2) x₀ (φ.symm z.2)
      (τ z.1 (φ.symm z.2) (EuclideanSpace.single i 1)) with hc
  have hp₀ : φ.symm w.2.1 ∈ φ.source := φ.map_target hw
  have hp₀c : φ.symm w.2.1 ∈ (chartAt E3 x₀).source := by simpa [hφ, extChartAt_source] using hp₀
  have hci : ∀ i, ContDiffAt ℝ ∞ (c i) (w.1, w.2.1) := by
    intro i
    have h1 := (h.smooth_framing i) (w.1, φ.symm w.2.1)
    have h2 := (((trivializationAt E3 (TangentSpace (𝓡 3)) x₀).contMDiffAt_iff
      (by simpa [TangentBundle.trivializationAt_baseSet] using hp₀c)).1 h1).2
    have hs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ.symm w.2.1 :=
      (contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hw)
    have hpair : ContMDiffAt 𝓘(ℝ, ℝ × E3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun z : ℝ × E3 => (z.1, φ.symm z.2)) (w.1, w.2.1) :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk
        (hs.comp (w.1, w.2.1) contDiff_snd.contMDiff.contMDiffAt)
    exact contMDiffAt_iff_contDiffAt.1 (h2.comp (w.1, w.2.1) hpair)
  set L : ℝ × E3 → E3 →L[ℝ] E3 := fun z => ∑ i : Fin 3,
    (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (c i z) with hL
  have hLd : ContDiffAt ℝ ∞ L (w.1, w.2.1) :=
    ContDiffAt.sum fun i _ => ((ContinuousLinearMap.smulRightL ℝ E3 E3
      (EuclideanSpace.proj (𝕜 := ℝ) i)).contDiff.contDiffAt).comp (w.1, w.2.1) (hci i)
  have hLe : ∀ z, ∀ v : E3, L z v = tangentCoordChange (𝓡 3) (φ.symm z.2) x₀ (φ.symm z.2)
      (τ z.1 (φ.symm z.2) v) := by
    intro z v
    let A : E3 →ₗ[ℝ] E3 := (tangentCoordChange (𝓡 3) (φ.symm z.2) x₀ (φ.symm z.2)).toLinearMap.comp
      (τ z.1 (φ.symm z.2)).toLinearMap
    have hA : ((L z : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) = A := by
      refine (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun j => ?_
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      show L z (EuclideanSpace.single j 1) = c j z
      simp [hL, PiLp.single_apply, ite_smul]
    exact congrArg (fun T : E3 →ₗ[ℝ] E3 => T v) hA
  have hinv : ∀ z : ℝ × E3, φ.symm z.2 ∈ φ.source → ∃ K : E3 ≃L[ℝ] E3,
      L z = (K : E3 →L[ℝ] E3) ∧
        ∀ v, Manifold.framedDirection x₀ (τ z.1) (z.2, v) = K.symm v := by
    intro z hz
    let K : E3 ≃ₗ[ℝ] E3 := (τ z.1 (φ.symm z.2)).trans
      { toFun := tangentCoordChange (𝓡 3) (φ.symm z.2) x₀ (φ.symm z.2)
        invFun := tangentCoordChange (𝓡 3) x₀ (φ.symm z.2) (φ.symm z.2)
        map_add' := map_add _
        map_smul' := map_smul _
        left_inv := fun v => (tangentCoordChange_comp
            ⟨⟨mem_extChartAt_source _, hz⟩, mem_extChartAt_source _⟩).trans
              (tangentCoordChange_self (mem_extChartAt_source _))
        right_inv := fun v => (tangentCoordChange_comp
            ⟨⟨hz, mem_extChartAt_source _⟩, hz⟩).trans (tangentCoordChange_self hz) }
    refine ⟨K.toContinuousLinearEquiv, ?_, fun v => rfl⟩
    ext1 v
    rw [hLe]
    rfl
  obtain ⟨K₀, hK₀, -⟩ := hinv (w.1, w.2.1) hp₀
  have hi : ContDiffAt ℝ ∞ (fun z => ContinuousLinearMap.inverse (L z)) (w.1, w.2.1) := by
    refine ContDiffAt.comp (g := (ContinuousLinearMap.inverse : (E3 →L[ℝ] E3) → E3 →L[ℝ] E3))
      (f := L) _ ?_ hLd
    rw [hK₀]
    exact contDiffAt_map_inverse _
  have hfin : ContDiffAt ℝ ∞ (fun q : ℝ × E3 × E3 =>
      ContinuousLinearMap.inverse (L (q.1, q.2.1)) q.2.2) w :=
    (hi.comp (f := fun q : ℝ × E3 × E3 => (q.1, q.2.1)) w
      (contDiffAt_fst.prodMk (contDiffAt_fst.comp w contDiffAt_snd))).clm_apply
        (contDiffAt_snd.comp w contDiffAt_snd)
  refine hfin.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ q in 𝓝 w, q.2.1 ∈ φ.target :=
    (continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target x₀).mem_nhds hw)
  filter_upwards [hev] with q hq
  obtain ⟨K, hK, hKv⟩ := hinv (q.1, q.2.1) (φ.map_target hq)
  rw [hK, ContinuousLinearMap.inverse_equiv]
  exact hKv q.2.2

/-- The one-form of family data in polar coordinates is smooth. -/
theorem IsFamilyData.contDiffAt_familyConnection (h : IsFamilyData o τ α) (x₀ : M)
    {q : ℝ × PolarSpace} (hq : q.2.1 ∈ (extChartAt (𝓡 3) x₀).target) :
    ContDiffAt ℝ ∞ (familyConnection α x₀) q := by
  have hz := (h.smooth_form x₀).contDiffAt (x := (q.1, q.2.1))
    ((isOpen_univ.prod (isOpen_extChartAt_target x₀)).mem_nhds ⟨mem_univ _, hq⟩)
  have h' := (hz.comp (f := fun v : ℝ × PolarSpace => (v.1, v.2.1)) q
    (contDiffAt_fst.prodMk (contDiffAt_fst.comp q contDiffAt_snd))).clm_comp
      (contDiffAt_const (c := (ContinuousLinearMap.fst ℝ ℝ PolarSpace).prod
        ((ContinuousLinearMap.fst ℝ E3 (ℝ × E3)).comp
          (ContinuousLinearMap.snd ℝ ℝ PolarSpace))))
  exact h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => rfl)

end Gauge.AxelrodSinger

end
