/-
The conjugate of the diagram of genus zero of the three-sphere.
-/
import Canon.FloerAnalysis.Naturality.DiagramImage
import Canon.Lemmas.FloerAnalysis.Diagram.SphereSymmetries
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram

/-!
# The conjugate of the diagram of genus zero of the three-sphere

The hemispheres of the unit sphere of `ℝ⁴` in the other order, with the Riemann sphere mapped to
the equator by complex conjugation followed by the embedding, and the same basepoint.

## Main definitions and results

* `HeegaardFloer.ConjugateSphere.conjugateDiagram`: the diagram `(-Σ, β, α, z)`.
* `HeegaardFloer.ConjugateSphere.identification`: conjugation, read between the two surfaces.
-/

open scoped Manifold ContDiff
open Set Metric Canon.Models.RiemannSphereOnePoint FloerAnalysis

noncomputable section

namespace HeegaardFloer

namespace ConjugateSphere

open SphereDiagram SphereSymmetries Manifold3 Manifold3.UnknotDiagram

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- Complex conjugation commutes with inversion. -/
theorem conjCLE_inv (z : ℂ) : Complex.conjCLE z⁻¹ = (Complex.conjCLE z)⁻¹ :=
  map_inv₀ (starRingEnd ℂ) z

/-- Conjugation of the sphere conjugates the velocities of curves. -/
theorem velocity_conjSphere_comp {c : Circle → OnePoint ℂ} (hc : Continuous c) (s : Circle) :
    velocity (conjSphere ∘ c) s = (starRingEnd ℂ) (velocity c s) := by
  set f : ℝ → ℂ := fun θ => chartAt ℂ (c s) (c (s * Circle.exp θ)) with hf
  have hev : (fun θ : ℝ => chartAt ℂ ((conjSphere ∘ c) s) ((conjSphere ∘ c) (s * Circle.exp θ)))
      =ᶠ[nhds 0] Complex.conjCLE ∘ f := by
    have hcont : ContinuousAt (fun θ : ℝ => c (s * Circle.exp θ)) 0 := by fun_prop
    have hmem : (chartAt ℂ (c s)).source ∈ nhds (c (s * Circle.exp 0)) := by
      simpa using chart_source_mem_nhds ℂ (c s)
    filter_upwards [hcont.preimage_mem_nhds hmem] with θ hθ
    have h := writtenInExtChartAt_extend Complex.conjCLE conjCLE_inv (c s) (f θ)
    simp only [writtenInExtChartAt, extChartAt, mfld_simps, hf, Function.comp_apply] at h
    rw [(chartAt ℂ (c s)).left_inv hθ] at h
    exact h
  rw [velocity, hev.deriv_eq, ← fderiv_apply_one_eq_deriv,
    ContinuousLinearEquiv.comp_fderiv]
  rfl

/-- The inclusion of the sphere with the conjugate complex structure in the three-sphere. -/
def conjugateInclusion : OnePoint ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  embed ∘ conjSphere

/-- Conjugation of the sphere is an involution. -/
theorem conjSphere_conjSphere (x : OnePoint ℂ) : conjSphere (conjSphere x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg OnePoint.some (Complex.conj_conj z)

/-- The conjugate inclusion of `0` is the embedded `0`. -/
theorem conjugateInclusion_zero :
    conjugateInclusion ((0 : ℂ) : OnePoint ℂ) = embed ((0 : ℂ) : OnePoint ℂ) :=
  congrArg embed (congrArg OnePoint.some (map_zero (starRingEnd ℂ)))

/-- With the conjugate complex structure the hemispheres in the other order form a pointed
Heegaard diagram with a complex structure. -/
theorem isComplexHeegaardDiagram_conjugate
    (α β : Fin (0 + 1 - 1) → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 0 1 Manifold3.UnknotDiagram.upper
      Manifold3.UnknotDiagram.lower α β ![conjugateInclusion ((0 : ℂ) : OnePoint ℂ)]
      conjugateInclusion := by
  have hs := isHeegaardSplitting.symm
  refine ⟨isPointedHeegaardDiagram_one_iff.2 ⟨isHeegaardDiagram_zero_iff.2 hs,
      fun q hq => ?_, ?_⟩, ⟨hs, isEmbedding_embed.comp conjSphere.toHomeomorph.isEmbedding,
      contMDiff_and_injective_mfderiv_embed.1.comp conjSphere.contMDiff, fun x => ?_, ?_, ?_⟩,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  · rw [show circleSet α = ∅ from iUnion_of_empty (ι := Fin 0) _] at hq
    exact absurd hq.1 (notMem_empty q)
  · rw [show circleSet α = ∅ from iUnion_of_empty (ι := Fin 0) _,
      show circleSet β = ∅ from iUnion_of_empty (ι := Fin 0) _, union_empty, sdiff_empty,
      inter_comm, conjugateInclusion_zero, embed_zero]
    exact wPt_mem
  · rw [show conjugateInclusion = embed ∘ conjSphere from rfl,
      mfderiv_comp x ((contMDiff_and_injective_mfderiv_embed.1 _).mdifferentiableAt (by simp))
        ((conjSphere.contMDiff x).mdifferentiableAt (by simp))]
    refine (contMDiff_and_injective_mfderiv_embed.2 _).comp ?_
    change Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extend Complex.conjCLE) x)
    rw [mfderiv_extend Complex.conjCLE conjCLE_inv x]
    exact Complex.conjCLE.injective
  · rw [conjugateInclusion, range_comp,
      show range conjSphere = univ from conjSphere.toHomeomorph.surjective.range_eq, image_univ,
      range_embed, inter_comm]
  · intro c c' s t ε hv hv' h
    have hcc : ∀ d : Circle → OnePoint ℂ, Continuous (conjugateInclusion ∘ d) → Continuous d :=
      fun d hd => (isEmbedding_embed.comp conjSphere.toHomeomorph.isEmbedding).continuous_iff.2 hd
    have hc := hcc c h.2.1.continuous
    have hc' := hcc c' h.2.2.1.continuous
    have hpos := pos_of_isHeegaardCrossing (c := conjSphere ∘ c') (c' := conjSphere ∘ c)
      (by rw [velocity_conjSphere_comp hc']; simpa using hv')
      (by rw [velocity_conjSphere_comp hc]; simpa using hv) h.symm
    rw [velocity_conjSphere_comp hc', velocity_conjSphere_comp hc, Complex.conj_conj,
      mul_comm (velocity c' t)] at hpos
    exact hpos

/-- The diagram `(-Σ, β, α, z)` conjugate to the diagram of genus zero of the three-sphere. -/
def conjugateDiagram : AnalyticDiagram (Manifold.sphereOrientation 3) where
  genus := 0
  lowerBody := Manifold3.UnknotDiagram.upper
  upperBody := Manifold3.UnknotDiagram.lower
  Surface := OnePoint ℂ
  nonemptySurface := ⟨OnePoint.infty⟩
  inclusion := conjugateInclusion
  lower := fun k => k.elim0
  upper := fun k => k.elim0
  basepoint := ((0 : ℂ) : OnePoint ℂ)
  isDiagram := by
    convert isComplexHeegaardDiagram_conjugate _ _ using 2
    rename_i i
    fin_cases i
    rfl
  sphere_eq_const u v _ _ _ _ z :=
    (subsingleton_symmetricProduct (OnePoint ℂ)).elim _ _
  marked := {((0 : ℂ) : OnePoint ℂ)}
  nearDiagonal := ∅
  metric := SphereMetric.roundMetric
  exists_isNearlySymmetric := ⟨_, isNearlySymmetric_id _ _⟩
  meetsEveryRegion x hx := by
    refine ⟨_, rfl, ?_⟩
    rw [show (⋃ k : Fin 0, _ ∪ _)ᶜ = (univ : Set (OnePoint ℂ)) from by simp,
      connectedComponentIn_univ]
    exact PreconnectedSpace.connectedComponent_eq_univ x ▸ mem_univ _

/-- Conjugation of the sphere, read between the surfaces of the two diagrams. -/
def identification :
    SphereDiagram.analyticDiagram.Surface ≃ₜ conjugateDiagram.Surface :=
  conjSphere.toHomeomorph

/-- Any two paths on symmetric products without factors are intertwined. -/
theorem intertwinesPaths_zero {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] (h : S → S')
    (J : ℝ → ∀ x : SymmetricProductSpace S 0,
      TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x)
    (J' : ℝ → ∀ x : SymmetricProductSpace S' 0,
      TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x) :
    IntertwinesPaths h J J' := by
  have := SphereDiagram.subsingleton_symmetricProduct S
  have := SphereDiagram.subsingleton_symmetricProduct S'
  exact ⟨fun _ => SymmetricProductSpace.mk fun k => k.elim0,
    fun x => ⟨fun k => k.elim0, Equiv.refl _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    fun r _ x v => Subsingleton.elim (α := Fin 0 → ℂ) _ _⟩

end ConjugateSphere

end HeegaardFloer
