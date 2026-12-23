/-
Heegaard diagrams with a complex structure have analytic data.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.Checks.Heegaard.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticModelForms
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticType
import Canon.Lemmas.FloerAnalysis.Diag.SphereThroughGenerator
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.SURG.PositiveJacobian
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.Surface.PuncturedClassification

/-!
# Analytic data over a Heegaard diagram

A pointed Heegaard diagram in general position with a complex structure on its surface carries the
analytic data of Heegaard Floer homology, in every genus.  The complex structure is replaced by one
from a hyperelliptic curve of the same genus for which no holomorphic sphere passes through a
generator; marked points, an open set about the diagonal and a metric exist over it.

## Main results

* `HeegaardFloer.IsSurfaceComplexStructure.comp_diffeomorph`: a complex structure on a Heegaard
  surface after an orientation-preserving diffeomorphism of Riemann surfaces.
* `HeegaardFloer.IsComplexHeegaardDiagram.exists_analyticDiagram_diffeomorph`,
  `HeegaardFloer.IsComplexHeegaardDiagram.exists_analyticDiagram`: the diagram with analytic data.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {H₁ H₂ : Set M}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}

/-- The area of the parallelogram of two complex numbers is their determinant. -/
theorem im_conj_mul_eq_det (v v' : ℂ) :
    ((starRingEnd ℂ) v * v').im = Complex.basisOneI.det ![v, v'] := by
  simp [Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply]
  ring

/-- A map of Riemann surfaces that preserves the orientations `1, i` carries positive frames to
positive frames. -/
theorem im_conj_mfderiv_pos {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] {oS' : Manifold.Orientation 𝓘(ℝ, ℂ) S'}
    {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    (hoS' : ∀ x, oS'.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {Φ : S' → S} {x : S'} (hΦ : oS'.PreservesAt oS Φ x) {v v' : ℂ}
    (hv : 0 < ((starRingEnd ℂ) v * v').im) :
    let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x
    0 < ((starRingEnd ℂ) (D v) * D v').im := by
  intro D
  obtain ⟨A, hA, hAo⟩ := hΦ
  let B : ℂ ≃ₗ[ℝ] ℂ := A
  have hB : ∀ u : ℂ, B u = D u := hA
  have hdet : 0 < LinearMap.det (B : ℂ →ₗ[ℝ] ℂ) := by
    refine (Orientation.map_eq_iff_det_pos
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation B
      (by simp)).1 ?_
    rw [hoS', hoS] at hAo
    exact hAo
  have h1 : ((starRingEnd ℂ) (B v) * B v').im =
      LinearMap.det (B : ℂ →ₗ[ℝ] ℂ) * ((starRingEnd ℂ) v * v').im := by
    rw [im_conj_mul_eq_det, im_conj_mul_eq_det, ← Module.Basis.det_comp]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [← hB, ← hB, h1]
  exact mul_pos hdet hv

/-- A complex structure on a Heegaard surface after an orientation-preserving diffeomorphism of
Riemann surfaces is one. -/
theorem IsSurfaceComplexStructure.comp_diffeomorph {S' : Type*} [TopologicalSpace S']
    [ChartedSpace ℂ S'] [RiemannSurface S'] {oS' : Manifold.Orientation 𝓘(ℝ, ℂ) S'}
    {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} (h : IsSurfaceComplexStructure o g H₁ H₂ ι)
    (hoS' : ∀ x, oS'.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (Φ : S' ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (hΦ : oS'.Preserves oS Φ) :
    IsSurfaceComplexStructure o g H₁ H₂ (ι ∘ Φ) := by
  obtain ⟨hs, hι, hr, hp⟩ := Checks.Heegaard.isSurfaceComplexStructure_iff.1 h
  have hd : ∀ x, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (ι ∘ Φ) x =
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (Φ x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x) := fun x =>
    mfderiv_comp x (h.contMDiff.mdifferentiable (by simp) _)
      (Φ.contMDiff.mdifferentiable (by simp) _)
  refine Checks.Heegaard.isSurfaceComplexStructure_iff.2 ⟨hs,
    ⟨Manifold.isImmersion_of_injective_mfderiv (by simp) (h.contMDiff.comp Φ.contMDiff)
      fun x => ?_, h.isEmbedding.comp Φ.toHomeomorph.isEmbedding⟩, ?_, ?_⟩
  · rw [hd]
    refine (h.injective_mfderiv _).comp ?_
    rw [← Φ.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  · rw [(show Surjective Φ from Φ.surjective).range_comp, hr]
  · intro x v v' c B hv hc hc0 hc₂ hBc h1 h2
    refine hp (Φ x) _ _ c B (im_conj_mfderiv_pos hoS' hoS (hΦ x) hv) hc hc0 hc₂ hBc ?_ ?_
    · rw [h1, hd]
      rfl
    · rw [h2, hd]
      rfl

/-- **Every Heegaard diagram on a Riemann surface has analytic data**, on a Riemann surface that is
diffeomorphic to it over the manifold, preserving orientation. -/
theorem IsComplexHeegaardDiagram.exists_analyticDiagram_diffeomorph
    {a b : Fin (g + 1 - 1) → Circle → S} {z : S}
    (h : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i)
      (fun _ => ι z) ι) :
    ∃ (D : AnalyticDiagram o) (e : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface),
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) ∧
      D.inclusion ∘ e = ι ∧ D.lowerBody = H₁ ∧ D.upperBody = H₂ ∧
      (⟨D.genus, D.lower, D.upper⟩ : (n : ℕ) × (Fin (n + 1 - 1) → Circle → D.Surface) ×
        (Fin (n + 1 - 1) → Circle → D.Surface)) = ⟨g, fun i => e ∘ a i, fun i => e ∘ b i⟩ ∧
      D.basepoint = e z := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := SmoothEmbedding.isManifold_real S
  have hS : Surface.IsOfType S g 0 0 :=
    h.complexStructure.isHeegaardSplitting.isOfType_inter.of_homeomorph
      (h.complexStructure.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr h.complexStructure.range_eq)).symm
  have := hS.compactSpace
  obtain ⟨ha, hb, hx⟩ := DiagramClasses.isCurveFamily_and_crosses h fun i u => ⟨rfl, rfl⟩
  -- a generic complex structure, from the hyperelliptic curve
  obtain ⟨p, q, hC⟩ := FloerAnalysis.Diag.Hyperelliptic.exists_isHyperellipticModel g
  obtain ⟨oC, hoC⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation
    (FloerAnalysis.Diag.Hyperelliptic.Curve g)
  obtain ⟨oS, hoS⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation S
  obtain ⟨e, he⟩ := Surface.exists_diffeomorph_of_isOfType_punctured oC oS
    (FloerAnalysis.Diag.Hyperelliptic.isOfType g) hS
  obtain ⟨ψ, hψo, hψ⟩ := hC.exists_diffeomorph_forall_eq_apply_zero
    (P := e ⁻¹' ((⋃ i, range (a i)) ∩ ⋃ j, range (b j)))
    ((FloerAnalysis.finite_curves_inter ha hb hx).preimage e.injective.injOn)
  let Φ := ψ.trans e
  have hΦp : oC.Preserves oS Φ := (hψo oC).diffeomorph_trans he
  have hΦ : (ι ∘ Φ) ∘ Φ.symm = ι := funext fun y => congrArg ι (Φ.apply_symm_apply y)
  have hι := h.complexStructure.comp_diffeomorph hoC hoS Φ hΦp
  have h' : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => (ι ∘ Φ) ∘ Φ.symm ∘ a i)
      (fun i => (ι ∘ Φ) ∘ Φ.symm ∘ b i) (fun _ => (ι ∘ Φ) (Φ.symm z)) (ι ∘ Φ) := by
    simp only [← comp_assoc _ Φ.symm, hΦ, show (ι ∘ Φ) (Φ.symm z) = ι z from congrFun hΦ z]
    exact { h with complexStructure := hι }
  obtain ⟨ha', hb', hx'⟩ := DiagramClasses.isCurveFamily_and_crosses h' fun i u => ⟨rfl, rfl⟩
  obtain ⟨B, V, η, hzB, hmeet, hV, hJ⟩ := FloerAnalysis.Diag.exists_analyticData ha' hb' hx'
    (finite_singleton (Φ.symm z)) (disjoint_singleton_left.2 fun hm => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      have := DiagramClasses.basepoint_notMem h' (fun i u => ⟨rfl, rfl⟩) (w' := fun _ => Φ.symm z)
        (fun i => rfl) 0 k
      exact hk.elim this.1 this.2)
  exact ⟨{
    genus := g
    lowerBody := H₁
    upperBody := H₂
    Surface := FloerAnalysis.Diag.Hyperelliptic.Curve g
    inclusion := ι ∘ Φ
    lower := fun i => Φ.symm ∘ a i
    upper := fun i => Φ.symm ∘ b i
    basepoint := Φ.symm z
    isDiagram := h'
    sphere_eq_const := FloerAnalysis.Diag.forall_eq_apply_zero_of_mem_torus_inter ha'.disjoint
      (Q := Φ ⁻¹' ((⋃ i, range (a i)) ∩ ⋃ j, range (b j))) (fun i j x hx => by
        obtain ⟨⟨s, rfl⟩, t, ht⟩ := hx
        refine ⟨mem_iUnion.2 ⟨i, s, (Φ.apply_symm_apply _).symm⟩, mem_iUnion.2 ⟨j, t, ?_⟩⟩
        exact (Φ.apply_symm_apply _).symm.trans (congrArg Φ ht)) hψ
    marked := B
    nearDiagonal := V
    metric := η
    exists_isNearlySymmetric := hJ
    meetsEveryRegion := hmeet
    basepoint_mem_marked := hzB rfl
    disjoint_closure := hV }, Φ.symm, fun x =>
      FloerAnalysis.Surgery.det_mfderiv_pos_of_preserves hoS hoC (hΦp.diffeomorph_symm x),
    hΦ, rfl, rfl, rfl, rfl⟩

/-- **Every Heegaard diagram with a complex structure has analytic data.**  A pointed Heegaard
diagram in general position with a complex structure on its surface is the pointed diagram of one
with analytic data: the handlebodies, the circles and the basepoint are the same. -/
theorem IsComplexHeegaardDiagram.exists_analyticDiagram
    {α β : Fin (g + 1 - 1) → Circle → M} {w : Fin 1 → M}
    (h : IsComplexHeegaardDiagram o g 1 H₁ H₂ α β w ι) :
    ∃ D : AnalyticDiagram o, D.lowerBody = H₁ ∧ D.upperBody = H₂ ∧
      (⟨D.genus, fun i => D.inclusion ∘ D.lower i, fun i => D.inclusion ∘ D.upper i⟩ :
        (n : ℕ) × (Fin (n + 1 - 1) → Circle → M) × (Fin (n + 1 - 1) → Circle → M)) = ⟨g, α, β⟩ ∧
      D.inclusion D.basepoint = w 0 := by
  have hr := h.complexStructure.range_eq
  choose a hα using fun i u => (hr.symm ▸ h.isPointed.lower_subset i (mem_range_self u) :
    α i u ∈ range ι)
  choose b hβ using fun i u => (hr.symm ▸ h.isPointed.upper_subset i (mem_range_self u) :
    β i u ∈ range ι)
  obtain ⟨z, hz⟩ := (hr.symm ▸ (h.isPointed.basepoint_mem 0).1 : w 0 ∈ range ι)
  obtain rfl : (fun i => ι ∘ a i) = α := funext fun i => funext fun u => hα i u
  obtain rfl : (fun i => ι ∘ b i) = β := funext fun i => funext fun u => hβ i u
  obtain rfl : (fun _ => ι z) = w := funext fun i => hz.trans (congrArg w (Subsingleton.elim 0 i))
  obtain ⟨D, e, -, rfl, h₁, h₂, hD, hw⟩ := h.exists_analyticDiagram_diffeomorph
  exact ⟨D, h₁, h₂, congrArg (fun c : (n : ℕ) × (Fin (n + 1 - 1) → Circle → D.Surface) ×
    (Fin (n + 1 - 1) → Circle → D.Surface) => (⟨c.1, fun i => D.inclusion ∘ c.2.1 i,
      fun i => D.inclusion ∘ c.2.2 i⟩ : (n : ℕ) × (Fin (n + 1 - 1) → Circle → M) ×
        (Fin (n + 1 - 1) → Circle → M))) hD, congrArg D.inclusion hw⟩

end HeegaardFloer
