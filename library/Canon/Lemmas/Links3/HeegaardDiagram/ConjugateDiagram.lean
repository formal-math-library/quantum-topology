import Canon.Lemmas.HeegaardFloer.Conjugation.Diagram
import Canon.Lemmas.Links3.HeegaardDiagram.ConjugateSurface

/-!
# Diagrams on the conjugate surface

If the handlebodies of a Heegaard splitting change places, the complex structure of the Heegaard
surface is replaced by the conjugate one
(`Published3.ConjugateSurface.isSurfaceComplexStructure_of_symm`), and a Heegaard diagram with its
two families of curves exchanged is again one of the same oriented three-manifold
(`Published3.ConjugateSurface.isComplexHeegaardDiagram_of_symm`).  An anti-biholomorphic map is an
orientation preserving diffeomorphism from the conjugate surface
(`Published3.IsAntiBiholomorphic.diffeomorph`,
`Published3.IsAntiBiholomorphic.isOrientationPreservingOn_diffeomorph`).
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff ComplexConjugate

namespace Published3

namespace ConjugateSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {g k : ℕ} {H₁ H₂ : Set M} {ι : S → M}

/-- When the handlebodies change places, the complex structure of the Heegaard surface is replaced
by its conjugate. -/
theorem isSurfaceComplexStructure_of_symm (h : IsSurfaceComplexStructure o g H₁ H₂ ι) :
    IsSurfaceComplexStructure o g H₂ H₁ (ι ∘ (of S).symm) where
  isHeegaardSplitting := h.isHeegaardSplitting.symm
  isEmbedding := h.isEmbedding.comp (of S).symm.isEmbedding
  contMDiff := h.contMDiff.comp contMDiff_of_symm
  injective_mfderiv x := by
    rw [mfderiv_comp x (h.contMDiff.mdifferentiableAt (by simp))
      (contMDiff_of_symm.mdifferentiableAt (by simp)), (hasMFDerivAt_of_symm x).mfderiv]
    exact (h.injective_mfderiv _).comp Complex.conjCLE.injective
  range_eq := by
    rw [(of S).symm.surjective.range_comp, h.range_eq, inter_comm]
  frame c c' s t ε hc hc' hx := by
    have e : velocity c s = conj (velocity ((of S).symm ∘ c) s) :=
      velocity_of_comp ((of S).symm ∘ c) s
    have e' : velocity c' t = conj (velocity ((of S).symm ∘ c') t) :=
      velocity_of_comp ((of S).symm ∘ c') t
    have hpos := h.frame ((of S).symm ∘ c') ((of S).symm ∘ c) t s ε
      (fun h0 => hc' (by rw [e', h0, map_zero])) (fun h0 => hc (by rw [e, h0, map_zero]))
      hx.symm
    rw [e, e', Complex.conj_conj, mul_comm (velocity _ s)]
    exact hpos

/-- A Heegaard diagram with handlebodies and curves exchanged is a Heegaard diagram on the conjugate
surface. -/
theorem isComplexHeegaardDiagram_of_symm {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) :
    IsComplexHeegaardDiagram o g k H₂ H₁ β α w (ι ∘ (of S).symm) where
  isPointed := Conjugation.isPointedHeegaardDiagram_exchange h.isPointed
  complexStructure := isSurfaceComplexStructure_of_symm h.complexStructure
  lower_isSmoothEmbedding := h.upper_isSmoothEmbedding
  upper_isSmoothEmbedding := h.lower_isSmoothEmbedding
  exists_crossing i j s t heq := (h.exists_crossing j i t s heq.symm).imp fun _ hε => hε.symm

end ConjugateSurface

namespace IsAntiBiholomorphic

open ConjugateSurface

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {h : S ≃ₜ S'}
  (hh : IsAntiBiholomorphic h)

include hh in
/-- An anti-biholomorphic map is smooth as a map of real surfaces. -/
theorem contMDiff : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h :=
  (isAntiBiholomorphic_iff.1 hh).1

include hh in
/-- The inverse of an anti-biholomorphic map is smooth as a map of real surfaces. -/
theorem contMDiff_symm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h.symm :=
  (mdifferentiable_of_comp_iff.1 hh.2).1

/-- An anti-biholomorphic map as a diffeomorphism from the conjugate surface. -/
def diffeomorph : ConjugateSurface S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S' where
  toEquiv := (of S).symm.toEquiv.trans h.toEquiv
  contMDiff_toFun := hh.contMDiff.comp contMDiff_of_symm
  contMDiff_invFun := (contMDiff_of (S := S)).comp hh.contMDiff_symm

/-- An anti-biholomorphic map preserves the orientation of the conjugate surface. -/
theorem isOrientationPreservingOn_diffeomorph : IsOrientationPreservingOn hh.diffeomorph univ := by
  intro q _
  obtain ⟨p, rfl⟩ := (of S).surjective q
  have hi := (isAntiBiholomorphic_iff_injective.1 hh).2 p
  obtain ⟨hs, hI⟩ := isAntiBiholomorphic_iff.1 hh
  obtain ⟨D, hD⟩ : ∃ D : ℂ →L[ℝ] ℂ, D = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p := ⟨_, rfl⟩
  have hf : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p D :=
    hD ▸ (hs.mdifferentiableAt (by simp)).hasMFDerivAt
  have hg : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) hh.diffeomorph (of S p)
      (D.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) :=
    HasMFDerivAt.comp (g := h) (f := (of S).symm) (of S p) hf (hasMFDerivAt_of_symm (of S p))
  have hi' : Function.Injective D := hD ▸ hi
  have h1 : D 1 ≠ 0 := (map_ne_zero_iff D hi').2 one_ne_zero
  have h2 : D (Complex.I * 1) = -(Complex.I * D 1) := hD ▸ hI p 1
  have h3 := im_conj_map_mul (D.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) 1 Complex.I
  have h4 : (D.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) Complex.I = Complex.I * D 1 := by
    rw [mul_one] at h2
    show D (conj Complex.I) = _
    rw [Complex.conj_I, map_neg, h2, neg_neg]
  have h5 : (D.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) 1 = D 1 := congrArg D (map_one conj)
  rw [h4, h5, mul_left_comm, ← Complex.normSq_eq_conj_mul_self] at h3
  rw [hg.mfderiv]
  have h6 := Complex.normSq_pos.2 h1
  simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
    Complex.ofReal_re, one_mul, zero_add, map_one, mul_one] at h3
  exact h3 ▸ h6

end IsAntiBiholomorphic

end Published3
