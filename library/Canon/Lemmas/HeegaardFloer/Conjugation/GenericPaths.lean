/-
Generic paths are closed under conjugation.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.RegularPaths
import Canon.Lemmas.HeegaardFloer.Conjugation.SphereFree
import Canon.Lemmas.HeegaardFloer.Conjugation.StripTransversality
import Canon.Lemmas.HeegaardFloer.ConstantFamily

/-!
# Generic paths under conjugation

The conjugate path `s ↦ -F_* J_{1-s}` of a generic path of a diagram is a generic path of the
conjugate diagram: it lies in the conjugate of the neighbourhood of the complex structure, and
the reflection of the strip carries its moduli spaces and their linearised equations to those of
the path.  Since genericity sees a path over `0 ≤ s ≤ 1` only, the same holds for every nearly
symmetric path that is conjugate to a generic one there.

## Main results

* `FloerAnalysis.GenericPaths.IsTransverse.congr_path`: transversality depends on the path over
  `[0, 1]`.
* `FloerAnalysis.GenericPaths.conjPath_mem`: the conjugate of a generic path.
* `FloerAnalysis.GenericPaths.mem_of_intertwinesPaths`: paths conjugate to a generic path.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.Conjugation

noncomputable section

namespace FloerAnalysis.GenericPaths

section Model

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {X : Type*}
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {q : (Fin d → S) → X} {a b : Fin d → Set S}
  {J J' : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

omit [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Transversality of all classes depends on the path over `[0, 1]` only. -/
theorem IsTransverse.congr_path (hJ : ∀ s ∈ Icc (0 : ℝ) 1, J s = J' s)
    (h : IsTransverse q a b J) : IsTransverse q a b J' := by
  intro x y φ u hu
  obtain ⟨hac, hW, hφ, hsm, heq⟩ := hu
  have hac' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J :=
    ⟨fun s hs => (hJ s hs).symm ▸ hac.1 s hs,
      hac.2.congr fun c hc => by simp only [hJ c.1 hc.1]⟩
  obtain ⟨r, hr, hmap, hlin, hs⟩ := h x y φ u
    ⟨hac', hW, hφ, hsm, fun z hz => by
      rw [hJ _ (stripCoordinate_mem_Icc (mem_ball_zero_iff.1 hz))]
      exact heq z hz⟩
  have hop : r.operator J = r.operator J' := by
    funext ξ p
    by_cases hp : p ∈ strip
    · simp only [StripRep.operator, if_pos hp, hJ p.1 hp.1]
    · simp only [StripRep.operator, if_neg hp]
  refine ⟨r, hr, hmap, fun ξ hξ p hp => ?_, hop ▸ hs⟩
  have hp' : p.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp.1
  have := hlin ξ hξ p hp
  simp only [hop, pathInChart, hJ p.1 hp'] at this ⊢
  exact this

/-- A path is transverse exactly when it is transverse as a family over the strip. -/
theorem isTransverseStripFamily_const_iff :
    IsTransverseStripFamily (fun s _ => J s) (torus.model q a) (torus.model q b) ↔
      IsTransverse q a b J :=
  ⟨fun h x y φ u hu => h x x.2 y y.2 φ u ⟨isAlmostComplexFamily_const_iff.2 hu.1, hu.2⟩,
    fun h x hx y hy φ u hu =>
      h ⟨x, hx⟩ ⟨y, hy⟩ φ u ⟨isAlmostComplexFamily_const_iff.1 hu.1, hu.2⟩⟩

end Model

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}

/-- **The conjugate of a generic path is generic for the conjugate diagram.** -/
theorem conjPath_mem {J : D.StructurePath} (hJ : J ∈ GenericPaths D) :
    conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J ∈
      GenericPaths (conjugateDiagram D) := by
  obtain ⟨hns, ⟨U, hU, hJU⟩, htr⟩ := hJ
  obtain ⟨U', hU', hfwd⟩ := hU.conjugate
  have hh := isAntiBiholomorphic_conjugateHomeomorph D
  have hns' := (isConjugateTriple_conjugateDiagram D).isNearlySymmetricPathFor_conjPath hns
  refine ⟨hns', ⟨U', hU', fun r hr => ?_⟩, isTransverseStripFamily_const_iff.1
    (isTransverseStripFamily_of_intertwines (Φ := symDiffeomorph hh _) (K := fun s _ => J s)
      (fun t r _ q w => ?_) ?_ ?_ ?_ ?_ (isTransverseStripFamily_const_iff.2 htr))⟩
  · rw [conjPath_eq_conjField]
    exact hfwd _ (hJU (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩)
  · have h1 := conjPath_symDeriv hh J (1 - r) q w
    rw [sub_sub_cancel] at h1
    exact (neg_neg _).symm.trans (congrArg Neg.neg h1).symm
  · exact isAlmostComplexFamily_const_iff.2 hns.1
  · exact isAlmostComplexFamily_const_iff.2 hns'.1
  · exact image_torus (conjugateHomeomorph D) (σ := Equiv.refl _) (b := range ∘ D.upper)
      (a' := range ∘ (conjugateDiagram D).lower)
      fun k => range_comp (conjugateHomeomorph D) (D.upper k)
  · exact image_torus (conjugateHomeomorph D) (σ := Equiv.refl _) (b := range ∘ D.lower)
      (a' := range ∘ (conjugateDiagram D).upper)
      fun k => range_comp (conjugateHomeomorph D) (D.lower k)

/-- **A nearly symmetric path conjugate to a generic path is generic for the conjugate diagram.** -/
theorem mem_of_intertwinesPaths {J : D.StructurePath} (hJ : J ∈ GenericPaths D)
    {J' : (conjugateDiagram D).StructurePath}
    (hns : IsNearlySymmetricPathFor SymmetricProductSpace.mk (conjugateDiagram D).nearDiagonal
      (conjugateDiagram D).metric J')
    (hJJ' : IntertwinesPaths (conjugateHomeomorph D) J fun r x => -J' (1 - r) x) :
    J' ∈ GenericPaths (conjugateDiagram D) := by
  have heq := conjPath_eqOn_of_intertwinesPaths (isAntiBiholomorphic_conjugateHomeomorph D) hJJ'
  obtain ⟨-, ⟨U, hU, hJU⟩, htr⟩ := conjPath_mem hJ
  exact ⟨hns, ⟨U, hU, fun r hr => heq r hr ▸ hJU r hr⟩, htr.congr_path heq⟩

end FloerAnalysis.GenericPaths

end
