/-
The path of a stretched stabilisation is determined by its datum.
-/
import Canon.FloerAnalysis.Naturality.Stabilisation
import Canon.Lemmas.HeegaardFloer.Conjugation.Paths
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Retraction.Identity

/-!
# The path of a stretched stabilisation is unique

A stretched stabilisation places the connected sum of its datum in the manifold.  Off a disc the
place of a point is prescribed, so the placing is unique by the identity theorem, and so is the path
that it carries from the connected sum to the new diagram.

## Main results

* `FloerTheory.StabilisationExample.eq_of_intertwinesPaths`: a biholomorphism carries a path to one
  path only.
* `FloerTheory.StabilisationExample.path_eq_of_isStretchedStabilisation`: the path of a stretched
  stabilisation.
-/

open scoped Manifold ContDiff Topology
open HeegaardFloer FloerAnalysis Set

noncomputable section

namespace FloerTheory.StabilisationExample

/-- A biholomorphism of surfaces carries a path of structures to one path only. -/
theorem eq_of_intertwinesPaths {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {n n' : ℕ} (e : n' = n) {h : S ≃ₜ S'} (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hh' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm)
    {J : ℝ → ∀ x : SymmetricProductSpace S n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x}
    {J₁ J₂ : ℝ → ∀ x : SymmetricProductSpace S' n',
      TangentSpace 𝓘(ℝ, Fin n' → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n' → ℂ) x}
    (h₁ : IntertwinesPaths h J J₁) (h₂ : IntertwinesPaths h J J₂) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    J₁ r = J₂ r := by
  obtain ⟨F, hF⟩ := exists_diffeomorph_carries_of_mdifferentiable hh hh' e
  obtain ⟨F₁, hF₁, hJ₁⟩ := h₁
  obtain ⟨F₂, hF₂, hJ₂⟩ := h₂
  obtain rfl : F₁ = F := funext fun x => Carries.unique (hF₁ x) (hF x)
  obtain rfl : F₂ = F := funext fun x => Carries.unique (hF₂ x) (hF x)
  funext y
  obtain ⟨x, rfl⟩ := F.surjective y
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := (F.mfderivToContinuousLinearEquiv (by simp) x).surjective v
  exact (hJ₁ r hr x u).symm.trans (hJ₂ r hr x u)

/-- **The path of a stretched stabilisation is unique**: two paths on the same diagram that are both
the stretched stabilisation by one datum, with one neck parameter, agree. -/
theorem path_eq_of_isStretchedStabilisation {X : BasedThreeManifold}
    {D : AnalyticDiagram X.orientation}
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x}
    {K : StabilisationDatum D J} {ε : ℝ} {D' : AnalyticDiagram X.orientation}
    {J₁ J₂ : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x}
    (h₁ : IsStretchedStabilisation K ε D' J₁) (h₂ : IsStretchedStabilisation K ε D' J₂) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : J₁ r = J₂ r := by
  obtain ⟨hg, hε, h, hh, hh', hJ₁, -, -, -, c, -, -, -, hc, -⟩ := h₁
  obtain ⟨-, _, k, hk, -, hJ₂, -, -, -, d, -, -, -, hd, -⟩ := h₂
  have hι := D'.isDiagram.complexStructure
  have hconn : IsPreconnected (univ : Set D'.Surface) := by
    rw [← hι.isEmbedding.isInducing.isPreconnected_image, image_univ, hι.range_eq]
    exact hι.isHeegaardSplitting.isConnected_inter.isPreconnected
  have : PreconnectedSpace (K.ConnectedSum ⟨ε, hε⟩) :=
    ⟨by simpa using hconn.image h.symm h.symm.continuous.continuousOn⟩
  have hpl := K.isPlumbing ⟨ε, hε⟩
  let B : Set D.Surface := K.chart.symm '' Metric.closedBall 0 1
  have hB : IsClosed B := ((isCompact_closedBall 0 1).image_of_continuousOn
    (K.chart.continuousOn_symm.mono K.closedBall_subset)).isClosed
  have hb : D.basepoint ∉ B := fun h => disjoint_left.1 K.disjoint_disc h (.inr rfl)
  have hsource : Bᶜ ⊆ (K.oldPart ⟨ε, hε⟩).source := by
    rw [hpl.1]
    exact compl_subset_compl.2 (image_mono (Metric.closedBall_subset_closedBall
      (by linarith [hε.2])))
  have hhk : h = k := Homeomorph.ext fun q => by
    refine StableMappingClass.Moduli.apply_eq_of_eventuallyEq hh hk
      (x₀ := K.oldPart ⟨ε, hε⟩ D.basepoint) ?_ (by
        rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ q)
    refine Filter.eventually_of_mem (((K.oldPart ⟨ε, hε⟩).isOpen_image_of_subset_source
      hB.isOpen_compl hsource).mem_nhds ⟨_, hb, rfl⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hι.isEmbedding.injective ((hc x hx).trans (hd x hx).symm)
  subst hhk
  exact eq_of_intertwinesPaths (by omega) hh hh' hJ₁ hJ₂ hr

end FloerTheory.StabilisationExample
