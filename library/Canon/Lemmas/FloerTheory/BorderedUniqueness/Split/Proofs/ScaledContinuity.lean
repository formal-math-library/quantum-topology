/-
Scaling towards the complex structure by a fixed function is continuous on paths.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.JoiningFamily
import Canon.Lemmas.HeegaardFloer.NearlySymmetricContractible

/-!
# Scaling by a fixed function is continuous

Scaling the paths of the data of a based diagram towards the complex structure by a fixed smooth
function on the symmetric product with values in `[0, 1]` is continuous for convergence with all
derivatives: in a chart the coefficients of the scaled path are a smooth function of the function
and of those of the path.

## Main results

* `FloerTheory.BorderedUniqueness.tendsto_scaledPath`: the continuity.
* `FloerTheory.BorderedUniqueness.scaledPath_complexStructurePath`: the complex structure is fixed.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Scaling
  HeegaardFloer.PathCoefficients HeegaardFloer.NearlySymmetricContractible

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The complex structure scaled towards itself is itself. -/
theorem scaledPath_complexStructurePath {X : Type*} [TopologicalSpace X] {d : ℕ}
    [ChartedSpace (Fin d → ℂ) X] (ρ : ℝ → X → ℝ) :
    scaledPath ρ (complexStructurePath (d := d) X) = complexStructurePath X := by
  funext s x
  exact ContinuousLinearMap.ext fun v =>
    scaledPath_apply_of_eq (J := complexStructurePath (d := d) X) (fun _ => rfl) v

variable {D : FarFloer.Based.BasedDiagram} (A : FarFloer.Based.NearlySymmetricData D)

/-- **Scaling by a fixed function is continuous on the paths of the data.** -/
theorem tendsto_scaledPath {ρ : SymmetricProductSpace D.Surface D.d → ℝ}
    (hρ : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, ℝ) ∞ ρ) (hρI : ∀ x, ρ x ∈ Icc (0 : ℝ) 1)
    {ι : Type*} {l : Filter ι}
    {J : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : ∀ i, A.IsPath (J i)) (hJ₀ : A.IsPath J₀) (h : Tendsto J l (𝓝 J₀)) :
    Tendsto (α := ι) (β := EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)) (fun i => scaledPath (fun _ => ρ) (J i)) l
      (𝓝 (scaledPath (fun _ => ρ) J₀)) := by
  have hpath : ∀ K, A.IsPath K → A.IsPath (scaledPath (fun _ => ρ) K) := fun K hK =>
    isNearlySymmetricPathFor_scaledPath A.diagonal_subset A.metric_mul_I hK
      (hρ.comp contMDiff_snd).contMDiffOn fun _ _ x => hρI x
  refine PathSpace.tendsto_nhds_iff.2 fun x₀ k K hK hKs => ?_
  set φ := extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀
  set s : Set (ℝ × (Fin D.d → ℂ)) := Icc (0 : ℝ) 1 ×ˢ φ.target with hsdef
  have hs : UniqueDiffOn ℝ s :=
    (uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target x₀).uniqueDiffOn
  have hk : ∀ j : ℕ, ((j : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := fun j => by exact_mod_cast le_top
  have hc : ∀ L, A.IsPath L → ContDiffOn ℝ ∞ (coefficients L x₀) s := fun L hL =>
    contDiffOn_coefficients hL.1.2 x₀
  set r : ℝ × (Fin D.d → ℂ) → ℝ := fun q => ρ (φ.symm q.2)
  have hr : ContDiffOn ℝ ∞ r s :=
    (contMDiffOn_iff_contDiffOn.1 (hρ.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin D.d → ℂ)) (n := ∞) x₀))).comp
      contDiffOn_snd fun q hq => hq.2
  have hkey : ∀ L, A.IsPath L → ∀ q ∈ s, (r q, coefficients L x₀ q) ∈ scalingDomain D.d ∧
      coefficients (scaledPath (fun _ => ρ) L) x₀ q = scaleToI (r q) (coefficients L x₀ q) := by
    rintro L hL ⟨t, y⟩ ⟨ht, hy⟩
    obtain ⟨h1, h2⟩ := A.isUnit_scaling hL ht (φ.symm y) (hρI (φ.symm y))
    obtain ⟨h3, h4, h5⟩ := Scaling.coefficients_scaledPath (ρ := fun _ => ρ) (J := L) x₀
      (s := t) hy h1 h2
    exact ⟨⟨h3, h4⟩, h5⟩
  refine tendstoUniformlyOn_of_tendsto_prod_nhdsWithin hK hKs
    ((hc _ (hpath J₀ hJ₀)).continuousOn_iteratedFDerivWithin (hk k) hs) fun q hq => ?_
  have hqs : q ∈ s := hKs hq
  obtain ⟨ε, hε, hεT⟩ := nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target x₀).mem_nhds hqs.2)
  have hK' : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall q.2 ε) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hK's : Icc (0 : ℝ) 1 ×ˢ closedBall q.2 ε ⊆ s := prod_mono_right hεT
  have hmem : Icc (0 : ℝ) 1 ×ˢ closedBall q.2 ε ∈ 𝓝[s] q := by
    refine mem_of_superset (inter_mem_nhdsWithin s
      ((continuous_snd.tendsto q).eventually (closedBall_mem_nhds q.2 hε))) ?_
    exact fun a ha => ⟨ha.1.1, ha.2⟩
  have hfl : ∀ j, Tendsto (fun p : ι × (ℝ × (Fin D.d → ℂ)) =>
      iteratedFDerivWithin ℝ j (coefficients (J p.1) x₀) s p.2) (l ×ˢ 𝓝[s] q)
      (𝓝 (iteratedFDerivWithin ℝ j (coefficients J₀ x₀) s q)) := fun j =>
    tendsto_prod_nhdsWithin_of_tendstoUniformlyOn hmem
      ((hc _ hJ₀).continuousOn_iteratedFDerivWithin (hk j) hs q hqs)
      (PathSpace.tendsto_nhds_iff.1 h x₀ j _ hK' hK's)
  have hgs : ContDiffOn ℝ ∞
      (fun w : ℝ × ((Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) => scaleToI w.1 w.2)
      (scalingDomain D.d) :=
    fun w hw => (contDiffAt_scaleToI hw.1 hw.2).contDiffWithinAt
  have hlim := tendsto_iteratedFDerivWithin_comp hs isOpen_scalingDomain.uniqueDiffOn
    (f := fun i x => (r x, coefficients (J i) x₀ x)) (g := fun _ w => scaleToI w.1 w.2)
    (f₀ := fun x => (r x, coefficients J₀ x₀ x)) (g₀ := fun w => scaleToI w.1 w.2)
    (fun i => hr.prodMk (hc _ (hJ i))) (hr.prodMk (hc _ hJ₀)) (fun _ => hgs) hgs
    (fun i x hx => (hkey _ (hJ i) x hx).1) (fun x hx => (hkey _ hJ₀ x hx).1) hqs
    (fun j => tendsto_iteratedFDerivWithin_prodMk hs (fun _ => hr) hr (fun i => hc _ (hJ i))
      (hc _ hJ₀) hqs (tendsto_iteratedFDerivWithin_self hs hr hqs j) (hfl j))
    (fun j => tendsto_iteratedFDerivWithin_self isOpen_scalingDomain.uniqueDiffOn hgs
      (hkey _ hJ₀ q hqs).1 j) k
  have hval : ∀ L, A.IsPath L → EqOn (coefficients (scaledPath (fun _ => ρ) L) x₀)
      ((fun w => scaleToI w.1 w.2) ∘ fun x => (r x, coefficients L x₀ x)) s :=
    fun L hL x hx => (hkey L hL x hx).2
  rw [← iteratedFDerivWithin_congr (hval J₀ hJ₀) hqs k] at hlim
  refine hlim.congr' ?_
  filter_upwards [tendsto_snd.eventually eventually_mem_nhdsWithin] with p hp
  exact (iteratedFDerivWithin_congr (hval _ (hJ p.1)) hp k).symm

end FloerTheory.BorderedUniqueness

end
