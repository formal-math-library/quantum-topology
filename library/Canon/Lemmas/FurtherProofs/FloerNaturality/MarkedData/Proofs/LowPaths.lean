/-
Nearly symmetric paths that are regular in low index, over families of marked surfaces.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.ContinuedPaths
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.HatRegular
import Canon.Lemmas.FloerAnalysis.TR.Proofs.EdgeRegularity
import Canon.Lemmas.HeegaardFloer.Conjugation.GenericPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.Persistence

/-!
# Regular paths over marked surfaces

Over every marked surface there are nearly symmetric paths that are regular in index at most one.
Over a smooth family of marked surfaces such a path extends to nearby parameters, continuously
along all smooth curves.

## Main definition

* `FurtherProofs.FloerNaturality.LowPath A p S X`: the paths over the marked surface `X`.

## Main results

* `FurtherProofs.FloerNaturality.nonempty_lowPath`: they exist.
* `FurtherProofs.FloerNaturality.exists_lowPath_family`: they extend over families.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
  FloerAnalysis.SymFamily FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

section Curve

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [Nonempty S] {d : ℕ}
  {V : Set (SymmetricProductSpace S d)} {c : ℝ → MarkedSurface S}
  {J J' : ∀ t, EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (c t).Carrier d)}

/-- Paths that are continuous for all identifications are continuous along the curve. -/
theorem isContinuousCurve_of_isContinuousPath [RiemannSurface S]
    (hc : IsSurfaceFamily univ fun t => (c t).map) (h : IsContinuousPath V c J) :
    IsContinuousCurve V c J where
  isSurfaceFamily := hc
  tendsto τ W Φ g g' _ hτ hWV hF := h τ W Φ g g' hτ.self_of_nhds hWV hF

/-- Continuity at the time `0` depends on the paths near this time alone. -/
theorem IsContinuousCurve.congr [RiemannSurface S] (h : IsContinuousCurve V c J)
    (hJ : ∀ᶠ t in 𝓝 0, J' t = J t) : IsContinuousCurve V c J' where
  isSurfaceFamily := h.isSurfaceFamily
  tendsto τ W Φ g g' hτs hτ hWV hF := by
    rw [hJ.self_of_nhds]
    refine (h.tendsto τ W Φ g g' hτs hτ hWV hF).congr' ?_
    filter_upwards [hJ, hτ] with a ha hτa
    have hb : J' (τ a) = J (τ a) := by rwa [hτa]
    rw [hb]

end Curve

/-- Regularity in low index depends on the path over `[0, 1]` only. -/
theorem isLowRegular_congr_path {D : PointedDiagram} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S : Set D.Generator}
    {J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, J s = J' s) (h : IsLowRegular p S J) : IsLowRegular p S J' := by
  rintro x hx y hy φ μ hμ hμ1 u ⟨hac, hW, hφ, hsm, heq⟩ hne
  refine isRegularDisc_congr_path hJ (h x hx y hy φ μ hμ hμ1 u
    ⟨GenericPaths.isAlmostComplexPath_congr (fun s hs => (hJ s hs).symm) hac, hW, hφ, hsm,
      fun z hz => ?_⟩ hne)
  rw [hJ _ (stripCoordinate_mem_Icc (mem_ball_zero_iff.1 hz))]
  exact heq z hz

variable {D : PointedDiagram} (A : AnalyticData D) (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set D.Generator)

/-- The paths of the data `A`, read with the complex structure of the marked surface `X`, that are
regular in low index on the set `S` of generators. -/
abbrev LowPath (X : MarkedSurface D.Surface) : Type :=
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace X.Carrier D.d) //
    (markedData X A).IsPath J ∧
      IsLowRegular (D := markedDiagram D X) p (markedGenerator D X '' S) J}

variable {A p S} (hp : 2 < p) (hp' : p ≠ ⊤)

include hp hp'

/-- **Regular paths exist** over every marked surface. -/
theorem nonempty_lowPath (X : MarkedSurface D.Surface) : Nonempty (LowPath A p S X) := by
  obtain ⟨J, hJ⟩ := TR.exists_regular_path_eq_I_on (markedData X A) hp hp'
    ((markedData X A).hasDiscIndex hp hp') isClosed_empty (notMem_empty _)
  refine ⟨⟨J.1.1, J.1.2, ?_⟩⟩
  rintro x - y - φ μ - - u ⟨-, hW, -, hhol⟩ hne
  exact hJ x y u ⟨hW, hhol⟩ hne

/-- **Regular paths extend over families** of marked surfaces, to nearby parameters and continuously
along all smooth curves of parameters. -/
theorem exists_lowPath_family (hk : D.k = 1)
    (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Degeneration.Cls D.lower D.upper x y) → y ∈ S)
    (hord : HasDomainOrder D S) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X : E → MarkedSurface D.Surface}
    (hX : IsSurfaceFamily univ fun b => (X b).map) (b₀ : E) :
    ∃ J : ∀ b, LowPath A p S (X b), ∀ᶠ b in 𝓝 b₀, ∀ c : ℝ → E, ContDiff ℝ ∞ c → c 0 = b →
      IsContinuousCurve A.nearDiagonal (fun t => X (c t)) fun t => (J (c t)).1 := by
  classical
  set J₀ : ∀ b, LowPath A p S (X b) := fun b => (nonempty_lowPath hp hp' (X b)).some
  obtain ⟨K, hK₀, hK⟩ := exists_continuedPath hX (g := fun b => (markedData (X b) A).metric)
    (fun b => (markedData (X b) A).toNearlySymmetricData.metric_mul_I)
    (fun b => metric_markedData (X b) A) A.toNearlySymmetricData.isOpen_nearDiagonal
    A.toNearlySymmetricData.diagonal_subset (b₀ := b₀) (J₀ := (J₀ b₀).1)
    (nearDiagonal_markedData (X b₀) A ▸ (J₀ b₀).2.1)
  simp_rw [← nearDiagonal_markedData] at hK
  change ∀ᶠ b in 𝓝 b₀, (markedData (X b) A).IsPath (K b) ∧ _ at hK
  set K' : ∀ b, EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (X b).Carrier D.d) :=
    fun b => if (markedData (X b) A).IsPath (K b) then K b else (J₀ b).1 with hK'
  have hK'path : ∀ b, (markedData (X b) A).IsPath (K' b) := fun b => by
    by_cases h : (markedData (X b) A).IsPath (K b)
    · simpa only [hK', if_pos h] using h
    · simpa only [hK', if_neg h] using (J₀ b).2.1
  have hcont : ∀ᶠ b in 𝓝 b₀, ∀ c : ℝ → E, ContDiff ℝ ∞ c → c 0 = b →
      IsContinuousCurve A.nearDiagonal (fun t => X (c t)) fun t => K' (c t) := by
    filter_upwards [hK.eventually_nhds] with b hb c hc hcb
    refine (isContinuousCurve_of_isContinuousPath (hX.comp hc.contDiffOn (mapsTo_univ _ _))
      (hb.self_of_nhds.2 c hc hcb)).congr ?_
    have h1 : Tendsto c (𝓝 0) (𝓝 b) := hcb ▸ hc.continuous.tendsto 0
    filter_upwards [h1.eventually hb] with t ht
    exact if_pos ht.1
  have hlow : ∀ᶠ b in 𝓝 b₀,
      IsLowRegular (D := markedDiagram D (X b)) p (markedGenerator D (X b) '' S) (K' b) := by
    refine eventually_nhds_of_forall_curve fun c hc hcb => ?_
    refine ((hcont.self_of_nhds c hc hcb).eventually (A := A) (fun t => hK'path (c t)) hk hp hp' hS
      hord ?_).mono fun t ht => ht.1
    subst hcb
    have h1 : K' (c 0) = K (c 0) := if_pos hK.self_of_nhds.1
    rw [h1]
    exact isLowRegular_congr_path (D := markedDiagram D (X (c 0))) (fun s hs => (hK₀ s hs).symm)
      (J₀ (c 0)).2.2
  refine ⟨fun b => if h : IsLowRegular (D := markedDiagram D (X b)) p (markedGenerator D (X b) '' S)
    (K' b) then ⟨K' b, hK'path b, h⟩ else J₀ b, ?_⟩
  filter_upwards [hcont, hlow.eventually_nhds] with b hb hlb c hc hcb
  refine (hb c hc hcb).congr ?_
  have h1 : Tendsto c (𝓝 0) (𝓝 b) := hcb ▸ hc.continuous.tendsto 0
  filter_upwards [h1.eventually hlb] with t ht
  rw [dif_pos ht]

end FurtherProofs.FloerNaturality
