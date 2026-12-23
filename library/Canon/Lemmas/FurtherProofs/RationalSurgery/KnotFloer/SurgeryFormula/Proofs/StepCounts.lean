/-
The counts of one level for a step of a seam at regular data.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.Face
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TranslateCounts
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.WaveCoreCycle

/-!
# The counts of one level for a step

Let the strands of both curves of a step system be off the radius of the longitude at the heights
`|r| ≤ 1 / 4`.  Then the lower circles, the family of waves of the lower curve and the cores form,
about the basepoint `w`, a triple beside the translates of that wave, whose discs without an edge
on the lower circles have one multiplicity at both basepoints and are finitely many when the pair
is admissible.  So at regular data its counts of the classes of a level have the properties that
the map of the level needs, as soon as the second vertex is a cycle.  The system read in the other
direction gives the same for the upper curve.

## Main definitions

* `KnotFloer.SurgeryFormula.IsStepSystem.wTriple`: the triple about `w`.

## Main results

* `KnotFloer.SurgeryFormula.IsStepSystem.isTranslateTriple`.
* `KnotFloer.SurgeryFormula.IsStepSystem.hasCounts_of_regular`: the counts.
-/

open scoped Manifold ContDiff Topology Real ENNReal NNReal
open Set Function Filter Metric HeegaardFloer Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (abs_wave_le)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t₀ : ℕ} {T : Knot.Tube K} {φT : Fin t₀ → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y}
  {F : WindingFrame S (t₀ + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b' b η : ℝ}
  {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S} {d r : ℤ} {l₁ h₁ l₂ h₂ : ℝ}

omit [RiemannSurface S] [Nonempty S] in
/-- A family of waves misses the segment between the basepoints when the strands do. -/
theorem IsFractionalSystem.segment_notMem_waveFamily
    (D : IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b η L γ) (hv : |v.1| + |v.2| ≤ 1 / 4) {x : ℝ}
    (hx : |x| ≤ 1 / 4) (hfree : ∀ j, F.s₀ ≠ L j x) :
    F.band F.μ (F.s₀, x) ∉ circleSet (waveFamily F v γ) := by
  intro h
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
  rcases eq_or_ne j F.μ with rfl | hj
  · exact D.segment_notMem hx hfree (mem_iUnion.2 ⟨F.μ, u, by
      rw [fractionalFamily_self]; rwa [waveFamily_self] at hu⟩)
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [waveFamily_exp v γ hj] at hu
    exact hj (F.band_disjoint j F.μ _ _ ((abs_wave_le v s).trans_lt (hv.trans_lt (by norm_num)))
      (hx.trans_lt (by norm_num)) hu)

namespace IsStepSystem

variable (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂)
  (hfree' : ∀ j (x : ℝ), |x| ≤ 1 / 4 → F.s₀ ≠ L' j x)
  (hfree : ∀ j (x : ℝ), |x| ≤ 1 / 4 → F.s₀ ≠ L j x)

include D hfree' hfree

omit [RiemannSurface S] [Nonempty S] in
/-- The basepoint `w` is off the four families. -/
theorem wPoint_notMem (i : Fin 4) : F.wPoint ∉ circleSet (stepFamilies F v' v γ' γ i) := by
  have h : |(-(1 / 4) : ℝ)| ≤ 1 / 4 := by norm_num
  fin_cases i
  exacts [F.notMem_lower (by norm_num),
    D.upper.segment_notMem_waveFamily D.waves.small' h fun j => hfree' j _ h,
    D.lower.segment_notMem_waveFamily D.waves.small h fun j => hfree j _ h,
    F.notMem_core (by norm_num) (by norm_num)]

/-- The triple of the lower circles, the lower curve's family and the cores about `w`. -/
@[reducible] def wTriple : MultiDiagram 3 :=
  (D.quadruple F.wPoint (D.wPoint_notMem hfree' hfree)).face ![0, 2, 3] (by decide) (by norm_num)

/-- **The triple lies beside the translates** of its wave. -/
theorem isTranslateTriple : WindingFrame.IsTranslateTriple (D.wTriple hfree' hfree) F v where
  lower := rfl
  core := rfl
  translate _ hj s := waveFamily_exp (S := S) (F := F) v γ hj s
  small := D.waves.small
  ne := D.waves.ne_zero.2
  band_only _ hj _ u hp hu := D.lower.curve.band_ne D.lower.strands D.lower.frame D.lower.injective
    D.lower.gap D.lower.slots hj hp u ((congrFun (waveFamily_self v γ) u).symm.trans hu).symm
  segment _ hy := D.lower.segment_notMem_waveFamily D.waves.small hy fun j => hfree j _ hy

variable (hε : 0 < ε) (hεη : |b - F.s₀| + ε * q ≤ η / 2) (hι : Topology.IsEmbedding ι)
  (hadm : ((D.wTriple hfree' hfree).pair 1 2 (by decide)).IsAdmissible)
  (Δ : MultiAnalyticData (D.wTriple hfree' hfree))
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin 3 → Fin 3 → ℝ → ∀ x : SymmetricProductSpace S (t₀ + 1),
    TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x}
  (hJ01 : Δ.IsRegularPath p 0 1 (by decide) (J 0 1))
  (hJ12 : Δ.IsRegularPath p 1 2 (by decide) (J 1 2))
  (hJ02 : Δ.IsRegularPath p 0 2 (by decide) (J 0 2))
  (hfred : ∀ T', 1 ≤ T' → HasTriangleFredholm (range ∘ (D.wTriple hfree' hfree).curve 0)
    (range ∘ (D.wTriple hfree' hfree).curve 1) (range ∘ (D.wTriple hfree' hfree).curve 2)
    Δ.marked Δ.nearDiagonal Δ.metric (J 0 1) (J 1 2) (J 0 2) T' p)
  (hindex : ∀ T', 1 ≤ T' → HasTriangleFredholmIndex (range ∘ (D.wTriple hfree' hfree).curve 0)
    (range ∘ (D.wTriple hfree' hfree).curve 1) (range ∘ (D.wTriple hfree' hfree).curve 2)
    Δ.marked Δ.nearDiagonal Δ.metric (J 0 1) (J 1 2) (J 0 2) T' p)
  {Jt : ℂ → ∀ x : SymmetricProductSpace S (t₀ + 1),
    TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x}
  (hK : Δ.IsRegularFamily p J 0 1 2 Jt)
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin (D.wTriple hfree' hfree).d → ℂ) ∞
    (Fin (D.wTriple hfree' hfree).d → ℂ)
    fun x : SymmetricProductSpace (D.wTriple hfree' hfree).Surface (D.wTriple hfree' hfree).d =>
      TangentSpace 𝓘(ℝ, Fin (D.wTriple hfree' hfree).d → ℂ) x)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace (D.wTriple hfree' hfree).Surface (D.wTriple hfree' hfree).d → W}
  (he : ∀ i j, i ≠ j → IsStripTarget (E := Fin (D.wTriple hfree' hfree).d → ℂ)
    (torus (range ∘ (D.wTriple hfree' hfree).curve j))
    (torus (range ∘ (D.wTriple hfree' hfree).curve i)) e)
  (hcharts : (D.wTriple hfree' hfree).HasBoundedCharts 0 1 2 G e (J 0 1) (J 1 2) (J 0 2) Jt 1)
  (hnullY : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower)
    (circleSet (waveFamily F v γ)) (range fun _ : Fin 1 => F.zPoint) f →
      ∀ u ∉ circleSet F.lower ∪ circleSet (waveFamily F v γ), f u = 0)
  (hnullK : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.core)
    (range fun _ : Fin 1 => F.wPoint) f →
      ∀ u ∉ circleSet F.lower ∪ circleSet F.core, f u = 0)
  {Hb H : Fin (t₀ + 1) → ℝ → ℝ}
  (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
    (fun _ => id) F.map Hb H)
  {θ : ↥(torus (range ∘ waveFamily F v γ) ∩ torus (range ∘ F.core))}
  (hcycle : minusDifferential (range ∘ waveFamily F v γ) (range ∘ F.core)
    (fun _ : Fin 1 => F.wPoint) (J 1 2) (Finsupp.single θ 1) = 0)

include hε hεη hι hadm Δ hp hp' hJ01 hJ12 hJ02 hfred hindex hK he hcharts hnullY hnullK hW hcycle

/-- **The counts of one level** of the lower curve of a step. -/
theorem hasCounts_of_regular (t : ℤ) :
    LevelTriangles.HasCounts (range ∘ F.lower) (range ∘ waveFamily F v γ) (range ∘ F.core)
      F.wPoint F.zPoint (F.coreGrading Hb) t (J 0 1) (J 1 2) (J 0 2) Jt θ := by
  have hγ : ∀ x : ℝ, |x| ≤ 1 / 4 → F.band F.μ (F.s₀, x) ∉ range γ := fun x hx h =>
    D.lower.segment_notMem_waveFamily D.waves.small hx (fun j => hfree j _ hx)
      (mem_iUnion.2 ⟨F.μ, by rwa [waveFamily_self]⟩)
  have : Subsingleton (Fin (D.wTriple hfree' hfree).k) := inferInstanceAs (Subsingleton (Fin 1))
  exact (D.isTranslateTriple hfree' hfree).hasCounts_of_regular (fun _ => rfl) ⟨0, one_pos⟩ Δ hp
    hp' hJ01 hJ12 hJ02 hfred hindex hK G he hcharts hnullY hnullK hW
    (fun y y' ψ m k hm hk => D.lower.eq_of_wave_core_class D.waves.small D.waves.ne_zero.2
      D.preconnected hε hεη hι (hγ _ (by norm_num)) (hγ _ (by norm_num)) ψ hm hk)
    (fun y y' => D.lower.finite_discs_wave_core D.waves.small D.waves.ne_zero.2 D.preconnected
      (hγ _ (by norm_num)) hε hεη hι (Δ.pairData 1 2 (by decide)) hp hp' hadm hJ12.path
      hJ12.isMinusRegular y y')
    hcycle t

end IsStepSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula
