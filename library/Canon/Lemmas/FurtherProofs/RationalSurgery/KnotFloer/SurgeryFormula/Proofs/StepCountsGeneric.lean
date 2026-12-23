/-
The counts of one level of a step at generic paths and families of the data of the quadruple.
-/
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.Proofs.PositiveCharts
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepCounts

/-!
# The counts of one level of a step for generic choices

Let the quadruple of a step system about `w` be admissible and carry data for polygons, so that
all diagrams of a level can share them.  Then there are generic sets of paths of the three pairs
of the lower circles, a curve's family and the cores such that at paths in them generic families
over the triangle give, at every level and every corner through all tops, the counts that the map
of the level needs.

## Main results

* `KnotFloer.SurgeryFormula.IsStepSystem.exists_generic_hasCounts`: the generic sets.
-/

open scoped Manifold ContDiff Topology Real ENNReal NNReal
open Set Function Filter Metric HeegaardFloer Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (topPoint)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsStepSystem

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t₀ : ℕ} {T : Knot.Tube K} {φT : Fin t₀ → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y}
  {F : WindingFrame S (t₀ + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b' b η : ℝ}
  {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S} {d r : ℤ} {l₁ h₁ l₂ h₂ : ℝ}
  (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂)
  (hfree' : ∀ j (x : ℝ), |x| ≤ 1 / 4 → F.s₀ ≠ L' j x)
  (hfree : ∀ j (x : ℝ), |x| ≤ 1 / 4 → F.s₀ ≠ L j x)
  (hε : 0 < ε) (hεη : |b - F.s₀| + ε * q ≤ η / 2) (hι : Topology.IsEmbedding ι)
  (hadm : (D.quadruple F.wPoint (D.wPoint_notMem hfree' hfree)).IsAdmissible)
  (Δ : MultiAnalyticData (D.quadruple F.wPoint (D.wPoint_notMem hfree' hfree)))
  (hnullY : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower)
    (circleSet (waveFamily F v γ)) (range fun _ : Fin 1 => F.zPoint) f →
      ∀ u ∉ circleSet F.lower ∪ circleSet (waveFamily F v γ), f u = 0)
  (hnullK : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.core)
    (range fun _ : Fin 1 => F.wPoint) f →
      ∀ u ∉ circleSet F.lower ∪ circleSet F.core, f u = 0)
  {Hb H : Fin (t₀ + 1) → ℝ → ℝ}
  (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
    (fun _ => id) F.map Hb H)

include D hfree' hfree hε hεη hι hadm Δ hnullY hnullK hW

/-- **The counts at generic paths and families.**  At paths of the three pairs in some generic
sets, generic families over the triangle have the counts of every level at every corner through
all tops. -/
theorem exists_generic_hasCounts [Fact (1 ≤ (3 : ℝ≥0∞))] :
    ∃ P₁ P₂ P₃ : (ℝ → ∀ x : SymmetricProductSpace S (t₀ + 1),
        TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x) → Prop,
      (Δ.pairData 0 2 (by decide)).HoldsForGenericPath P₁ ∧
      (Δ.pairData 2 3 (by decide)).HoldsForGenericPath P₂ ∧
      (Δ.pairData 0 3 (by decide)).HoldsForGenericPath P₃ ∧
      ∀ J₁ J₂ J₃, P₁ J₁ → P₂ J₂ → P₃ J₃ →
        HoldsForGenericTriangleFamily
          (range ∘ (D.quadruple F.wPoint (D.wPoint_notMem hfree' hfree)).curve 0)
          (range ∘ (D.quadruple F.wPoint (D.wPoint_notMem hfree' hfree)).curve 2)
          (range ∘ (D.quadruple F.wPoint (D.wPoint_notMem hfree' hfree)).curve 3)
          Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ fun L =>
          ∀ (t : ℤ) (θ : ↥(torus (range ∘ waveFamily F v γ) ∩ torus (range ∘ F.core))),
            (∀ k, k ≠ F.μ → topPoint F.band v 0 k ∈ SymmetricProductSpace.points θ.1) →
            LevelTriangles.HasCounts (range ∘ F.lower) (range ∘ waveFamily F v γ)
              (range ∘ F.core) F.wPoint F.zPoint (F.coreGrading Hb) t J₁ J₂ J₃
              (show ℂ → ∀ x : SymmetricProductSpace S (t₀ + 1),
                TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x
                  →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x from L) θ := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  let M₃ := D.wTriple hfree' hfree
  let Δ₃ : MultiAnalyticData M₃ := Δ.face ![0, 2, 3] (by decide) (by norm_num)
  have hadm12 : (M₃.pair 1 2 h12).IsAdmissible := hadm.pair (i := 2) (j := 3) (by decide)
  have hadm01 : (M₃.pair 0 1 h01).IsAdmissible := hadm.pair (i := 0) (j := 2) (by decide)
  have hadm02 : (M₃.pair 0 2 h02).IsAdmissible := hadm.pair (i := 0) (j := 3) (by decide)
  have hwγ : F.wPoint ∉ range γ := fun h => D.wPoint_notMem hfree' hfree 2
    (mem_iUnion.2 ⟨F.μ, show F.wPoint ∈ range (waveFamily F v γ F.μ) by rwa [waveFamily_self]⟩)
  obtain ⟨U, hU, hUd, hcyc⟩ := D.lower.holdsForGenericPath_cycle_wave_core D.waves.small
    D.waves.ne_zero.2 D.preconnected hwγ hε hεη hι (Δ₃.pairData 1 2 h12) hp hp' hadm12
  obtain ⟨U', hU', hUd', hgood⟩ := Δ₃.holdsForGenericPath_isGoodPath hp hp' h12 hadm12
  obtain ⟨U'', hU'', hUd'', hboth⟩ := (Δ₃.pairData 1 2 h12).holdsForGenericPath_forall
    (ι := Bool) (P := fun c (J : ℝ → ∀ x : SymmetricProductSpace S (t₀ + 1),
      TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x) =>
      cond c (Δ₃.IsGoodPath 3 1 2 h12 J)
      ((Δ₃.pairData 1 2 h12).IsPath J → (M₃.pair 1 2 h12).IsMinusRegular 3 J →
        ∀ θ : ↥(torus (range ∘ waveFamily F v γ) ∩ torus (range ∘ F.core)),
          (∀ k, k ≠ F.μ → topPoint (S := S) F.band v 0 k ∈ SymmetricProductSpace.points θ.1) →
          minusDifferential (S := S) (range ∘ waveFamily F v γ) (range ∘ F.core)
            (fun _ : Fin 1 => F.wPoint) J (Finsupp.single θ 1) = 0))
    (Bool.forall_bool.2 ⟨⟨U, hU, hUd, hcyc⟩, ⟨U', hU', hUd', hgood⟩⟩)
  refine ⟨Δ₃.IsGoodPath 3 0 1 h01, fun J => Δ₃.IsGoodPath 3 1 2 h12 J ∧
      ∀ θ : ↥(torus (range ∘ waveFamily F v γ) ∩ torus (range ∘ F.core)),
        (∀ k, k ≠ F.μ → topPoint F.band v 0 k ∈ SymmetricProductSpace.points θ.1) →
        minusDifferential (S := S) (range ∘ waveFamily F v γ) (range ∘ F.core)
          (fun _ : Fin 1 => F.wPoint) J (Finsupp.single θ 1) = 0,
    Δ₃.IsGoodPath 3 0 2 h02, Δ₃.holdsForGenericPath_isGoodPath hp hp' h01 hadm01,
    ⟨U'', hU'', hUd'', fun P hP => ⟨hboth P hP true,
      hboth P hP false (hboth P hP true).path (hboth P hP true).isMinusRegular⟩⟩,
    Δ₃.holdsForGenericPath_isGoodPath hp hp' h02 hadm02, fun J₁ J₂ J₃ g₁ g₂ g₃ => ?_⟩
  obtain ⟨g₂, hcycle⟩ := g₂
  let J : Fin 3 → Fin 3 → M₃.PathOn := fun i j => if i = 0 then (if j = 1 then J₁ else J₃) else J₂
  have : CompactSpace (SymmetricProductSpace M₃.Surface M₃.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace M₃.Surface M₃.d)
    (E := Fin M₃.d → ℂ)
  obtain ⟨_, e, he⟩ := Δ₃.exists_isStripTarget
  have hfred := fun T => Δ₃.hasTriangleFredholm h01 h12 h02 g₁.path g₂.path g₃.path hp hp' T
  have hindex := fun T =>
    Δ₃.hasTriangleFredholmIndex h01 h12 h02 g₁.path g₂.path g₃.path hp hp' T
  intro T hT
  obtain ⟨hex, V, hV, hVd, hreg⟩ := Δ₃.holdsForGenericTriangleFamily_hasRegularTriangles h01 h12
    h02 g₁.path g₂.path g₃.path hp hp' (fun T _ => Δ₃.hasTriangleCoefficients h01 h12 _ _ _ T)
    (fun T _ => hfred T) T hT
  refine ⟨hex, V, hV, hVd, fun L hL t θ hθ => ?_⟩
  have hK : Δ₃.IsRegularFamily 3 J 0 1 2 L.1 := ⟨hreg L hL, T, hT, L.2⟩
  have : Subsingleton (Fin M₃.k) := inferInstanceAs (Subsingleton (Fin 1))
  exact D.hasCounts_of_regular hfree' hfree hε hεη hι hadm12 Δ₃ hp hp' (J := J)
    g₁.toIsRegularPath g₂.toIsRegularPath g₃.toIsRegularPath (fun T _ => hfred T)
    (fun T _ => hindex T) hK G he
    (Δ₃.hasBoundedCharts_of_isRegularFamily ⟨0, one_pos⟩ h01 h12 h02 hp hp' g₁.toIsRegularPath
      g₂.toIsRegularPath g₃.toIsRegularPath (fun T _ => hindex T) hK G he le_rfl)
    hnullY hnullK hW (hcycle θ hθ) t

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsStepSystem
