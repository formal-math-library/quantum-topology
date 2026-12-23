/-
The labels and degrees along a chain of bridge steps.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.BridgeDegrees
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepDiagram

/-!
# The labels and degrees along a bridge

On a surgery of the three-sphere with nonzero slope the diagram of every step has gradings at every
basepoint off it.  Along successive steps whose shift is zero the triangles of the moves then keep
the residue of `q` times the label and change the grading from the first position by one number for
each residue and twice the multiplicity: the relation that the square of the bridge carries.

Ozsváth and Szabó, *Knot Floer homology and rational surgeries*, Section 4.

## Main results

* `KnotFloer.SurgeryFormula.IsStepSystem.exists_grading`: the gradings.
* `KnotFloer.SurgeryFormula.exists_bridgeRelation`: the relation.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
  FurtherProofs.RationalSurgery.FloerAnalysis.Diag HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (wave)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {t : ℕ} {φT : Fin t → E3 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε η : ℝ}
  (h : SurfaceCollar (Manifold.sphereOrientation 3) T φT oX C)
  (hφ : IsTunnelCharts T.closedTube φT)
  (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φT))
  (hoS : ∀ x, oS.toFun x =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
  (hΦ : oS.Preserves oX Φ) {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E3 Q]
  [IsManifold (𝓡 3) ∞ Q] {oQ : Manifold.Orientation (𝓡 3) Q}
  (hQ : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => N) (fun _ => (q : ℤ)) oQ)
  (hz : T.IsZeroFramed) (hN : N ≠ 0) {p : S}

include h hφ hH hoS hΦ hQ hz hN

/-- **The grading of a step** at a point off it: classes of discs change it by their index less
twice their multiplicity there. -/
theorem IsStepSystem.exists_grading {b' b : ℝ} {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ}
    {γ' γ : Circle → S} {d r : ℤ} {l₁ h₁ l₂ h₂ : ℝ}
    (D : IsStepSystem T φT (level C ∘ Φ) F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂)
    (hp : ∀ i, p ∉ circleSet (stepFamilies F v' v γ' γ i)) :
    ∃ M : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ waveFamily F v γ)) → ℤ,
      ∀ x x' (φ : WhitneyClass (torus (range ∘ F.lower))
        (torus (range ∘ waveFamily F v γ)) x.1 x'.1) (μ k : ℤ),
        IsMaslovIndex (range ∘ F.lower) (range ∘ waveFamily F v γ) φ μ →
          IsClassMultiplicity (range ∘ F.lower) (range ∘ waveFamily F v γ) p φ k →
            M x - M x' = μ - 2 * k := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : LocallyPathConnectedSpace Q :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Q
  set P := (D.quadruple p hp).pair 0 2 (by decide)
  have : Subsingleton (Fin P.k) := inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨M, hM⟩ := P.exists_grading_of_periodic_null (0 : Fin 1) fun f hf =>
    (D.isDiagramOf_lower h hφ hH hoS hΦ hQ hp).eq_zero_of_forall_isNull rfl
      (isNull_of_isRationalHomologySphere (hQ.isRationalHomologySphere hz hN)) hf
  exact ⟨M, fun x x' φ μ k hμ hk => (hM x x' φ μ k hμ hk).symm⟩

variable {b : ℕ → ℝ} {L : ℕ → ℤ → ℝ → ℝ} {v : ℕ → ℝ × ℝ} {γ : ℕ → Circle → S} {r : ℕ → ℤ}
  {l₁ h₁ l₂ h₂ : ℕ → ℝ} {P : ℕ}
  (D : ∀ i < P, IsStepSystem T φT (level C ∘ Φ) F a₀ δ₀ σ q N ε (b i) (b (i + 1)) η (L i)
    (L (i + 1)) (v i) (v (i + 1)) (γ i) (γ (i + 1)) 0 (r i) (l₁ i) (h₁ i) (l₂ i) (h₂ i))
  (hp₀ : p ∉ circleSet F.lower) (hp₁ : ∀ i ≤ P, p ∉ circleSet (waveFamily F (v i) (γ i)))
  (hp₂ : p ∉ circleSet F.core)
  (hband : ∀ j, j ≠ F.μ → ∀ u : ℝ × ℝ, |u.2| ≤ 1 / 2 → F.band j u ≠ p)
  {Hb : Fin (t + 1) → ℝ → ℝ} {M : Fin (t + 1) → ℝ × ℝ → ℝ} {R : ℕ → ℝ × ℝ → ℝ}
  {Hw : ℕ → ℝ → ℝ} (hM : F.IsBandLifts Hb M)
  (hHw : ∀ i ≤ P, IsFractionalLift F a₀ δ₀ q N ε (b i) (L i) (γ i) (M F.μ) (R i) (Hw i))
  {θ : ∀ i, ↥(torus (range ∘ waveFamily F (v i) (γ i)) ∩
    torus (range ∘ waveFamily F (v (i + 1)) (γ (i + 1))))}
  (hloops : ∀ i < P, ∀ n : ℤ,
    ∃ (c : WhitneyClass (torus (range ∘ waveFamily F (v i) (γ i)))
      (torus (range ∘ waveFamily F (v (i + 1)) (γ (i + 1)))) (θ i).1 (θ i).1) (g : S → ℤ),
    IsDomain (range ∘ waveFamily F (v i) (γ i)) (range ∘ waveFamily F (v (i + 1)) (γ (i + 1)))
      c g ∧
    IsMaslovIndex (range ∘ waveFamily F (v i) (γ i))
      (range ∘ waveFamily F (v (i + 1)) (γ (i + 1))) c 0 ∧ g p = 0 ∧
    ∀ x, (∀ j, waveFamily F (v i) (γ i) F.μ (Circle.exp x) ∉
        range (waveFamily F (v (i + 1)) (γ (i + 1)) j)) →
      HasJump g (waveFamily F (v i) (γ i) F.μ) x n)
  {Mg : ∀ i, ↥(torus (range ∘ F.lower) ∩ torus (range ∘ waveFamily F (v i) (γ i))) → ℤ}
  (hMg : ∀ i ≤ P, ∀ x x' (φ : WhitneyClass (torus (range ∘ F.lower))
    (torus (range ∘ waveFamily F (v i) (γ i))) x.1 x'.1) (μ k : ℤ),
    IsMaslovIndex (range ∘ F.lower) (range ∘ waveFamily F (v i) (γ i)) φ μ →
      IsClassMultiplicity (range ∘ F.lower) (range ∘ waveFamily F (v i) (γ i)) p φ k →
        Mg i x - Mg i x' = μ - 2 * k)

include D hp₀ hp₁ hp₂ hband hM hHw hloops hMg

/-- **The relation along a bridge.**  The triangles of index zero at the corners of the steps keep
the residue of the first position and the number by which each residue changes the grading. -/
theorem exists_bridgeRelation :
    ∃ τ : ℕ → ZMod N.natAbs → ℤ, (∀ ζ, τ 0 ζ = 0) ∧
      ∀ i < P, ∀ x z (j : ℤ) y (l : ℤ),
        ((q : ZMod N.natAbs) * surgeryLabel N.natAbs (waveFamily F (v i) (γ i))
              (update (fun k s => M k (s, wave (v i) s)) F.μ (Hw i))
              (z : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ waveFamily F (v i) (γ i)))).1 =
            (q : ZMod N.natAbs) * surgeryLabel N.natAbs (waveFamily F (v 0) (γ 0))
              (update (fun k s => M k (s, wave (v 0) s)) F.μ (Hw 0))
              (x : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ waveFamily F (v 0) (γ 0)))).1 ∧
          Mg i z = Mg 0 x + τ i ((q : ZMod N.natAbs) * surgeryLabel N.natAbs
              (waveFamily F (v 0) (γ 0))
              (update (fun k s => M k (s, wave (v 0) s)) F.μ (Hw 0)) x.1) + 2 * j) →
        ∀ ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ waveFamily F (v i) (γ i)))
          (torus (range ∘ waveFamily F (v (i + 1)) (γ (i + 1)))) z.1 (θ i).1
          (y : ↥(torus (range ∘ F.lower) ∩
            torus (range ∘ waveFamily F (v (i + 1)) (γ (i + 1))))).1,
        IsTriangleIndex (range ∘ F.lower) (range ∘ waveFamily F (v i) (γ i))
          (range ∘ waveFamily F (v (i + 1)) (γ (i + 1))) ψ 0 →
        IsTriangleMultiplicity p ψ l →
          (q : ZMod N.natAbs) * surgeryLabel N.natAbs (waveFamily F (v (i + 1)) (γ (i + 1)))
              (update (fun k s => M k (s, wave (v (i + 1)) s)) F.μ (Hw (i + 1))) y.1 =
            (q : ZMod N.natAbs) * surgeryLabel N.natAbs (waveFamily F (v 0) (γ 0))
              (update (fun k s => M k (s, wave (v 0) s)) F.μ (Hw 0)) x.1 ∧
          Mg (i + 1) y = Mg 0 x + τ (i + 1) ((q : ZMod N.natAbs) * surgeryLabel N.natAbs
              (waveFamily F (v 0) (γ 0))
              (update (fun k s => M k (s, wave (v 0) s)) F.μ (Hw 0)) x.1) + 2 * (j + l) := by
  classical
  have hoff : ∀ i < P, ∀ k,
      p ∉ circleSet (stepFamilies F (v i) (v (i + 1)) (γ i) (γ (i + 1)) k) := fun i hi k => by
    fin_cases k
    exacts [hp₀, hp₁ i hi.le, hp₁ (i + 1) hi, hp₂]
  choose e he using fun i (hi : i < P) => (D i hi).exists_stepDegree h hφ hH hoS hΦ hQ hz hN
    (hoff i hi) hM (hHw i hi.le) hband (hHw (i + 1) hi) (hloops i hi) (hMg i hi.le)
    (hMg (i + 1) hi)
  refine ⟨fun i ζ => ∑ k ∈ Finset.range i, if hk : k < P then e k hk ζ else 0, fun ζ => by simp,
    fun i hi x z j y l ⟨hlab, hdeg⟩ ψ hμ hl => ?_⟩
  obtain ⟨hlab', hdeg'⟩ := he i hi z y ψ l hμ hl
  simp only [Int.cast_zero, add_zero] at hlab'
  refine ⟨hlab'.trans hlab, ?_⟩
  rw [hdeg', hdeg, hlab]
  simp only [Finset.sum_range_succ, dif_pos hi]
  ring

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
