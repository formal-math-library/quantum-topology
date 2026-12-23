/-
The diagram of a surgery on a surgery geometry, through a surgery map.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.DehnSurgery.Cosmetic.Proofs.MeridianCore
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.Geometry

/-!
# The diagrams of a geometry through a surgery map

The diagram of the surgery on a surgery geometry has its surface in the surgered manifold through
a surgery map after the level of the collar.

## Main results

* `FarFloer.Cosmetic.exists_surgeryDiagram_filling`
* `FarFloer.Cosmetic.exists_diagrams_filling`
-/

open scoped Manifold ContDiff Topology Real
open Set Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer KnotFloer
  KnotFloer.SurgeryFormula FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

noncomputable section

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

open FurtherProofs.RationalSurgery

section Twisted

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [SimplyConnectedSpace Y]
  [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φT : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ}
  {ε b c η φ : ℝ} {γ δ : Circle → S} {p : S}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M}

/-- **The diagram of the surgery with analytic data, through a surgery map.** -/
theorem exists_surgeryDiagram_filling
    (D : IsTwistedSystem T φT (level C ∘ Φ) F a₀ δ₀ σ q n m a ε b c η φ γ δ)
    (h : SurfaceCollar oY T φT oX C) (hφ : IsTunnelCharts T.closedTube φT)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φT))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) (hp : ∀ i, p ∉ circleSet (IsTwistedSystem.families F φ γ δ i))
    (hz : T.IsZeroFramed) (hn : n ≠ 0)
    (hM : IsOrientedDehnSurgery oY T (fun _ => n) (fun _ => (q : ℤ)) oM)
    (hs : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ F.lower) ∩ torus (range ∘ shiftedFamily F φ γ) → ∀ z, u z = u 0)
    (A : AnalyticData ((D.quadruple p hp).pair 0 1 (by decide))) :
    ∃ g : Y → M, IsSurgeryMap oY T (fun _ => n) (fun _ => (q : ℤ)) oM g ∧
      ∃ (H₁ H₂ : Set M)
        (hc : IsComplexHeegaardDiagram oM (t + 1) 1 H₁ H₂
          (fun i : Fin (t + 1 + 1 - 1) => (g ∘ (level C ∘ Φ)) ∘ F.lower i)
          (fun i : Fin (t + 1 + 1 - 1) => (g ∘ (level C ∘ Φ)) ∘ shiftedFamily F φ γ i)
          (fun _ => (g ∘ (level C ∘ Φ)) p) (g ∘ (level C ∘ Φ))),
        (analyticDiagramOfData (w := p) hc hs A.exists_isNearlySymmetric A.meetsEveryRegion
          (A.w_mem (0 : Fin 1)) A.disjoint_closure).IsAdmissible := by
  obtain ⟨g, hg, H₁, H₂, hc⟩ := exists_complexDiagram_filling D.first h hφ hH hoS hΦ hM
    (shiftHeight_spec φ).1.continuous (shiftHeight_spec φ).2.1 D.isSmoothEmbedding_first
    D.isCurveFamily_first D.preconnected D.crosses_lower_first (p := p)
    fun hm => hm.elim (hp 0) (hp 1)
  refine ⟨g, hg, H₁, H₂, hc, (isAdmissible_analyticDiagramOfData_iff ..).2 ?_⟩
  have e : ({p} : Set S) = range (fun _ : Fin 1 => p) := range_const.symm
  rw [e]
  exact D.isAdmissible_first h hφ hH hoS hΦ hp hz hn hM

end Twisted

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace E3 Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}

/-- **Both diagrams exist, with labels, and the one of the surgery through a surgery map.** -/
theorem exists_diagrams_filling (G : SurgeryGeometry T q n) (hz : T.IsZeroFramed) (hn : n ≠ 0)
    (hY : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => n)
      (fun _ => (q : ℤ)) o) (A₁ : AnalyticData G.knotPair) (A : AnalyticData G.surgeryPair)
    {Hb : Fin (G.t + 1) → ℝ → ℝ} {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hw : ℝ → ℝ}
    (hM : G.F.IsBandLifts Hb M)
    (hHw : IsFractionalLift G.F G.a₀ G.δ₀ q n G.ε G.b
      (fun j θ => G.b + turnLevel q n G.ε j θ) G.γ (M G.F.μ) R Hw) :
    ∃ (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (ι : G.S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (hc₁ : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) (G.t + 1) 1 H₁ H₂
        (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.lower i)
        (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.core i) (fun _ => ι G.F.wPoint) ι)
      (U₁ U₂ : Set Y) (j : G.S → Y)
      (hc : IsComplexHeegaardDiagram o (G.t + 1) 1 U₁ U₂
        (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ G.F.lower i)
        (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ shiftedFamily G.F G.φ G.γ i) (fun _ => j G.p) j),
      (∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Y,
        IsSurgeryMap (Manifold.sphereOrientation 3) T (fun _ => n)
          (fun _ => (q : ℤ)) o g ∧ j = g ∘ (level G.collar ∘ G.Φ)) ∧
      IsSecondBasepoint K (G.knotDiagram A₁ hc₁) G.F.zPoint ∧
      (G.surgeryDiagram A hc).IsAdmissible ∧
      ∃ r : ZMod n.natAbs → SmoothEulerStructure (𝓡 3) Y, Bijective r ∧
        ∀ i, (G.surgeryDiagram A hc).spinGenerators (r i) =
          {x | (q : ZMod n.natAbs) * surgeryLabel n.natAbs (shiftedFamily G.F G.φ G.γ)
            (update (fun k s => M k (s, shiftHeight G.φ s)) G.F.μ Hw) x.1 = i} := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have ho : T.PreservesOrientation (Manifold.sphereOrientation 3) := hY.2.1
  obtain ⟨H₁, H₂, ι, hc₁, hK⟩ := exists_knotDiagram_of_isKnotDiagramOf
    (G.frame.isKnotDiagramOf_tripleW G.isCollar ho G.isTunnel G.isHandlebody G.oS_eq G.preserves
      0 0) G.sphere_knot A₁
  obtain ⟨g, hg, U₁, U₂, hc, hadm⟩ := exists_surgeryDiagram_filling G.first G.isCollar
    G.isTunnel G.isHandlebody G.oS_eq G.preserves (G.first.base_notMem G.picture G.gap) hz hn hY
    G.sphere_surgery A
  obtain ⟨r, hr, hlab⟩ := G.first.exists_bijective_spinClass hz hn hY hM hHw
    (G.nonempty_generator A₁ hc₁) hc G.sphere_surgery A.exists_isNearlySymmetric
    A.meetsEveryRegion (A.w_mem (0 : Fin 1)) A.disjoint_closure
  exact ⟨H₁, H₂, ι, hc₁, U₁, U₂, _, hc, ⟨g, hg, rfl⟩, hK, hadm, r, hr,
    fun i => Set.ext fun x => hlab x i⟩

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
