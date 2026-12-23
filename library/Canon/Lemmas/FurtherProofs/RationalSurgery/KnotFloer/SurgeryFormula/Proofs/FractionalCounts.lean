/-
The counts of one level for a fractional system at regular data.
-/
import Canon.Lemmas.Manifold3.SurgeryRationalHomologySphere
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.DiagramPeriodic
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalDiagram
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TranslateCounts

/-!
# The counts of one level for a fractional curve

Let the strands of a curve of slope `N / q` be off the radius of the longitude at the heights
`|r| ≤ 1 / 4`.  The family then lies beside the translates and misses the segment between the
basepoints, so discs without an edge on the cores have one multiplicity at both, and where the
periodic domains of the diagrams of the surgery and of the knot vanish the selected classes are
rigid.  So at regular data the counts of the classes of a level have the properties that the map
of the level needs as soon as the discs of the family and the cores have one multiplicity at the
basepoints and those of index one are finitely many, and the second vertex is a cycle.

## Main results

* `KnotFloer.SurgeryFormula.IsFractionalSystem.isTranslateTriple`.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.periodic_null`: in a rational homology sphere.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.hasCounts_of_regular`: the counts.
-/

open scoped Manifold ContDiff Topology Real ENNReal NNReal
open Set Function Filter Metric HeegaardFloer Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
  FurtherProofs.RationalSurgery.FloerAnalysis.Diag

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsFractionalSystem

open FurtherProofs.RationalSurgery

variable {t₀ : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {F : WindingFrame S (t₀ + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ}
  {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S}

/-- The periodic domains of the diagram of a surgery with `N ≠ 0` on a knot in a simply connected
manifold that avoid a basepoint vanish. -/
theorem periodic_null {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [SimplyConnectedSpace Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
    {φ : Fin t₀ → E3 → Y}
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}
    {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (D : IsFractionalSystem T φ (level C ∘ Φ) F a₀ δ₀ σ q N ε b η L γ)
    (h : SurfaceCollar oY T φ oX C) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t₀ + 1) (tunnelExterior T φ))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) (hN : N ≠ 0)
    (hM : IsOrientedDehnSurgery oY T (fun _ => N) (fun _ => (q : ℤ)) oM) (hz : T.IsZeroFramed)
    {u : S} (hu : u ∉ circleSet F.lower ∪ circleSet (fractionalFamily F γ) ∪ circleSet F.core)
    (f : S → ℤ) (hf : IsPeriodicDomain univ (circleSet F.lower)
      (circleSet (fractionalFamily F γ)) (range fun _ : Fin 1 => u) f) :
    ∀ v ∉ circleSet F.lower ∪ circleSet (fractionalFamily F γ), f v = 0 := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  exact fun v hv => (D.isDiagramOf_triple h hφ hH hoS hΦ hM hu).eq_zero_of_forall_isNull rfl
    (isNull_of_isRationalHomologySphere (hM.isRationalHomologySphere hz hN)) hf v hv

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {φ : Fin t₀ → E3 → Y} {ι : S → Y}
  (D : IsFractionalSystem T φ ι F a₀ δ₀ σ q N ε b η L γ)
  (hfree : ∀ j (r : ℝ), |r| ≤ 1 / 4 → F.s₀ ≠ L j r)

include D hfree

omit [RiemannSurface S] [Nonempty S] in
/-- The basepoint `w` is off the three families. -/
theorem wPoint_notMem :
    F.wPoint ∉ circleSet F.lower ∪ circleSet (fractionalFamily F γ) ∪ circleSet F.core :=
  D.point_notMem (by norm_num) (by norm_num) fun j => hfree j _ (by norm_num)

/-- The triple about the basepoint `w`. -/
@[reducible] def wTriple : MultiDiagram 3 :=
  D.triple F.wPoint (D.wPoint_notMem hfree)

/-- **The triple lies beside the translates.** -/
theorem isTranslateTriple :
    WindingFrame.IsTranslateTriple (D.wTriple hfree) F (1 / 4, 0) where
  lower := rfl
  core := rfl
  translate _ hj s := (fractionalFamily_exp (S := S) (F := F) γ hj s).trans
    (by rw [WindingFrame.wave_quarter])
  small := by norm_num
  ne h := by norm_num [Prod.ext_iff] at h
  band_only _ hj _ u hp hu := D.curve.band_ne D.strands D.frame D.injective D.gap D.slots hj hp u
    ((congrFun (fractionalFamily_self γ) u).symm.trans hu).symm
  segment _ hy := D.segment_notMem hy fun j => hfree j _ hy

variable (Δ : MultiAnalyticData (D.wTriple hfree))
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin 3 → Fin 3 → ℝ → ∀ x : SymmetricProductSpace S (t₀ + 1),
    TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x}
  (hJ01 : Δ.IsRegularPath p 0 1 (by decide) (J 0 1))
  (hJ12 : Δ.IsRegularPath p 1 2 (by decide) (J 1 2))
  (hJ02 : Δ.IsRegularPath p 0 2 (by decide) (J 0 2))
  (hfred : ∀ T', 1 ≤ T' → HasTriangleFredholm (range ∘ (D.wTriple hfree).curve 0)
    (range ∘ (D.wTriple hfree).curve 1)
    (range ∘ (D.wTriple hfree).curve 2)
    Δ.marked Δ.nearDiagonal Δ.metric (J 0 1) (J 1 2) (J 0 2) T' p)
  (hindex : ∀ T', 1 ≤ T' → HasTriangleFredholmIndex (range ∘ (D.wTriple hfree).curve 0)
    (range ∘ (D.wTriple hfree).curve 1)
    (range ∘ (D.wTriple hfree).curve 2)
    Δ.marked Δ.nearDiagonal Δ.metric (J 0 1) (J 1 2) (J 0 2) T' p)
  {Jt : ℂ → ∀ x : SymmetricProductSpace S (t₀ + 1),
    TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x}
  (hK : Δ.IsRegularFamily p J 0 1 2 Jt)
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin (D.wTriple hfree).d → ℂ) ∞
    (Fin (D.wTriple hfree).d → ℂ)
    fun x : SymmetricProductSpace (D.wTriple hfree).Surface
      (D.wTriple hfree).d =>
      TangentSpace 𝓘(ℝ, Fin (D.wTriple hfree).d → ℂ) x)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace (D.wTriple hfree).Surface (D.wTriple hfree).d → W}
  (he : ∀ i j, i ≠ j → IsStripTarget (E := Fin (D.wTriple hfree).d → ℂ)
    (torus (range ∘ (D.wTriple hfree).curve j))
    (torus (range ∘ (D.wTriple hfree).curve i)) e)
  (hcharts : (D.wTriple hfree).HasBoundedCharts 0 1 2 G e (J 0 1) (J 1 2)
    (J 0 2) Jt 1)
  (hnullY : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower)
    (circleSet (fractionalFamily F γ)) (range fun _ : Fin 1 => F.zPoint) f →
      ∀ u ∉ circleSet F.lower ∪ circleSet (fractionalFamily F γ), f u = 0)
  (hnullK : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.core)
    (range fun _ : Fin 1 => F.wPoint) f →
      ∀ u ∉ circleSet F.lower ∪ circleSet F.core, f u = 0)
  {Hb H : Fin (t₀ + 1) → ℝ → ℝ}
  (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
    (fun _ => id) F.map Hb H)
  (htheta : ∀ (y y' : ↥(torus (range ∘ fractionalFamily F γ) ∩ torus (range ∘ F.core)))
    (ψ : WhitneyClass (torus (range ∘ fractionalFamily F γ)) (torus (range ∘ F.core)) y.1 y'.1)
    (m k : ℤ),
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ fractionalFamily F γ) (range ∘ F.core)
      F.wPoint ψ m →
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ fractionalFamily F γ) (range ∘ F.core)
      F.zPoint ψ k → k = m)
  (hfin : ∀ y y' : ↥(torus (range ∘ fractionalFamily F γ) ∩ torus (range ∘ F.core)),
    Finite (MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk
      (range ∘ fractionalFamily F γ) (range ∘ F.core) (J 1 2) y.1 y'.1))
  {θ : ↥(torus (range ∘ fractionalFamily F γ) ∩ torus (range ∘ F.core))}
  (hcycle : minusDifferential (range ∘ fractionalFamily F γ) (range ∘ F.core)
    (fun _ : Fin 1 => F.wPoint) (J 1 2) (Finsupp.single θ 1) = 0)

include Δ hp hp' hJ01 hJ12 hJ02 hfred hindex hK he hcharts hnullY hnullK hW htheta hfin hcycle

/-- **The counts of one level.** -/
theorem hasCounts_of_regular (t : ℤ) :
    LevelTriangles.HasCounts (range ∘ F.lower) (range ∘ fractionalFamily F γ) (range ∘ F.core)
      F.wPoint F.zPoint (F.coreGrading Hb) t (J 0 1) (J 1 2) (J 0 2) Jt θ :=
  have : Subsingleton (Fin (D.wTriple hfree).k) := inferInstanceAs (Subsingleton (Fin 1))
  (D.isTranslateTriple hfree).hasCounts_of_regular (fun _ => rfl) ⟨0, one_pos⟩ Δ hp hp' hJ01 hJ12
    hJ02 hfred hindex hK G he hcharts hnullY hnullK hW htheta hfin hcycle t

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsFractionalSystem
