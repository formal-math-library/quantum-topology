import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.HomotopicRealisation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.KernelDomains
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.Slides
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.BP.Proofs.ArcPlacedMoves

/-!
# The diagram of the slid system

Isotopies and slides of the upper circles keep their discs in the upper handlebody, so a system
joined to the upper one gives a diagram of the same manifold.  So every realised pair of systems
gives one whose periodic domains have a basis with boundary coefficients the identity matrix on
some of the upper circles (Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants:
properties and applications*, Section 10).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_disc_of_systemsJoined`: joined
  systems bound together.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_isRealisedBy_of_systemsJoined`:
  the diagram.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_adaptedRealisation`: the diagram
  with a basis of periodic domains. -/

open scoped Manifold ContDiff

open Set Function Metric HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerTheory.GradingAgreement FurtherProofs.DInvariant.FloerTheory.GradingAgreement Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {g : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [CompactSpace S] {a b b' : Fin g → Circle → S} {z : S} {ε : ℝ}
  {D : AnalyticDiagram o}

omit [CompactSpace S] in
include o in
/-- **Joined systems bound together**: when the surface lies in a set and the circles of a system
bound discs in it, so do those of every system joined to it. -/
theorem exists_disc_of_systemsJoined {ι : S → Y} (hι : Topology.IsEmbedding ι)
    {T : Set Y} (hT : ∀ x, ι x ∈ T) (hj : MOV.SystemsJoined {z} b b')
    (h : ∀ i, ∃ F : C(closedBall (0 : ℂ) 1, Y), range F ⊆ T ∧
      ∀ (w : closedBall (0 : ℂ) 1) (u : Circle), (w : ℂ) = u → F w = ι (b i u)) :
    ∀ j, ∃ F : C(closedBall (0 : ℂ) 1, Y), range F ⊆ T ∧
      ∀ (w : closedBall (0 : ℂ) 1) (u : Circle), (w : ℂ) = u → F w = ι (b' j u) := by
  let M : Canon.ClosedOrientedManifold 3 := { carrier := Y, orientation := o.toOther }
  induction hj with
  | refl => exact h
  | tail _ hs ih =>
    have := HeegaardFloer.SmoothEmbedding.isManifold_real S
    obtain ⟨h₁, h₂, hiso | hsl⟩ := hs
    · exact MOV.exists_disc_of_isSmoothCircleIsotopy hι (fun x _ => hT x)
        (fun i => (h₁.isSmoothEmbedding i).isEmbedding)
        (fun i => (h₂.isSmoothEmbedding i).isEmbedding.continuous) hiso ih
    · obtain ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hd, -, hdis, hbd⟩ := hsl
      have key := (BP.discs_and_shadows_of_handleslide (M := M) (e := ι) (A := T)
        isClosed_empty hι hT (fun i => (h₁.isSmoothEmbedding i).isEmbedding)
        (fun i => (h₂.isSmoothEmbedding i).isEmbedding.continuous)
        ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hd, by simp, hdis, hbd⟩
        (by simpa using ih)).1
      simpa using key

omit [CompactSpace S] in
/-- **Joined systems present one manifold.** -/
theorem exists_isRealisedBy_of_systemsJoined (hg : 0 < g) (hD : IsRealisedBy a b z ε D)
    (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z) (hb' : IsAttachingFamily b' z)
    (hab : IsTransversePair a b') (hj : MOV.SystemsJoined {z} b b') :
    ∃ D' : AnalyticDiagram o, IsRealisedBy a b' z ε D' := by
  exact exists_isRealisedBy_of_bounds hg hD ha hb' hab fun ι hι T hT hd =>
    exists_disc_of_systemsJoined (o := o) hι hT hj fun i =>
      hd i (hb.1 i).isEmbedding.continuous

/-- **The adapted diagram.**  A realised pair of systems is joined, by moves of the second, to a
pair realised in the same oriented manifold whose periodic domains have a basis with the jumps of
the identity matrix along some circles of the second. -/
theorem exists_adaptedRealisation (hg : 0 < g) (hD : IsRealisedBy a b z ε D)
    (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z) :
    ∃ (k : ℕ) (idx : Fin k ↪ Fin g) (b' : Fin g → Circle → S) (P : Fin k → S → ℤ)
      (D' : AnalyticDiagram o), IsAttachingFamily b' z ∧ MOV.SystemsJoined {z} b b' ∧
      IsTransversePair a b' ∧ IsRealisedBy a b' z ε D' ∧
      (∀ i p, intersectionMatrix a b' i (idx p) = 0) ∧
      (∀ v, Matrix.mulVec (intersectionMatrix a b') v = 0 → ∀ j, j ∉ range idx → v j = 0) ∧
      (∀ q, IsPeriodicDomain univ (circleSet a) (circleSet b') {z} (P q)) ∧
      (∀ p q θ, b' (idx p) (Circle.exp θ) ∉ circleSet a →
        HasJump (P q) (b' (idx p)) θ (if p = q then 1 else 0)) ∧
      ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet a) (circleSet b') {z} f →
        ∃ c : Fin k → ℤ, ∀ x ∉ circleSet a ∪ circleSet b', f x = ∑ q, c q * P q x := by
  have hS : _root_.Surface.IsOfType S g 0 0 := by
    obtain ⟨hgen, e, -⟩ := id hD
    exact hgen ▸ (isOfType_surface D).of_homeomorph e.toHomeomorph.symm
  obtain ⟨k, idx, b', hb', hj, hab, hcol, hker⟩ := exists_adaptedSystem hS ha hb
  obtain ⟨P, hP, hPj, hspan⟩ := exists_periodicBasis hS ha hb' hab idx hcol hker
  obtain ⟨D', hD'⟩ := exists_isRealisedBy_of_systemsJoined hg hD ha hb hb' hab hj
  exact ⟨k, idx, b', P, D', hb', hj, hab, hD', hcol, hker, hP, hPj, hspan⟩

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing
