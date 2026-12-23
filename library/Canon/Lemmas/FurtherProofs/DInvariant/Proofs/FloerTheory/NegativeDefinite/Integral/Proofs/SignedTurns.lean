import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.GenericFamilies
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.MarkedData
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.Potentials
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Integral.Proofs.SignedStep

/-!
# The signed step at every basepoint of a pushed frame

The quadruples of a pushed frame differ in the basepoint alone, and their basepoints share a
region of the meridian and middle families.  So there are finitely many systems of orientations
for each basepoint, given before the paths, such that at generic paths and families with the
middle path near the complex structure and the first top a cycle modulo two at one basepoint,
each selection of triangles has, at every basepoint, a lift to an integral chain map for one of
them.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.count_eq_of_region`: counts of discs at two
  points of one region.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_signedStep_pushPoints`: the systems
  and the lifts.
-/

open Set Function Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Winding FloerAnalysis.BasepointChange

open FloerAnalysis.Degeneration (Gen)

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

/-- The discs are counted alike at two points of one region. -/
theorem count_eq_of_region {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} {α β : Fin d → Circle → S} (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    {p p' : S} (hp : p' ∈ connectedComponentIn (offCurves (range ∘ α) (range ∘ β)) p)
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (x y : Gen α β) (n : ℤ) :
    DiscLevels.count α β p' J x y n = DiscLevels.count α β p J x y n := by
  have h₀ : p ∈ offCurves (range ∘ α) (range ∘ β) := connectedComponentIn_nonempty_iff.1 ⟨p', hp⟩
  have h₁ : p' ∈ offCurves (range ∘ α) (range ∘ β) := connectedComponentIn_subset _ _ hp
  have hiff : ∀ (φ : Degeneration.Cls α β x y) (k : ℤ),
      IsClassMultiplicity (range ∘ α) (range ∘ β) p' φ k ↔
        IsClassMultiplicity (range ∘ α) (range ∘ β) p φ k := fun φ k => by
    obtain ⟨f, hf⟩ := exists_isDomain φ
    rw [hf p' h₁ k, hf p h₀ k, hf.eq_of_mem_connectedComponentIn
      (fun i => (isCompact_range (hα.continuous i)).isClosed)
      (fun i => (isCompact_range (hβ.continuous i)).isClosed) h₀ hp]
  show levelCount _ _ _ _ _ _ _ _ = levelCount _ _ _ _ _ _ _ _
  simp only [levelCount]
  congr 2
  funext φ
  exact propext (and_congr_right fun _ => forall_congr' fun k => iff_congr (hiff φ k) Iff.rfl)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {a : ℕ} {w : ℝ} {h : IsPush F a w} {ha : 0 < a} {k : ℕ}
  {hk : k ≤ a} {Q K' : Set S} {circ : S → Fin (t + 1)} {lo up : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1} {hs : (h.frame ha hk).IsSmall Q K' circ lo up ch q hε hε'}
  {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hc : ∀ l, l ≠ 0 → IsPreconnected (circleSet ((h.frame ha hk).families hε hε' l))ᶜ}

/-- **The signed step at every basepoint.** -/
theorem exists_signedStep_pushPoints (hε20 : ε < 1 / 20) (hεw : 4 * ε ≤ w)
    (hall : ∀ i (hi : i ≤ a), (h.frame ha hi).IsSmall Q K' circ lo up ch q hε hε')
    (Δ : MultiAnalyticData ((h.frame ha hk).quadruple hs hS hc))
    (hmarked : ∀ i ≤ a, pushPoint F w a i ∈ Δ.marked) :
    ∃ V ∈ 𝓝 (complexStructurePath (d := ((h.frame ha hk).quadruple hs hS hc).d)
        (SymmetricProductSpace ((h.frame ha hk).quadruple hs hS hc).Surface
          ((h.frame ha hk).quadruple hs hS hc).d)),
    ∃ (o₁ : Fin (a + 1) → (Fin t → ℤˣ) → CoherentOrientation
        {J : ((h.frame ha hk).quadruple hs hS hc).PathOn |
          (Δ.pairData 0 1 (by decide)).IsPath J}
        (torus (range ∘ ((h.frame ha hk).quadruple hs hS hc).curve 0))
        (torus (range ∘ ((h.frame ha hk).quadruple hs hS hc).curve 1)))
      (o₂ : Fin (a + 1) → (Fin t → ℤˣ) → CoherentOrientation
        {J : ((h.frame ha hk).quadruple hs hS hc).PathOn |
          (Δ.pairData 0 2 (by decide)).IsPath J}
        (torus (range ∘ ((h.frame ha hk).quadruple hs hS hc).curve 0))
        (torus (range ∘ ((h.frame ha hk).quadruple hs hS hc).curve 2))),
      Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun L _ =>
        J 1 2 ∈ V →
        (∀ y (n : ℤ), DiscLevels.count (((h.frame ha hk).quadruple hs hS hc).curve 1)
          (((h.frame ha hk).quadruple hs hS hc).curve 2) (h.frame ha hk).base (J 1 2)
          (hs.topFirst hS hc) y n = 0) →
        ∀ i : Fin (a + 1),
          MinusTriangle.LevelEnds (((h.frame ha hk).quadruple hs hS hc).curve 0)
            (((h.frame ha hk).quadruple hs hS hc).curve 1)
            (((h.frame ha hk).quadruple hs hS hc).curve 2) (pushPoint (S := S) F w a i)
            (J 0 1) (J 1 2) (J 0 2) (L 0 1 2) →
          ∃ s, HasSignedSelections ((h.frame ha hk).quadruple hs hS hc)
            (pushPoint (S := S) F w a i) (hs.topFirst hS hc) (o₁ i s) (o₂ i s) (J 0 1) (J 0 2)
            (L 0 1 2) := by
  have hi : ∀ i : Fin (a + 1), (i : ℕ) ≤ a := fun i => Nat.lt_succ_iff.1 i.2
  choose V hV o₁ o₂ hX using fun i : Fin (a + 1) =>
    exists_signedStep_topFirst (hall i (hi i)) hε20 hS hc
      (pushData (hi := hi i) Δ (hall i (hi i)) (hmarked i (hi i)))
  refine ⟨⋂ i, V i, Filter.iInter_mem.2 hV, o₁, o₂, ?_⟩
  obtain ⟨P, hP, hQ⟩ := holdsForGenericPaths_families_forall (Δ := Δ) fun i => hX i
  refine ⟨P, hP, fun J hJ => ?_⟩
  obtain ⟨G, hG, hK⟩ := hQ J hJ
  refine ⟨G, hG, fun L L' hL hL' hJV hcyc i hends => ?_⟩
  refine hK L L' hL hL' i (mem_iInter.1 hJV i) (fun y n => ?_) hends
  exact (count_eq_of_region (Diag.isCurveFamily_of_isSmoothEmbedding
      (((h.frame ha hk).quadruple hs hS hc).curve_isSmoothEmbedding 1)
      (((h.frame ha hk).quadruple hs hS hc).curve_disjoint 1))
    (Diag.isCurveFamily_of_isSmoothEmbedding
      (((h.frame ha hk).quadruple hs hS hc).curve_isSmoothEmbedding 2)
      (((h.frame ha hk).quadruple hs hS hc).curve_disjoint 2))
    (pushPoint_mem_middle_region h ha hk hε hε' hεw hk (hi i)) (hs.topFirst hS hc) y n).trans
    (hcyc y n)

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
