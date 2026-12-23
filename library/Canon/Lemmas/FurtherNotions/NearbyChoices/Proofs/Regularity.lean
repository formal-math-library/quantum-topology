/-
Transversality of the discs of low index of a choice, read on the marked surface.
-/
import Canon.FloerAnalysis.Naturality.SmallPerturbation
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.CarriedRegular
import Canon.Lemmas.FurtherTheory.PathOverInterval
import Canon.Lemmas.HeegaardFloer.Conjugation.RegularPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.AgreeingPaths

/-!
# Regular discs of choices

The discs of index at most one of a choice for an embedded diagram are cut out transversally when
the path on the marked surface is regular in low index.

## Main results

* `FurtherNotions.isLowRegular_congr`: regularity depends on the path over the unit interval.
* `FurtherNotions.hasRegularLowDiscs_of_markedPath`: the discs of the choice.
-/

open scoped Manifold ContDiff ENNReal
open Set Function HeegaardFloer FloerAnalysis FloerTheory.BorderedUniqueness
  FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality

noncomputable section

namespace FurtherNotions

/-- Regularity in low index depends on the path for the times of the unit interval only. -/
theorem isLowRegular_congr {D : PointedDiagram} {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set D.Generator}
    {J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (h : ∀ r ∈ Icc (0 : ℝ) 1, J r = J' r) (hreg : IsLowRegular p S J) : IsLowRegular p S J' :=
  fun x hx y hy φ μ hμ hμ1 u hu hne => HeegaardFloer.Conjugation.isRegularDisc_congr_path h
    (hreg x hx y hy φ μ hμ hμ1 u (FurtherTheory.moduliSpace_congr h _ _ _ _ φ ▸ hu) hne)

variable {X : BasedThreeManifold} {D E : AnalyticDiagram X.orientation}
  {h : D.Surface ≃ₜ E.Surface} {F : D.SymProduct → E.SymProduct} {s : X.SpinClass} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- **The discs of low index of a choice are cut out transversally** if the path on the marked
surface is regular in low index. -/
theorem hasRegularLowDiscs_of_markedPath (hd : 0 < D.genus + 1 - 1) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hA : AgreeUpToStructure D E h F) {K : E.StructurePath}
    (hK : IsNearlySymmetricPathFor SymmetricProductSpace.mk E.nearDiagonal E.metric K)
    (hlow : IsLowRegular (D := markedDiagram (AnalyticBridge.pointed D hd) (markedSurface hA)) p
      (markedGenerator (AnalyticBridge.pointed D hd) (markedSurface hA) '' D.spinGenerators s)
      (markedPath hA K)) :
    HasRegularLowDiscs (range ∘ E.lower) (range ∘ E.upper)
      (Subtype.val '' E.spinGenerators s) K := by
  have hd' : 0 < E.genus + 1 - 1 := hA.1.1 ▸ hd
  have hreg : IsLowRegular (D := AnalyticBridge.pointed E hd') p (E.spinGenerators s) K := by
    obtain ⟨e, he⟩ := exists_equiv_spinGenerators s hA.1
    obtain ⟨π, ρ, hπ, hρ⟩ := exists_equiv_circles hA.1
    obtain ⟨g, lb, ub, S', inc, lo, up, bp, isD, sph, ma, nd, me, ex, mr, bm, dc⟩ := E
    obtain rfl : g = D.genus := hA.1.1
    have hT : torus (range ∘ lo) = torus (range ∘ fun i => h ∘ D.lower i) := torus_eq_of_perm hπ
    have hU : torus (range ∘ up) = torus (range ∘ fun i => h ∘ D.upper i) := torus_eq_of_perm hρ
    rintro ⟨x', hx₀⟩ hx' ⟨y', hy₀⟩ hy' φ μ hμ hμ1 u ⟨hac, hw, rfl, hol⟩ hne
    obtain ⟨x, hx⟩ := e.surjective ⟨⟨x', hx₀⟩, hx'⟩
    obtain ⟨y, hy⟩ := e.surjective ⟨⟨y', hy₀⟩, hy'⟩
    obtain rfl : (markedGenerator (AnalyticBridge.pointed D hd) (markedSurface hA) x.1).1 = x' :=
      map_eq_of_carries ((he x _).2 hx.symm)
    obtain rfl : (markedGenerator (AnalyticBridge.pointed D hd) (markedSurface hA) y.1).1 = y' :=
      map_eq_of_carries ((he y _).2 hy.symm)
    have hw' : IsWhitneyDisk (torus (range ∘ fun i => h ∘ D.lower i))
        (torus (range ∘ fun i => h ∘ D.upper i))
        (markedGenerator (AnalyticBridge.pointed D hd) (markedSurface hA) x.1).1
        (markedGenerator (AnalyticBridge.pointed D hd) (markedSurface hA) y.1).1 u := by
      rw [← hT, ← hU]
      exact hw
    have hπ' : ∀ k, (range ∘ fun i => h ∘ D.lower i) k = (range ∘ lo) (π.symm k) := fun k => by
      have := hπ (π.symm k)
      rw [π.apply_symm_apply] at this
      exact this.symm
    have hρ' : ∀ k, (range ∘ fun i => h ∘ D.upper i) k = (range ∘ up) (ρ.symm k) := fun k => by
      have := hρ (ρ.symm k)
      rw [ρ.apply_symm_apply] at this
      exact this.symm
    exact isRegularDisc_congr hT.symm hU.symm (hlow _ (mem_image_of_mem _ x.2) _
      (mem_image_of_mem _ y.2) (Quot.mk _ ⟨u, hw'⟩) μ (isMaslovIndex_of_perm hπ' hρ' hw hw' hμ)
      hμ1 u ⟨hac, hw', rfl, hol⟩ hne)
  exact hreg.hasRegularLowDiscs (A := AnalyticBridge.data E hd') hp hp' hK

end FurtherNotions
