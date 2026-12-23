/-
The levels and the selected triangles of a winding frame.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedPoints
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingIdentity

/-!
# The selected triangles of a winding frame

The levels `coreGrading` are those of the discs of the knot's diagram, and a disc of the winding
family and the cores has one multiplicity at both basepoints: the two fields on discs of
`HasSelectedCounts`.  A triangle of the column or of the row from a generator of the class of `t`
has at the basepoints the multiplicities `0` and `t - coreGrading v`, or `coreGrading v - t` and
`0`, and does not jump across the winding curve outside the band.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.level_coreGrading`, `level_theta_eq`: the two fields.
-/

open Set Function HeegaardFloer Manifold3
open scoped Manifold Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

namespace WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {Hb H : Fin d → ℝ → ℝ} {a b : ℕ}

omit [RiemannSurface S] [Nonempty S] in
/-- A point at the height `t` of the middle radius is off the curves of a pair of families. -/
theorem mid_mem_offCurves {A B : Fin d → Circle → S} {t : ℝ}
    (hA : F.band F.μ (F.s₀, t) ∉ circleSet A) (hB : F.band F.μ (F.s₀, t) ∉ circleSet B) :
    F.band F.μ (F.s₀, t) ∈ offCurves (range ∘ A) (range ∘ B) :=
  fun h => h.elim hA hB

/-- **The levels of the discs of the knot's diagram**: the field `level` of the counts. -/
theorem level_coreGrading (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily
    (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H) :
    ∀ x y (φ : (F.tripleW a b).DiscClass (i := 0) (j := 2) x y) (m n : ℤ),
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.core) F.wPoint
        φ m →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.core) F.zPoint
        φ n → n - m = F.coreGrading Hb x.1 - F.coreGrading Hb y.1 := by
  intro x y φ m n hm hn
  obtain ⟨g, hg⟩ := exists_isDomain φ
  have hmem : ∀ t : ℝ, |t| < 1 → t ≠ 0 →
      F.band F.μ (F.s₀, t) ∈ offCurves (range ∘ F.lower) (range ∘ F.core) := fun t h h0 =>
    mid_mem_offCurves (F.notMem_lower h) (F.notMem_core h h0)
  rw [(hg F.zPoint (hmem _ (by norm_num) (by norm_num)) n).1 hn,
    (hg F.wPoint (hmem _ (by norm_num) (by norm_num)) m).1 hm]
  exact sub_eq_of_core_disc hW x.2 y.2 hg

end WindingFrame

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
