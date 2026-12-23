/-
The chart of a dual framed local system.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.CornerSystems
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.Spec

/-!
# The coordinates of the involution

The dual of a framed local system has at the corners of every triangle and of every quadrilateral
the dual flags.  So its coordinates are the vertex and edge functions of the dual flags of those of
the system itself.

## Main statements

* `GarsideBaxter.DonaldsonThomas.isDualFlag_sideQuad`: the quadrilateral of a dual system.
* `GarsideBaxter.DonaldsonThomas.hasInnerCoordinates_dual_iff`: the chart of a dual system.
-/

open Surface FockGoncharov
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}
  {L L' : FramedLocalSystem K m P} {G G' : F → Fin 3 → Flag K m}

/-- The four flags of a glued side of a dual system are dual to those of the system. -/
theorem isDualFlag_sideQuad (h : IsDualSystem L L') (hd : ∀ f i, IsDualFlag (G f i) (G' f i))
    (q q' : F × Fin 3) (i : Fin 4) :
    IsDualFlag (sideQuad (T := T) L G q q' i) (sideQuad (T := T) L' G' q q' i) := by
  fin_cases i
  · exact hd _ _
  · show IsDualFlag ((centreCrossing T L q q')⁻¹ • sideTriple G q' 2)
      ((centreCrossing T L' q q')⁻¹ • sideTriple G' q' 2)
    rw [centreCrossing_of_isDualSystem h, ← map_inv]
    exact (hd _ _).smul _
  · exact hd _ _
  · exact hd _ _

variable [CompactSpace M] [T2Space M] {y : Cluster.InnerVertex T.side m → K}

/-- **The chart of a dual system**: the functions of the dual flags of each triangle and of each
quadrilateral. -/
theorem hasInnerCoordinates_dual_iff (h : IsDualSystem L L')
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) :
    HasInnerCoordinates T L' y ↔
      (∀ f, ∀ S : Fin 3 → Flag K m, (∀ i, IsDualFlag (G f i) (S i)) →
        IsGenericTriple S ∧ ∀ w, faceValues T y f w = vertexCoordinate S w.1) ∧
      ∀ q q', T.IsMate q q' → ∀ Q : Fin 4 → Flag K m,
        (∀ i, IsDualFlag (sideQuad (T := T) L G q q' i) (Q i)) → ∀ a, 0 < a → a < m →
          sideValues T y q a = edgeCoordinate Q a := by
  choose G' hG' using fun f i => exists_isCornerFlag T L' f i triangleCentre
  have hd : ∀ f i, IsDualFlag (G f i) (G' f i) :=
    fun f i => isDualFlag_of_isDualSystem h (hG f i) (hG' f i)
  rw [hasInnerCoordinates_iff_edgeCoordinate hG']
  refine and_congr (forall_congr' fun f => ⟨fun hf S hS => ?_, fun hf => hf _ (hd f)⟩)
    (forall₂_congr fun q q' => forall_congr' fun _ =>
      ⟨fun he Q hQ => ?_, fun he => he _ (isDualFlag_sideQuad h hd q q')⟩)
  · rwa [show S = G' f from funext fun i => (hS i).unique (hd f i)]
  · rwa [show Q = sideQuad (T := T) L' G' q q' from
      funext fun i => (hQ i).unique (isDualFlag_sideQuad h hd q q' i)]

end GarsideBaxter.DonaldsonThomas
