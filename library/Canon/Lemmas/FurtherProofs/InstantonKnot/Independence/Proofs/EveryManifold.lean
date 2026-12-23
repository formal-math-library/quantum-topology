/-
Instanton knot homology in a closed connected 3-manifold does not depend on the data.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.JoinedClosures
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Proofs.KnotData

/-!
# Instanton knot homology in every 3-manifold

The knot lies in a closed connected oriented 3-manifold and need not bound a surface.  All closures
of its exterior, with odd curves off the exterior, are joined by moves to one closure by an annulus.
So the instanton knot homology is the same for all data, and its summands are the same for all data
with one Seifert surface.

## Main results

* `InstantonKnot.joined_annulusClosure`, `InstantonKnot.joined_knotData`: the closures are joined.
* `InstantonKnot.Laws.nonempty_knotHomology_equiv`: the groups are isomorphic.
* `InstantonKnot.Laws.nonempty_khi_equiv`: so are the summands.
-/

open scoped Manifold ContDiff
open Set Sutured
open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
  {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1}

/-- **Closures of a knot exterior**, with odd curves off the exterior, are joined to the closure by
an annulus. -/
theorem joined_annulusClosure {T : Knot.Tube K} (hT : T.PreservesOrientation oZ)
    {oY : Manifold.Orientation (𝓡 3) (Closed T)}
    (hY : (oZ.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl)
    [ConnectedSpace (Closed T)] {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} (C : (meridianSutures T oZ hT).Closure o)
    (hC : 0 < C.genus) (hC' : C.HasNonseparatingCurve) {w : Set Y}
    (hw : MeetsOddly C.fibreSurface w) (hd : Disjoint w (range C.inclM)) :
    (Marked.ofClosure C hw isCircleMap_neg_one).Joined
      (.ofClosure (annulusClosure hT hY) (meetsOddly_oddCircle hT hY) isCircleMap_neg_one) := by
  have hγ := PreferredClosure.isBalanced_of_isKnotExterior (isKnotExterior_meridianSutures hT) C
  have : Nonempty (Shell T) := (isConnected_rPlus hT).nonempty.to_type
  obtain ⟨n, L, rfl⟩ := hw.1.exists_link
  have h1 := meetSurfacesWithSameParity_oddCircle hT hY L (contMDiffOn_inclM_interior C)
    fun x _ h => disjoint_left.1 hd h ⟨x, rfl⟩
  have h2 := genus_annulusClosure hT hY
  obtain h3 | h3 := (Int.add_one_le_iff.2 hC).eq_or_lt
  · exact (joined_of_genus_eq hγ (h2.trans (by omega)) (by omega) (meetsOddly_oddCircle hT hY) hw
      h1).symm
  · obtain ⟨Y', _, _, _, _, _, _, o', C', v, hv, h4, h5, h6, h7, -⟩ := exists_isTorusSum hT hY
      (meetsOddly_oddCircle hT hY) (inr_mem_range_oddCircle_iff T) one_pos one_pos le_rfl
    exact (joined_closures hγ C' C (by omega) h5 (by omega) hC' hv hw
      (meetSurfacesWithSameParity_congr (meetsOddly_oddCircle hT hY).1 hv.1 h1
        fun x _ => h6 x)).symm.trans _ _ _ (.symm _ _ (.rel _ _ (.inr (.inr h7))))

attribute [local instance] connectedSpace_knotClosure_of_connectedSpace

/-- **The closures of all data are joined**, with the trivial grading. -/
theorem joined_knotData (D D' : KnotData K oZ) :
    (Marked.ofClosure D.geometry.closure D.meetsOddly isCircleMap_neg_one).Joined
      (.ofClosure D'.geometry.closure D'.meetsOddly isCircleMap_neg_one) := by
  obtain ⟨T, hT⟩ := K.exists_tube_of_compactSpace oZ
  obtain ⟨oY, hY⟩ := exists_orientation T oZ
  have := connectedSpace_of_isBalanced (annulusClosure hT hY)
    (PreferredClosure.isBalanced_of_isKnotExterior (isKnotExterior_meridianSutures hT)
      (annulusClosure hT hY))
  have key (D : KnotData K oZ) :
      (Marked.ofClosure D.geometry.closure D.meetsOddly isCircleMap_neg_one).Joined
        (.ofClosure (annulusClosure hT hY) (meetsOddly_oddCircle hT hY) isCircleMap_neg_one) := by
    obtain ⟨μ, e, -, hμ, -⟩ :=
      exists_isSuturedDiffeo (isKnotExterior_meridianSutures hT) D.geometry.isKnotExterior
    have h1 := hμ.isSuturedHomeomorph
    have h2 := h1.genus_closure hμ.contMDiff hμ.preserves D.geometry.closure
    refine (congrArg (fun g => Marked.Joined { Marked.ofClosure D.geometry.closure D.meetsOddly
      isCircleMap_neg_one with genus := g } _) h2).mp (joined_annulusClosure hT hY
        (h1.closure hμ.contMDiff hμ.preserves D.geometry.closure) (h2.symm ▸ D.geometry.genus_pos)
          (h1.hasNonseparatingCurve_closure hμ.contMDiff hμ.preserves _
            D.geometry.hasNonseparatingCurve) D.meetsOddly
              (D.disjoint_inclM.mono_right (range_comp_subset_range μ D.geometry.closure.inclM)))
  exact (key D).trans _ _ _ (key D').symm

/-- **Instanton knot homology does not depend on the data**, for knots in a closed connected
oriented 3-manifold. -/
theorem Laws.nonempty_knotHomology_equiv (hL : Laws) (D D' : KnotData K oZ) :
    Nonempty (↥D.knotHomology ≃ₗ[ℂ] ↥D'.knotHomology) := by
  rw [D.knotHomology_eq, D'.knotHomology_eq]
  exact nonempty_suturedHomology_equiv (C := D.geometry.closure) (C' := D'.geometry.closure) _ _
    (Marked.Joined.hasSameSummands hL (joined_knotData D D')) _ _

/-- **The summands of instanton knot homology do not depend on the data** but for the Seifert
surface, for knots in a closed connected oriented 3-manifold. -/
theorem Laws.nonempty_khi_equiv (hL : Laws) {D D' : KnotData K oZ}
    (h : D.geometry.seifertSurface = D'.geometry.seifertSurface) (i : ℤ) :
    Nonempty (↥(D.khi i) ≃ₗ[ℂ] ↥(D'.khi i)) := by
  refine nonempty_khi_equiv_of_closure (Marked.Joined.hasSameSummands hL ?_) i
  by_cases hK : ∃ F, Knot.IsSeifertSurface K F
  · have : Fact (∃ F, Knot.IsSeifertSurface K F) := ⟨hK⟩
    obtain ⟨-, -, -, ⟨⟨-, hF⟩, -⟩, -⟩ := D.geometry.isSeifertCapping
    obtain ⟨T, δ, θ, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      Supplements.SeifertMap.exists_seifertMap oZ hF
    have h0 : IsSeifertMap T _ δ θ oZ := ⟨h1, hF, h2, h3, h4, h5, h6, h7, h8⟩
    exact (h0.joined (fun _ => sameSeifertClass_of_seifertSurface_eq) D.meetsOddly
      D.disjoint_inclM).1.symm.trans _ _ _ (h0.joined
        (fun _ hG => sameSeifertClass_of_seifertSurface_eq (hG.trans h)) D'.meetsOddly
          D'.disjoint_inclM).1
  · have key (D : KnotData K oZ) : Marked.ofClosure D.geometry.closure D.meetsOddly
        (isCircleMap_cappedDual D.geometry) =
          .ofClosure D.geometry.closure D.meetsOddly isCircleMap_neg_one := by
      have h1 := funext (D.geometry.eq_empty (not_exists.1 hK)).2
      simp only [Marked.ofClosure, h1]
    rw [key D, key D']
    exact joined_knotData D D'

end FurtherProofs.InstantonKnot
