/-
Instanton knot homology does not depend on the data, if it obeys the laws.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.KnotGenus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.KnotJoined
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.OddParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SameParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.KnotSpan
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Moves

/-!
# Instanton knot homology does not depend on the data

All closures of a knot with capped Seifert surfaces of one class on the exterior are joined by moves
to the closure of one Seifert map by an annulus: closures of one genus are joined, and the closure
by an annulus is joined to one of every genus.  In the 3-sphere all Seifert surfaces have one class.
So the summands of instanton knot homology are the same for all data.

## Main results

* `InstantonKnot.IsSeifertMap.joined`: the closures are joined.
* `InstantonKnot.hasSameSummands_ofKnotData`: the summands are the same for all data.
-/

open scoped Manifold ContDiff
open Set Sutured InstantonFloer.Admissible
open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior

noncomputable section

namespace FurtherProofs.InstantonKnot

section General

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [ConnectedSpace Z] {oZ : Manifold.Orientation (𝓡 3) Z}
  {K : Knot.Link (𝓡 3) Z 1}

/-- Closures of knot exteriors are connected, if the 3-manifold is. -/
theorem connectedSpace_knotClosure_of_connectedSpace (G : KnotClosure K oZ) : ConnectedSpace G.Y :=
  connectedSpace_of_isBalanced G.closure
    (PreferredClosure.isBalanced_of_isKnotExterior G.isKnotExterior G.closure)

attribute [local instance] connectedSpace_knotClosure_of_connectedSpace

variable [CompactSpace Z] {T : Knot.Tube K} {S : Set Z} {δ : ℝ} {θ : Z → ℂ}

/-- **All closures of a knot are joined** to the closure of a Seifert map by an annulus, if the odd
curve lies off the exterior and the capped Seifert surface has the class of the given one. -/
theorem IsSeifertMap.joined (h : IsSeifertMap T S δ θ oZ) {G : KnotClosure K oZ}
    (hG : ∀ G' : KnotClosure K oZ, G'.seifertSurface = S → SameSeifertClass G' G) {v : Set G.Y}
    (hv : MeetsOddly G.closure.fibreSurface v) (hd : Disjoint v (range G.closure.inclM)) :
    (Marked.ofClosure (seifertClosure h).closure (meetsOddly_oddCircle h.preservesOrientation
        (preserves_seifertClosure h)) (InstantonKnot.isCircleMap_cappedDual _)).Joined
        (.ofClosure G.closure hv (InstantonKnot.isCircleMap_cappedDual G)) ∧
      (Marked.ofClosure (seifertClosure h).closure (meetsOddly_oddCircle h.preservesOrientation
        (preserves_seifertClosure h)) isCircleMap_neg_one).Joined
        (.ofClosure G.closure hv isCircleMap_neg_one) := by
  have : Fact (∃ F, Knot.IsSeifertSurface K F) := ⟨S, h.isSeifertSurface⟩
  have hT := h.preservesOrientation
  have hY := preserves_seifertClosure h
  obtain ⟨n, L, rfl⟩ := hv.1.exists_link
  -- the curves have one parity
  have hp (μ : Shell T ≃ₜ G.M) (hμ : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ μ) :
      MeetSurfacesWithSameParity (𝓡∂ 3) (𝓡 3) (𝓡 3) (seifertClosure h).closure.inclM
        (range (oddCircle T)) (G.closure.inclM ∘ μ) L.carrier :=
    meetSurfacesWithSameParity_oddCircle hT hY L
      ((contMDiffOn_inclM_interior G.closure).comp hμ.contMDiffOn fun x hx =>
        (Brouwer.image_interior_of_homeomorph (𝓡∂ 3) (𝓡∂ 3) μ).subset ⟨x, hx, rfl⟩)
        fun x _ hx => disjoint_left.1 hd hx ⟨μ x, rfl⟩
  have h1 := GaugeAnalysis.PreferredClosure.genus_eq_genusT_add_one G
  rcases Nat.eq_zero_or_pos G.closure.genusT with h2 | h2
  · exact joined_of_knotClosure (hG _ rfl) (by
      rw [h1, h2, genus_seifertClosure]
      norm_num) _ hv hp
  · have : ConnectedSpace (Closed T) :=
      connectedSpace_knotClosure_of_connectedSpace (seifertClosure h)
    obtain ⟨Y, _, _, _, _, _, _, o, C, w, hw, h3, h4, h5, h6, h7⟩ := exists_isTorusSum hT hY
      (meetsOddly_oddCircle hT hY) (inr_mem_range_oddCircle_iff T) h2 h.pos h.le_one
    obtain ⟨κ, hκ, h8, h9⟩ := h7 h
    let G' : KnotClosure K oZ :=
      { M := Shell T
        orientationM := shellOrientation T oZ
        sutures := meridianSutures T oZ hT
        inclusion := Shell.val
        Y := Y
        orientation := o
        closure := C
        seifertSurface := S
        cappedDual := κ
        isKnotExterior := isKnotExterior_meridianSutures hT
        genus_pos := by rw [h3]; positivity
        hasNonseparatingCurve := h4
        isSeifertCapping := h8
        eq_empty := fun hF => absurd h.isSeifertSurface (hF S) }
    obtain ⟨h10, h11⟩ := joined_of_knotClosure (hG G' rfl) (h3.trans h1.symm) hw hv fun μ hμ =>
      meetSurfacesWithSameParity_congr (meetsOddly_oddCircle hT hY).1 hw.1 (hp μ hμ) fun x _ => h5 x
    exact ⟨(Relation.EqvGen.rel _ _ (.inr (.inr h9))).trans _ _ _ h10,
      (Relation.EqvGen.rel _ _ (.inr (.inr h6))).trans _ _ _ h11⟩

end General

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The summands of instanton knot homology are the same for all data**, graded by the capped
Seifert surface and with the trivial grading. -/
theorem hasSameSummands_ofKnotData (L : Laws) (D D' : KnotData K) :
    (Marked.ofKnotData D).HasSameSummands (.ofKnotData D') L ∧
      (Marked.ofKnotData D).ungraded.HasSameSummands (Marked.ofKnotData D').ungraded L := by
  have := isConnected_iff_connectedSpace.1 (isConnected_sphere (Module.lt_rank_of_lt_finrank
    (by simp)) (0 : EuclideanSpace ℝ (Fin 4)) zero_le_one)
  obtain ⟨T, F, δ, θ, h⟩ := exists_isSeifertMap K
  obtain ⟨h1, h2⟩ := h.joined (fun G _ => sameSeifertClass_sphere G D.geometry) D.meetsOddly
    D.disjoint_inclM
  obtain ⟨h3, h4⟩ := h.joined (fun G _ => sameSeifertClass_sphere G D'.geometry) D'.meetsOddly
    D'.disjoint_inclM
  exact ⟨Marked.Joined.hasSameSummands L (h1.symm.trans _ _ _ h3),
    Marked.Joined.hasSameSummands L (h2.symm.trans _ _ _ h4)⟩

end FurtherProofs.InstantonKnot
