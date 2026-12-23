/-
The bands of a cut tangle in one piece of a surface gluing.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.FurtherTheory.Disorientation.DisjointUnion
import Canon.Lemmas.Links2.Proofs.SurfaceGluing.CutMap
import Canon.Lemmas.Links2.Proofs.SurfaceGluing.Cuts
import Canon.Lemmas.Skein.Cut.Preimage
import Canon.Lemmas.Skein.Cut.WallCut
import Canon.Lemmas.Skein.TangleSummand
import Canon.Lemmas.Skein.Wall.CutFamily

/-!
# The bands of a cut tangle in one piece

The bands of a tangle which crosses the cuts of a surface gluing vertically and transversally are
cut into bands of tangles in the pieces.

## Main definitions and results

* `Published2.Links.SurfaceGluing.isSummand_sheet`: the pieces are summands of their disjoint union.
* `Published2.Links.SurfaceGluing.CrossesCuts`: bands which cross the cuts.
* `Published2.Links.SurfaceGluing.CrossesCuts.exists_isPieceOf`: the bands in one piece.
-/

noncomputable section

open Set Function Canon Skein FieldTheoryResults.RTDefect FurtherTheory.Disorientation
open scoped Manifold ContDiff Topology

namespace Published2.Links.SurfaceGluing

variable {S : MarkedSurface} (G : SurfaceGluing S)

/-- The orientation of the disjoint union of the pieces. -/
def sheetsOrientation : Manifold.Orientation (𝓡∂ 2) (Sheets G) :=
  sigmaOrientation fun k => Manifold.Orientation.ofOther (G.piece k).puncturedOrientation

variable {G} in
/-- The retraction of the disjoint union onto a piece, constant on the other pieces. -/
def retraction {k : Fin G.numPieces} (x₀ : (G.piece k).punctured) (z : Sheets G) :
    (G.piece k).punctured :=
  if h : z.1 = k then h ▸ z.2 else x₀

/-- The pieces are summands of their disjoint union. -/
theorem isSummand_sheet {k : Fin G.numPieces} (x₀ : (G.piece k).punctured) :
    Skein.IsSummand (Manifold.Orientation.ofOther (G.piece k).puncturedOrientation)
      (sheetsOrientation G) (sheet G k) (retraction x₀) where
  contMDiff := (isLocalDiffeomorph_sheet G k).contMDiff
  contMDiff_retraction := by
    rintro ⟨l, x⟩
    have h := isLocalDiffeomorph_sheet G l x
    have h1 : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun y => retraction x₀ (sheet G l y) := by
      by_cases hl : l = k
      · subst hl
        exact contMDiff_id.congr fun y => dif_pos rfl
      · exact (contMDiff_const (c := x₀)).congr fun y => dif_neg hl
    refine ContMDiffAt.congr_of_eventuallyEq ((h1 _).comp _ h.localInverse_contMDiffAt) ?_
    filter_upwards [h.localInverse_eventuallyEq_right] with z hz
    exact (congrArg (retraction x₀) hz).symm
  leftInverse x := dif_pos rfl
  isClopen_range := isClopen_range_sigmaMk
  preserves := preserves_sigmaMk
    (fun k => Manifold.Orientation.ofOther (G.piece k).puncturedOrientation) k
  boundary x hx := mem_boundary_sheet_iff.2 hx

variable {n m : ℕ}

/-- The bands `c`, `a` of a tangle cross the cuts vertically and transversally, at different heights
over one cut. -/
structure CrossesCuts (c : Fin n → ℝ × ℝ → S.punctured × ℝ) (a : Fin m → ℝ × ℝ → S.punctured × ℝ) :
    Prop where
  isTangleParam : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S.punctured) c a
  closed : ∀ d i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (c i p).1 ∈ cut G d →
    IsVerticalCrossing (𝓡∂ 2) (cut G d) (c i) p
  arcs : ∀ d j, ∀ p ∈ bandRect, (a j p).1 ∈ cut G d → IsVerticalCrossing (𝓡∂ 2) (cut G d) (a j) p
  heights : ∀ d, ∀ p ∈ bandSystemSet c a, ∀ q ∈ bandSystemSet c a, p.1 ∈ cut G d → q.1 ∈ cut G d →
    p.2 = q.2 → p = q

variable {G} {c : Fin n → ℝ × ℝ → S.punctured × ℝ} {a : Fin m → ℝ × ℝ → S.punctured × ℝ}

/-- The bands `c₁`, `a₁` of the piece `k` are what the cuts leave there of the bands `c`, `a`: they
are the bands of a tangle, each of them covers a closed band or a part of a band downstairs, and
together they are the preimage of the bands downstairs. -/
structure IsPieceOf (k : Fin G.numPieces) {n₁ m₁ : ℕ}
    (c₁ : Fin n₁ → ℝ × ℝ → (G.piece k).punctured × ℝ)
    (a₁ : Fin m₁ → ℝ × ℝ → (G.piece k).punctured × ℝ) (c : Fin n → ℝ × ℝ → S.punctured × ℝ)
    (a : Fin m → ℝ × ℝ → S.punctured × ℝ) : Prop where
  isTangleParam : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (G.piece k).punctured) c₁ a₁
  preimage : bandSystemSet c₁ a₁ = G.thickProj k ⁻¹' bandSystemSet c a
  closed : ∀ i₁, ∃ i, ∀ s t, |t| ≤ 1 → G.thickProj k (c₁ i₁ (s, t)) = c i (s, t)
  arcs : ∀ l, ∃ (b : ℝ × ℝ → S.punctured × ℝ) (u v : ℝ),
    ((∃ i, b = c i) ∨ ∃ j, b = a j ∧ 0 ≤ u ∧ v ≤ 1) ∧ u < v ∧
      ∀ p ∈ bandRect, G.thickProj k (a₁ l p) = b (u + p.1 * (v - u), p.2)

/-- **A tangle which crosses the cuts is cut into tangles of the pieces.** -/
theorem CrossesCuts.exists_isPieceOf (h : CrossesCuts G c a) (k : Fin G.numPieces) :
    ∃ (n₁ m₁ : ℕ) (c₁ : Fin n₁ → ℝ × ℝ → (G.piece k).punctured × ℝ)
      (a₁ : Fin m₁ → ℝ × ℝ → (G.piece k).punctured × ℝ), IsPieceOf k c₁ a₁ c a := by
  rcases isEmpty_or_nonempty (G.piece k).punctured with he | ⟨⟨x₀⟩⟩
  · have : IsEmpty ((G.piece k).punctured × ℝ) := Prod.isEmpty_left
    exact ⟨0, 0, _, _, TangleStack.isTangleParam_empty, Subsingleton.elim _ _, fun i => i.elim0,
      fun i => i.elim0⟩
  have hc := compl_offCut G
  have hx : ∀ {x}, x ∈ G.offCutᶜ → ∃ d, x ∈ cut G d := fun h => mem_iUnion.1 (hc ▸ h)
  obtain ⟨n', m', cl, al, hp, hset, hcl, hal, -⟩ := (isCutMap G).exists_isTangleParam_preimage
    h.isTangleParam
    (fun i p hp h' => by
      obtain ⟨d, hd⟩ := hx h'
      exact hc ▸ (isVerticalCrossing_iUnion_iff (isClosed_cut G) (disjoint_cut G) hd).2
        (h.closed d i p hp hd))
    (fun j p hp h' => by
      obtain ⟨d, hd⟩ := hx h'
      exact hc ▸ (isVerticalCrossing_iUnion_iff (isClosed_cut G) (disjoint_cut G) hd).2
        (h.arcs d j p hp hd))
    ((isCutMap G).apply_eq_of_component_heights h.isTangleParam fun p hp q hq hpx hqx e => by
      obtain ⟨d, hd⟩ := hx hpx
      refine h.heights d p hp q hq hd ?_
      rw [← connectedComponentIn_iUnion_eq_of_isPreconnected (isClosed_cut G) (disjoint_cut G)
        (isPreconnected_cut G) hd, ← hc, e]
      exact mem_connectedComponentIn hqx)
  have hs := isSummand_sheet G x₀
  obtain ⟨n₁, m₁, e, e', he, he', hm, hm', hsj, hsj'⟩ :=
    hp.1.exists_enumerations hs.isClopen_range_prodMap
  have hb : sheet G k ⁻¹' (𝓡∂ 2).boundary (Sheets G) = (𝓡∂ 2).boundary (G.piece k).punctured :=
    ext fun x => mem_boundary_sheet_iff
  refine ⟨n₁, m₁, _, _, hb ▸ hs.isTangleParam_corestrict hp he he' hm hm', ?_, fun i₁ => ?_,
    fun l => ?_⟩
  · rw [hs.bandSystemSet_corestrict hm hm' hsj hsj', hset]
    rfl
  · obtain ⟨i, hi⟩ := hcl (e i₁)
    refine ⟨i, fun s t ht => ?_⟩
    rw [← hi s t ht, ← hs.prodMap_retraction (hm i₁ (s, t))]
    rfl
  · obtain ⟨b, u, v, hb, huv, hbp⟩ := hal (e' l)
    refine ⟨b, u, v, hb, huv, fun p hp => ?_⟩
    rw [← hbp p hp, ← hs.prodMap_retraction (hm' l p hp)]
    rfl

end Published2.Links.SurfaceGluing
