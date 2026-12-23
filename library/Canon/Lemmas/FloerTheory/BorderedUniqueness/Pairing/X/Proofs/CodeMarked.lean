/-
The marked corners of the capped diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Picture.Cells
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Proofs.CodeCharts
import Canon.Lemmas.FloerTheory.DiagonalPiece.Corners
import Canon.Lemmas.Manifold3.CrossingChart

/-!
# The marked corners of the capped diagram

When the region of the base point consists of the old one with the marked cells, the corners in it
are the marked corners of the capped code.

## Main results

* `FloerTheory.BorderedUniqueness.cappedCharts_marked`: the marked corners.
-/

open scoped Manifold ContDiff Real
open Set Metric Topology Function BorderedFloer BorderedFloer.CodeGluing BorderedFloer.Gluing
  BorderedFloer.PointedMatchedCircle BorderedFloer.CurvePairing HeegaardFloer
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.DiagonalPiece (oldPoint IsMarkedCell marked)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M} {o : Manifold.Orientation (𝓡∂ 3) M}
  {H : AnalyticBorderedDiagram torusCircle} {γ : Fin 2 → Circle → H.Surface} {m : ℕ} {p₀ : Fin m}
  {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4} {low₀ : Fin m → Fin H.alphaCount ⊕ Fin 2}
  {up₀ : Fin m → Fin (H.alphaCount + 1)} {P₀ : Finset (Fin m × ZMod 4)} {pt₀ : Fin m → H.Surface}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {w₀ : H.Surface}
  {e : H.Surface → M} {Hα Hβ : Set M} {turn : ℝ → ℝ}
  {Κ : torusCircle.Surface × ℝ → M} {push : M → M}
  {a : Fin (H.alphaCount + 1) → Circle → M} {b : Fin (H.alphaCount + 1 + 1) → Circle → M}
  {l : Fin 2 → Circle → M} {cT : OpenPartialHomeomorph ((𝓡∂ 3).boundary M) ℂ}
  {cH : OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {N : Circle × ℝ → M}
  {cc : Fin (m + 8) → OpenPartialHomeomorph
    (sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N) ℂ}

/-- At the crossing of the loops only the corner `0` is in a marked cell. -/
theorem isMarkedCell_pointCell_extra (j : ZMod 4) :
    IsMarkedCell p₀ P₀ (pointCell (Sum.inr 0) j) ↔ j = 0 := by
  rw [show pointCell (Sum.inr 0) j = DiagonalPiece.cornerCell (DiagonalPiece.topCorner j).1
    (DiagonalPiece.topCorner j).2 from rfl, IsMarkedCell, (DiagonalPiece.cornerCell_topCorner j).1]
  exact or_iff_left_of_imp fun h =>
    by_contra fun hj => (DiagonalPiece.cornerCell_topCorner j).2 hj h.1

/-- The cell of a corner tells whether it is marked. -/
theorem mem_marked_piece {P : PicturePoint} (hP : P ≠ Sum.inr 1) (j : ZMod 4) :
    (piecePoint p₀ P, j) ∈ marked p₀ P₀ ↔ IsMarkedCell p₀ P₀ (pointCell P j) := by
  rcases P with q | i
  · exact DiagonalPiece.mem_marked_new q j
  · obtain rfl : i = 0 := by
      by_contra h
      exact hP (congrArg Sum.inr (by omega))
    rw [piecePoint_inr_zero, DiagonalPiece.mem_marked_extra, isMarkedCell_pointCell_extra]

/-- **The marked corners.** -/
theorem cappedCharts_marked (hK : IsCapping φ o e Hα Hβ turn Κ push a b l (c p₀) cT cH N)
    (hcc : IsCappedCharts φ e push p₀ c cT cH N cc)
    (h₀ : IsBorderedCodeAt univ H.alpha (fun j => H.beta (j.cast (add_comm _ _))) γ p₀ edge₀ low₀
      up₀ P₀ pt₀ c w₀) {R : Set M}
    (hold : ∀ x ∉ ((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪
        ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _))),
      (push (e x) ∈ R ↔ x ∈ region univ (((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪
        ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _)))) w₀))
    (hcell : ∀ d, ∀ x ∈ pictureCell d, (push (φ (pushOut x)) ∈ R ↔ IsMarkedCell p₀ P₀ d))
    (d : Fin (m + 8) × ZMod 4) :
    d ∈ marked p₀ P₀ ↔ cornerSet (cc d.1) d.2 ⊆ R := by
  obtain ⟨z, j⟩ := d
  obtain ⟨v, hv⟩ : ∃ v, v ∈ sector j :=
    ⟨_, (Manifold3.exists_mem_sector_inter_ball j one_pos).choose_spec.1⟩
  rcases piecePoint_cases p₀ z with ⟨P, hP, rfl⟩ | ⟨p, hp, rfl⟩
  · obtain ⟨ε, hε, h⟩ := hcc.piece_apply hK hP
    have key : ∀ w ∈ sector j,
        ((((cc (piecePoint p₀ P)).symm w :
          sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N) : M) ∈ R ↔
          (piecePoint p₀ P, j) ∈ marked p₀ P₀) := fun w hw => by
      obtain ⟨-, he⟩ := h w (Manifold3.sector_subset_ball j hw)
      obtain ⟨y, hy, hy'⟩ := exists_mem_pictureCell_of_mem_sector P j ((ε : ℂ) * w)
        (by simpa [Complex.real_smul] using Manifold3.smul_mem_sector hw hε.1 hε.2)
      rw [he, (apply_eq_iff_isTranslate hK.bordered _ _).2 (isTranslate_pushOut hy'),
        hcell _ y hy, mem_marked_piece hP]
    refine ⟨?_, fun hsub => (key v hv).1 (hsub ⟨v, hv, rfl⟩)⟩
    rintro hm _ ⟨w, hw, rfl⟩
    exact (key w hw).2 hm
  · obtain ⟨ε, hε, h⟩ := hcc.old_apply hK hp
    obtain ⟨hct, -, hc⟩ := h₀.2.2.1 p
    have hmark := h₀.2.2.2.2.2.2.2 (p, -j)
    have hoff : Disjoint (cornerSet (c p) (-j)) (((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪
        ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _)))) := by
      rw [disjoint_left]
      rintro _ ⟨w, hw, rfl⟩ hmem
      obtain ⟨h1, h2, -, -⟩ := hc w (Manifold3.sector_subset_ball _ hw)
      rw [if_neg hp] at h1 h2
      rcases hmem with hA | hB
      exacts [Manifold3.im_ne_zero_of_mem_sector hw (h1.1 hA),
        Manifold3.re_ne_zero_of_mem_sector hw (h2.1 hB)]
    have hconn : IsPreconnected (cornerSet (c p) (-j)) :=
      (Manifold3.convex_sector (-j)).isPreconnected.image _
        (continuous_subtype_val.comp_continuousOn ((c p).continuousOn_symm.mono
          (hct ▸ Manifold3.sector_subset_ball (-j))))
    have hpt : ∀ w ∈ sector j,
        (((c p).symm (mirror ((ε : ℂ) * w)) : (univ : Set H.Surface)) : H.Surface) ∈
          cornerSet (c p) (-j) ∧
        (((cc (oldPoint p)).symm w :
          sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N) : M) =
          push (e (((c p).symm (mirror ((ε : ℂ) * w)) : (univ : Set H.Surface)) : H.Surface)) :=
      fun w hw => ⟨⟨_, mirror_mem_sector
        (by simpa [Complex.real_smul] using Manifold3.smul_mem_sector hw hε.1 hε.2), rfl⟩,
        (h w (Manifold3.sector_subset_ball j hw)).2⟩
    rw [DiagonalPiece.mem_marked_old hp, hmark]
    refine ⟨fun hsub => ?_, fun hsub => ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨hx, he⟩ := hpt w hw
      exact mem_of_eq_of_mem he ((hold _ (disjoint_left.1 hoff hx)).2 (hsub hx))
    · obtain ⟨hx, he⟩ := hpt v hv
      have hm := (hold _ (disjoint_left.1 hoff hx)).1 (mem_of_eq_of_mem he.symm (hsub ⟨v, hv, rfl⟩))
      refine (hconn.subset_connectedComponentIn hx (F := univ \ (((⋃ i, range (H.alpha i)) ∪
        ⋃ s, range (γ s)) ∪ ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _)))))
        fun x hx' => ⟨mem_univ x, disjoint_left.1 hoff hx'⟩).trans ?_
      rw [region, ← connectedComponentIn_eq hm]

end FloerTheory.BorderedUniqueness
