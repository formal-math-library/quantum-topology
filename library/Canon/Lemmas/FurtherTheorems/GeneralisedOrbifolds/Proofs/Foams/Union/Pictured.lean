/-
The size of the coupons of a ribbon graph along the dual of a triangulation.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Union.Shrink
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Exists
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Legs

/-!
# Coupons of any size along the dual of a triangulation

A ribbon graph along the lines and points dual to a triangulation is drawn in every tetrahedron with
a coupon of a certain size.  A move inside the tetrahedra makes the coupons larger, up to the
largest size that is allowed.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.IsPictured`: the picture in the coordinates of the
  triangulation itself.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.isAlongDual_iff`.
* `FurtherTheorems.GeneralisedOrbifolds.IsPictured.exists_larger`.
-/

open BordismB CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum DGGPR
  FurtherTheory.Orbifold Function MonoidalCategory FurtherNotions.DualGraph RibbonGraphB Set
  FieldTheoryResults.Orbifold.Dual
open scoped ContDiff Manifold

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' : DecoratedSurface C} {W : BordismB R.surface R'.surface}
  {τ : OrderedTriangulation R.surface} {τ' : OrderedTriangulation R'.surface}

open scoped Classical in
/-- The ribbons and coupons of `G` lie along the lines and points dual to `t`, in the coordinates of
`t` itself and with coupons of the size `r`. -/
structure IsPictured (t : BordismTriangulation W τ τ') (G : CobordismGraph (S := R) (S' := R') W)
    (line : Fin G.diagram.graph.ribbons → t.toTriangulation.Simplex 2)
    (point : Fin G.diagram.graph.coupons → t.toTriangulation.Simplex 3) (r : ℝ) : Prop where
  size : r ∈ Ioo (0 : ℝ) (1 / 4)
  legs : ∀ c top, (G.diagram.graph.legs c top).map (fun b => line b.1) =
      ((legFaces (t.sign (point c)) top).map (point c).face).filter (· ∈ range line) ∧
    ∀ b ∈ G.diagram.graph.legs c top, G.diagram.graph.upward b (!top) = true
  coupon : ∀ h c, ∀ q ∈ unitSquare,
    G.chart h (G.diagram.plaque c q) ∈ t.toTriangulation.simplex (point c).1 ∧
      inCube (t.sign (point c)) (fun j => coordinates t.toTriangulation
        (G.chart h (G.diagram.plaque c q)) ((point c).vertex j)) =
          (2 * r * (2 * q.1 - 1), r * (2 * q.2 - 1), 0)
  strand : ∀ h ρ, ∀ u ∈ Icc (0 : ℝ) 1, G.diagram.strand ρ u ∈ openCube →
    let p := G.diagram.strand ρ u
    let κ (s : t.toTriangulation.Simplex 3) (p : ℝ × ℝ × ℝ) (j : Fin 4) : ℝ :=
      coordinates t.toTriangulation (G.chart h p) (s.vertex j)
    ∃ (s : t.toTriangulation.Simplex 3) (i : Fin 4), s.face i = line ρ ∧
      G.chart h p ∈ t.toTriangulation.simplex s.1 ∧
      (∃ d ∈ Icc (2 * r) 1, inCube (t.sign s) (κ s p) =
        legCurve r (-inCube (t.sign s) (Pi.single i 1)) d) ∧
      ((∀ j, 0 < κ s p j) → IsInFront i (fderiv ℝ (κ s) p (deriv (G.diagram.strand ρ) u))
        (fderiv ℝ (κ s) p (G.diagram.framing ρ u)))

variable {t : BordismTriangulation W τ τ'} {G : CobordismGraph (S := R) (S' := R') W}
  {line : Fin G.diagram.graph.ribbons → t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons → t.toTriangulation.Simplex 3} {r r' : ℝ}

/-- A graph lies along the dual when it is drawn in the coordinates after a move. -/
theorem isAlongDual_iff : IsAlongDual t G line point ↔
    ∃ (φ : _) (h : IsMove t φ) (r : ℝ), IsPictured (moved t h) G line point r :=
  ⟨fun ⟨φ, r, h1, h2, h3, h4, h5, h6⟩ => ⟨φ, ⟨h1, h2⟩, r, h3, h4, h5, h6⟩,
    fun ⟨φ, h, r, h3, h4, h5, h6⟩ => ⟨φ, r, h.1, h.2, h3, h4, h5, h6⟩⟩

/-- The front of a line is the same in coordinates in which the directions of its face are
stretched. -/
private theorem isInFront_of_map {i : Fin 4} {L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} (hL : Injective L)
    {s : ℝ} (hs : 0 < s) (hLs : ∀ v, rate v i = 0 → L v = s • v) {δ n : ℝ × ℝ × ℝ}
    (h : IsInFront i (rate (L δ)) (rate (L n))) : IsInFront i (rate δ) (rate n) := by
  obtain ⟨x, hx, y, z, e⟩ := h
  obtain ⟨h1, h2⟩ := rate_faceStep_sheetRow i
  have h3 : rate (faceStep i) i = 0 := by rw [h1]; simp [(Fin.succAbove_ne _ _).symm]
  have h4 : rate (sheetRow i) i = 0 := by rw [h2]; simp [(Fin.succAbove_ne _ _).symm]
  rw [← h1, ← h2, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add] at e
  have e' := congrArg lastThree e
  rw [lastThree_rate, lastThree_rate] at e'
  have e2 : n = (x / s) • faceStep i + (y / s) • sheetRow i + z • δ := by
    refine hL ?_
    rw [map_add, map_add, map_smul, map_smul, map_smul, hLs _ h3, hLs _ h4, smul_smul, smul_smul,
      div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne']
    exact e'
  refine ⟨x / s, div_pos hx hs, y / s, z, ?_⟩
  rw [← h1, ← h2, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, ← e2]

section Cell

variable {M : Type} [TopologicalSpace M] {T T' : TriangulationB M} {s : T.Simplex 3}
  {s' : T'.Simplex 3} {ε : ℤˣ} {y : M}

/-- A coupon in coordinates before the tetrahedron is shrunk. -/
private theorem mem_coupon_of_shrinkCell (hr0 : 0 < r') (hr' : r' < 1 / 4)
    (hH : ∀ z ∈ closedCell, cellPoint T' s' z =
      cellPoint T s (shrinkCell (r / r') ((1 - 4 * r') / 8) z))
    (hy : y ∈ T.simplex s.1) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (h : inCube ε (fun j => coordinates T y (s.vertex j)) =
      (2 * r * (2 * q.1 - 1), r * (2 * q.2 - 1), 0)) :
    y ∈ T'.simplex s'.1 ∧ inCube ε (fun j => coordinates T' y (s'.vertex j)) =
      (2 * r' * (2 * q.1 - 1), r' * (2 * q.2 - 1), 0) := by
  have hz : rectangle r' ((ε : ℤ) : ℝ) q ∈ closedCell := fun j =>
    le_trans (by linarith) (le_bary_rectangle hr0 hr' hq j)
  have h1 : cellCoord T s y = rectangle r ((ε : ℤ) : ℝ) q := by
    rw [← ofCube_inCube ε (cellCoord T s y), bary_cellCoord hy, h, ← inCube_rectangle,
      ofCube_inCube]
  obtain ⟨h2, h3⟩ := coordinates_of_cellPoint_eq hz ((hH _ hz).trans (by
    rw [shrinkCell_rectangle hr0 hr' hq, div_mul_cancel₀ _ hr0.ne', ← h1, cellPoint_cellCoord hy]))
  exact ⟨h2, by rw [h3, inCube_rectangle]⟩

variable [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]

/-- A dual line in coordinates before the tetrahedron is shrunk. -/
private theorem mem_line_of_shrinkCell (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1)
    (hT' : T'.IsOfClass (𝓡∂ (2 + 1)) 1) (hr : 0 < r) (hrr : r ≤ r') (hr' : r' < 1 / 4)
    (hH : ∀ z ∈ closedCell, cellPoint T' s' z =
      cellPoint T s (shrinkCell (r / r') ((1 - 4 * r') / 8) z))
    (hy : y ∈ T.simplex s.1) {i : Fin 4} {d : ℝ} (hd : d ∈ Icc (2 * r) 1)
    (h : inCube ε (fun j => coordinates T y (s.vertex j)) =
      legCurve r (-inCube ε (Pi.single i 1)) d) :
    y ∈ T'.simplex s'.1 ∧ (∃ d ∈ Icc (2 * r') 1,
      inCube ε (fun j => coordinates T' y (s'.vertex j)) =
        legCurve r' (-inCube ε (Pi.single i 1)) d) ∧
    (y ∈ cellInterior s' → y ∈ cellInterior s ∧ ∀ a b : EuclideanSpace ℝ (Fin (2 + 1)),
      IsInFront i (rate (cellVelocity T s ⟨y, a⟩)) (rate (cellVelocity T s ⟨y, b⟩)) →
        IsInFront i (rate (cellVelocity T' s' ⟨y, a⟩)) (rate (cellVelocity T' s' ⟨y, b⟩))) := by
  have hr0 : 0 < r' := hr.trans_le hrr
  have hc : 0 < r / r' := div_pos hr hr0
  have hc1 : r / r' ≤ 1 := (div_le_one hr0).2 hrr
  have hcr : r / r' * r' = r := div_mul_cancel₀ _ hr0.ne'
  have hleg := isOnLeg_of_inCube (sum_coordinates_eq_one hy) hd h
  obtain ⟨x, hx, e⟩ := exists_shrinkCell_dualLine (ε := ε) (i := i) hc hc1 hr0 hr'
    (hcr.symm ▸ hleg.mem)
  have hz := dualLine_mem_closedCell ε hr0 hr' i hx
  have h1 : cellPoint T s (shrinkCell (r / r') ((1 - 4 * r') / 8) (dualLine ε r' i x)) = y := by
    rw [e, hcr, ← lastThree_bary (dualLine ε r i _), ← hleg.eq]
    exact cellPoint_cellCoord hy
  obtain ⟨h2, h3⟩ := coordinates_of_cellPoint_eq hz ((hH _ hz).trans h1)
  refine ⟨h2, ⟨1 - 4 * x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩, fun hpos => ?_⟩
  · rw [h3]
    exact inCube_ofCube _ _
  have hz' : dualLine ε r' i x ∈ openCell := fun j => congrFun h3 j ▸ hpos j
  have hz'' := (isCellMove_shrinkCell (l := (1 - 4 * r') / 8) hc hc1 (by linarith)
    (by linarith)).mem_openCell hz'
  obtain ⟨L, hL, hLi, k, hk, hLk⟩ :=
    exists_hasFDerivAt_shrinkCell (ε := ε) (i := i) hc hc1 hr0 hr' hx
  refine ⟨h1 ▸ cellPoint_mem_cellInterior s hz'', fun a b hab => isInFront_of_map hLi hk hLk ?_⟩
  have key := apply_cellVelocity hT hT' hH hz' hz'' hL
  rw [h1] at key
  rwa [key, key]

end Cell

/-- **Larger coupons.** -/
theorem IsPictured.exists_larger {φ : t.toTriangulation.complex.stdRealization ≃ₜ W.carrier}
    {h : IsMove t φ} (hG : IsPictured (moved t h) G line point r) (hr : r ≤ r') (hr' : r' < 1 / 4) :
    ∃ (φ' : _) (h' : IsMove t φ'), IsPictured (moved t h') G line point r' := by
  have hr0 : 0 < r' := hG.size.1.trans_le hr
  obtain ⟨φ', h', hφ⟩ := h.exists_cellPoint fun _ => isCellMove_shrinkCell (l := (1 - 4 * r') / 8)
    (div_pos hG.size.1 hr0) ((div_le_one hr0).2 hr) (by linarith) (by linarith)
  refine ⟨φ', h', ⟨hr0, hr'⟩, hG.legs, fun k c q hq => ?_, fun k ρ u hu hcube => ?_⟩
  · obtain ⟨h1, h2⟩ := hG.coupon k c q hq
    exact mem_coupon_of_shrinkCell hr0 hr' (hφ (point c)) h1 hq h2
  · obtain ⟨s, i, hi, h1, ⟨d, hd, h2⟩, h3⟩ := hG.strand k ρ u hu hcube
    obtain ⟨h4, h5, h6⟩ := mem_line_of_shrinkCell h.1 h'.1 hG.size.1 hr hr' (hφ s) h1 hd h2
    have hp := G.support_subset_nhd ⟨G.diagram.strand_mem_support ρ hu, hcube⟩
    refine ⟨s, i, hi, h4, h5, fun hpos => ?_⟩
    obtain ⟨h7, h8⟩ := h6 hpos
    have e := fderiv_coordinates_chart G h.1 k s hp h7
    have e' := fderiv_coordinates_chart G h'.1 k s hp hpos
    exact (iff_of_eq (congrArg₂ (IsInFront i) (e' _) (e' _))).2
      (h8 _ _ ((iff_of_eq (congrArg₂ (IsInFront i) (e _) (e _))).1 (h3 h7)))

end FurtherTheorems.GeneralisedOrbifolds

end
