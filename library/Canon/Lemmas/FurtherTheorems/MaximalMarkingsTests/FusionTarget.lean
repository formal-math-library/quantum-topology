/-
The F-move which removes a given cut leads to one marking only.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.BelowCut
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ClosedPiece
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.CutSides

/-!
# The target of an F-move

An F-move removes a cut which is drawn in some chart.  The marking which it leaves does not depend
on the chart, up to isotopy: the distinguished edges show which side of the cut is its inside.

## Main results

* `FurtherTheorems.MaximalMarkings.IsDrawnCut.sides_eq`: the inside and the outside of the cut.
* `FurtherTheorems.MaximalMarkings.IsFMove.equiv`: F-moves which remove one cut.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M M' N : Marking X} {R R' b b' r r' : ℝ} {a a' : Finset ℂ} {φ φ' : ℂ → S}
  {B B' C C' : Set ℂ}

/-- The lowest point of the outer circle lies outside a round cut. -/
theorem IsRoundCut.notMem_closedBall (h : IsRoundCut R a b r) :
    -R * Complex.I ∉ closedBall (b : ℂ) r := fun hR => by
  have := (h.of_dist_le hR).1
  rw [dist_zero_right, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real] at this
  exact absurd this (not_lt.2 (le_abs_self R))

omit [FiniteDimensional ℝ E] in
/-- An edge is drawn from one circle only. -/
theorem IsLowerChart.eq_of_mem (h : IsLowerChart M R a φ) {s : Set ℂ} (hs : s ⊆ holedDisc R a)
    (hsc : IsPreconnected s) (hA : φ '' s ∈ seamsIn M.edges (φ '' openHoledDisc R a)) {v w : ℂ}
    (hv : v ∈ s) (hvo : v ∉ openHoledDisc R a) (hw : w ∈ s) (hwo : w ∉ openHoledDisc R a) :
    v = w := by
  obtain ⟨L, p, hL, he⟩ := h.exists_isLowerStar
  obtain ⟨u, hu, e⟩ := he.subset hA
  exact (hL.eq_of_mem h.isRowDisc (isCutSystem M) h.isPieceChart hu hs hsc e.symm hv hvo).trans
    (hL.eq_of_mem h.isRowDisc (isCutSystem M) h.isPieceChart hu hs hsc e.symm hw hwo).symm

omit [FiniteDimensional ℝ E] in
/-- No edge leads from a cut to the outer circle. -/
theorem IsDrawnCut.notMem (h : IsDrawnCut R a φ b r N M) (hB : IsSides b r B B') {s : Set ℂ}
    (hs : s ⊆ holedDisc R a) (hsc : IsPreconnected s)
    (hA : φ '' s ∈ seamsIn N.edges (φ '' (openHoledDisc R a \ B'))) (hR : -R * Complex.I ∈ s) :
    φ (b - r * Complex.I) ∉ φ '' s := by
  have := X.t2Space
  rintro ⟨z, hz, e⟩
  have hφ := h.isLowerChart.isPieceChart
  have hRD := h.isLowerChart.isRowDisc
  have hpo : (b - r * Complex.I : ℂ) ∈ openHoledDisc R a :=
    h.isRoundCut.subset (by simp [abs_of_pos h.isRoundCut.pos])
  obtain rfl : z = b - r * Complex.I := hφ.2.1 (mem_open_of_apply_mem hφ (hs hz)
    (mem_of_eq_of_mem e (mem_image_of_mem φ hpo))) hpo e
  obtain ⟨R₁, a₁, σ, hσ, hσ₀, hψ⟩ := h.exists_isCutMap hB
  have h₁ := hψ.isRowDisc
  have hD₁ := vertices_subset_holedDisc h₁.mem h₁.half_lt
  have hv₁ := fun v hv => (vertex_bounds (p := v) h₁.mem h₁.half_lt hv).2.2
  have hsB := h.subset_side hB Subset.rfl hs hsc hA
  obtain ⟨t, ht, htc, rfl⟩ := exists_isPreconnected_image_eq (isCompact_holedDisc R₁ a₁)
    hσ.continuousOn hσ.bijOn (subset_inter hs hsB) hsc
  obtain ⟨u, hu, e₁⟩ := hσ.exists_apply_eq h.isRoundCut hRD (mem_insert _ _) (hsB hR)
  have key : ∀ w ∈ vertices R₁ a₁, σ w ∈ σ '' t → w ∈ t := by
    rintro w hw ⟨y, hy, ey⟩
    exact hσ.bijOn.injOn (ht hy) (hD₁ hw) ey ▸ hy
  have hv₀ : -R₁ * Complex.I ∈ vertices R₁ a₁ := mem_insert _ _
  have := hψ.eq_of_mem ht htc (by rwa [image_comp, image_comp, hσ.bijOn_open.image_eq])
    (key _ hv₀ (hσ₀ ▸ hz)) (hv₁ _ hv₀) (key u hu (e₁ ▸ hR)) (hv₁ u hu)
  refine (vertex_bounds hRD.mem hRD.half_lt (mem_insert _ _)).2.2 ?_
  rwa [← e₁, ← this, hσ₀]

omit [FiniteDimensional ℝ E] in
/-- **The distinguished edges beside a cut which an F-move removes** start at the outer circle or at
the cut. -/
theorem IsDrawnCut.of_distinguished (h : IsDrawnCut R a φ b r N M)
    (hN : IsDrawnBelow N R a {sphere (b : ℂ) r}
      {s | -R * Complex.I ∈ s ∨ b - r * Complex.I ∈ s ∧ s ⊆ closedBall (b : ℂ) r} φ)
    (hB : IsSides b r B B') {A : Set S}
    (hA : A ∈ seamsIn N.distinguished (φ '' (openHoledDisc R a \ B'))) :
    ∃ s ⊆ holedDisc R a, IsPreconnected s ∧ φ '' s = A ∧
      (-R * Complex.I ∈ B → -R * Complex.I ∈ s) ∧ (-R * Complex.I ∉ B → b - r * Complex.I ∈ s) := by
  have := X.t2Space
  have hAe := N.distinguished_subset hA.1
  have hφ := h.isLowerChart.isPieceChart
  obtain ⟨s, hs, hsc, rfl, hsd⟩ := hN.2.2.2.2 A ⟨hAe, hA.2.mono
    (inter_subset_inter_right _ (image_mono sdiff_subset))⟩
  have hs' := hs.trans inter_subset_left
  have hsB := h.subset_side hB Subset.rfl hs' hsc ⟨hAe, hA.2⟩
  refine ⟨s, hs', hsc, rfl, fun hR => (hsd.1 hA.1).resolve_right fun hs'' => ?_,
    fun hR => ((hsd.1 hA.1).resolve_left fun h => hR (hsB h)).1⟩
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hB
  · exact h.isRoundCut.notMem_closedBall hR
  · obtain ⟨_, ⟨z, hz, rfl⟩, y, hy, e⟩ := hA.2
    exact hy.2 (hφ.2.1 hy.1 (mem_open_of_apply_mem hφ (hs' hz) (e ▸ mem_image_of_mem φ hy.1)) e ▸
      hs''.2 hz)

omit [FiniteDimensional ℝ E] in
/-- Each side of a cut has one distinguished edge. -/
theorem IsDrawnCut.exists_distinguished (h : IsDrawnCut R a φ b r N M) (hB : IsSides b r B B') :
    ∃ A, seamsIn N.distinguished (φ '' (openHoledDisc R a \ B')) = {A} := by
  refine (exists_seamsIn_distinguished N (h.isCutComponent hB)).resolve_left fun h₀ => ?_
  obtain ⟨R₁, a₁, σ, hσ, -, hψ⟩ := h.exists_isCutMap hB
  obtain ⟨L, p, -, he⟩ := hψ.exists_isLowerStar
  rw [image_comp, hσ.bijOn_open.image_eq, h₀] at he
  exact (he.superset (mem_image_of_mem _ (mem_insert _ _))).elim

omit [FiniteDimensional ℝ E] in
/-- The pieces in which a drawn cut lies are its sides. -/
theorem IsDrawnCut.eq_side_or (h : IsDrawnCut R a φ b r N M) (hB : IsSides b r B B') {V : Set S}
    (hV : IsCutComponent I N.curves V) (hVU : V ⊆ φ '' openHoledDisc R a) :
    V = φ '' (openHoledDisc R a \ B') ∨ V = φ '' (openHoledDisc R a \ B) := by
  have hφ := h.isLowerChart.isPieceChart
  have : V = φ '' (openHoledDisc R a ∩ ball (b : ℂ) r) ∨
      V = φ '' (openHoledDisc R a \ closedBall (b : ℂ) r) := by
    refine ((h.isRoundCut.isCutComponent_iff hφ).1 (h.curves ▸ hV)).resolve_left fun hV' => ?_
    obtain ⟨x, hx⟩ := (isConnected_of_isCutComponent hV).nonempty
    exact disjoint_left.1 ((eq_or_disjoint hφ.2.2.1 hV'.1).resolve_left hV'.2) hx (hVU hx)
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hB <;> rw [sdiff_compl]
  exacts [this, this.symm]

omit [FiniteDimensional ℝ E] in
/-- **The sides of a cut which an F-move removes** are the same in every chart: only on one side the
distinguished edge starts at the cut. -/
theorem IsDrawnCut.sides_eq (h : IsDrawnCut R a φ b r N M) (h' : IsDrawnCut R' a' φ' b' r' N M')
    (hN : IsDrawnBelow N R a {sphere (b : ℂ) r}
      {s | -R * Complex.I ∈ s ∨ b - r * Complex.I ∈ s ∧ s ⊆ closedBall (b : ℂ) r} φ)
    (hN' : IsDrawnBelow N R' a' {sphere (b' : ℂ) r'}
      {s | -R' * Complex.I ∈ s ∨ b' - r' * Complex.I ∈ s ∧ s ⊆ closedBall (b' : ℂ) r'} φ')
    (hU : φ '' openHoledDisc R a = φ' '' openHoledDisc R' a')
    (hp : φ (b - r * Complex.I) = φ' (b' - r' * Complex.I)) (hB : IsSides b r B B')
    (hC : IsSides b' r' C C') (hRB : -R * Complex.I ∈ B') (hRC : -R' * Complex.I ∉ C) :
    φ '' (openHoledDisc R a \ B') = φ' '' (openHoledDisc R' a' \ C') ∧
      φ '' (openHoledDisc R a \ B) = φ' '' (openHoledDisc R' a' \ C) := by
  obtain ⟨A, hA⟩ := h'.exists_distinguished hC
  have hin : φ' '' (openHoledDisc R' a' \ C') = φ '' (openHoledDisc R a \ B') := by
    refine (h.eq_side_or hB (h'.isCutComponent hC) (hU ▸ image_mono sdiff_subset)).resolve_right
      fun e => ?_
    obtain ⟨s', -, -, rfl, -, hs'⟩ := h'.of_distinguished hN' hC (hA.superset rfl)
    obtain ⟨s, hs, hsc, es, hsR, -⟩ := h.of_distinguished hN hB.symm (e ▸ hA.superset rfl)
    have hAs := hA.superset rfl
    refine h.notMem hB.symm hs hsc (es ▸ e ▸ ⟨N.distinguished_subset hAs.1, hAs.2⟩) (hsR hRB) ?_
    rw [es, hp]
    exact mem_image_of_mem φ' (hs' hRC)
  refine ⟨hin.symm, ((h.eq_side_or hB (h'.isCutComponent hC.symm)
    (hU ▸ image_mono sdiff_subset)).resolve_left fun e => ?_).symm⟩
  obtain ⟨x, hx⟩ := (isConnected_of_isCutComponent (h'.isCutComponent hC)).nonempty
  obtain ⟨y, hy, ey⟩ := (hin.trans e.symm).subset hx
  obtain ⟨z, hz, rfl⟩ := hx
  obtain rfl := h'.isLowerChart.isPieceChart.2.1 hy.1 hz.1 ey
  exact (hC.spec.2.2.1.superset (mem_univ y)).elim hy.2 hz.2

omit [FiniteDimensional ℝ E] in
/-- Markings with the same cuts lack a cut of a finer marking in the same piece. -/
theorem IsCutIn.eq {U V : Set S} (h : IsCutIn U N M) (h' : IsCutIn V N M')
    (hc : M.curves = M'.curves) : U = V := by
  obtain ⟨c, hcU, e⟩ := h.curves
  obtain ⟨c', hcV, e'⟩ := h'.curves
  obtain rfl : c = c' := ((e.symm.trans e').subset (mem_insert _ _)).resolve_right fun h₀ =>
    not_subset_piece (isCutSystem M) h.isCutComponent (hc ▸ h₀) hcU
  obtain ⟨x, hx⟩ := (N.isSimpleClosedCurve c (e.superset (mem_insert _ _))).isConnected.nonempty
  exact (eq_or_disjoint (hc ▸ h'.isCutComponent) h.isCutComponent).resolve_right fun hd =>
    disjoint_left.1 hd (hcU hx) (hcV hx)

omit [FiniteDimensional ℝ E] in
/-- A closed piece has no edges. -/
theorem seamsIn_eq_empty (M : Marking X) {U : Set S} (hU : IsCutComponent I M.curves U)
    (hT : IsOfType U 0 0 0) : seamsIn M.edges U = ∅ ∧ seamsIn M.distinguished U = ∅ := by
  rcases isPieceStar M hU with ⟨R, a, G, D, φ, ⟨ha, hd, v, hv, hv', -⟩, hφ, rfl, -⟩ | h
  · exact absurd (isCompact_iff_compactSpace.2 hT.compactSpace)
      (IsRowDisc.not_isCompact ⟨half_lt_of_vertex hv hv', ha, hd⟩ hφ)
  · exact h.2

/-- **A drawn cut which an F-move removes** determines the marking without it. -/
theorem IsDrawnBelow.equiv_of_agreeOutside
    (ho : Marking.AgreeOutside (φ '' openHoledDisc R a) N M)
    (hN : IsDrawnBelow N R a {sphere (b : ℂ) r}
      {s | -R * Complex.I ∈ s ∨ b - r * Complex.I ∈ s ∧ s ⊆ closedBall (b : ℂ) r} φ)
    (hM : IsDrawnBelow M R a ∅ {s | -R * Complex.I ∈ s} φ)
    (ho' : Marking.AgreeOutside (φ' '' openHoledDisc R' a') N M')
    (hN' : IsDrawnBelow N R' a' {sphere (b' : ℂ) r'}
      {s | -R' * Complex.I ∈ s ∨ b' - r' * Complex.I ∈ s ∧ s ⊆ closedBall (b' : ℂ) r'} φ')
    (hM' : IsDrawnBelow M' R' a' ∅ {s | -R' * Complex.I ∈ s} φ') (hc : M.curves = M'.curves) :
    M ≈ M' := by
  have := X.t2Space
  have h := isDrawnCut_of_isDrawnBelow ho hN hM
  have h' := isDrawnCut_of_isDrawnBelow ho' hN' hM'
  have hpb : (b - r * Complex.I : ℂ) ∈ sphere (b : ℂ) r := by simp [abs_of_pos h.isRoundCut.pos]
  have hpb' : (b' - r' * Complex.I : ℂ) ∈ sphere (b' : ℂ) r' := by
    simp [abs_of_pos h'.isRoundCut.pos]
  -- the cut, its piece and its marked point are the same
  have hcut : φ '' sphere (b : ℂ) r = φ' '' sphere (b' : ℂ) r' :=
    ((h.curves.symm.trans h'.curves).subset (mem_insert _ _)).resolve_right fun h₀ =>
      not_subset_piece (isCutSystem M) h.isCutIn.isCutComponent (hc ▸ h₀)
        (image_mono h.isRoundCut.subset)
  have hU := h.isCutIn.eq h'.isCutIn hc
  have hp : φ (b - r * Complex.I) = φ' (b' - r' * Complex.I) :=
    (N.existsUnique_point _ (h.curves.superset (mem_insert _ _))).unique
      ⟨hN.apply_lowest_mem_points, mem_image_of_mem φ hpb⟩
      ⟨hN'.apply_lowest_mem_points, hcut.superset (mem_image_of_mem φ' hpb')⟩
  have hRb := h.isRoundCut.notMem_closedBall
  have hRb' := h'.isRoundCut.notMem_closedBall
  have hRo : -R * Complex.I ∈ (ball (b : ℂ) r)ᶜ := fun h => hRb (ball_subset_closedBall h)
  have hRo' : -R' * Complex.I ∈ (ball (b' : ℂ) r')ᶜ := fun h => hRb' (ball_subset_closedBall h)
  have hB : IsSides b r (closedBall (b : ℂ) r) (ball (b : ℂ) r)ᶜ := .inl ⟨rfl, rfl⟩
  have hC : IsSides b' r' (closedBall (b' : ℂ) r') (ball (b' : ℂ) r')ᶜ := .inl ⟨rfl, rfl⟩
  obtain ⟨hV, hV'⟩ := h.sides_eq h' hN hN' hU hp hB hC hRo hRb'
  obtain ⟨A, hA⟩ := h.exists_distinguished hB.symm
  have hAs := hA.superset rfl
  obtain ⟨s, hs, hsc, es, hsR, -⟩ := h.of_distinguished hN hB.symm hAs
  obtain ⟨s', hs', hsc', es', hsR', -⟩ := h'.of_distinguished hN' hC.symm (hV' ▸ hAs)
  rw [← hU] at ho'
  exact h.equiv_of_sides h' hM hM' hU ⟨ho.2.1, ho'.2.1, ho.2.2.1.symm.trans ho'.2.2.1,
    ho.2.2.2.1.symm.trans ho'.2.2.2.1, ho.2.2.2.2.1.symm.trans ho'.2.2.2.2.1,
    ho.2.2.2.2.2.symm.trans ho'.2.2.2.2.2⟩ hB hC hV hV' hp hRb hRb' ⟨s, hs, s', hs', hsc, hsc',
      es.trans es'.symm, es ▸ ⟨N.distinguished_subset hAs.1, hAs.2⟩, hsR hRo, hsR' hRo'⟩

/-- **The cut which an F-move removes determines its target**, up to isotopy. -/
theorem IsFMove.equiv (h : IsFMove N M) (h' : IsFMove N M') (hc : M.curves = M'.curves) :
    M ≈ M' := by
  have := X.t2Space
  have key : ∀ {R b r : ℝ} {a φ} {U c : Set S} {M M' : Marking X},
      Marking.AgreeOutside (φ '' openHoledDisc R a) N M → IsDrawnBelow N R a {sphere (b : ℂ) r}
        {s | -R * Complex.I ∈ s ∨ b - r * Complex.I ∈ s ∧ s ⊆ closedBall (b : ℂ) r} φ →
      IsDrawnBelow M R a ∅ {s | -R * Complex.I ∈ s} φ → IsOfType U 0 0 0 →
      Marking.AgreeOutside U N M' → {d ∈ N.curves | d ⊆ U} = {c} →
      {d ∈ M'.curves | d ⊆ U} = ∅ → M.curves ≠ M'.curves := by
    intro R b r a φ U c M M' ho hN hM hU ho' hN' hM' hc
    have h := isDrawnCut_of_isDrawnBelow ho hN hM
    obtain rfl := h.isCutIn.eq (isCutIn_of_sphere hU ho' hN' hM') hc
    exact h.isLowerChart.isRowDisc.not_isCompact h.isLowerChart.isPieceChart
      (isCompact_iff_compactSpace.2 hU.compactSpace)
  obtain ⟨R, a, b, r, φ, -, ho, hN, hM⟩ | ⟨U, c, hU, ho, hN, hM⟩ := h <;>
  obtain ⟨R', a', b', r', φ', -, ho', hN', hM'⟩ | ⟨U', c', hU', ho', hN', hM'⟩ := h'
  · exact hN.equiv_of_agreeOutside ho hM ho' hN' hM' hc
  · exact (key ho hN hM hU' ho' hN' hM' hc).elim
  · exact (key ho' hN' hM' hU ho hN hM hc.symm).elim
  · have h := isCutIn_of_sphere hU ho hN hM
    have h' := isCutIn_of_sphere hU' ho' hN' hM'
    obtain rfl := h.eq h' hc
    have e := seamsIn_eq_empty M h.isCutComponent hU
    have e' := seamsIn_eq_empty M' h'.isCutComponent hU
    exact eq_of_seamsIn hc (h.points.symm.trans h'.points) ⟨h.edges.symm.trans h'.edges,
      ho.2.2.2.2.2.symm.trans ho'.2.2.2.2.2⟩ (e.1.trans e'.1.symm) (e.2.trans e'.2.symm) ▸
        Setoid.refl M

end FurtherTheorems.MaximalMarkings
