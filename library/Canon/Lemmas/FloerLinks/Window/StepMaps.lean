/-
The maps of steps of movies are linear over what lies outside.
-/
import Canon.Lemmas.FloerLinks.RootValue.Flow
import Canon.Lemmas.FloerLinks.Sweep.TracePigments
import Canon.Lemmas.FloerLinks.Window.OutsideLinear
import Canon.Lemmas.FoamCategories.Reidemeister.MovePieces

/-!
# Steps keep the outside

A colouring of a foam made of a piece over a disc and walls outside has the same pigments at the
two ends of a wall, and a colouring of the trace of an isotopy has the same pigments at both ends
of the trace of a segment.  So the maps of Reidemeister moves, of flat pieces and of isotopies of
the plane commute with the dots on segments outside, and they join only states that agree there.

## Main definitions

* `FloerLinks.Window.discOutside D D' U m`: what lies outside a disc.
* `FloerLinks.Window.isotopyOutside ψ σ`: what an isotopy of the plane carries along.

## Main results

* `FloerLinks.Window.isOutsideLinear_of_isLocalMapWith`,
  `FloerLinks.Window.isOutsideLinear_of_isReidemeisterMap`,
  `FloerLinks.Window.isOutsideLinear_of_isFlatMap`,
  `FloerLinks.Window.isOutsideLinear_of_isTracingMap`.
-/

open GlFoam GlFoam.FoamBetween FoamCat Set

noncomputable section

namespace FloerLinks.Window

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

section Dots

variable {Γ Γ' : PlaneWeb}

/-- If all colourings of a foam have the same pigments at a segment below and one above, its map
exchanges the dots on these segments. -/
theorem dotMap_comp_foamMap (h : CovectorsSeparate N Γ) (h' : CovectorsSeparate N Γ')
    (W : FoamBetween Γ Γ') {e : Fin Γ.numEdges} {e' : Fin Γ'.numEdges}
    (hW : ∀ y : Colouring N W.toFoam, W.bottomPigments y e = W.topPigments y e') :
    (dotMap h' e').comp (StateSpace.foamMap N ℤ W) =
      (StateSpace.foamMap N ℤ W).comp (dotMap h e) := by
  rw [← StateSpace.matrixMap_colourMatrix h W, dotMap, dotMap,
    ← StateSpace.matrixMap_mul h h' (carriesLattice_colourMatrix W) (carriesLattice_dotDiagonal e'),
    ← StateSpace.matrixMap_mul h h (carriesLattice_dotDiagonal e) (carriesLattice_colourMatrix W)]
  refine StateSpace.matrixMap_congr h _ _ fun F => congrArg _ (Matrix.ext fun γ γ' => ?_)
  rw [dotDiagonal, dotDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  by_cases hne : colourMatrix N W γ γ' = 0
  · rw [hne, mul_zero, mul_zero]
  · classical
    obtain ⟨y, hy, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨-, rfl, rfl⟩ := Finset.mem_filter.1 hy
    rw [hW y]

end Dots

variable {D D' : DrawnDiagram} {d : ℤ}

/-- A plain segment is in every resolution. -/
theorem pieceThickness_inl_ne_zero {e : Fin D.numEdges} (he : D.IsPlain e) (r : D.State) :
    D.pieceThickness r (.inl e) ≠ 0 := by
  simp only [DrawnDiagram.pieceThickness, Sum.elim_inl, if_pos he]
  exact (D.colour_pos e).ne'

/-- The dot on a piece is that on its copy in the resolution. -/
theorem pieceDot_eq_dotMap (r : D.State) {x : D.Piece} {i : Fin (D.present r).card}
    (h : D.pieceAt r i = x) :
    pieceDot N D r x = dotMap (Γ := D.resolution r) (D.isDualWeb_resolution N r).separate i :=
  Finset.sum_eq_single (M := StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] _) i
    (fun _ hj hji => absurd (D.pieceAt_injective r ((Finset.mem_filter.1 hj).2.trans h.symm)) hji)
    fun hi => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩) hi

/-- If all colourings of a foam between resolutions have the same pigments at two pieces, its map
exchanges the dots on these pieces. -/
theorem pieceDot_comp_foamMap {r : D.State} {r' : D'.State}
    (W : FoamBetween (D.resolution r) (D'.resolution r')) {x : D.Piece} {x' : D'.Piece}
    {i : Fin (D.present r).card} {i' : Fin (D'.present r').card} (hi : D.pieceAt r i = x)
    (hi' : D'.pieceAt r' i' = x')
    (hW : ∀ y : Colouring N W.toFoam, W.bottomPigments y i = W.topPigments y i') :
    (pieceDot N D' r' x').comp (StateSpace.foamMap N ℤ W) =
      (StateSpace.foamMap N ℤ W).comp (pieceDot N D r x) := by
  rw [pieceDot_eq_dotMap r hi, pieceDot_eq_dotMap r' hi']
  exact dotMap_comp_foamMap _ _ W hW

section Disc

variable {U : Set (ℝ × ℝ)} {m : ℕ}

/-- What two diagrams have in common outside a disc: the crossings numbered below `m` and the
pieces of all resolutions that leave the disc. -/
def discOutside (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ) : Outside D D' where
  crossings := {c | (c.1 : ℕ) = c.2 ∧ (c.1 : ℕ) < m}
  pieces := {x | (∀ r, D.pieceThickness r x.1 ≠ 0) ∧ (∀ r, D'.pieceThickness r x.2 ≠ 0) ∧
    D'.pieceTail x.2 = D.pieceTail x.1 ∧ D'.pieceHead x.2 = D.pieceHead x.1 ∧
    (D.pieceTail x.1 ∉ U ∨ D.pieceHead x.1 ∉ U)}

/-- The plain segments that leave the disc are outside. -/
theorem inl_mem_discOutside {e : Fin D.numEdges} {e' : Fin D'.numEdges} (he : D.IsPlain e)
    (he' : D'.IsPlain e') (hout : ¬InDisc D U e) (ht : D'.tail e' = D.tail e)
    (hh : D'.head e' = D.head e) : (.inl e, .inl e') ∈ (discOutside D D' U m).pieces :=
  ⟨pieceThickness_inl_ne_zero he, pieceThickness_inl_ne_zero he', ht, hh, not_and_or.1 hout⟩

/-- The map of a foam made of a piece over a disc exchanges the dots on the pieces outside. -/
theorem pieceDot_comp_foamMap_of_isRealizedBy (hU : AgreeOutside D D' U m) {r : D.State}
    {r' : D'.State} {W : FoamBetween (D.resolution r) (D'.resolution r')} {T : LocalTerm N}
    (hW : T.IsRealizedBy U W) {x : D.Piece × D'.Piece} (hx : x ∈ (discOutside D D' U m).pieces) :
    (pieceDot N D' r' x.2).comp (StateSpace.foamMap N ℤ W) =
      (StateSpace.foamMap N ℤ W).comp (pieceDot N D r x.1) := by
  obtain ⟨he, he', ht, hh, hout⟩ := hx
  obtain ⟨i, hi⟩ := D.exists_pieceAt (he r)
  obtain ⟨i', hi'⟩ := D'.exists_pieceAt (he' r')
  refine pieceDot_comp_foamMap W hi hi' fun y =>
    RootValue.bottomPigments_eq_topPigments hU.1 hU.2.1.isClosed hW y ?_ ?_ ?_
  · show D'.pieceTail (D'.pieceAt r' i') = D.pieceTail (D.pieceAt r i)
    rw [hi, hi', ht]
  · show D'.pieceHead (D'.pieceAt r' i') = D.pieceHead (D.pieceAt r i)
    rw [hi, hi', hh]
  · show D.pieceTail (D.pieceAt r i) ∉ U ∨ D.pieceHead (D.pieceAt r i) ∉ U
    rwa [hi]

/-- States that agree at the outer crossings agree outside. -/
theorem sameOutside_discOutside {r : D.State} {r' : D'.State} :
    SameOutside (discOutside D D' U m) r r' ↔ SameOuter D D' m r r' :=
  ⟨fun h c c' hc hm => h (c, c') ⟨hc, hm⟩, fun h c hc => h c.1 c.2 hc.1 hc.2⟩

/-- **Maps made of pieces in a disc keep the outside.** -/
theorem isOutsideLinear_of_isLocalMapWith (hU : AgreeOutside D D' U m)
    {terms : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {f : GradedChainMap N D D' d}
    (hf : IsLocalMapWith U m terms f) : IsOutsideLinear (discOutside D D' U m) f := by
  intro r r'
  rw [sameOutside_discOutside]
  refine ⟨(hf r r').1, fun x hx => ?_⟩
  by_cases h : SameOuter D D' m r r'
  · obtain ⟨W, hW, e⟩ := (hf r r').2 h
    rw [e]
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]
    exact Finset.sum_congr rfl fun k _ => congrArg _
      (LinearMap.congr_fun (pieceDot_comp_foamMap_of_isRealizedBy hU (hW k) hx) v)
  · rw [(hf r r').1 h, LinearMap.comp_zero, LinearMap.zero_comp]

/-- **Reidemeister moves keep the outside**, and so does an inverse up to homotopy. -/
theorem isOutsideLinear_of_isReidemeisterMap {f : GradedChainMap N D D' 0}
    (hf : IsReidemeisterMap U f) :
    ∃ (m : ℕ) (g : GradedChainMap N D' D 0), AgreeOutside D D' U m ∧ f.IsHomotopyInverse g ∧
      IsOutsideLinear (discOutside D D' U m) f ∧ IsOutsideLinear (discOutside D' D U m) g := by
  obtain ⟨m, g, tf, tg, hU, hf, hg, hfg, -⟩ := hf.exists_matrix
  exact ⟨m, g, hU, hfg, isOutsideLinear_of_isLocalMapWith hU hf,
    isOutsideLinear_of_isLocalMapWith hU.symm hg⟩

/-- **Flat pieces keep the outside.** -/
theorem isOutsideLinear_of_isFlatMap {T : LocalTerm N} {f : GradedChainMap N D D' d}
    (hf : IsFlatMap U T f) :
    AgreeOutside D D' U D.numCrossings ∧
      IsOutsideLinear (discOutside D D' U D.numCrossings) f := by
  obtain ⟨m, hU, rfl, -, -, -, -, hf⟩ := hf
  refine ⟨hU, fun r r' => ?_⟩
  rw [sameOutside_discOutside]
  refine ⟨(hf r r').1, fun x hx => ?_⟩
  by_cases h : SameOuter D D' D.numCrossings r r'
  · obtain ⟨W, hW, e⟩ := (hf r r').2 h
    rw [e]
    exact pieceDot_comp_foamMap_of_isRealizedBy hU hW hx
  · rw [(hf r r').1 h, LinearMap.comp_zero, LinearMap.zero_comp]

end Disc

section Isotopy

variable {ψ : PlaneIsotopy} {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}

/-- What an isotopy of the plane carries from one diagram to the other: the crossings, and the
plain segments of which a part goes into a given one. -/
def isotopyOutside (ψ : PlaneIsotopy) (σ : Fin D.numCrossings ≃ Fin D'.numCrossings) :
    Outside D D' where
  crossings := {c | c.2 = σ c.1}
  pieces := {x | ∃ e e', D.IsPlain e ∧ D'.IsPlain e' ∧
    {p ∈ segment ℝ (D.tail e) (D.head e) |
      ψ.toFun 1 p ∈ segment ℝ (D'.tail e') (D'.head e')}.Infinite ∧ x = (Sum.inl e, Sum.inl e')}

/-- If an inner point of a plain segment goes to one of another, so do infinitely many. -/
theorem mem_isotopyOutside (h : CarriesDiagram D D' ψ σ) {e : Fin D.numEdges}
    {e' : Fin D'.numEdges} (he : D.IsPlain e) (he' : D'.IsPlain e') {s s' : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1)
    (hp : ψ.toFun 1 (AffineMap.lineMap (D.tail e) (D.head e) s) =
      AffineMap.lineMap (D'.tail e') (D'.head e') s') :
    (Sum.inl e, Sum.inl e') ∈ (isotopyOutside ψ σ).pieces := by
  refine ⟨e, e', he, he', ?_, rfl⟩
  let K : Set (ℝ × ℝ) := ⋃ e₁ ∈ {e₁ | D'.IsPlain e₁ ∧ e₁ ≠ e'},
    segment ℝ (D'.tail e₁) (D'.head e₁)
  have hK : IsClosed K := (Set.toFinite _).isClosed_biUnion fun e₁ _ => by
    rw [← convexHull_pair]
    exact (Set.toFinite _).isClosed_convexHull ℝ
  have hinj := AffineMap.lineMap_injective ℝ (D'.tail_ne_head e')
  have hsK : ψ.toFun 1 (AffineMap.lineMap (D.tail e) (D.head e) s) ∉ K := by
    rw [hp]
    intro hm
    obtain ⟨e₁, ⟨he₁, hne⟩, hm⟩ := mem_iUnion₂.1 hm
    have hseg : AffineMap.lineMap (D'.tail e') (D'.head e') s' ∈
        segment ℝ (D'.tail e') (D'.head e') := by
      rw [segment_eq_image_lineMap]
      exact ⟨s', Ioo_subset_Icc_self hs', rfl⟩
    rcases (D'.meet e' e₁ hne.symm (fun c => ⟨fun h => (he' c).1 h.1, fun h => (he' c).2 h.2⟩)
      ⟨hseg, hm⟩).1 with h0 | h1
    · exact hs'.1.ne' (hinj (h0.trans (AffineMap.lineMap_apply_zero _ _).symm))
    · exact hs'.2.ne (hinj (h1.trans (AffineMap.lineMap_apply_one _ _).symm))
  have hnear : {t | t ∈ Ioo (0 : ℝ) 1 ∧
      ψ.toFun 1 (AffineMap.lineMap (D.tail e) (D.head e) t) ∉ K} ∈ nhds s :=
    Filter.inter_mem (isOpen_Ioo.mem_nhds hs) ((hK.isOpen_compl.preimage
      ((ψ.toFun 1).continuous.comp AffineMap.lineMap_continuous)).mem_nhds hsK)
  refine ((infinite_of_mem_nhds s hnear).image
    (AffineMap.lineMap_injective ℝ (D.tail_ne_head e)).injOn).mono ?_
  rintro _ ⟨t, ⟨ht, htK⟩, rfl⟩
  have hseg : AffineMap.lineMap (D.tail e) (D.head e) t ∈ segment ℝ (D.tail e) (D.head e) := by
    rw [segment_eq_image_lineMap]
    exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  refine ⟨hseg, ?_⟩
  obtain ⟨e₁, he₁, hm⟩ := mem_iUnion₂.1
    (h.2.2.1.subset (mem_image_of_mem _ (mem_iUnion₂.2 ⟨e, he, hseg⟩)))
  obtain rfl : e₁ = e' := by_contra fun hne => htK (mem_iUnion₂.2 ⟨e₁, ⟨he₁, hne⟩, hm⟩)
  exact hm

/-- **Isotopies of the plane keep everything.** -/
theorem isOutsideLinear_of_isTracingMap {f : GradedChainMap N D D' 0} (hf : IsTracingMap ψ σ f) :
    IsOutsideLinear (isotopyOutside ψ σ) f := by
  intro r r'
  have hsame : SameOutside (isotopyOutside ψ σ) r r' ↔ ∀ c, (r c : ℕ) = r' (σ c) :=
    ⟨fun h c => h (c, σ c) rfl, fun h c hc => (h c.1).trans (by rw [show c.2 = σ c.1 from hc])⟩
  obtain ⟨h₀, h₁⟩ := hf.2.2.2 r r'
  refine ⟨fun h => h₀ (not_forall.1 fun h' => h (hsame.2 h')), fun x hx => ?_⟩
  by_cases h : ∀ c, (r c : ℕ) = r' (σ c)
  · obtain ⟨W, hW, e⟩ := h₁ h
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    obtain ⟨i, hi⟩ := D.exists_pieceAt (pieceThickness_inl_ne_zero ha r)
    obtain ⟨j, hj⟩ := D'.exists_pieceAt (pieceThickness_inl_ne_zero hb r')
    have key := pieceDot_comp_foamMap (N := N) W hi hj fun y => congrArg y.1
      (Sweep.facet_bottomSide_eq_topSide_of_infinite hW (e := i) (e₁ := j) (by
        show {p ∈ segment ℝ (D.pieceTail (D.pieceAt r i)) (D.pieceHead (D.pieceAt r i)) |
          ψ.toFun 1 p ∈ segment ℝ (D'.pieceTail (D'.pieceAt r' j))
            (D'.pieceHead (D'.pieceAt r' j))}.Infinite
        rw [hi, hj]
        exact hab))
    rw [e, LinearMap.comp_smul, LinearMap.smul_comp, key]
  · rw [h₀ (not_forall.1 h), LinearMap.comp_zero, LinearMap.zero_comp]

end Isotopy

end FloerLinks.Window

end
