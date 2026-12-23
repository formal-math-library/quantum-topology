/-
The chain maps of cutting segments in a disc as tangle maps.
-/
import Canon.Lemmas.FloerLinks.InnerMoves.CutFoams
import Canon.Lemmas.FloerLinks.InnerMoves.CutLifts
import Canon.Lemmas.FloerLinks.TangleMaps.Carried
import Canon.Lemmas.FloerLinks.TraceMatching.Composites
import Canon.Lemmas.FloerLinks.TraceUnique
import Canon.Lemmas.FoamCategories.Lasagna.ClearResolutions

/-!
# Cuts in a disc give tangle maps

The map of a subdivision that changes a diagram only inside a disc is the signed straight foam of
each resolution.  Over the disc this foam and the sign depend only on the choices inside, so the
maps, there and back, are made of pieces that give the maps of the cut in all surroundings.

## Main results

* `FloerLinks.InnerMoves.exists_cut_map`: cutting gives a tangle map and trace map.
* `FloerLinks.InnerMoves.exists_uncut_map`: so does joining again.
-/

noncomputable section

open Set GlFoam GlFoam.FoamBetween FoamCat

namespace FloerLinks.InnerMoves

open TraceMatching TangleMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {U : Set (ℝ × ℝ)} {m m' : ℕ}

/-- The straight foams of a subdivision are traces of the isotopy that does not move. -/
theorem isTraceFoam_straight {Γ Γ' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges}
    (h : IsSubdivision Γ Γ' parent) :
    IsTraceFoam PlaneIsotopy.refl h.downFoam ∧ IsTraceFoam PlaneIsotopy.refl h.upFoam := by
  refine ⟨⟨fun _ => rfl, ?_⟩, fun _ => rfl, ?_⟩
  · rw [FloerLinks.foamSupport_downFoam h]
    ext ⟨x, z⟩
    exact ⟨fun ⟨hx, hz⟩ => ⟨hz, x, hx, rfl⟩, fun ⟨hz, _, hy, e⟩ => ⟨e ▸ hy, hz⟩⟩
  · rw [FloerLinks.foamSupport_upFoam h]
    ext ⟨x, z⟩
    rw [webSupport_subdivision h]
    exact ⟨fun ⟨hx, hz⟩ => ⟨hz, x, hx, rfl⟩, fun ⟨hz, _, hy, e⟩ => ⟨e ▸ hy, hz⟩⟩

/-- One term realised by one foam. -/
theorem exists_realisation_of_singleton {Γ Γ' : PlaneWeb} {L : List (LocalTerm N)}
    {T : LocalTerm N} (hL : L = [T]) {W : FoamBetween Γ Γ'} (hW : T.IsRealizedBy U W)
    {F : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ'}
    (hF : F = T.coeff • StateSpace.foamMap N ℤ W) :
    ∃ V : Fin L.length → FoamBetween Γ Γ', (∀ k, LocalTerm.IsRealizedBy (L.get k) U (V k)) ∧
      F = ∑ k, (L.get k).coeff • StateSpace.foamMap N ℤ (V k) := by
  subst hL
  refine ⟨fun _ => W, fun k => ?_, ?_⟩
  · rw [List.get_eq_getElem, List.getElem_singleton]
    exact hW
  · simp [hF]

/-- No term is realised by no foam. -/
theorem exists_realisation_of_empty {Γ Γ' : PlaneWeb} {L : List (LocalTerm N)} (hL : L = [])
    {F : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ'} (hF : F = 0) :
    ∃ V : Fin L.length → FoamBetween Γ Γ', (∀ k, LocalTerm.IsRealizedBy (L.get k) U (V k)) ∧
      F = ∑ k, (L.get k).coeff • StateSpace.foamMap N ℤ (V k) := by
  subst hL
  exact ⟨fun k => k.elim0, fun k => k.elim0, by simp [hF]⟩

/-- A state with the choices inside of another. -/
theorem exists_state_innerState {D E : DrawnDiagram} (hD : D.IsUncoloured) (hE : E.IsUncoloured)
    (hs : SameInside D E U m m') (r : E.State) :
    ∃ r₀ : D.State, innerState D m r₀ = innerState E m' r := by
  have hn := hs.2.1
  have hlt : ∀ c : Fin D.numCrossings,
      (if m ≤ (c : ℕ) then innerState E m' r ((c : ℕ) - m) else 0) <
        min (D.leftColour c) (D.rightColour c) + 1 := fun c => by
    have h2 : min (D.leftColour c) (D.rightColour c) + 1 = 2 := by
      simp [DrawnDiagram.leftColour, DrawnDiagram.rightColour, show ∀ e, D.colour e = 1 from hD]
    rw [h2]
    split_ifs with hc
    · unfold innerState
      split_ifs with hd
      · refine lt_of_lt_of_eq (r _).2 ?_
        simp [DrawnDiagram.leftColour, DrawnDiagram.rightColour,
          show ∀ e, E.colour e = 1 from hE]
      · omega
    · omega
  refine ⟨fun c => ⟨_, hlt c⟩, funext fun i => ?_⟩
  by_cases hi : m + i < D.numCrossings
  · rw [innerState, dif_pos hi]
    simp
  · rw [innerState, dif_neg hi, innerState, dif_neg (by omega)]

variable {D D' E E' : DrawnDiagram} {p : Fin D'.numEdges → Fin D.numEdges}
  {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}

section Completion

variable (hA : AgreeOutside D D' U m) (h : IsSegmentSubdivision D D' p σ)
  (hA' : AgreeOutside E E' U m') (hs : SameInside D E U m m') (hs' : SameInside D' E' U m m')
  {q : Fin E'.numEdges → Fin E.numEdges} {τ : Fin E.numCrossings ≃ Fin E'.numCrossings}
  (hq : IsSegmentSubdivision E E' q τ)
  (hout : ∀ c : Fin E.numCrossings, (c : ℕ) < m' → (τ c : ℕ) = c)
  (hin : ∀ (c : Fin E.numCrossings) (c₀ : Fin D.numCrossings), m ≤ (c₀ : ℕ) →
    (c : ℕ) + m = c₀ + m' → (τ c : ℕ) + m = σ c₀ + m')
include hA h hA' hs hs' hout hin

/-- States that agree outside are matched exactly if their choices inside are those of matched
states. -/
theorem matched_iff (hD : D.IsUncoloured) (hD' : D'.IsUncoloured) {r : E.State} {r' : E'.State}
    (hr : SameOuter E E' m' r r') :
    (∀ c, (r c : ℕ) = r' (τ c)) ↔ ∃ r₀ : D.State, innerState D m r₀ = innerState E m' r ∧
      innerState D' m (h.subdividedState hD hD' r₀) = innerState E' m' r' := by
  obtain ⟨-, -, -, hEu, -, -⟩ := id hA'
  have h₁ := hs.2.1
  have h₂ := hs'.2.1
  constructor
  · intro hm
    obtain ⟨r₀, hr₀⟩ := exists_state_innerState hD hEu hs r
    refine ⟨r₀, hr₀, funext fun i => ?_⟩
    by_cases hi : m + i < D'.numCrossings
    · obtain ⟨c₀, hc₀⟩ := σ.surjective ⟨m + i, hi⟩
      have hv := congrArg Fin.val hc₀
      simp only at hv
      have hge : m ≤ (c₀ : ℕ) := by
        by_contra hlt
        have := crossing_outer hA h (not_le.1 hlt)
        omega
      have h₃ := c₀.2
      let c : Fin E.numCrossings := ⟨(c₀ : ℕ) + m' - m, by omega⟩
      have hτ := hin c c₀ hge (by simp [c]; omega)
      have key : (r₀ c₀ : ℕ) = r c := by
        rw [← innerState_sub D r₀ hge, hr₀, ← innerState_sub E r (m := m') (c := c)
          (by simp [c]; omega)]
        congr 1
        simp [c]
        omega
      rw [innerState, dif_pos hi, innerState, dif_pos (by omega), ← hc₀,
        show (h.subdividedState hD hD' r₀ (σ c₀) : ℕ) = r₀ c₀ from
          h.codeMatch.val_stateEquiv hD hD' r₀ c₀, key, hm c]
      have hv' : (c₀ : ℕ) + m' - m = c := rfl
      exact congrArg (fun d => (r' d : ℕ)) (Fin.ext (show (τ c : ℕ) = m' + i by omega))
    · rw [innerState, dif_neg hi, innerState, dif_neg (by omega)]
  · rintro ⟨r₀, hr₀, hr₁⟩ c
    by_cases hc : (c : ℕ) < m'
    · exact hr c (τ c) (hout c hc).symm hc
    · have h₃ := c.2
      let c₀ : Fin D.numCrossings := ⟨(c : ℕ) + m - m', by omega⟩
      have hge : m ≤ (c₀ : ℕ) := by simp [c₀]; omega
      have hτ := hin c c₀ hge (by simp [c₀]; omega)
      have hge' := crossing_inner hA h hge
      calc (r c : ℕ) = innerState E m' r ((c : ℕ) - m') := (innerState_sub E r (not_lt.1 hc)).symm
        _ = innerState D m r₀ ((c₀ : ℕ) - m) := by
          rw [hr₀]
          congr 1
          simp [c₀]
          omega
        _ = r₀ c₀ := innerState_sub D r₀ hge
        _ = h.subdividedState hD hD' r₀ (σ c₀) :=
          (h.codeMatch.val_stateEquiv hD hD' r₀ c₀).symm
        _ = innerState D' m (h.subdividedState hD hD' r₀) ((σ c₀ : ℕ) - m) :=
          (innerState_sub D' _ hge').symm
        _ = innerState E' m' r' ((τ c : ℕ) - m') := by
          rw [hr₁]
          congr 1
          omega
        _ = r' (τ c) := innerState_sub E' r' (by omega)

omit hout hin in
include hq in
/-- Equal choices inside give straight foams with equal pieces, realised by both. -/
theorem isRealizedBy_straight (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    (hE : E.IsUncoloured) (hE' : E'.IsUncoloured) {r₀ : D.State} {r : E.State}
    (hr : innerState D m r₀ = innerState E m' r)
    (hr' : innerState D' m (h.subdividedState hD hD' r₀) =
      innerState E' m' (hq.subdividedState hE hE' r)) (a : SymPoly N ℤ) :
    LocalTerm.IsRealizedBy
        (a, localPieces U (h.isSubdivision_resolution hD hD' r₀).downFoam, []) U
        (hq.isSubdivision_resolution hE hE' r).downFoam ∧
      LocalTerm.IsRealizedBy
        (a, localPieces U (h.isSubdivision_resolution hD hD' r₀).upFoam, []) U
        (hq.isSubdivision_resolution hE hE' r).upFoam := by
  obtain ⟨hU, -, hne, -, -, hDf, hD'f, -, -⟩ := id hA
  obtain ⟨-, -, -, -, -, hEf, hE'f, -, -⟩ := id hA'
  have clear : ∀ {X : DrawnDiagram} {n : ℕ}, FitsDisc X U n → ∀ s,
      IsClearOutside U (X.resolution s) := fun hX s =>
    isClearOutside_resolution hU.convex hne hX (hasClearSegments_of_strictConvex hU hX) s
  obtain ⟨hdown, hup⟩ := localPieces_straight_congr (hq.isSubdivision_resolution hE hE' r)
    (h.isSubdivision_resolution hD hD' r₀) hU (clear hDf _) (clear hD'f _) (clear hEf _)
    (clear hE'f _)
    (innerSegments_resolution_congr hU.convex hne hD hE hs hDf hEf r₀ r fun i => congrFun hr i)
    (innerSegments_resolution_congr hU.convex hne hD' hE' hs' hD'f hE'f _ _
      fun i => congrFun hr' i)
  obtain ⟨hwd, hwu⟩ := isWallsOutside_straight (hq.isSubdivision_resolution hE hE' r) hU
    (clear hEf _)
  exact ⟨isRealizedBy_of_localPieces _ rfl hdown hwd fun _ => rfl,
    isRealizedBy_of_localPieces _ rfl hup hwu fun _ => rfl⟩

include hq in
open Classical in
/-- **The pieces of a cut give its map in other surroundings.** -/
theorem isLocalMapWith_cut (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    {f : GradedChainMap N E E' 0} (hf : IsTraceMap PlaneIsotopy.refl τ f) :
    IsLocalMapWith U m' (fun x y =>
      if hx : ∃ r₀ : D.State, innerState D m r₀ = x ∧
          innerState D' m (h.subdividedState hD hD' r₀) = y then
        [((renumberSign σ hx.choose : SymPoly N ℤ),
          localPieces U (h.isSubdivision_resolution hD hD' hx.choose).downFoam, [])]
      else []) f := by
  intro r r'
  refine ⟨fun hno => ?_, fun hr => ?_⟩
  · obtain ⟨c, c', e, hc, hne⟩ : ∃ (c : Fin E.numCrossings) (c' : Fin E'.numCrossings),
        (c : ℕ) = c' ∧ (c : ℕ) < m' ∧ (r c : ℕ) ≠ r' c' := by
      simp only [SameOuter, not_forall] at hno
      obtain ⟨c, c', e, hc, hne⟩ := hno
      exact ⟨c, c', e, hc, hne⟩
    refine hf.component_eq_zero r r' ⟨c, ?_⟩
    rwa [show τ c = c' from Fin.ext ((hout c hc).trans e)]
  · have hiff := matched_iff hA h hA' hs hs' hout hin hD hD' hr
    by_cases hm : ∀ c, (r c : ℕ) = r' (τ c)
    · have hx := hiff.1 hm
      obtain ⟨hr₀, hr₁⟩ := hx.choose_spec
      have hE := hf.uncoloured
      have hE' := hf.uncoloured'
      obtain ⟨W, hW, hcomp⟩ := hf.component_eq r r' hm
      obtain rfl : r' = hq.subdividedState hE hE' r := funext fun c' => by
        obtain ⟨c, rfl⟩ := τ.surjective c'
        exact Fin.ext ((hm c).symm.trans (hq.codeMatch.val_stateEquiv hE hE' r c).symm)
      refine exists_realisation_of_singleton (dif_pos hx)
        (isRealizedBy_straight hA h hA' hs hs' hq hD hD' hE hE' hr₀ hr₁ _).1 ?_
      rw [hcomp, Trace.foamMap_eq_of_isTraceFoam PlaneIsotopy.refl hW (isTraceFoam_straight _).1,
        renumberSign_lift hA h hs hout hin hr₀]
      exact (Int.cast_smul_eq_zsmul _ _ _).symm
    · push Not at hm
      exact exists_realisation_of_empty (dif_neg fun hx => hm.elim fun c hc => hc (hiff.2 hx c))
        (hf.component_eq_zero r r' hm)

include hq in
open Classical in
/-- **The pieces of joining again give its map in other surroundings.** -/
theorem isLocalMapWith_uncut (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    {f : GradedChainMap N E' E 0} (hf : IsTraceMap PlaneIsotopy.refl τ.symm f) :
    IsLocalMapWith U m' (fun y x =>
      if hx : ∃ r₀ : D.State, innerState D m r₀ = x ∧
          innerState D' m (h.subdividedState hD hD' r₀) = y then
        [((renumberSign σ hx.choose : SymPoly N ℤ),
          localPieces U (h.isSubdivision_resolution hD hD' hx.choose).upFoam, [])]
      else []) f := by
  intro r' r
  refine ⟨fun hno => ?_, fun hr' => ?_⟩
  · obtain ⟨c', c, e, hc, hne⟩ : ∃ (c' : Fin E'.numCrossings) (c : Fin E.numCrossings),
        (c' : ℕ) = c ∧ (c' : ℕ) < m' ∧ (r' c' : ℕ) ≠ r c := by
      simp only [SameOuter, not_forall] at hno
      obtain ⟨c', c, e, hc, hne⟩ := hno
      exact ⟨c', c, e, hc, hne⟩
    refine hf.component_eq_zero r' r ⟨c', ?_⟩
    rwa [show τ.symm c' = c from (Equiv.symm_apply_eq _).2
      (Fin.ext (e.trans (hout c (e ▸ hc)).symm))]
  · have hr : SameOuter E E' m' r r' := fun c c' e hc => (hr' c' c e.symm (e ▸ hc)).symm
    have hiff := matched_iff hA h hA' hs hs' hout hin hD hD' hr
    by_cases hm : ∀ c, (r c : ℕ) = r' (τ c)
    · have hx := hiff.1 hm
      obtain ⟨hr₀, hr₁⟩ := hx.choose_spec
      have hE := hf.uncoloured'
      have hE' := hf.uncoloured
      obtain ⟨W, hW, hcomp⟩ := hf.component_eq r' r fun c' => by
        rw [hm (τ.symm c'), Equiv.apply_symm_apply]
      obtain rfl : r' = hq.subdividedState hE hE' r := funext fun c' => by
        obtain ⟨c, rfl⟩ := τ.surjective c'
        exact Fin.ext ((hm c).symm.trans (hq.codeMatch.val_stateEquiv hE hE' r c).symm)
      refine exists_realisation_of_singleton (dif_pos hx)
        (isRealizedBy_straight hA h hA' hs hs' hq hD hD' hE hE' hr₀ hr₁ _).2 ?_
      rw [hcomp, Trace.foamMap_eq_of_isTraceFoam PlaneIsotopy.refl hW (isTraceFoam_straight _).2,
        show renumberSign τ.symm (hq.subdividedState hE hE' r) = renumberSign τ r from
          renumberSign_symm hE hE' hq.codeMatch r,
        renumberSign_lift hA h hs hout hin hr₀]
      exact (Int.cast_smul_eq_zsmul _ _ _).symm
    · push Not at hm
      obtain ⟨c, hc⟩ := hm
      exact exists_realisation_of_empty (dif_neg fun hx => hc (hiff.2 hx c))
        (hf.component_eq_zero r' r ⟨τ c, by rw [Equiv.symm_apply_apply]; exact hc.symm⟩)

end Completion

/-- **Cutting segments in a disc gives a tangle map that is the map of standing still.** -/
theorem exists_cut_map (hA : AgreeOutside D D' U m) (h : IsSegmentSubdivision D D' p σ) (N : ℕ) :
    ∃ f : GradedChainMap N D D' 0,
      IsTangleMap U m f ∧ IsTraceMap PlaneIsotopy.refl σ f := by
  obtain ⟨-, -, -, hD, hD', -⟩ := id hA
  obtain ⟨f, hf⟩ := exists_isTracingMap_subdivision hD hD' h N
  have hf' := isTraceMap_of_isTracingMap hf
  refine ⟨f, ⟨hA, _, isLocalMapWith_cut hA h hA (sameInside_refl D U m) (sameInside_refl D' U m) h
    (fun c hc => crossing_outer hA h hc)
    (fun c c₀ _ e => by rw [show c = c₀ from Fin.ext (by omega)]) hD hD' hf', ?_⟩, hf'⟩
  intro E E' m' hA' hs hs'
  obtain ⟨q, τ, hq, hout, hin⟩ := exists_cut_lift hA h hA' hs hs'
  obtain ⟨g, hg⟩ := exists_isTracingMap_subdivision hA'.2.2.2.1 hA'.2.2.2.2.1 hq N
  exact ⟨g, isLocalMapWith_cut hA h hA' hs hs' hq hout hin hD hD'
    (isTraceMap_of_isTracingMap hg)⟩

/-- **Joining cut segments again gives such a map.** -/
theorem exists_uncut_map (hA : AgreeOutside D D' U m) (h : IsSegmentSubdivision D D' p σ)
    (N : ℕ) : ∃ f : GradedChainMap N D' D 0,
      IsTangleMap U m f ∧ IsTraceMap PlaneIsotopy.refl σ.symm f := by
  obtain ⟨-, -, -, hD, hD', -⟩ := id hA
  obtain ⟨f, hf⟩ := exists_isTracingMap_subdivision_back hD hD' h N
  have hf' := isTraceMap_of_isTracingMap hf
  refine ⟨f, ⟨hA.symm, _, isLocalMapWith_uncut hA h hA (sameInside_refl D U m)
    (sameInside_refl D' U m) h (fun c hc => crossing_outer hA h hc)
    (fun c c₀ _ e => by rw [show c = c₀ from Fin.ext (by omega)]) hD hD' hf', ?_⟩, hf'⟩
  intro E' E m' hA' hs' hs
  obtain ⟨q, τ, hq, hout, hin⟩ := exists_cut_lift hA h hA'.symm hs hs'
  obtain ⟨g, hg⟩ := exists_isTracingMap_subdivision_back hA'.2.2.2.2.1 hA'.2.2.2.1 hq N
  exact ⟨g, isLocalMapWith_uncut hA h hA'.symm hs hs' hq hout hin hD hD'
    (isTraceMap_of_isTracingMap hg)⟩

end FloerLinks.InnerMoves

end
