/-
The elementary pieces of foam at a standard parallel bigon.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMovePinch
import Canon.Lemmas.FloerLinks.Reidemeister.StackedPieces

/-!
# Elementary pieces at a standard parallel bigon

The membranes at the two crossings, the two halves of the pinch and the straight foams between the
strands and the smoothed bigon are pieces in the disc, read off the standard position, and walls
outside, whatever lies there.

* `FoamCat.isPieceSum_plain`: an undecorated membrane foam as a piece.
* `FoamCat.StandardBigon.isPieceSum_riseMap`, `FoamCat.StandardBigon.isPieceSum_fallMap`: the
  membranes at the crossings.
* `FoamCat.StandardBigon.isPieceSum_bigonPinchMap`: the pinch.
* `FoamCat.StandardBigon.exists_straight`: the straight foams, there and back.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram FloerLinks

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

/-- The triangles inside of a foam as a piece without dots, with coefficient one. -/
noncomputable def plainTerm (N : ℕ) (U : Set (ℝ × ℝ)) {Γ Γ' : PlaneWeb} (W : FoamBetween Γ Γ') :
    LocalTerm N :=
  (1, localPieces U W, [])

/-- An undecorated foam that is walls outside and has given triangles inside is that piece. -/
theorem isPieceSum_localPieces {U : Set (ℝ × ℝ)} {Γ Γ' Δ Δ' : PlaneWeb}
    {W : FoamBetween Γ Γ'} {W₀ : FoamBetween Δ Δ'} (hpieces : localPieces U W₀ = localPieces U W)
    (hwall : IsWallsOutside U W) (hone : IsUndecorated W) :
    IsPieceSum U [plainTerm N U W₀] (StateSpace.foamMap N ℤ W) := by
  have h := IsPieceSum.single (T := plainTerm N U W₀) (fun d hd => absurd hd (List.not_mem_nil))
    (isRealizedBy_of_localPieces _ rfl hpieces hwall hone)
  rwa [show (plainTerm N U W₀).coeff = 1 from rfl, one_smul] at h

/-- A piece shaped like a membrane foam depends on the webs inside alone. -/
theorem isPieceSum_plain {U : Set (ℝ × ℝ)} (hU : Convex ℝ U) {n l : ℕ} [NeZero n]
    {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ} {Γ Γ' Δ Δ' : PlaneWeb}
    {W : FoamBetween Γ Γ'} {W₀ : FoamBetween Δ Δ'} (hW₀ : IsPolygonShaped W₀ P C l)
    (hW : IsPolygonShaped W P C l) (hone : IsUndecorated W) (hP : ∀ j, P j ∈ U) (hC : C ∈ U)
    (hΓ : IsClearOutside U Γ) (hΓ' : IsClearOutside U Γ') (hΔ : IsClearOutside U Δ)
    (hΔ' : IsClearOutside U Δ') (hbot : innerSegments U Δ = innerSegments U Γ)
    (htop : innerSegments U Δ' = innerSegments U Γ')
    (hsame : outerSegments U Γ = outerSegments U Γ') :
    IsPieceSum U [plainTerm N U W₀] (StateSpace.foamMap N ℤ W) :=
  isPieceSum_localPieces (hW₀.localPieces_congr hW hU hΔ hΔ' hΓ hΓ' hbot htop)
    (hW.isWallsOutside hU hP hC hΓ hΓ' hsame) hone

/-- A membrane is shaped like a polygon step about the centre of its quadrilateral. -/
theorem isPolygonShaped_membrane {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}
    (h : IsSquareStep Γ Γ' P) :
    IsPolygonShaped (FoamBetween.membrane h) P ((1 / 4 : ℝ) • (P 0 + P 1 + P 2 + P 3)) 1 :=
  ⟨⟨Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- The centre of a quadrilateral in a convex set. -/
theorem quadCentre_mem {U : Set (ℝ × ℝ)} (hU : Convex ℝ U) {P : Fin 4 → ℝ × ℝ}
    (hP : ∀ j, P j ∈ U) : (1 / 4 : ℝ) • (P 0 + P 1 + P 2 + P 3) ∈ U := by
  have key := hU (hU (hP 0) (hP 1) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)) (hU (hP 2) (hP 3) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  convert key using 1
  module

/-- A membrane as the piece of a membrane round the same quadrilateral with the same segments
inside. -/
theorem isPieceSum_membrane {U : Set (ℝ × ℝ)} (hU : Convex ℝ U) {P P₀ : Fin 4 → ℝ × ℝ}
    {Γ Γ' Δ Δ' : PlaneWeb} (h₀ : IsSquareStep Δ Δ' P₀) (h : IsSquareStep Γ Γ' P) (e : P₀ = P)
    (hP : ∀ j, P j ∈ U) (hΓ : IsClearOutside U Γ) (hΓ' : IsClearOutside U Γ')
    (hΔ : IsClearOutside U Δ) (hΔ' : IsClearOutside U Δ')
    (hbot : innerSegments U Δ = innerSegments U Γ) (htop : innerSegments U Δ' = innerSegments U Γ')
    (hsame : outerSegments U Γ = outerSegments U Γ') :
    IsPieceSum U [plainTerm N U (FoamBetween.membrane h₀)]
      (StateSpace.foamMap N ℤ (FoamBetween.membrane h)) := by
  subst e
  exact isPieceSum_plain hU (isPolygonShaped_membrane h₀) (isPolygonShaped_membrane h)
    (fun _ => rfl) hP (quadCentre_mem hU hP) hΓ hΓ' hΔ hΔ' hbot htop hsame

namespace StandardBigon

/-- The disc is strictly convex. -/
theorem strictConvex_disc : StrictConvex ℝ disc := (agreeOutside true).1

/-- The four corners of the membrane at a crossing. -/
noncomputable def squareCorners (c : Fin 2) (down : Bool) : Fin 4 → ℝ × ℝ :=
  bif down then ![intPoint (bigonNodes c 6), intPoint (bigonNodes c 7), intPoint (bigonNodes c 4),
      intPoint (bigonNodes c 5)]
    else ![intPoint (bigonNodes c 5), intPoint (bigonNodes c 4), intPoint (bigonNodes c 7),
      intPoint (bigonNodes c 6)]

/-- They are in the disc. -/
theorem squareCorners_mem (c : Fin 2) (down : Bool) (j : Fin 4) :
    squareCorners c down j ∈ disc := by
  have key : ∀ (c : Fin 2) (k : Fin 8), InRound (bigonNodes c k) := by decide
  cases down <;> fin_cases j <;>
    simpa [squareCorners, intPoint_mem_disc] using key c _

section Bigon

variable {E : DrawnDiagram} {m : ℕ} {pos : Bool} (hs' : SameInside (bigon pos) E disc 0 m)
  (hf : FitsDisc E disc m) (hu : E.IsUncoloured)

include hf in
/-- The webs of a standard bigon are clear outside. -/
theorem isClearOutside_bigon (r : E.State) : IsClearOutside disc (E.resolution r) :=
  isClearOutside_resolution convex_disc interior_disc_nonempty hf
    (hasClearSegments_of_strictConvex strictConvex_disc hf) r

include hf in
/-- A web made of pieces of a standard bigon is clear outside. -/
theorem isClearOutside_collapsed {r : E.State} (hA : (r (crossingIndex hs' 0) : ℕ) = 1)
    (hB : (r (crossingIndex hs' 1) : ℕ) = 1) :
    IsClearOutside disc (collapsedWeb hs' hf hu hA hB) :=
  isClearOutside_of_pieces convex_disc interior_disc_nonempty hf
    (hasClearSegments_of_strictConvex strictConvex_disc hf) fun _ => ⟨_, rfl, rfl⟩

include hs' in
/-- Choices that differ at a crossing of the bigon alone agree outside. -/
theorem sameOuter_of_ne {r r' : E.State} {c : Fin 2}
    (hne : ∀ d, d ≠ crossingIndex hs' c → r' d = r d) : SameOuter E E m r r' := by
  intro d d' h hd
  obtain rfl := Fin.ext h
  rw [hne d fun q => by
    have := congrArg Fin.val q
    simp only [crossingIndex] at this
    omega]

include hs' hf hu in
/-- Webs of the bigon with equal choices outside agree on and outside the disc. -/
theorem webSupport_bigon_eq {r r' : E.State} (hr : SameOuter E E m r r') :
    webSupport (E.resolution r) \ interior disc = webSupport (E.resolution r') \ interior disc :=
  webSupport_sdiff_interior_eq strictConvex_disc
    (outerSegments_resolution_eq convex_disc hu hf r r' hr)
    (by rw [rimPoints_bigon hs' hf hu, rimPoints_bigon hs' hf hu])

/-- A membrane at a crossing of the standard bigon upwards. -/
noncomputable def riseTerm (N : ℕ) (pos : Bool) {a a' : Fin 2 → Fin 2} {c : Fin 2}
    (hne : ∀ d, d ≠ c → a' d = a d) (hc : (a' c : ℕ) = a c + 1) : LocalTerm N :=
  plainTerm N disc (FoamBetween.membrane ((bigon pos).isSquareStep_resolution
    (r := standardState pos a) (r' := standardState pos a') (c := c)
    (fun d hd => Fin.ext (congrArg Fin.val (hne d hd) :)) hc))

/-- A membrane at a crossing of the standard bigon downwards. -/
noncomputable def fallTerm (N : ℕ) (pos : Bool) {a a' : Fin 2 → Fin 2} {c : Fin 2}
    (hne : ∀ d, d ≠ c → a' d = a d) (hc : (a' c : ℕ) = a c + 1) : LocalTerm N :=
  plainTerm N disc (FoamBetween.membrane ((bigon pos).isSquareStep_resolution_symm
    (r := standardState pos a) (r' := standardState pos a') (c := c)
    (fun d hd => Fin.ext (congrArg Fin.val (hne d hd) :)) hc))

section Membranes

variable {r r' : E.State} {a a' : Fin 2 → Fin 2} {c : Fin 2}
  (ha : ∀ d, (r (crossingIndex hs' d) : ℕ) = a d)
  (ha' : ∀ d, (r' (crossingIndex hs' d) : ℕ) = a' d) (hne : ∀ d, d ≠ c → a' d = a d)
  (hc : (a' c : ℕ) = a c + 1) (hne' : ∀ d, d ≠ crossingIndex hs' c → r' d = r d)
  (hc' : (r' (crossingIndex hs' c) : ℕ) = r (crossingIndex hs' c) + 1)
include hf hu ha ha'

omit hu ha ha' hf in
/-- The corners are the inner points of the crossing. -/
theorem squareCorners_eq (c : Fin 2) :
    squareCorners c false = ![E.node (crossingIndex hs' c) 5, E.node (crossingIndex hs' c) 4,
        E.node (crossingIndex hs' c) 7, E.node (crossingIndex hs' c) 6] ∧
      squareCorners c true = ![E.node (crossingIndex hs' c) 6, E.node (crossingIndex hs' c) 7,
        E.node (crossingIndex hs' c) 4, E.node (crossingIndex hs' c) 5] := by
  simp only [(exists_crossing hs' c).1]
  exact ⟨rfl, rfl⟩

omit hu ha ha' hf in
/-- The corners in the standard position. -/
theorem squareCorners_standard (pos : Bool) (c : Fin 2) :
    squareCorners c false = ![(bigon pos).node c 5, (bigon pos).node c 4, (bigon pos).node c 7,
        (bigon pos).node c 6] ∧
      squareCorners c true = ![(bigon pos).node c 6, (bigon pos).node c 7, (bigon pos).node c 4,
        (bigon pos).node c 5] := by
  simp only [node_bigon]
  exact ⟨rfl, rfl⟩

/-- **The membrane up at a crossing** is its piece. -/
theorem isPieceSum_riseMap :
    IsPieceSum disc [riseTerm N pos hne hc] (DrawnDiagram.riseMap N hne' hc') := by
  refine isPieceSum_membrane convex_disc _ _
    ((squareCorners_standard pos c).1.symm.trans (squareCorners_eq hs' c).1)
    (fun j => (squareCorners_eq hs' c).1 ▸ squareCorners_mem c false j)
    (isClearOutside_bigon hf r) (isClearOutside_bigon hf r')
    (isClearOutside_bigon (fitsDisc_bigon pos) _) (isClearOutside_bigon (fitsDisc_bigon pos) _)
    ?_ ?_ (outerSegments_resolution_eq convex_disc hu hf r r' (sameOuter_of_ne hs' hne'))
  · rw [innerSegments_bigon hs' hf hu r a ha, innerSegments_standard]
  · rw [innerSegments_bigon hs' hf hu r' a' ha', innerSegments_standard]

/-- **The membrane down at a crossing** is its piece. -/
theorem isPieceSum_fallMap :
    IsPieceSum disc [fallTerm N pos hne hc] (DrawnDiagram.fallMap N hne' hc') := by
  refine isPieceSum_membrane convex_disc _ _
    ((squareCorners_standard pos c).2.symm.trans (squareCorners_eq hs' c).2)
    (fun j => (squareCorners_eq hs' c).2 ▸ squareCorners_mem c true j)
    (isClearOutside_bigon hf r') (isClearOutside_bigon hf r)
    (isClearOutside_bigon (fitsDisc_bigon pos) _) (isClearOutside_bigon (fitsDisc_bigon pos) _)
    ?_ ?_ (outerSegments_resolution_eq convex_disc hu hf r r' (sameOuter_of_ne hs' hne')).symm
  · rw [innerSegments_bigon hs' hf hu r' a' ha', innerSegments_standard]
  · rw [innerSegments_bigon hs' hf hu r a ha, innerSegments_standard]

end Membranes

/-- The step round the octagon in the standard position. -/
theorem isPolygonStep_standard (pos : Bool) :
    IsPolygonStep ((bigon pos).resolution (standardState pos fun _ => 1))
      (collapsedWeb (sameInside_refl (bigon pos) disc 0) (fitsDisc_bigon pos) (fun _ => rfl)
        (r := standardState pos fun _ => 1) rfl rfl) 1 octagonPoints octagonCentre :=
  isPolygonStep_pinch (sameInside_refl (bigon pos) disc 0) (fitsDisc_bigon pos) (fun _ => rfl)
    rfl rfl

/-- The pieces of the pinch: down to the collapsed web and back. -/
noncomputable def pinchTerms (N : ℕ) (pos : Bool) : List (LocalTerm N) :=
  stackTerms [plainTerm N disc (FoamBetween.polygonStep (isPolygonStep_standard pos) 1)]
    [plainTerm N disc (FoamBetween.polygonStep (isPolygonStep_standard pos).symm 1)]

variable {r : E.State} (hA : (r (crossingIndex hs' 0) : ℕ) = 1)
  (hB : (r (crossingIndex hs' 1) : ℕ) = 1)
include hf hu hA hB

/-- **The pinch** is its pieces. -/
theorem isPieceSum_bigonPinchMap :
    IsPieceSum disc (pinchTerms N pos) ((isParallelBigon' hs' hf).bigonPinchMap N hu hA hB) := by
  have hc₀ := fitsDisc_bigon pos
  have hs₀ := sameInside_refl (bigon pos) disc 0
  have ha : ∀ c, (r (crossingIndex hs' c) : ℕ) = ((fun _ => 1 : Fin 2 → Fin 2) c : ℕ) := by
    intro c
    fin_cases c
    exacts [hA, hB]
  have clear₀ := isClearOutside_bigon hc₀ (standardState pos fun _ => 1)
  have clearT₀ := isClearOutside_collapsed hs₀ hc₀ (fun _ => rfl)
    (r := standardState pos fun _ => 1) rfl rfl
  have clearT := isClearOutside_collapsed hs' hf hu hA hB
  have inner : innerSegments disc ((bigon pos).resolution (standardState pos fun _ => 1)) =
      innerSegments disc (E.resolution r) := by
    rw [innerSegments_bigon hs' hf hu r _ ha, innerSegments_standard]
  have innerT := innerSegments_pieceWeb_congr (U := disc) (isParallelBigon' hs₀ hc₀)
    (isParallelBigon' hs' hf) (fun _ => rfl) hu
    (r := standardState pos fun _ => 1) rfl rfl hA hB
    (fun l => ((arc_eq hs' convex_disc interior_disc_nonempty hf l).2.1).trans
      ((arc_eq hs₀ convex_disc interior_disc_nonempty hc₀ l).2.1).symm)
    (fun j hj => by
      rw [bigonSize_eq hs₀ convex_disc interior_disc_nonempty hc₀] at hj
      rw [bigonPoint_eq hs' convex_disc interior_disc_nonempty hf ⟨j, hj⟩,
        bigonPoint_eq hs₀ convex_disc interior_disc_nonempty hc₀ ⟨j, hj⟩]) inner
  have outerT := outerSegments_pieceWeb (U := disc) (isParallelBigon' hs' hf) hu hA hB
    fun j => interior_subset (bigonCycle_mem_interior hs' hf j)
  have hP : ∀ j, octagonPoints j ∈ disc := fun j => interior_subset (octagon_mem_interior j)
  have hC : octagonCentre ∈ disc :=
    interior_subset (intPoint_mem_interior (by norm_num))
  have hmap := (foamMap_stack (k := ℤ) (N := N)
    (FoamBetween.polygonStep (isPolygonStep_pinch hs' hf hu hA hB) 1)
    (FoamBetween.polygonStep (isPolygonStep_pinch hs' hf hu hA hB).symm 1))
  rw [← foamMap_pinchFoam hs' hf hu hA hB, pinchFoam, hmap]
  refine IsPieceSum.comp
    (isPieceSum_plain convex_disc (isPolygonShaped_polygonStep _ _)
      (isPolygonShaped_polygonStep _ _) (isUndecorated_polygonStep _) hP hC
      (isClearOutside_bigon hf r) clearT clear₀ clearT₀ inner innerT outerT.symm)
    (isPieceSum_plain convex_disc (isPolygonShaped_polygonStep _ _)
      (isPolygonShaped_polygonStep _ _) (isUndecorated_polygonStep _) (fun j => hP _) hC
      clearT (isClearOutside_bigon hf r) clearT₀ clear₀ innerT inner outerT) ?_
  exact webSupport_sdiff_interior_eq strictConvex_disc outerT
    (by rw [rimPoints_collapsed hs' hf hu r hA hB, rimPoints_bigon hs' hf hu r])

end Bigon

section Straight

/-- The straight foam from the strands to the smoothed bigon in the standard position. -/
theorem exists_standard_straight (pos : Bool) :
    (∃ parent, IsSubdivision (strands.resolution fun c => c.elim0)
        ((bigon pos).resolution (standardState pos fun _ => 0)) parent ∧
      ∀ e', ((bigon pos).resolution (standardState pos fun _ => 0)).tail e' =
          (strands.resolution fun c => c.elim0).tail (parent e') ∧
        ((bigon pos).resolution (standardState pos fun _ => 0)).head e' =
          (strands.resolution fun c => c.elim0).head (parent e')) ∧
    ∃ parent, IsSubdivision ((bigon pos).resolution (standardState pos fun _ => 0))
        (strands.resolution fun c => c.elim0) parent ∧
      ∀ e', (strands.resolution fun c => c.elim0).tail e' =
          ((bigon pos).resolution (standardState pos fun _ => 0)).tail (parent e') ∧
        (strands.resolution fun c => c.elim0).head e' =
          ((bigon pos).resolution (standardState pos fun _ => 0)).head (parent e') := by
  have hin : innerSegments disc (strands.resolution fun c => c.elim0) =
      innerSegments disc ((bigon pos).resolution (standardState pos fun _ => 0)) := by
    rw [innerSegments_standard,
      innerSegments_strands (sameInside_refl strands disc 0) fitsDisc_strands fun _ => rfl]
  exact ⟨exists_renaming_resolution (agreeOutside pos)
      (fun _ _ _ h => absurd h (Nat.not_lt_zero _)) hin,
    exists_renaming_resolution (agreeOutside pos).symm
      (fun _ _ _ h => absurd h (Nat.not_lt_zero _)) hin.symm⟩

/-- The straight piece from the strands to the smoothed bigon. -/
noncomputable def straightTerm (N : ℕ) (pos : Bool) : LocalTerm N :=
  plainTerm N disc (exists_standard_straight pos).1.choose_spec.1.downFoam

/-- The straight piece from the smoothed bigon to the strands. -/
noncomputable def straightBackTerm (N : ℕ) (pos : Bool) : LocalTerm N :=
  plainTerm N disc (exists_standard_straight pos).2.choose_spec.1.downFoam

/-- The pieces of the inverse of the straight foam. -/
noncomputable def unstraightTerms (N : ℕ) (pos : Bool) : List (LocalTerm N) :=
  stackTerms (stackTerms [straightBackTerm N pos] [straightTerm N pos]) [straightBackTerm N pos]

variable {E E' : DrawnDiagram} {m : ℕ} {pos : Bool} (hA : AgreeOutside E E' disc m)
  (hs : SameInside strands E disc 0 m) (hs' : SameInside (bigon pos) E' disc 0 m)
include hA hs hs'

/-- **The straight foams, there and back**, are their pieces. -/
theorem exists_straight {r : E.State} {s : E'.State} (hr : SameOuter E E' m r s)
    (h0 : ∀ c, (s (crossingIndex hs' c) : ℕ) = 0) :
    ∃ parent, ∃ h : IsSubdivision (E.resolution r) (E'.resolution s) parent,
      (∀ e', (E'.resolution s).tail e' = (E.resolution r).tail (parent e') ∧
        (E'.resolution s).head e' = (E.resolution r).head (parent e')) ∧
      webSupport (E'.resolution s) \ interior disc = webSupport (E.resolution r) \ interior disc ∧
      IsPieceSum disc [straightTerm N pos] (h.stateSpaceEquiv (N := N) (k := ℤ)).toLinearMap ∧
      IsPieceSum disc (unstraightTerms N pos)
        (h.stateSpaceEquiv (N := N) (k := ℤ)).symm.toLinearMap := by
  obtain ⟨hU, -, hint, hEu, hEu', hf, hf', -⟩ := id hA
  have hin : innerSegments disc (E.resolution r) = innerSegments disc (E'.resolution s) := by
    rw [innerSegments_strands hs hf hEu r, innerSegments_bigon hs' hf' hEu' s (fun _ => 0) h0]
  have hr' : SameOuter E' E m s r := fun c c' e hc => (hr c' c e.symm (e ▸ hc)).symm
  obtain ⟨parent, h, hends⟩ := exists_renaming_resolution hA hr hin
  obtain ⟨parent', h', hends'⟩ := exists_renaming_resolution hA.symm hr' hin.symm
  obtain ⟨-, hends₀⟩ := (exists_standard_straight pos).1.choose_spec
  obtain ⟨-, hends₀'⟩ := (exists_standard_straight pos).2.choose_spec
  have clear : IsClearOutside disc (E.resolution r) :=
    isClearOutside_resolution convex_disc interior_disc_nonempty hf
      (hasClearSegments_of_strictConvex hU hf) r
  have clear₀ : IsClearOutside disc (strands.resolution fun c => c.elim0) :=
    isClearOutside_resolution convex_disc interior_disc_nonempty fitsDisc_strands
      (hasClearSegments_of_strictConvex hU fitsDisc_strands) _
  have clear' := isClearOutside_bigon hf' s
  have clear₀' := isClearOutside_bigon (fitsDisc_bigon pos) (standardState pos fun _ => 0)
  have forth : IsPieceSum disc [straightTerm N pos] (StateSpace.foamMap N ℤ h.downFoam) :=
    isPieceSum_localPieces (localPieces_downFoam_congr _ hends₀ convex_disc clear₀ h hends clear
      (by rw [innerSegments_strands hs hf hEu r,
        innerSegments_strands (sameInside_refl strands disc 0) fitsDisc_strands fun _ => rfl]))
      (isWallsOutside_downFoam h hends convex_disc clear)
      fun f => (h.carriesColourings_down (N := N)).decoration_eq_one f
  have back : IsPieceSum disc [straightBackTerm N pos] (StateSpace.foamMap N ℤ h'.downFoam) :=
    isPieceSum_localPieces (localPieces_downFoam_congr _ hends₀' convex_disc clear₀' h' hends'
      clear' (by rw [innerSegments_bigon hs' hf' hEu' s (fun _ => 0) h0, innerSegments_standard]))
      (isWallsOutside_downFoam h' hends' convex_disc clear')
      fun f => (h'.carriesColourings_down (N := N)).decoration_eq_one f
  have supp : webSupport (E'.resolution s) \ interior disc =
      webSupport (E.resolution r) \ interior disc :=
    webSupport_sdiff_interior_eq hU (outerSegments_resolution_congr hA r s hr).symm
      (by rw [rimPoints_bigon hs' hf' hEu' s, rimPoints_strands hs hf hEu r])
  refine ⟨parent, h, hends, supp, forth, ?_⟩
  rw [← foamMap_renaming_symm N h hends h' hends', foamMap_stack, foamMap_stack]
  exact (back.comp forth supp.symm).comp back rfl

end Straight

end StandardBigon

end FoamCat
