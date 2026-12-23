/-
The matrices that split the middle corner of a braid-like third move.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdMiddleColours
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdSplit
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceStepRows

/-!
# The matrices of the middle corner

Up at the last crossing and through the pinch of the digon is `g`, through the pinch and down
there is `π`.  A colouring over the corner below has one colouring above it, which collapses to
one, and that opens to this one and to one that cannot go down.  So `g` followed by the step down
is a sign, `g` followed by `π` is zero, being integral of negative degree, and with a detour up and
down at the middle crossing between them it is a sign again.  The step down and `π` tell vectors
apart.

* `GlFoam.DrawnDiagram.IsBraidTriangle.pinchSlab`: collapse and opening.
* `GlFoam.DrawnDiagram.IsBraidTriangle.exists_middlePath`: the colourings over one below.
* `GlFoam.DrawnDiagram.IsBraidTriangle.colourMatrix_section_sq`,
  `GlFoam.DrawnDiagram.IsBraidTriangle.colourMatrix_retract_section`,
  `GlFoam.DrawnDiagram.IsBraidTriangle.colourMatrix_detour_sq`: the three products.
* `GlFoam.DrawnDiagram.IsBraidTriangle.colourMatrix_sandwich`: a diagonal map between the two.
* `GlFoam.DrawnDiagram.IsBraidTriangle.eq_zero_of_vecMul_middle`: vectors told apart.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {l : Bool} {c : Fin 3 → Fin D.numCrossings} {r rA rT : D.State}

/-- The membrane up at a crossing as a slab foam. -/
noncomputable abbrev riseSlab {d : Fin D.numCrossings} {s s' : D.State}
    (hne : ∀ x, x ≠ d → s' x = s x) (hc : (s' d : ℕ) = s d + 1) :
    SlabFoam (D.resolution s) (D.resolution s') :=
  (FoamBetween.membrane (D.isSquareStep_resolution hne hc)).toSlab

/-- The membrane down at a crossing as a slab foam. -/
noncomputable abbrev fallSlab {d : Fin D.numCrossings} {s s' : D.State}
    (hne : ∀ x, x ≠ d → s' x = s x) (hc : (s' d : ℕ) = s d + 1) :
    SlabFoam (D.resolution s') (D.resolution s) :=
  (FoamBetween.membrane (D.isSquareStep_resolution_symm hne hc)).toSlab

/-- The membranes at a crossing of strands of colour one are steps on pieces. -/
theorem isPieceStep_riseSlab (hD : D.IsUncoloured) {d : Fin D.numCrossings} {s s' : D.State}
    (hne : ∀ x, x ≠ d → s' x = s x) (hc : (s' d : ℕ) = s d + 1) :
    IsPieceStep (hg := D.isThinning_pieceThickness s) (hg' := D.isThinning_pieceThickness s') N
        (riseSlab hne hc) ∧
      IsPieceStep (hg := D.isThinning_pieceThickness s') (hg' := D.isThinning_pieceThickness s) N
        (fallSlab hne hc) := by
  have hx : D.pieceThickness s' (.inr (d, 4)) ≠ D.pieceThickness s (.inr (d, 4)) := by
    rw [hD.pieceThickness_inr, hD.pieceThickness_inr]
    simp [hc]
  exact ⟨isPieceStep_membrane _ hx, isPieceStep_membrane _ hx.symm⟩

open Classical in
/-- A diagonal matrix of a slab foam on a resolution has integers on the diagonal in degree zero
and zeros in negative degree. -/
theorem exists_int_of_diagonal {W : SlabFoam (D.resolution r) (D.resolution r)} {d : ℤ}
    (hW : SlabFoam.HasWeightDegree N W d)
    (hdiag : ∀ γ δ, (D.resolution r).IsColouring γ → δ ≠ γ →
      SlabFoam.colourMatrix N W γ δ = 0)
    {γ : Fin (D.resolution r).numEdges → Finset (Fin N)} (hγ : (D.resolution r).IsColouring γ) :
    (d = 0 → ∃ z : ℤ, SlabFoam.colourMatrix N W γ γ = z) ∧
      (d < 0 → SlabFoam.colourMatrix N W γ γ = 0) := by
  have e : colourBlock (SlabFoam.colourMatrix N W) =
      Matrix.diagonal fun x => SlabFoam.colourMatrix N W x.1 x.1 := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [colourBlock]
    · rw [Matrix.diagonal_apply_ne _ hxy]
      exact hdiag _ _ (Finset.mem_filter.1 x.2).2 fun h => hxy (Subtype.ext h.symm)
  have h := SlabFoam.pairsInDegree_colourBlock hW (D.isThinning_pieceThickness r).isFillable
    (D.isThinning_pieceThickness r).isFillable
  rw [e] at h
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · subst hd
    exact h.exists_int_diagonal (D.hasIntegralSplitting_resolution N r)
      ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩
  · exact congrFun (h.diagonal_eq_zero (D.hasIntegralSplitting_resolution N r) hd)
      ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩

namespace IsBraidTriangle

variable (h : D.IsBraidTriangle l c) (hr : IsMiddleCorner c r) (hD : D.IsUncoloured)

include h hr hD in
/-- The piece that enters the middle crossing from outside keeps its thickness. -/
theorem digonThickness_middle :
    D.digonThickness l c r (D.entryPiece (c 1, !l)) = 1 := by
  rw [entryPiece, h.digonThickness_eq hr hD]
  cases l <;> rfl

/-- The digon collapses and opens again. -/
noncomputable def pinchSlab : SlabFoam (D.resolution r) (D.resolution r) :=
  ((h.isCycleStep_digon hr hD).slab 1).stack ((h.isCycleStep_digon hr hD).symm.slab 1)

include h hr hD in
/-- The pinch has degree minus two. -/
theorem hasWeightDegree_pinchSlab : SlabFoam.HasWeightDegree N (h.pinchSlab hr hD) (-2) := by
  obtain ⟨h₁, h₂⟩ := h.hasWeightDegree_digon (N := N) hr hD
  simpa [pinchSlab] using h₁.stack h₂

variable (hne : ∀ x, x ≠ c 2 → r x = rA x) (hc : (r (c 2) : ℕ) = rA (c 2) + 1)

set_option genInjectivity false in
/-- The colourings over a colouring `γ` of the corner below: `μ` above it, the collapse `ω` and
the other opening `ν`, with the pigments `p` and `q` that tell them apart. -/
structure MiddlePath (γ : Fin (D.resolution rA).numEdges → Finset (Fin N)) where
  /-- The colouring above. -/
  top : Fin (D.resolution r).numEdges → Finset (Fin N)
  /-- The other opening. -/
  other : Fin (D.resolution r).numEdges → Finset (Fin N)
  /-- The collapse. -/
  collapsed : Fin (D.pieceWeb (h.isThinning_digon hr hD)).numEdges → Finset (Fin N)
  /-- The pigment of the side through the middle crossing above. -/
  fst : Fin N
  /-- The one of the other opening. -/
  snd : Fin N
  /-- They differ. -/
  fst_ne_snd : fst ≠ snd
  /-- The colouring above is one. -/
  isColouring_top : (D.pieceWeb (D.isThinning_pieceThickness r)).IsColouring top
  /-- So is the other opening. -/
  isColouring_other : (D.pieceWeb (D.isThinning_pieceThickness r)).IsColouring other
  /-- The side above. -/
  side_top : D.webColour (D.pieceThickness r) top (D.exitPiece (c 0, l)) = {fst}
  /-- The side of the other opening. -/
  side_other : D.webColour (D.pieceThickness r) other (D.exitPiece (c 0, l)) = {snd}
  /-- Outside the digon they agree at the middle crossing. -/
  middle : D.webColour (D.pieceThickness r) top (D.entryPiece (c 1, !l)) =
    D.webColour (D.pieceThickness r) other (D.entryPiece (c 1, !l))
  /-- Up there is one colouring. -/
  rise : ∀ x, SlabFoam.colourMatrix N (riseSlab hne hc) γ x ≠ 0 → x = top
  /-- It is reached. -/
  rise_ne : SlabFoam.colourMatrix N (riseSlab hne hc) γ top ≠ 0
  /-- It collapses to one. -/
  collapse_top : ∀ x,
    SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).slab 1) top x ≠ 0 → x = collapsed
  /-- It does. -/
  collapse_ne :
    SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).slab 1) top collapsed ≠ 0
  /-- So does the other opening. -/
  collapse_other : ∀ x,
    SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).slab 1) other x ≠ 0 → x = collapsed
  /-- The collapse opens to the two. -/
  opening : ∀ x,
    SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).symm.slab 1) collapsed x ≠ 0 →
      x = top ∨ x = other
  /-- It opens to the colouring above. -/
  opening_ne :
    SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).symm.slab 1) collapsed top ≠ 0
  /-- Down from the colouring above is back. -/
  fall : ∀ x, SlabFoam.colourMatrix N (fallSlab hne hc) top x ≠ 0 → x = γ
  /-- It is. -/
  fall_ne : SlabFoam.colourMatrix N (fallSlab hne hc) top γ ≠ 0
  /-- The other opening cannot go down. -/
  fall_other : ∀ x, SlabFoam.colourMatrix N (fallSlab hne hc) other x = 0
  /-- Up and down again. -/
  roundTrip : (SlabFoam.colourMatrix N (riseSlab hne hc) γ top *
      SlabFoam.colourMatrix N (fallSlab hne hc) top γ) ^ 2 =
    algebraMap (MvPolynomial (Fin N) ℤ) _ (MvPolynomial.X fst - MvPolynomial.X snd) ^ 2

/-- **The colourings over one of the corner below.** -/
theorem exists_middlePath {γ : Fin (D.resolution rA).numEdges → Finset (Fin N)}
    (hγ : (D.pieceWeb (D.isThinning_pieceThickness rA)).IsColouring γ) :
    Nonempty (h.MiddlePath hr hD hne hc γ) := by
  classical
  have hA : (rA (c 2) : ℕ) = 0 := by have := hr.third; omega
  have hne' : ∀ x, x ≠ c 2 → rA x = r x := fun x hx => (hne x hx).symm
  have gA := D.isThinning_pieceThickness rA
  have gM := D.isThinning_pieceThickness r
  have gW := h.isThinning_digon hr hD
  obtain ⟨hU, hF⟩ := isPieceStep_riseSlab (N := N) hD hne hc
  have hK := isPieceStep_slab (N := N) gM gW (h.isCycleStep_digon hr hD)
  have hO := isPieceStep_slab (N := N) gW gM (h.isCycleStep_digon hr hD).symm
  obtain ⟨e0, e2, e21⟩ := h.digonThickness_exit hr hD
  have x1 := fun (s : D.State) x => (hD.pieceThickness_exitPiece s x).1
  have y1 := fun (s : D.State) x => (hD.pieceThickness_exitPiece s x).2
  have t3 : D.pieceThickness rA (.inr (c 2, 3)) = 1 ∧ D.pieceThickness r (.inr (c 2, 3)) = 0 := by
    simp [pieceThickness_smooth hD hA, pieceThickness_crossing hD hr.third]
  have t4 : D.pieceThickness r (.inr (c 2, 4)) = 1 ∧ D.pieceThickness rA (.inr (c 2, 4)) = 0 := by
    simp [pieceThickness_smooth hD hA, pieceThickness_crossing hD hr.third]
  have kA := (isPieceColouring_webColour_iff gA).2 hγ
  -- the colouring above
  obtain ⟨a, κ, hκ, hs⟩ := h.exists_middle hr hD hne' hA kA
  obtain ⟨μ, hμ, rfl, uμ⟩ := hU.exists_entry hγ hκ hs
  obtain ⟨δ, -, hδ', dμ⟩ := hF.exists_entry hμ kA hs.symm
  obtain rfl : γ = δ := (webColour_injective hδ').symm
  obtain ⟨s₁, s₂⟩ := h.straight_of_step hr hD hA kA hκ hs
  -- the collapse
  obtain ⟨p, κ', hp, hκ', hsK⟩ := h.exists_collapse hr hD hκ
  obtain ⟨ω, hω, rfl, kω⟩ := hK.exists_entry hμ hκ' hsK
  obtain ⟨μ', -, hμ', oμ⟩ := hO.exists_entry hω hκ hsK.symm
  obtain rfl : μ = μ' := (webColour_injective hμ').symm
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 ((hκ.card (D.exitPiece (c 0, !l))).trans (x1 r _))
  obtain ⟨hnotp, hins⟩ := hsK.of_succ (x := D.exitPiece (c 0, !l)) (by rw [e2, x1])
  rw [hq, Finset.mem_singleton] at hnotp
  rw [hq] at hins
  -- the other opening
  obtain ⟨κν, hκν, hsO⟩ := h.exists_open hr hD hκ' (a := q) (by simp [hins])
  obtain ⟨ν, hν, rfl, -⟩ := hO.exists_entry hω hκν hsO
  have hνq := (h.open_pigment hr hD hκ' hsO).1
  obtain ⟨ω', -, hω', kν⟩ := hK.exists_entry hν hκ' hsO.symm
  obtain rfl : ω = ω' := (webColour_injective hω').symm
  refine ⟨⟨μ, ν, ω, p, q, hnotp, hμ, hν, hp, hνq, ?_, fun x hx => hU.eq_of_row t3.1 t3.2 hx uμ,
    uμ, fun x hx => hK.eq_of_row (x1 r _) e0 hx kω, kω,
    fun x hx => hK.eq_of_row (x1 r _) e0 hx kν, fun x hx => ?_, oμ,
    fun x hx => hF.eq_of_row t4.1 t4.2 hx dμ, dμ, fun x => by_contra fun hx => ?_, ?_⟩⟩
  · rw [← hsK.eq_of_eq (by rw [h.digonThickness_middle hr hD, y1]),
      ← hsO.eq_of_eq (by rw [h.digonThickness_middle hr hD, y1])]
  · obtain ⟨-, -, b, hb⟩ := hO.exists_of_ne_zero hx
    obtain ⟨-, hmem⟩ := h.open_pigment hr hD hκ' hb
    rw [hins, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact .inl (webColour_injective (hb.unique hsK.symm))
    · exact .inr (webColour_injective (hb.unique hsO))
  · obtain ⟨-, kx, b, hb⟩ := hF.exists_of_ne_zero hx
    obtain ⟨e, -⟩ :=
      h.straight_of_step hr hD hA ((isPieceColouring_webColour_iff gA).2 kx) hκν hb.symm
    rw [hνq, hsO.eq_of_eq (by rw [x1, e21]), hsK.eq_of_eq (by rw [e21, x1]), ← s₁, hp,
      Finset.singleton_inj] at e
    exact hnotp e.symm
  · -- the pigments that enter the smoothed last crossing
    have hh : ∀ b, D.pieceColour rA γ (D.entryPiece (c 2, b)) =
        D.webColour (D.pieceThickness r) μ (D.exitPiece (c 2, !b)) := fun b => by
      have z : ∀ k : Fin 8, k = 4 ∨ k = 5 → D.pieceThickness rA (.inr (c 2, k)) = 0 := by
        intro k hk
        rcases hk with rfl | rfl <;> simp [pieceThickness_smooth hD hA]
      rw [hs.eq_of_eq (by rw [x1, x1]), ← kA.entry_eq_exit (z 4 (.inl rfl)) (z 5 (.inr rfl))]
      erw [webColour_pieceThickness]
    have hl := hh l
    have hl' := hh (!l)
    rw [← s₂, hq] at hl
    rw [Bool.not_not, ← s₁, hp] at hl'
    have H := fun a b => roundTrip_membrane_sq hD (D.isSquareStep_resolution hne hc)
      (D.isSquareStep_resolution_symm hne hc) (.inl rfl) (.inr rfl) hA hr.third uμ dμ (p := a)
      (q := b)
    cases l <;> simp only [entryPiece, Bool.not_false, Bool.not_true, cond_false, cond_true]
      at hl hl'
    · rw [H _ _ hl hl', ← map_pow, ← map_pow]
      congr 1
      ring
    · exact H _ _ hl' hl

variable (hneT : ∀ x, x ≠ c 1 → rT x = r x) (hcT : (rT (c 1) : ℕ) = r (c 1) + 1)

include h hr hD in
/-- Up and down at the middle crossing is diagonal, zero where the two strands have one pigment,
and otherwise squares to the square of their difference. -/
theorem colourMatrix_middle_detour {ν : Fin (D.resolution r).numEdges → Finset (Fin N)}
    (hν : (D.pieceWeb (D.isThinning_pieceThickness r)).IsColouring ν) {a z : Fin N}
    (ha : D.webColour (D.pieceThickness r) ν (D.exitPiece (c 0, l)) = {a})
    (hz : D.webColour (D.pieceThickness r) ν (D.entryPiece (c 1, !l)) = {z}) :
    (∀ x, x ≠ ν → (SlabFoam.colourMatrix N (riseSlab hneT hcT) *
        SlabFoam.colourMatrix N (fallSlab hneT hcT)) ν x = 0) ∧
      (a = z → (SlabFoam.colourMatrix N (riseSlab hneT hcT) *
        SlabFoam.colourMatrix N (fallSlab hneT hcT)) ν ν = 0) ∧
      (a ≠ z → (SlabFoam.colourMatrix N (riseSlab hneT hcT) *
        SlabFoam.colourMatrix N (fallSlab hneT hcT)) ν ν ^ 2 =
          algebraMap (MvPolynomial (Fin N) ℤ) _ (MvPolynomial.X a - MvPolynomial.X z) ^ 2) := by
  classical
  have gM := D.isThinning_pieceThickness r
  have gT := D.isThinning_pieceThickness rT
  have hT : (rT (c 1) : ℕ) = 1 := by have := hr.second; omega
  obtain ⟨hU, hF⟩ := isPieceStep_riseSlab (N := N) hD hneT hcT
  have t3 : D.pieceThickness r (.inr (c 1, 3)) = 1 ∧ D.pieceThickness rT (.inr (c 1, 3)) = 0 := by
    simp [pieceThickness_smooth hD hr.second, pieceThickness_crossing hD hT]
  have t4 : D.pieceThickness rT (.inr (c 1, 4)) = 1 ∧ D.pieceThickness r (.inr (c 1, 4)) = 0 := by
    simp [pieceThickness_smooth hD hr.second, pieceThickness_crossing hD hT]
  have kM := (isPieceColouring_webColour_iff gM).2 hν
  have ha' : D.webColour (D.pieceThickness r) ν (D.entryPiece (c 1, l)) = {a} := by
    rw [← h.arc₀₁, kM.entryPiece_arcEnd gM, ha]
  -- an entry up leaves the strands apart and comes back
  have back : ∀ τ, SlabFoam.colourMatrix N (riseSlab hneT hcT) ν τ ≠ 0 → a ≠ z ∧
      (∀ x, SlabFoam.colourMatrix N (fallSlab hneT hcT) τ x ≠ 0 → x = ν) ∧
      SlabFoam.colourMatrix N (fallSlab hneT hcT) τ ν ≠ 0 := fun τ hτ => by
    obtain ⟨-, hτc, b, hb⟩ := hU.exists_of_ne_zero hτ
    obtain ⟨ν', -, e, dν⟩ := hF.exists_entry hτc kM hb.symm
    obtain rfl : ν = ν' := (webColour_injective e).symm
    refine ⟨?_, fun x hx => hF.eq_of_row t4.1 t4.2 hx dν, dν⟩
    obtain ⟨hd, -⟩ := ((isPieceColouring_webColour_iff gT).2 hτc).disjoint (c := c 1)
      (by simp [pieceThickness_crossing hD hT])
    rw [hb.eq_of_eq (by simp [pieceThickness_smooth hD hr.second, pieceThickness_crossing hD hT]),
      hb.eq_of_eq (by simp [pieceThickness_smooth hD hr.second, pieceThickness_crossing hD hT])]
      at hd
    cases l <;> simp [entryPiece] at ha' hz <;> rw [ha', hz, Finset.disjoint_singleton] at hd
    exacts [hd.symm, hd]
  have off : ∀ x, (∀ τ, SlabFoam.colourMatrix N (riseSlab hneT hcT) ν τ ≠ 0 →
      SlabFoam.colourMatrix N (fallSlab hneT hcT) τ x = 0) →
      (SlabFoam.colourMatrix N (riseSlab hneT hcT) *
        SlabFoam.colourMatrix N (fallSlab hneT hcT)) ν x = 0 := fun x hx => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun τ _ => ?_
    by_cases hτ : SlabFoam.colourMatrix N (riseSlab hneT hcT) ν τ = 0
    · rw [hτ, zero_mul]
    · rw [hx τ hτ, mul_zero]
  refine ⟨fun x hx => off x fun τ hτ => by_contra fun hd => hx ((back τ hτ).2.1 x hd),
    fun e => off ν fun τ hτ => absurd e (back τ hτ).1, fun e => ?_⟩
  obtain ⟨b, κT, hκT, hb⟩ := exists_thicken hD (fun x hx => hneT x hx) hr.second hT kM (by
    cases l <;> simp [entryPiece] at ha' hz <;> rw [ha', hz, Finset.disjoint_singleton]
    exacts [Ne.symm e, e])
  obtain ⟨τ, -, rfl, uτ⟩ := hU.exists_entry hν hκT hb
  erw [mul_apply_of_row fun x hx => hU.eq_of_row t3.1 t3.2 hx uτ]
  have H := fun a b => roundTrip_membrane_sq hD (D.isSquareStep_resolution hneT hcT)
    (D.isSquareStep_resolution_symm hneT hcT) (.inl rfl) (.inr rfl) hr.second hT uτ
    (back τ uτ).2.2 (p := a) (q := b)
  erw [webColour_pieceThickness] at ha' hz
  cases l <;> simp only [entryPiece, Bool.not_false, Bool.not_true, cond_false, cond_true]
    at ha' hz
  · exact H _ _ ha' hz
  · refine (H _ _ hz ha').trans ?_
    rw [← map_pow, ← map_pow]
    congr 1
    ring

/-- Up at the last crossing and through the pinch. -/
noncomputable def sectionSlab : SlabFoam (D.resolution rA) (D.resolution r) :=
  (riseSlab hne hc).stack (h.pinchSlab hr hD)

/-- Through the pinch and down at the last crossing. -/
noncomputable def retractSlab : SlabFoam (D.resolution r) (D.resolution rA) :=
  (h.pinchSlab hr hD).stack (fallSlab hne hc)

/-- The section, a detour at the middle crossing, and the retraction. -/
noncomputable def detourSlab : SlabFoam (D.resolution rA) (D.resolution rA) :=
  ((h.sectionSlab hr hD hne hc).stack ((riseSlab hneT hcT).stack (fallSlab hneT hcT))).stack
    (h.retractSlab hr hD hne hc)

variable {γ : Fin (D.resolution rA).numEdges → Finset (Fin N)}

/-- The rows of the section, of the retraction and of their products at the colouring above. -/
theorem MiddlePath.rows (P : h.MiddlePath hr hD hne hc γ) :
    let up := SlabFoam.colourMatrix N (riseSlab hne hc) γ P.top
    let K := SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).slab 1)
    let O := SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).symm.slab 1)
    let down := SlabFoam.colourMatrix N (fallSlab hne hc) P.top
    (∀ x, SlabFoam.colourMatrix N (h.sectionSlab hr hD hne hc) γ x =
        up * K P.top P.collapsed * O P.collapsed x) ∧
      (∀ x, SlabFoam.colourMatrix N (h.retractSlab hr hD hne hc) P.top x =
        K P.top P.collapsed * O P.collapsed P.top * down x) ∧
      ∀ x, SlabFoam.colourMatrix N (h.retractSlab hr hD hne hc) P.other x =
        K P.other P.collapsed * O P.collapsed P.top * down x := by
  intro up K O down
  have fill := D.isFillable_resolution (N := N) r
  have pinch : ∀ (m : Fin (D.resolution r).numEdges → Finset (Fin N)),
      (∀ x, K m x ≠ 0 → x = P.collapsed) → ∀ x,
      SlabFoam.colourMatrix N (h.pinchSlab hr hD) m x = K m P.collapsed * O P.collapsed x :=
    fun m hm x => by
      rw [pinchSlab, SlabFoam.colourMatrix_stack _ _
        (h.isThinning_digon hr hD).isFillable]
      exact mul_apply_of_row hm x
  have below : ∀ (m : Fin (D.resolution r).numEdges → Finset (Fin N)),
      (∀ x, K m x ≠ 0 → x = P.collapsed) → ∀ x,
      SlabFoam.colourMatrix N (h.retractSlab hr hD hne hc) m x =
        K m P.collapsed * O P.collapsed P.top * down x := fun m hm x => by
    rw [retractSlab, SlabFoam.colourMatrix_stack _ _ fill,
      mul_apply_of_row₂ (m := P.top) (n := P.other) ?_ fun y hy => ?_, pinch m hm, P.fall_other,
      mul_zero, add_zero]
    · exact fun e => P.fst_ne_snd (Finset.singleton_injective
        (P.side_top.symm.trans ((congrArg (fun f => D.webColour _ f _) e).trans P.side_other)))
    · rw [pinch m hm] at hy
      exact P.opening y (mul_ne_zero_iff.1 hy).2
  refine ⟨fun x => ?_, below _ P.collapse_top, below _ P.collapse_other⟩
  rw [sectionSlab, SlabFoam.colourMatrix_stack _ _ fill, mul_apply_of_row P.rise,
    pinch _ P.collapse_top, mul_assoc]

include h in
/-- The colouring above and the other opening differ. -/
theorem MiddlePath.top_ne_other (P : h.MiddlePath hr hD hne hc γ) : P.top ≠ P.other := fun e =>
  P.fst_ne_snd (Finset.singleton_injective
    (P.side_top.symm.trans ((congrArg (fun f => D.webColour _ f _) e).trans P.side_other)))

/-- **The section followed by the step down is a sign.** -/
theorem colourMatrix_section_fall (hγ : (D.resolution rA).IsColouring γ)
    (P : h.MiddlePath hr hD hne hc γ) :
    (∀ x, x ≠ γ → SlabFoam.colourMatrix N
        ((h.sectionSlab hr hD hne hc).stack (fallSlab hne hc)) γ x = 0) ∧
      SlabFoam.colourMatrix N ((h.sectionSlab hr hD hne hc).stack (fallSlab hne hc)) γ γ ^ 2 =
        1 ∧
      SlabFoam.colourMatrix N ((h.sectionSlab hr hD hne hc).stack (fallSlab hne hc)) γ γ =
        SlabFoam.colourMatrix N (riseSlab hne hc) γ P.top *
          SlabFoam.colourMatrix N (fallSlab hne hc) P.top γ *
          (SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).slab 1) P.top P.collapsed *
            SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).symm.slab 1) P.collapsed
              P.top) := by
  classical
  have e : ∀ {δ : Fin (D.resolution rA).numEdges → Finset (Fin N)}
      (P : h.MiddlePath hr hD hne hc δ) x, SlabFoam.colourMatrix N
      ((h.sectionSlab hr hD hne hc).stack (fallSlab hne hc)) δ x =
        SlabFoam.colourMatrix N (riseSlab hne hc) δ P.top *
          SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).slab 1) P.top P.collapsed *
          SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).symm.slab 1) P.collapsed
            P.top * SlabFoam.colourMatrix N (fallSlab hne hc) P.top x := fun {δ} P x => by
    rw [SlabFoam.colourMatrix_stack _ _ (D.isFillable_resolution r),
      mul_apply_of_row₂ P.top_ne_other fun y hy => ?_, (P.rows).1, P.fall_other, mul_zero,
      add_zero]
    rw [(P.rows).1] at hy
    exact P.opening y (mul_ne_zero_iff.1 hy).2
  have diag : ∀ δ x, (D.resolution rA).IsColouring δ → x ≠ δ → SlabFoam.colourMatrix N
      ((h.sectionSlab hr hD hne hc).stack (fallSlab hne hc)) δ x = 0 := fun δ x hδ hx => by
    obtain ⟨Q⟩ := h.exists_middlePath hr hD hne hc hδ
    rw [e Q, not_ne_iff.1 (mt (Q.fall x) hx), mul_zero]
  have hdeg := ((hasWeightDegree_membrane (N := N) (D.isSquareStep_resolution hne hc) (.inl rfl)
    (.inl hc)).stack (h.hasWeightDegree_pinchSlab hr hD)).stack
      (hasWeightDegree_membrane (N := N) (D.isSquareStep_resolution_symm hne hc) (.inr rfl)
        (.inr hc))
  norm_num at hdeg
  obtain ⟨z, hz⟩ := (exists_int_of_diagonal hdeg diag hγ).1 rfl
  refine ⟨fun x hx => diag γ x hγ hx, ?_, (e P γ).trans (by ring)⟩
  change SlabFoam.colourMatrix N
    ((h.sectionSlab hr hD hne hc).stack (fallSlab hne hc)) γ γ = z at hz
  have hne0 : SlabFoam.colourMatrix N
      ((h.sectionSlab hr hD hne hc).stack (fallSlab hne hc)) γ γ ≠ 0 := by
    rw [e P]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero P.rise_ne P.collapse_ne) P.opening_ne) P.fall_ne
  have gM := D.isThinning_pieceThickness r
  have gW := h.isThinning_digon hr hD
  obtain ⟨hU, hF⟩ := isPieceStep_riseSlab (N := N) hD hne hc
  have hK := isPieceStep_slab (N := N) gM gW (h.isCycleStep_digon hr hD)
  have hO := isPieceStep_slab (N := N) gW gM (h.isCycleStep_digon hr hD).symm
  have fA := (D.isThinning_pieceThickness rA).isFillable γ hγ
  have fM := gM.isFillable _ P.isColouring_top
  have fW := gW.isFillable _ (hK.exists_of_ne_zero P.collapse_ne).2.1
  obtain ⟨u₁, h₁, k₁⟩ := hU.exists_sq fA fM P.rise_ne
  obtain ⟨u₂, h₂, k₂⟩ := hK.exists_sq fM fW P.collapse_ne
  obtain ⟨u₃, h₃, k₃⟩ := hO.exists_sq fW fM P.opening_ne
  obtain ⟨u₄, h₄, k₄⟩ := hF.exists_sq fM fA P.fall_ne
  have key : ∀ A B C E v w y u₁ u₂ u₃ u₄ : FractionRing (MvPolynomial (Fin N) ℤ),
      A ^ 2 * v = u₁ * w → B ^ 2 * w = u₂ * y → C ^ 2 * y = u₃ * w → E ^ 2 * w = u₄ * v →
      v ≠ 0 → w ≠ 0 → y ≠ 0 → (A * B * C * E) ^ 2 = u₁ * u₂ * u₃ * u₄ :=
    fun A B C E v w y u₁ u₂ u₃ u₄ ka kb kc ke hv hw hy =>
      mul_right_cancel₀ hv (mul_right_cancel₀ hw (mul_right_cancel₀ hy (by
        linear_combination (B ^ 2 * C ^ 2 * E ^ 2 * w * y) * ka +
          (u₁ * C ^ 2 * E ^ 2 * w * y) * kb + (u₁ * u₂ * E ^ 2 * w * y) * kc +
          (u₁ * u₂ * u₃ * w * y) * ke)))
  have hsq := key _ _ _ _ _ _ _ _ _ _ _ k₁ k₂ k₃ k₄
    ((FoamBetween.webSquare_ne_zero_iff _).2 fA)
    ((FoamBetween.webSquare_ne_zero_iff _).2 fM)
    ((FoamBetween.webSquare_ne_zero_iff _).2 fW)
  rw [hz] at hne0 ⊢
  have e' := (e P γ).symm.trans hz
  rw [← Int.cast_pow, int_sq_eq_one (N := N) (by simpa using hne0) ?_, Int.cast_one]
  rw [← e']
  exact hsq ▸ ((h₁.mul h₂).mul h₃).mul h₄

open Classical in
/-- **The section followed by the step down squares to one.** -/
theorem colourMatrix_section_sq {δ : Fin (D.resolution rA).numEdges → Finset (Fin N)}
    (hγ : (D.resolution rA).IsColouring γ) :
    SlabFoam.colourMatrix N (((h.sectionSlab hr hD hne hc).stack (fallSlab hne hc)).stack
      ((h.sectionSlab hr hD hne hc).stack (fallSlab hne hc))) γ δ =
        if γ = δ then 1 else 0 := by
  obtain ⟨P⟩ := h.exists_middlePath hr hD hne hc hγ
  obtain ⟨off, sq, -⟩ := h.colourMatrix_section_fall hr hD hne hc hγ P
  rw [SlabFoam.colourMatrix_stack _ _ (D.isFillable_resolution rA),
    mul_apply_of_row fun x hx => by_contra fun hn => hx (off x hn)]
  by_cases e : γ = δ
  · subst e
    rw [if_pos rfl, ← sq, pow_two]
  · rw [if_neg e, off δ fun hh => e hh.symm, mul_zero]

open Classical in
/-- **The section followed by the retraction is zero**, and so the two openings of a collapse
cancel. -/
theorem colourMatrix_retract_section (hγ : (D.resolution rA).IsColouring γ) :
    (∀ x, SlabFoam.colourMatrix N
        ((h.sectionSlab hr hD hne hc).stack (h.retractSlab hr hD hne hc)) γ x = 0) ∧
      ∀ P : h.MiddlePath hr hD hne hc γ,
        SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).slab 1) P.top P.collapsed *
            SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).symm.slab 1) P.collapsed
              P.top +
          SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).symm.slab 1) P.collapsed
              P.other *
            SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).slab 1) P.other P.collapsed =
          0 := by
  have e : ∀ {δ : Fin (D.resolution rA).numEdges → Finset (Fin N)}
      (P : h.MiddlePath hr hD hne hc δ) x, SlabFoam.colourMatrix N
      ((h.sectionSlab hr hD hne hc).stack (h.retractSlab hr hD hne hc)) δ x =
        SlabFoam.colourMatrix N (riseSlab hne hc) δ P.top *
          SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).slab 1) P.top P.collapsed *
          SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).symm.slab 1) P.collapsed
            P.top * SlabFoam.colourMatrix N (fallSlab hne hc) P.top x *
        (SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).slab 1) P.top P.collapsed *
            SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).symm.slab 1) P.collapsed
              P.top +
          SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).symm.slab 1) P.collapsed
              P.other *
            SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).slab 1) P.other
              P.collapsed) := fun {δ} P x => by
    obtain ⟨r₁, r₂, r₃⟩ := P.rows
    rw [SlabFoam.colourMatrix_stack _ _ (D.isFillable_resolution r),
      mul_apply_of_row₂ P.top_ne_other fun y hy => ?_, r₁, r₁, r₂, r₃]
    · ring
    · rw [r₁] at hy
      exact P.opening y (mul_ne_zero_iff.1 hy).2
  have diag : ∀ δ x, (D.resolution rA).IsColouring δ → x ≠ δ → SlabFoam.colourMatrix N
      ((h.sectionSlab hr hD hne hc).stack (h.retractSlab hr hD hne hc)) δ x = 0 :=
    fun δ x hδ hx => by
      obtain ⟨Q⟩ := h.exists_middlePath hr hD hne hc hδ
      rw [e Q, not_ne_iff.1 (mt (Q.fall x) hx), mul_zero, zero_mul]
  have hdeg := ((hasWeightDegree_membrane (N := N) (D.isSquareStep_resolution hne hc) (.inl rfl)
    (.inl hc)).stack (h.hasWeightDegree_pinchSlab hr hD)).stack
      ((h.hasWeightDegree_pinchSlab hr hD).stack
        (hasWeightDegree_membrane (N := N) (D.isSquareStep_resolution_symm hne hc) (.inr rfl)
          (.inr hc)))
  have hz : SlabFoam.colourMatrix N
      ((h.sectionSlab hr hD hne hc).stack (h.retractSlab hr hD hne hc)) γ γ = 0 :=
    (exists_int_of_diagonal hdeg diag hγ).2 (by norm_num)
  refine ⟨fun x => ?_, fun P => ?_⟩
  · by_cases hx : x = γ
    · rw [hx, hz]
    · exact diag γ x hγ hx
  · rw [e P] at hz
    exact (mul_eq_zero.1 hz).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero P.rise_ne P.collapse_ne) P.opening_ne) P.fall_ne)

open Classical in
/-- The section, a diagonal map of the middle corner, and the retraction. -/
theorem colourMatrix_sandwich {S : SlabFoam (D.resolution r) (D.resolution r)}
    (hγ : (D.resolution rA).IsColouring γ) (P : h.MiddlePath hr hD hne hc γ)
    (hS : ∀ y, y ≠ P.top → SlabFoam.colourMatrix N S P.top y = 0)
    (hS' : ∀ y, y ≠ P.other → SlabFoam.colourMatrix N S P.other y = 0)
    (x : Fin (D.resolution rA).numEdges → Finset (Fin N)) :
    SlabFoam.colourMatrix N
        (((h.sectionSlab hr hD hne hc).stack S).stack (h.retractSlab hr hD hne hc)) γ x =
      SlabFoam.colourMatrix N (riseSlab hne hc) γ P.top *
        SlabFoam.colourMatrix N (fallSlab hne hc) P.top x *
        (SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).slab 1) P.top P.collapsed *
          SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).symm.slab 1) P.collapsed
            P.top) *
        (SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).slab 1) P.top P.collapsed *
          SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).symm.slab 1) P.collapsed
            P.top * (SlabFoam.colourMatrix N S P.top P.top -
              SlabFoam.colourMatrix N S P.other P.other)) := by
  obtain ⟨r₁, r₂, r₃⟩ := P.rows
  have hq := (h.colourMatrix_retract_section hr hD hne hc hγ).2 P
  have sb : ∀ y, SlabFoam.colourMatrix N ((h.sectionSlab hr hD hne hc).stack S) γ y =
      SlabFoam.colourMatrix N (h.sectionSlab hr hD hne hc) γ P.top *
          SlabFoam.colourMatrix N S P.top y +
        SlabFoam.colourMatrix N (h.sectionSlab hr hD hne hc) γ P.other *
          SlabFoam.colourMatrix N S P.other y := fun y => by
    rw [SlabFoam.colourMatrix_stack _ _ (D.isFillable_resolution r),
      mul_apply_of_row₂ P.top_ne_other fun y hy => ?_]
    rw [r₁] at hy
    exact P.opening y (mul_ne_zero_iff.1 hy).2
  rw [SlabFoam.colourMatrix_stack _ _ (D.isFillable_resolution r),
    mul_apply_of_row₂ P.top_ne_other fun y hy => ?_, sb, sb, hS' _ P.top_ne_other,
    hS _ P.top_ne_other.symm, r₁, r₁, r₂, r₃]
  · linear_combination (SlabFoam.colourMatrix N (riseSlab hne hc) γ P.top *
      SlabFoam.colourMatrix N (fallSlab hne hc) P.top x *
      (SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).slab 1) P.top P.collapsed *
        SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).symm.slab 1) P.collapsed
          P.top) * SlabFoam.colourMatrix N S P.other P.other) * hq
  · rw [sb] at hy
    by_contra hn
    rw [not_or] at hn
    exact hy (by rw [hS y hn.1, hS' y hn.2, mul_zero, mul_zero, add_zero])

open Classical in
/-- **With a detour at the middle crossing the section and the retraction give a sign.** -/
theorem colourMatrix_detour (hγ : (D.resolution rA).IsColouring γ) :
    (∀ x, x ≠ γ → SlabFoam.colourMatrix N (h.detourSlab hr hD hne hc hneT hcT) γ x = 0) ∧
      SlabFoam.colourMatrix N (h.detourSlab hr hD hne hc hneT hcT) γ γ ^ 2 = 1 := by
  set B := SlabFoam.colourMatrix N (riseSlab hneT hcT) *
    SlabFoam.colourMatrix N (fallSlab hneT hcT) with hB
  have hmid : ∀ {m : Fin (D.resolution r).numEdges → Finset (Fin N)},
      (D.pieceWeb (D.isThinning_pieceThickness r)).IsColouring m → ∀ {a z : Fin N},
      D.webColour (D.pieceThickness r) m (D.exitPiece (c 0, l)) = {a} →
      D.webColour (D.pieceThickness r) m (D.entryPiece (c 1, !l)) = {z} →
      (∀ y, y ≠ m → B m y = 0) ∧ (a = z → B m m = 0) ∧ (a ≠ z → B m m ^ 2 =
        algebraMap (MvPolynomial (Fin N) ℤ) _ (MvPolynomial.X a - MvPolynomial.X z) ^ 2) :=
    fun hm _ _ ha hz => h.colourMatrix_middle_detour hr hD hneT hcT hm ha hz
  have hb : ∀ {δ : Fin (D.resolution rA).numEdges → Finset (Fin N)}
      (P : h.MiddlePath hr hD hne hc δ), ∃ z,
        D.webColour (D.pieceThickness r) P.top (D.entryPiece (c 1, !l)) = {z} := fun P =>
    Finset.card_eq_one.1 ((((isPieceColouring_webColour_iff (D.isThinning_pieceThickness r)).2
      P.isColouring_top).card _).trans (hD.pieceThickness_exitPiece r _).2)
  have e : ∀ {δ : Fin (D.resolution rA).numEdges → Finset (Fin N)},
      (D.resolution rA).IsColouring δ → ∀ (P : h.MiddlePath hr hD hne hc δ) x,
      SlabFoam.colourMatrix N (h.detourSlab hr hD hne hc hneT hcT) δ x =
        SlabFoam.colourMatrix N (riseSlab hne hc) δ P.top *
          SlabFoam.colourMatrix N (fallSlab hne hc) P.top x *
          (SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).slab 1) P.top P.collapsed *
            SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).symm.slab 1) P.collapsed
              P.top) *
          (SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).slab 1) P.top P.collapsed *
            SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).symm.slab 1) P.collapsed
              P.top * (B P.top P.top - B P.other P.other)) := fun {δ} hδ P x => by
    obtain ⟨z, hz⟩ := hb P
    have st : SlabFoam.colourMatrix N ((riseSlab hneT hcT).stack (fallSlab hneT hcT)) = B :=
      SlabFoam.colourMatrix_stack _ _ (D.isFillable_resolution rT)
    rw [detourSlab, h.colourMatrix_sandwich hr hD hne hc hδ P
      (by rw [st]; exact (hmid P.isColouring_top P.side_top hz).1)
      (by rw [st]; exact (hmid P.isColouring_other P.side_other (P.middle ▸ hz)).1), st]
  have diag : ∀ δ x, (D.resolution rA).IsColouring δ → x ≠ δ →
      SlabFoam.colourMatrix N (h.detourSlab hr hD hne hc hneT hcT) δ x = 0 :=
    fun δ x hδ hx => by
      obtain ⟨Q⟩ := h.exists_middlePath hr hD hne hc hδ
      rw [e hδ Q, not_ne_iff.1 (mt (Q.fall x) hx), mul_zero, zero_mul, zero_mul]
  refine ⟨fun x hx => diag γ x hγ hx, ?_⟩
  obtain ⟨P⟩ := h.exists_middlePath hr hD hne hc hγ
  obtain ⟨z, hz⟩ := hb P
  obtain ⟨-, zμ, sμ⟩ := hmid P.isColouring_top P.side_top hz
  obtain ⟨-, zν, sν⟩ := hmid P.isColouring_other
    P.side_other (P.middle ▸ hz)
  obtain ⟨-, hR, hR'⟩ := h.colourMatrix_section_fall hr hD hne hc hγ P
  have hdeg := (((hasWeightDegree_membrane (N := N) (D.isSquareStep_resolution hne hc) (.inl rfl)
      (.inl hc)).stack (h.hasWeightDegree_pinchSlab hr hD)).stack
    ((hasWeightDegree_membrane (N := N) (D.isSquareStep_resolution hneT hcT) (.inl rfl)
      (.inl hcT)).stack (hasWeightDegree_membrane (N := N)
        (D.isSquareStep_resolution_symm hneT hcT) (.inr rfl) (.inr hcT)))).stack
    ((h.hasWeightDegree_pinchSlab hr hD).stack (hasWeightDegree_membrane (N := N)
      (D.isSquareStep_resolution_symm hne hc) (.inr rfl) (.inr hc)))
  obtain ⟨n, hn⟩ : ∃ n : ℤ,
      SlabFoam.colourMatrix N (h.detourSlab hr hD hne hc hneT hcT) γ γ = n :=
    (exists_int_of_diagonal hdeg diag hγ).1 (by norm_num)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, SlabFoam.colourMatrix N
      ((h.sectionSlab hr hD hne hc).stack (fallSlab hne hc)) γ γ = m := by
    rcases sq_eq_one_iff.1 hR with hR | hR
    exacts [⟨1, by simp [hR]⟩, ⟨-1, by simp [hR]⟩]
  rw [e hγ P] at hn ⊢
  rw [hR'] at hR hm
  set t := SlabFoam.colourMatrix N (riseSlab hne hc) γ P.top *
    SlabFoam.colourMatrix N (fallSlab hne hc) P.top γ
  set q := SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).slab 1) P.top P.collapsed *
    SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).symm.slab 1) P.collapsed P.top
  set x := algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
    (MvPolynomial.X P.fst - MvPolynomial.X P.snd) with hx
  have hqx : q ^ 2 * x ^ 2 = 1 := by
    rw [← hR, hx, ← P.roundTrip]
    ring
  rw [mul_pow, hR, one_mul]
  by_cases hzp : P.fst = z
  · rw [zμ hzp, zero_sub, mul_pow, neg_sq, sν fun hh => P.fst_ne_snd (hzp.trans hh.symm), ← hzp,
      ← hqx, hx, ← map_pow, ← map_pow]
    congr 2
    ring
  by_cases hzq : P.snd = z
  · rw [zν hzq, sub_zero, mul_pow, sμ hzp, ← hzq, ← hqx]
  have key := sq_add_eq_one_of_sq P.fst_ne_snd hzp hzq (a := -(q * B P.other P.other))
    (b := q * B P.top P.top) (n := m * n) ?_ ?_ ?_
  · linear_combination key
  · push_cast
    rw [← hm, ← hn]
    linear_combination (-(q * (B P.top P.top - B P.other P.other))) * hR
  · linear_combination (q ^ 2 * x ^ 2) * sν hzq + algebraMap (MvPolynomial (Fin N) ℤ) _
      (MvPolynomial.X P.snd - MvPolynomial.X z) ^ 2 * hqx
  · linear_combination (q ^ 2 * x ^ 2) * sμ hzp + algebraMap (MvPolynomial (Fin N) ℤ) _
      (MvPolynomial.X P.fst - MvPolynomial.X z) ^ 2 * hqx

open Classical in
/-- **The detour squares to one.** -/
theorem colourMatrix_detour_sq {δ : Fin (D.resolution rA).numEdges → Finset (Fin N)}
    (hγ : (D.resolution rA).IsColouring γ) :
    SlabFoam.colourMatrix N ((h.detourSlab hr hD hne hc hneT hcT).stack
      (h.detourSlab hr hD hne hc hneT hcT)) γ δ = if γ = δ then 1 else 0 := by
  obtain ⟨off, sq⟩ := h.colourMatrix_detour hr hD hne hc hneT hcT hγ
  rw [SlabFoam.colourMatrix_stack _ _ (D.isFillable_resolution rA),
    mul_apply_of_row fun x hx => by_contra fun hn => hx (off x hn)]
  by_cases e : γ = δ
  · subst e
    rw [if_pos rfl, ← sq, pow_two]
  · rw [if_neg e, off δ fun hh => e hh.symm, mul_zero]

open Classical in
/-- **The step down and the retraction tell vectors apart.** -/
theorem eq_zero_of_vecMul_middle {v : ColourFunction N (D.resolution r)}
    (hv : ∀ ν, ¬ (D.resolution r).IsColouring ν → v ν = 0)
    (h₁ : Matrix.vecMul v (SlabFoam.colourMatrix N (fallSlab hne hc)) = 0)
    (h₂ : Matrix.vecMul v (SlabFoam.colourMatrix N (h.retractSlab hr hD hne hc)) = 0) :
    v = 0 := by
  have hA : (rA (c 2) : ℕ) = 0 := by have := hr.third; omega
  have hne' : ∀ x, x ≠ c 2 → rA x = r x := fun x hx => (hne x hx).symm
  have gA := D.isThinning_pieceThickness rA
  have gM := D.isThinning_pieceThickness r
  have gW := h.isThinning_digon hr hD
  obtain ⟨-, hF⟩ := isPieceStep_riseSlab (N := N) hD hne hc
  have hK := isPieceStep_slab (N := N) gM gW (h.isCycleStep_digon hr hD)
  have hO := isPieceStep_slab (N := N) gW gM (h.isCycleStep_digon hr hD).symm
  obtain ⟨e0, -, e21⟩ := h.digonThickness_exit hr hD
  have x1 := fun (s : D.State) x => (hD.pieceThickness_exitPiece s x).1
  have t3 : D.pieceThickness r (.inr (c 2, 3)) = 0 ∧ D.pieceThickness rA (.inr (c 2, 3)) = 1 := by
    simp [pieceThickness_smooth hD hA, pieceThickness_crossing hD hr.third]
  -- colourings that can go down
  have straight : ∀ μ, (D.pieceWeb gM).IsColouring μ →
      D.webColour (D.pieceThickness r) μ (D.exitPiece (c 0, l)) =
        D.webColour (D.pieceThickness r) μ (D.exitPiece (c 2, l)) →
      ∃ γ, SlabFoam.colourMatrix N (fallSlab hne hc) μ γ ≠ 0 ∧ v μ = 0 := fun μ hμ hl => by
    obtain ⟨a, κ, hκ, hs⟩ :=
      h.exists_below hr hD hne' hA ((isPieceColouring_webColour_iff gM).2 hμ) hl
    obtain ⟨γ, -, -, dμ⟩ := hF.exists_entry hμ hκ hs
    refine ⟨γ, dμ, ?_⟩
    have k := congrFun h₁ γ
    erw [vecMul_apply_of_column fun x hx => hF.eq_of_column t3.1 t3.2 hx dμ] at k
    exact (mul_eq_zero.1 k).resolve_right dμ
  funext ν
  by_contra hvν
  have hν : (D.pieceWeb gM).IsColouring ν := by_contra fun k => hvν (hv ν k)
  have kν := (isPieceColouring_webColour_iff gM).2 hν
  by_cases hl : D.webColour (D.pieceThickness r) ν (D.exitPiece (c 0, l)) =
      D.webColour (D.pieceThickness r) ν (D.exitPiece (c 2, l))
  · exact hvν (straight ν hν hl).choose_spec.2
  -- its collapse opens to one that can go down
  obtain ⟨a, κ, ha, hκ, hsK⟩ := h.exists_collapse hr hD kν
  obtain ⟨ω, hω, rfl, kω⟩ := hK.exists_entry hν hκ hsK
  have pair := h.digon_pigments hr hD hκ
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 ((hκ.card (D.exitPiece (c 2, l))).trans (e21 l))
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 ((hκ.card (D.exitPiece (c 2, !l))).trans (e21 _))
  rw [hp, hq] at pair
  obtain ⟨κμ, hκμ, hsO⟩ := h.exists_open hr hD hκ (a := p) (by rw [pair]; simp)
  obtain ⟨μ, hμ, rfl, oμ⟩ := hO.exists_entry hω hκμ hsO
  have straightOf : ∀ {b : Fin N} {x}, D.IsPigmentChange b (D.digonThickness l c r)
      (D.pieceThickness r) (D.webColour (D.digonThickness l c r) ω)
      (D.webColour (D.pieceThickness r) x) → b = p →
      D.webColour (D.pieceThickness r) x (D.exitPiece (c 0, l)) =
        D.webColour (D.pieceThickness r) x (D.exitPiece (c 2, l)) := fun {b x} hb e => by
    rw [(h.open_pigment hr hD hκ hb).1, hb.eq_of_eq (by rw [x1, e21]), hp, e]
  obtain ⟨γ, dμ, -⟩ := straight μ hμ (straightOf hsO rfl)
  have k := congrFun h₂ γ
  rw [retractSlab, SlabFoam.colourMatrix_stack _ _ (D.isFillable_resolution r), pinchSlab,
    SlabFoam.colourMatrix_stack _ _ gW.isFillable, ← Matrix.vecMul_vecMul,
    ← Matrix.vecMul_vecMul] at k
  erw [vecMul_apply_of_column fun x hx => hF.eq_of_column t3.1 t3.2 hx dμ,
    vecMul_apply_of_column fun x hx => hO.eq_of_column e0 (x1 r _) hx oμ] at k
  replace k := (mul_eq_zero.1 ((mul_eq_zero.1 k).resolve_right dμ)).resolve_right oμ
  have hterm : ∀ x, x ≠ ν →
      v x * SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).slab 1) x ω = 0 := by
    intro x hxν
    by_contra hne0
    obtain ⟨hvx, hx⟩ := mul_ne_zero_iff.1 hne0
    obtain ⟨hxc, -, b, hb⟩ := hK.exists_of_ne_zero hx
    obtain ⟨-, hmem⟩ := h.open_pigment hr hD hκ hb.symm
    rw [pair, Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hvx (straight x hxc (straightOf hb.symm rfl)).choose_spec.2
    · obtain ⟨-, hma⟩ := h.open_pigment hr hD hκ hsK.symm
      rw [pair, Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at hma
      rcases hma with rfl | rfl
      · exact hl (straightOf hsK.symm rfl)
      · exact hxν (webColour_injective (hb.symm.unique hsK.symm))
  change ∑ x, v x * SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).slab 1) x ω = 0 at k
  rw [Finset.sum_eq_single ν (fun x _ hx => hterm x hx) fun hh => absurd (Finset.mem_univ _) hh]
    at k
  exact hvν ((mul_eq_zero.1 k).resolve_right kω)

end IsBraidTriangle

end DrawnDiagram

end GlFoam
