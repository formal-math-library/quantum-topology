/-
The matrices of the turn at a middle corner of a braid-like third move.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdMiddle

/-!
# The matrices of the turn and its way back

The turn goes up by the section and down at the first crossing, the way back up at the first
crossing and down by the retraction.  Of the two openings of a collapsed digon exactly one can go
down at the first crossing, and down and up again there squares to the square of the difference of
their pigments.  So turn and way back are a sign, and the way back is injective.

* `GlFoam.DrawnDiagram.IsBraidTriangle.MiddlePath.straight_first_iff`: the opening that goes down
  at the first crossing.
* `GlFoam.DrawnDiagram.IsBraidTriangle.colourMatrix_turn_sq`: turn and back twice.
* `GlFoam.DrawnDiagram.IsBraidTriangle.eq_zero_of_vecMul_turn`: the way back is injective.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {l : Bool} {c : Fin 3 → Fin D.numCrossings}
  {r rA rC : D.State}

namespace IsBraidTriangle

variable (h : D.IsBraidTriangle l c) (hr : IsMiddleCorner c r) (hD : D.IsUncoloured)
  (hne : ∀ x, x ≠ c 2 → r x = rA x) (hc : (r (c 2) : ℕ) = rA (c 2) + 1)
  (hneC : ∀ x, x ≠ c 0 → r x = rC x) (hcC : (r (c 0) : ℕ) = rC (c 0) + 1)
  {γ : Fin (D.resolution rA).numEdges → Finset (Fin N)}

/-- Going straight on at the first crossing, in the pigments of the side of the digon. -/
theorem isStraightAt_first_iff (hr : IsMiddleCorner c r) (hD : D.IsUncoloured)
    {κ : D.Piece → Finset (Fin N)} (hκ : D.IsPieceColouring (D.pieceThickness r) κ) :
    D.IsStraightAt (c 0) κ ↔ κ (D.entryPiece (c 0, !l)) = κ (D.exitPiece (c 0, l)) := by
  obtain ⟨d01, d67, -, -, e2, e2'⟩ := hκ.disjoint (c := c 0)
    (by simp [pieceThickness_crossing hD hr.first])
  rw [IsStraightAt]
  cases l <;> simp only [entryPiece, exitPiece, Bool.not_false, Bool.not_true, cond_false,
    cond_true]
  constructor <;> intro e
  · rw [← Finset.union_sdiff_cancel_right d01, ← e2, e2', e,
      Finset.union_sdiff_cancel_left d67]
  · rw [← Finset.union_sdiff_cancel_left d01, ← e2, e2', e,
      Finset.union_sdiff_cancel_right d67]

/-- The pigments at the first crossing of the two openings. -/
theorem MiddlePath.pigments_first (P : h.MiddlePath hr hD hne hc γ) :
    D.webColour (D.pieceThickness r) P.top (D.exitPiece (c 0, !l)) = {P.snd} ∧
      D.webColour (D.pieceThickness r) P.other (D.exitPiece (c 0, !l)) = {P.fst} ∧
      ∀ b, D.webColour (D.pieceThickness r) P.top (D.entryPiece (c 0, b)) =
        D.webColour (D.pieceThickness r) P.other (D.entryPiece (c 0, b)) := by
  have gM := D.isThinning_pieceThickness r
  have gW := h.isThinning_digon hr hD
  obtain ⟨e0, e2, -⟩ := h.digonThickness_exit hr hD
  have x1 := fun x => (hD.pieceThickness_exitPiece r x).1
  have hK := isPieceStep_slab (N := N) gM gW (h.isCycleStep_digon hr hD)
  obtain ⟨-, hω, a, ha⟩ := hK.exists_of_ne_zero P.collapse_ne
  have kω := (isPieceColouring_webColour_iff gW).2 hω
  obtain ⟨a', κ, hp, hκ, hs⟩ := h.exists_collapse hr hD
    ((isPieceColouring_webColour_iff gM).2 P.isColouring_other)
  obtain ⟨ω', -, rfl, kω'⟩ := hK.exists_entry P.isColouring_other hκ hs
  obtain rfl := P.collapse_other _ kω'
  obtain ⟨hat, hma⟩ := h.open_pigment hr hD kω ha.symm
  rw [P.side_top, Finset.singleton_inj] at hat
  subst hat
  rw [P.side_other, Finset.singleton_inj] at hp
  subst hp
  obtain ⟨-, hmb⟩ := h.open_pigment hr hD kω hs.symm
  have hset : D.webColour (D.digonThickness l c r) P.collapsed (D.exitPiece (c 0, !l)) =
      {P.fst, P.snd} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hma (Finset.singleton_subset_iff.2 hmb))
    (by rw [kω.card, e2, Finset.card_pair P.fst_ne_snd])).symm
  obtain ⟨n₁, i₁⟩ := ha.of_succ (x := D.exitPiece (c 0, !l)) (by rw [e2, x1])
  obtain ⟨n₂, i₂⟩ := hs.of_succ (x := D.exitPiece (c 0, !l)) (by rw [e2, x1])
  refine ⟨?_, ?_, fun b => ?_⟩
  · rw [← Finset.erase_insert n₁, ← i₁, hset,
      Finset.erase_insert (by simpa using P.fst_ne_snd)]
  · rw [← Finset.erase_insert n₂, ← i₂, hset, Finset.pair_comm,
      Finset.erase_insert (by simpa using P.fst_ne_snd.symm)]
  · have e1 : D.digonThickness l c r (D.entryPiece (c 0, b)) =
        D.pieceThickness r (D.entryPiece (c 0, b)) := by
      rw [(hD.pieceThickness_exitPiece r _).2, entryPiece, h.digonThickness_eq hr hD]
      cases l <;> cases b <;> rfl
    rw [← ha.eq_of_eq e1, hs.eq_of_eq e1]

/-- **Exactly one opening goes down at the first crossing.** -/
theorem MiddlePath.straight_first_iff (P : h.MiddlePath hr hD hne hc γ) :
    D.IsStraightAt (c 0) (D.webColour (D.pieceThickness r) P.top) ↔
      ¬ D.IsStraightAt (c 0) (D.webColour (D.pieceThickness r) P.other) := by
  have kt := (isPieceColouring_webColour_iff (D.isThinning_pieceThickness r)).2 P.isColouring_top
  have ko := (isPieceColouring_webColour_iff (D.isThinning_pieceThickness r)).2 P.isColouring_other
  obtain ⟨ht, -, hentry⟩ := P.pigments_first
  rw [isStraightAt_first_iff (l := l) hr hD kt, isStraightAt_first_iff (l := l) hr hD ko,
    ← hentry, P.side_top, P.side_other]
  have hl := P.side_top
  obtain ⟨-, -, -, -, e2, e2'⟩ := kt.disjoint (c := c 0)
    (by simp [pieceThickness_crossing hD hr.first])
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1
    ((kt.card (D.entryPiece (c 0, !l))).trans (hD.pieceThickness_exitPiece r _).2)
  have hmem : z ∈ ({P.fst, P.snd} : Finset (Fin N)) := by
    cases l <;> simp only [entryPiece, exitPiece, Bool.not_false, Bool.not_true, cond_false,
      cond_true] at hz hl ht <;> rw [e2, hz, hl, ht] at e2' <;>
      simpa [eq_comm, or_comm] using (Finset.ext_iff.1 e2' z).1 (by simp)
  rw [hz, Finset.singleton_inj, Finset.singleton_inj]
  rw [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact iff_of_true rfl P.fst_ne_snd
  · exact iff_of_false P.fst_ne_snd.symm fun k => k rfl

include hr hD in
/-- **Down and up at the first crossing** is diagonal, zero at the colourings that do not go
straight on there, and otherwise squares to the square of the difference of the two pigments. -/
theorem colourMatrix_first_detour {ν : Fin (D.resolution r).numEdges → Finset (Fin N)}
    (hν : (D.pieceWeb (D.isThinning_pieceThickness r)).IsColouring ν) {a b : Fin N}
    (ha : D.webColour (D.pieceThickness r) ν (D.exitPiece (c 0, l)) = {a})
    (hb : D.webColour (D.pieceThickness r) ν (D.exitPiece (c 0, !l)) = {b}) :
    (∀ x, x ≠ ν → SlabFoam.colourMatrix N
        ((fallSlab hneC hcC).stack (riseSlab hneC hcC)) ν x = 0) ∧
      (¬ D.IsStraightAt (c 0) (D.webColour (D.pieceThickness r) ν) →
        SlabFoam.colourMatrix N ((fallSlab hneC hcC).stack (riseSlab hneC hcC)) ν ν = 0) ∧
      (D.IsStraightAt (c 0) (D.webColour (D.pieceThickness r) ν) → SlabFoam.colourMatrix N
        ((fallSlab hneC hcC).stack (riseSlab hneC hcC)) ν ν ^ 2 =
          algebraMap (MvPolynomial (Fin N) ℤ) _ (MvPolynomial.X a - MvPolynomial.X b) ^ 2) := by
  classical
  have gM := D.isThinning_pieceThickness r
  have gC := D.isThinning_pieceThickness rC
  have hC : (rC (c 0) : ℕ) = 0 := by have := hr.first; omega
  obtain ⟨hU, hF⟩ := isPieceStep_riseSlab (N := N) hD hneC hcC
  have t3 : D.pieceThickness rC (.inr (c 0, 3)) = 1 ∧ D.pieceThickness r (.inr (c 0, 3)) = 0 := by
    simp [pieceThickness_smooth hD hC, pieceThickness_crossing hD hr.first]
  have t4 : D.pieceThickness r (.inr (c 0, 4)) = 1 ∧ D.pieceThickness rC (.inr (c 0, 4)) = 0 := by
    simp [pieceThickness_smooth hD hC, pieceThickness_crossing hD hr.first]
  have kM := (isPieceColouring_webColour_iff gM).2 hν
  have back : ∀ τ, SlabFoam.colourMatrix N (fallSlab hneC hcC) ν τ ≠ 0 →
      D.IsStraightAt (c 0) (D.webColour (D.pieceThickness r) ν) ∧
      (∀ x, SlabFoam.colourMatrix N (riseSlab hneC hcC) τ x ≠ 0 → x = ν) ∧
      SlabFoam.colourMatrix N (riseSlab hneC hcC) τ ν ≠ 0 := fun τ hτ => by
    obtain ⟨-, hτc, e, he⟩ := hF.exists_of_ne_zero hτ
    obtain ⟨ν', -, k, uν⟩ := hU.exists_entry hτc kM he.symm
    obtain rfl : ν = ν' := (webColour_injective k).symm
    obtain ⟨s16, -⟩ := ((isPieceColouring_webColour_iff gC).2 hτc).straight (c := c 0)
      (by simp [pieceThickness_smooth hD hC]) (by simp [pieceThickness_smooth hD hC])
    refine ⟨?_, fun x hx => hU.eq_of_row t3.1 t3.2 hx uν, uν⟩
    rw [IsStraightAt] at s16 ⊢
    rwa [← he.eq_of_eq (by
        simp [pieceThickness_smooth hD hC, pieceThickness_crossing hD hr.first]),
      ← he.eq_of_eq (by
        simp [pieceThickness_smooth hD hC, pieceThickness_crossing hD hr.first])]
  rw [SlabFoam.colourMatrix_stack _ _ (D.isFillable_resolution rC)]
  have off : ∀ x, (∀ τ, SlabFoam.colourMatrix N (fallSlab hneC hcC) ν τ ≠ 0 →
      SlabFoam.colourMatrix N (riseSlab hneC hcC) τ x = 0) →
      (SlabFoam.colourMatrix N (fallSlab hneC hcC) *
        SlabFoam.colourMatrix N (riseSlab hneC hcC)) ν x = 0 := fun x hx => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun τ _ => ?_
    by_cases hτ : SlabFoam.colourMatrix N (fallSlab hneC hcC) ν τ = 0
    · rw [hτ, zero_mul]
    · rw [hx τ hτ, mul_zero]
  refine ⟨fun x hx => off x fun τ hτ => by_contra fun hd => hx ((back τ hτ).2.1 x hd),
    fun e => off ν fun τ hτ => absurd (back τ hτ).1 e, fun e => ?_⟩
  obtain ⟨u, κC, hκC, hs⟩ :=
    exists_smoothen hD (fun x hx => (hneC x hx).symm) hr.first hC kM e
  obtain ⟨τ, -, rfl, dν⟩ := hF.exists_entry hν hκC hs
  erw [mul_apply_of_row fun x hx => hF.eq_of_row t4.1 t4.2 hx dν, mul_comm]
  obtain ⟨s16, s07, -⟩ := hκC.straight (c := c 0)
    (by simp [pieceThickness_smooth hD hC]) (by simp [pieceThickness_smooth hD hC])
  have keep : ∀ k : Fin 8, k = 6 ∨ k = 7 →
      D.webColour (D.pieceThickness rC) τ (.inr (c 0, k)) =
        D.webColour (D.pieceThickness r) ν (.inr (c 0, k)) := fun k hk => hs.eq_of_eq (by
    rcases hk with rfl | rfl <;>
      simp [pieceThickness_smooth hD hC, pieceThickness_crossing hD hr.first])
  rw [IsStraightAt, keep 6 (.inl rfl)] at s16
  rw [keep 7 (.inr rfl)] at s07
  have H := fun p q => roundTrip_membrane_sq hD (D.isSquareStep_resolution hneC hcC)
    (D.isSquareStep_resolution_symm hneC hcC) (.inl rfl) (.inr rfl) hC hr.first (back τ dν).2.2
    dν (p := p) (q := q)
  erw [webColour_pieceThickness] at s16 s07
  cases l <;> simp only [exitPiece, Bool.not_false, Bool.not_true, cond_false, cond_true]
    at ha hb
  · refine (H _ _ (s16.trans hb) (s07.trans ha)).trans ?_
    rw [← map_pow, ← map_pow]
    congr 1
    ring
  · exact H _ _ (s16.trans ha) (s07.trans hb)

/-- Down at the first crossing after the section, up again and the retraction. -/
noncomputable def turnSlab : SlabFoam (D.resolution rA) (D.resolution rA) :=
  ((h.sectionSlab hr hD hne hc).stack ((fallSlab hneC hcC).stack (riseSlab hneC hcC))).stack
    (h.retractSlab hr hD hne hc)

open Classical in
/-- **Turn and back are a sign.** -/
theorem colourMatrix_turnSlab (hγ : (D.resolution rA).IsColouring γ) :
    (∀ x, x ≠ γ → SlabFoam.colourMatrix N (h.turnSlab hr hD hne hc hneC hcC) γ x = 0) ∧
      SlabFoam.colourMatrix N (h.turnSlab hr hD hne hc hneC hcC) γ γ ^ 2 = 1 := by
  obtain ⟨P⟩ := h.exists_middlePath hr hD hne hc hγ
  obtain ⟨ht, ho, -⟩ := P.pigments_first
  obtain ⟨oμ, zμ, sμ⟩ :=
    colourMatrix_first_detour hr hD hneC hcC P.isColouring_top P.side_top ht
  obtain ⟨oν, zν, sν⟩ :=
    colourMatrix_first_detour hr hD hneC hcC P.isColouring_other P.side_other ho
  rw [turnSlab]
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [h.colourMatrix_sandwich hr hD hne hc hγ P oμ oν, not_ne_iff.1 (mt (P.fall x) hx),
      mul_zero, zero_mul, zero_mul]
  obtain ⟨-, hR, hR'⟩ := h.colourMatrix_section_fall hr hD hne hc hγ P
  rw [hR'] at hR
  rw [h.colourMatrix_sandwich hr hD hne hc hγ P oμ oν, mul_pow, hR, one_mul]
  rw [mul_pow, P.roundTrip, mul_comm] at hR
  by_cases e : D.IsStraightAt (c 0) (D.webColour (D.pieceThickness r) P.top)
  · rw [zν ((P.straight_first_iff).1 e), sub_zero, mul_pow, sμ e, hR]
  · rw [zμ e, zero_sub, mul_pow, neg_sq, sν (not_not.1 (mt (P.straight_first_iff).2 e))]
    refine Eq.trans ?_ hR
    rw [← map_pow, ← map_pow]
    congr 2
    ring

open Classical in
/-- **The turn and the way back, twice, are one.** -/
theorem colourMatrix_turn_sq {δ : Fin (D.resolution rA).numEdges → Finset (Fin N)}
    (hγ : (D.resolution rA).IsColouring γ) :
    SlabFoam.colourMatrix N
      ((((h.sectionSlab hr hD hne hc).stack (fallSlab hne hc)).stack
          (h.turnSlab hr hD hne hc hneC hcC)).stack
        (((h.sectionSlab hr hD hne hc).stack (fallSlab hne hc)).stack
          (h.turnSlab hr hD hne hc hneC hcC))) γ δ = if γ = δ then 1 else 0 := by
  obtain ⟨P⟩ := h.exists_middlePath hr hD hne hc hγ
  obtain ⟨off, sq, -⟩ := h.colourMatrix_section_fall hr hD hne hc hγ P
  obtain ⟨off', sq'⟩ := h.colourMatrix_turnSlab hr hD hne hc hneC hcC hγ
  have e : ∀ x, SlabFoam.colourMatrix N
      (((h.sectionSlab hr hD hne hc).stack (fallSlab hne hc)).stack
        (h.turnSlab hr hD hne hc hneC hcC)) γ x =
      SlabFoam.colourMatrix N
          ((h.sectionSlab hr hD hne hc).stack (fallSlab hne hc)) γ γ *
        SlabFoam.colourMatrix N (h.turnSlab hr hD hne hc hneC hcC) γ x := fun x => by
    rw [SlabFoam.colourMatrix_stack _ _ (D.isFillable_resolution rA),
      mul_apply_of_row fun y hy => by_contra fun hn => hy (off y hn)]
  rw [SlabFoam.colourMatrix_stack _ _ (D.isFillable_resolution rA),
    mul_apply_of_row fun x hx => by_contra fun hn => hx (by rw [e, off' x hn, mul_zero])]
  by_cases hd : γ = δ
  · subst hd
    rw [if_pos rfl, e, ← pow_two, mul_pow, sq, sq', mul_one]
  · rw [if_neg hd, e δ, off' δ fun hh => hd hh.symm, mul_zero, mul_zero]

open Classical in
/-- **The way back is injective.** -/
theorem eq_zero_of_vecMul_turn {v : ColourFunction N (D.resolution rC)}
    (hv : ∀ ν, ¬ (D.resolution rC).IsColouring ν → v ν = 0)
    (h₂ : Matrix.vecMul v (SlabFoam.colourMatrix N
      ((riseSlab hneC hcC).stack (h.retractSlab hr hD hne hc))) = 0) :
    v = 0 := by
  have hA : (rA (c 2) : ℕ) = 0 := by have := hr.third; omega
  have hC : (rC (c 0) : ℕ) = 0 := by have := hr.first; omega
  obtain ⟨h01, h02, h12⟩ := h.ne
  have gM := D.isThinning_pieceThickness r
  have gC := D.isThinning_pieceThickness rC
  have gW := h.isThinning_digon hr hD
  obtain ⟨hU, -⟩ := isPieceStep_riseSlab (N := N) hD hneC hcC
  obtain ⟨-, hF⟩ := isPieceStep_riseSlab (N := N) hD hne hc
  have hK := isPieceStep_slab (N := N) gM gW (h.isCycleStep_digon hr hD)
  have hO := isPieceStep_slab (N := N) gW gM (h.isCycleStep_digon hr hD).symm
  obtain ⟨e0, -, -⟩ := h.digonThickness_exit hr hD
  have x1 := fun x => (hD.pieceThickness_exitPiece r x).1
  have t3 : D.pieceThickness r (.inr (c 2, 3)) = 0 ∧ D.pieceThickness rA (.inr (c 2, 3)) = 1 := by
    simp [pieceThickness_smooth hD hA, pieceThickness_crossing hD hr.third]
  have t4 : D.pieceThickness rC (.inr (c 0, 4)) = 0 ∧ D.pieceThickness r (.inr (c 0, 4)) = 1 := by
    simp [pieceThickness_smooth hD hC, pieceThickness_crossing hD hr.first]
  set y := Matrix.vecMul v (SlabFoam.colourMatrix N (riseSlab hneC hcC))
  rw [SlabFoam.colourMatrix_stack _ _ (D.isFillable_resolution r),
    ← Matrix.vecMul_vecMul] at h₂
  -- what comes up goes straight on at the first crossing
  have straight : ∀ ν, y ν ≠ 0 →
      (D.pieceWeb gM).IsColouring ν ∧
        D.IsStraightAt (c 0) (D.webColour (D.pieceThickness r) ν) := fun ν hν => by
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (f := fun x => v x *
      SlabFoam.colourMatrix N (riseSlab hneC hcC) x ν) hν
    obtain ⟨hxc, hνc, a, ha⟩ := hU.exists_of_ne_zero (mul_ne_zero_iff.1 hx).2
    obtain ⟨s16, -⟩ := ((isPieceColouring_webColour_iff gC).2 hxc).straight (c := c 0)
      (by simp [pieceThickness_smooth hD hC]) (by simp [pieceThickness_smooth hD hC])
    refine ⟨hνc, ?_⟩
    rw [IsStraightAt] at s16 ⊢
    rwa [ha.eq_of_eq (by
        simp [pieceThickness_smooth hD hC, pieceThickness_crossing hD hr.first]),
      ha.eq_of_eq (by simp [pieceThickness_smooth hD hC, pieceThickness_crossing hD hr.first])]
  have h₁ : Matrix.vecMul y (SlabFoam.colourMatrix N (fallSlab hne hc)) = 0 := by
    funext γ
    by_cases hγ : (D.resolution rA).IsColouring γ
    swap
    · refine Finset.sum_eq_zero fun x _ => ?_
      show y x * SlabFoam.colourMatrix N (fallSlab hne hc) x γ = 0
      rw [SlabFoam.colourMatrix_eq_zero _ fun k => hγ k.2, mul_zero]
    obtain ⟨P⟩ := h.exists_middlePath hr hD hne hc hγ
    have col := fun x hx => hF.eq_of_column t3.1 t3.2 (γ₁ := x) hx P.fall_ne
    erw [vecMul_apply_of_column col]
    by_contra hne0
    have hy : y P.top ≠ 0 := (mul_ne_zero_iff.1 hne0).1
    have hyo : y P.other = 0 := by_contra fun k =>
      (P.straight_first_iff).1 (straight _ hy).2 (straight _ k).2
    have k := congrFun h₂ γ
    rw [retractSlab, SlabFoam.colourMatrix_stack _ _ (D.isFillable_resolution r), pinchSlab,
      SlabFoam.colourMatrix_stack _ _ gW.isFillable, ← Matrix.vecMul_vecMul,
      ← Matrix.vecMul_vecMul] at k
    erw [vecMul_apply_of_column col, vecMul_apply_of_column fun x hx =>
      hO.eq_of_column e0 (x1 _) hx P.opening_ne] at k
    change (∑ x, y x * SlabFoam.colourMatrix N ((h.isCycleStep_digon hr hD).slab 1) x
      P.collapsed) * _ * _ = 0 at k
    rw [Finset.sum_eq_single P.top (fun x _ hxt => by_contra fun hne1 => ?_)
      fun hh => absurd (Finset.mem_univ _) hh] at k
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hy P.collapse_ne) P.opening_ne) P.fall_ne k
    · -- only the two openings collapse there, and one of them carries nothing
      obtain ⟨hxc, hω, b, hb⟩ := hK.exists_of_ne_zero (mul_ne_zero_iff.1 hne1).2
      obtain rfl := (P.opening x ((hO.colourMatrix_ne_zero_iff (gW.isFillable _ hω)
        (gM.isFillable _ hxc)).2 ⟨hω, hxc, b, hb.symm⟩)).resolve_left hxt
      exact (mul_ne_zero_iff.1 hne1).1 hyo
  have hy : y = 0 := h.eq_zero_of_vecMul_middle hr hD hne hc (fun ν hν => by_contra fun k =>
    hν (straight ν k).1) h₁ h₂
  funext x
  by_contra hvx
  have hx : (D.pieceWeb gC).IsColouring x := by_contra fun k => hvx (hv x k)
  have kC := (isPieceColouring_webColour_iff gC).2 hx
  obtain ⟨k₁, k₂⟩ := h.entries_last kC gC
    (by rw [← hneC _ h01.symm]; exact hr.second) hD
  obtain ⟨hd, -⟩ := kC.disjoint (c := c 2)
    (by simp [pieceThickness_crossing hD
      ((congrArg Fin.val (hneC _ h02.symm)).symm.trans hr.third)])
  obtain ⟨s16, s07, -⟩ := kC.straight (c := c 0)
    (by simp [pieceThickness_smooth hD hC]) (by simp [pieceThickness_smooth hD hC])
  obtain ⟨a, κ, hκ, hs⟩ := exists_thicken hD (fun d hd => hneC d hd) hC hr.first kC (by
    rw [IsStraightAt] at s16
    rw [s07, s16]
    cases l <;> simp [exitPiece, entryPiece] at k₁ k₂
    all_goals rw [k₁, k₂] at hd
    all_goals exact hd)
  obtain ⟨ν, -, rfl, uν⟩ := hU.exists_entry hx hκ hs
  have k : y ν = 0 := congrFun hy ν
  change Matrix.vecMul v (SlabFoam.colourMatrix N (riseSlab hneC hcC)) ν = 0 at k
  erw [vecMul_apply_of_column fun z hz => hU.eq_of_column t4.1 t4.2 hz uν] at k
  exact hvx ((mul_eq_zero.1 k).resolve_right uν)

end IsBraidTriangle

end DrawnDiagram

end GlFoam
