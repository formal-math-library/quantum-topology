/-
The sign of the detour at the middle corner of a braid-like triangle.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.SignedRoundTrip
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdMiddleMaps

/-!
# The detour is minus one

At the middle corner of a braid-like triangle the section, up and down at the middle crossing and
the retraction square to one.  The round trips at the middle and at the last crossing carry the
same sign, so the composite is minus one.

* `KhovanovStudies.LasagnaBraid.colourMatrix_detour_eq`: the diagonal entry.
* `KhovanovStudies.LasagnaBraid.retractMap_detour`: the composite of the maps.
-/

namespace KhovanovStudies.LasagnaBraid

open GlFoam GlFoam.DrawnDiagram GlFoam.DrawnDiagram.IsBraidTriangle

set_option maxSynthPendingDepth 3

variable {D : DrawnDiagram} {N : ℕ} {l : Bool} {c : Fin 3 → Fin D.numCrossings}
  {r rA rT : D.State} (h : D.IsBraidTriangle l c) (hr : IsMiddleCorner c r) (hD : D.IsUncoloured)
  (hne : ∀ x, x ≠ c 2 → r x = rA x) (hc : (r (c 2) : ℕ) = rA (c 2) + 1)
  (hneT : ∀ x, x ≠ c 1 → rT x = r x) (hcT : (rT (c 1) : ℕ) = r (c 1) + 1)

include h hr hD in
/-- Up and down at the middle crossing with its sign, zero if the two strands have one pigment. -/
theorem middleDetour_apply_self {ν : Fin (D.resolution r).numEdges → Finset (Fin N)}
    (hν : (D.pieceWeb (D.isThinning_pieceThickness r)).IsColouring ν) {a z : Fin N}
    (ha : D.webColour (D.pieceThickness r) ν (D.exitPiece (c 0, l)) = {a})
    (hz : D.webColour (D.pieceThickness r) ν (D.entryPiece (c 1, !l)) = {z}) :
    (SlabFoam.colourMatrix N (riseSlab hneT hcT) * SlabFoam.colourMatrix N (fallSlab hneT hcT))
        ν ν = (bif l then -1 else 1) *
      algebraMap (MvPolynomial (Fin N) ℤ) _ (MvPolynomial.X a - MvPolynomial.X z) := by
  classical
  obtain ⟨-, hzero, hsq⟩ := h.colourMatrix_middle_detour hr hD hneT hcT hν ha hz
  by_cases e : a = z
  · rw [hzero e, e, sub_self, map_zero, mul_zero]
  have hT : (rT (c 1) : ℕ) = 1 := by have := hr.second; omega
  have t3 : D.pieceThickness r (.inr (c 1, 3)) = 1 ∧ D.pieceThickness rT (.inr (c 1, 3)) = 0 := by
    simp [pieceThickness_smooth hD hr.second, pieceThickness_crossing hD hT]
  obtain ⟨τ, uτ⟩ : ∃ τ, SlabFoam.colourMatrix N (riseSlab hneT hcT) ν τ ≠ 0 := by
    by_contra hno
    push Not at hno
    have hsq' := hsq e
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun τ _ => by rw [hno τ, zero_mul],
      zero_pow two_ne_zero] at hsq'
    exact algebraMap_X_sub_X_ne_zero e (eq_zero_of_pow_eq_zero hsq'.symm)
  obtain ⟨hU, -⟩ := isPieceStep_riseSlab (N := N) hD hneT hcT
  erw [mul_apply_of_row fun x hx => hU.eq_of_row t3.1 t3.2 hx uτ]
  have kM := (isPieceColouring_webColour_iff (D.isThinning_pieceThickness r)).2 hν
  have ha' : D.webColour (D.pieceThickness r) ν (D.entryPiece (c 1, l)) = {a} := by
    rw [← h.arc₀₁, kM.entryPiece_arcEnd (D.isThinning_pieceThickness r), ha]
  have H := fun (u v : Fin N) => roundTrip_membrane (p := u) (q := v) hD hneT hcT hr.second uτ
  erw [webColour_pieceThickness] at ha' hz
  cases l <;> simp only [entryPiece, Bool.not_false, Bool.not_true, cond_false, cond_true]
    at ha' hz ⊢
  · rw [one_mul]
    exact H a z ha' hz
  · refine (H z a hz ha').trans ?_
    rw [map_sub, map_sub]
    ring

open Classical in
include h in
/-- **The detour is minus one on each colouring.** -/
theorem colourMatrix_detour_eq {γ : Fin (D.resolution rA).numEdges → Finset (Fin N)}
    (hγ : (D.resolution rA).IsColouring γ) :
    SlabFoam.colourMatrix N (h.detourSlab hr hD hne hc hneT hcT) γ γ = -1 := by
  obtain ⟨P⟩ := h.exists_middlePath hr hD hne hc hγ
  have gA := D.isThinning_pieceThickness rA
  have gM := D.isThinning_pieceThickness r
  have hA : (rA (c 2) : ℕ) = 0 := by have := hr.third; omega
  have kM := (isPieceColouring_webColour_iff gM).2 P.isColouring_top
  have kA := (isPieceColouring_webColour_iff gA).2 hγ
  have x1 := fun (s : D.State) x => (hD.pieceThickness_exitPiece s x).1
  -- the detour at the middle crossing
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 ((kM.card (D.entryPiece (c 1, !l))).trans
    (hD.pieceThickness_exitPiece r _).2)
  obtain ⟨offT, -, -⟩ :=
    h.colourMatrix_middle_detour hr hD hneT hcT P.isColouring_top P.side_top hz
  obtain ⟨offO, -, -⟩ :=
    h.colourMatrix_middle_detour hr hD hneT hcT P.isColouring_other P.side_other (P.middle ▸ hz)
  have vT := middleDetour_apply_self h hr hD hneT hcT P.isColouring_top P.side_top hz
  have vO := middleDetour_apply_self h hr hD hneT hcT P.isColouring_other P.side_other
    (P.middle ▸ hz)
  -- the round trip at the last crossing
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 ((kM.card (D.exitPiece (c 0, !l))).trans (x1 r _))
  obtain ⟨-, -, b, hs⟩ := (isPieceStep_riseSlab (N := N) hD hne hc).1.exists_of_ne_zero P.rise_ne
  obtain ⟨s₁, s₂⟩ := h.straight_of_step hr hD hA kA kM hs
  have hh : ∀ b, D.pieceColour rA γ (D.entryPiece (c 2, b)) =
      D.webColour (D.pieceThickness r) P.top (D.exitPiece (c 2, !b)) := fun b => by
    have z₀ : ∀ k : Fin 8, k = 4 ∨ k = 5 → D.pieceThickness rA (.inr (c 2, k)) = 0 := by
      intro k hk
      rcases hk with rfl | rfl <;> simp [pieceThickness_smooth hD hA]
    rw [hs.eq_of_eq (by rw [x1, x1]), ← kA.entry_eq_exit (z₀ 4 (.inl rfl)) (z₀ 5 (.inr rfl))]
    erw [webColour_pieceThickness]
  have hl := hh l
  have hl' := hh (!l)
  rw [← s₂, hw] at hl
  rw [Bool.not_not, ← s₁, P.side_top] at hl'
  have ht : SlabFoam.colourMatrix N (riseSlab hne hc) γ P.top *
      SlabFoam.colourMatrix N (fallSlab hne hc) P.top γ = -(bif l then -1 else 1) *
        algebraMap (MvPolynomial (Fin N) ℤ) _ (MvPolynomial.X P.fst - MvPolynomial.X w) := by
    have H := fun (u v : Fin N) => roundTrip_membrane (p := u) (q := v) hD hne hc hA P.rise_ne
    cases l <;> simp only [entryPiece, Bool.not_false, Bool.not_true, cond_false, cond_true]
      at hl hl' ⊢
    · refine (H _ _ hl hl').trans ?_
      rw [map_sub, map_sub]
      ring
    · rw [neg_neg, one_mul]
      exact H _ _ hl' hl
  -- the pigment there is the other side of the digon
  obtain rfl : w = P.snd := by
    have sq := P.roundTrip
    have one : (bif l then -1 else 1 : FractionRing (MvPolynomial (Fin N) ℤ)) ^ 2 = 1 := by
      cases l <;> simp
    rw [ht, mul_pow, neg_sq, one, one_mul, ← map_pow, ← map_pow] at sq
    replace sq := IsFractionRing.injective (MvPolynomial (Fin N) ℤ)
      (FractionRing (MvPolynomial (Fin N) ℤ)) sq
    have e₁ := congrArg (MvPolynomial.eval (Pi.single P.fst (1 : ℤ))) sq
    have e₂ := congrArg (MvPolynomial.eval (Pi.single P.snd (1 : ℤ))) sq
    by_contra hw
    by_cases hf : w = P.fst
    · simp [hf, P.fst_ne_snd.symm] at e₁
    · simp [hw, P.fst_ne_snd] at e₂
  -- the product
  obtain ⟨-, hR, hR'⟩ := h.colourMatrix_section_fall hr hD hne hc hγ P
  have st : SlabFoam.colourMatrix N ((riseSlab hneT hcT).stack (fallSlab hneT hcT)) =
      SlabFoam.colourMatrix N (riseSlab hneT hcT) * SlabFoam.colourMatrix N (fallSlab hneT hcT) :=
    SlabFoam.colourMatrix_stack _ _ (D.isFillable_resolution rT)
  rw [hR', ht] at hR
  rw [detourSlab, h.colourMatrix_sandwich hr hD hne hc hγ P (by rw [st]; exact offT)
    (by rw [st]; exact offO), st, vT, vO, ht]
  rw [map_sub] at hR ⊢
  rw [map_sub, map_sub]
  linear_combination -hR

/-- **The detour is minus the identity.** -/
theorem retractMap_detour (x : StateSpace N ℤ (D.resolution rA)) :
    h.retractMap N hr hD hne hc (fallMap N hneT hcT (riseMap N hneT hcT
      (h.sectionMap N hr hD hne hc x))) = -x := by
  obtain ⟨e₁, e₂⟩ := h.map_sectionSlab (N := N) hr hD hne hc
  have e : (h.detourSlab hr hD hne hc hneT hcT).map (D.isDualWeb_resolution N rA)
      (D.isDualWeb_resolution N rA) = (h.retractMap N hr hD hne hc).comp
        (((fallMap N hneT hcT).comp (riseMap N hneT hcT)).comp (h.sectionMap N hr hD hne hc)) := by
    rw [detourSlab, SlabFoam.map_stack _ (D.isDualWeb_resolution N r),
      SlabFoam.map_stack _ (D.isDualWeb_resolution N r),
      SlabFoam.map_stack _ (D.isDualWeb_resolution N rT), SlabFoam.map_toSlab,
      SlabFoam.map_toSlab, e₁, e₂]
    rfl
  refine (LinearMap.congr_fun e x).symm.trans ?_
  obtain ⟨v, rfl⟩ := classOfVector_surjective x
  rw [SlabFoam.map_classOfVector, ← map_neg]
  refine congrArg _ (Subtype.ext (funext fun δ => ?_))
  change ∑ γ, v.1 γ * SlabFoam.colourMatrix N (h.detourSlab hr hD hne hc hneT hcT) γ δ = -v.1 δ
  rw [Finset.sum_eq_single δ (fun γ _ hγδ => ?_) fun hh => absurd (Finset.mem_univ _) hh]
  · by_cases hδ : (D.resolution rA).IsColouring δ
    · rw [colourMatrix_detour_eq h hr hD hne hc hneT hcT hδ, mul_neg, mul_one]
    · rw [eq_zero_of_mem_colourLattice v.2 hδ, zero_mul, neg_zero]
  · by_cases hγ : (D.resolution rA).IsColouring γ
    · rw [(h.colourMatrix_detour hr hD hne hc hneT hcT hγ).1 δ fun e => hγδ e.symm, mul_zero]
    · rw [eq_zero_of_mem_colourLattice v.2 hγ, zero_mul]

end KhovanovStudies.LasagnaBraid
