/-
The round trip at a parallel bigon is the identity.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.DigonSign
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.SignedRoundTrip
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelFamily

/-!
# The round trip at a parallel bigon

Zip at a smoothed crossing of a parallel bigon, close the digon between the two thick edges, open
it again and unzip: the identity, with its sign.

* `GlFoam.DrawnDiagram.IsParallelBigon.colourMatrix_pinch_self`: the entry of the digon closed and
  opened.
* `GlFoam.DrawnDiagram.IsParallelBigon.roundMap_eq_id`: **the round trip is the identity.**
* `GlFoam.DrawnDiagram.IsParallelBigon.cornerUp_eq`,
  `GlFoam.DrawnDiagram.IsParallelBigon.cornerDown_eq`: the corner maps without the round trip.
-/

open GlFoam GlFoam.DrawnDiagram Triangulation LinkPoly.FoamEvaluation

namespace GlFoam.DrawnDiagram.IsParallelBigon

set_option maxSynthPendingDepth 3

variable {D : DrawnDiagram} {N : ℕ} {A B c : Fin D.numCrossings} {r r' : D.State}
  (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1) (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1)

open Classical in
/-- **The digon closed and opened**: on a colouring with the pigment `p` on the right side and `q`
on the left side the entry is one over their difference. -/
theorem colourMatrix_pinch_self {γ : Fin (D.resolution r).numEdges → Finset (Fin N)}
    (hγ : (D.resolution r).IsColouring γ) {p q : Fin N} (hpq : p ≠ q)
    (hp : D.pieceColour r γ (.inr (A, 6)) = {p}) (hq : D.pieceColour r γ (.inr (A, 7)) = {q}) :
    SlabFoam.colourMatrix N (h.pinch hD hA hB) γ γ = (diagonal ℤ p q)⁻¹ := by
  have hg := D.isThinning_pieceThickness r
  have hT := h.isThinning_collapsed hD hA hB
  set k := h.isCycleStep hD hA hB with hk
  have κ : D.IsPieceColouring (D.pieceThickness r) (D.pieceColour r γ) := by
    rw [← webColour_pieceThickness]
    exact (isPieceColouring_webColour_iff hg).2 hγ
  have hm : D.arcLength (A, false) + 1 + 1 < D.bigonSize A := by
    simp only [bigonSize]
    omega
  have h3 : ∀ c, (r c : ℕ) = 1 → D.pieceThickness r (.inr (c, 3)) = 0 := fun c hc => by
    simp [pieceThickness_crossing hD hc]
  -- the flows of the pigments round the bigon
  have flow : ∀ i (j : Fin (D.bigonSize A)),
      (D.resolution r).pigmentFlow γ i (D.bigonCycle A B j) (D.bigonCycle A B (j + 1)) =
        if (j : ℕ) ≤ D.arcLength (A, false) + 1 then if i = q then 1 else 0
        else -if i = p then 1 else 0 := fun i j => by
    have ht := h.thickness_bigonPiece hD hA hB j
    have hv : D.IsValidPiece (D.bigonPiece A B j) :=
      D.isValidPiece_of_present (r := r) (by omega)
    have key := D.sum_pieceSign (x := D.bigonPiece A B j)
      (f := fun x => if i ∈ D.pieceColour r γ x then (1 : ℤ) else 0) (fun z hz => by
        simp [D.pieceColour_of_absent _ (D.pieceThickness_of_not_valid hz)]) hv
    have hcol := h.side_thick hD hg (h3 A hA) (h3 B hB) κ j
    have e := h.ends j
    by_cases hj : (j : ℕ) ≤ D.arcLength (A, false) + 1
    · rw [if_pos hj] at e hcol ⊢
      rw [← e.1, ← e.2, pigmentFlow_pieces]
      refine key.trans ?_
      simp only [hcol, hq, Finset.mem_singleton]
    · rw [if_neg hj] at e hcol ⊢
      rw [← e.1, ← e.2, PlaneWeb.pigmentFlow_swap, pigmentFlow_pieces]
      refine congrArg Neg.neg (key.trans ?_)
      simp only [hcol, hp, Finset.mem_singleton]
  -- the one colouring between
  obtain ⟨a, κ', -, hκ', hs⟩ := h.exists_collapse hD hA hB κ
  obtain ⟨δ, hδ, rfl⟩ := hκ'.exists_colouring hT
  have hstep : IsPigmentStep γ δ {a} (D.bigonCycle A B) := (isPigmentStep_iff hg hT k γ δ).2 (by
    erw [webColour_pieceThickness]
    exact hs)
  obtain ⟨y, yb, yt, ym⟩ := k.exists_colouring 1 hγ hδ (Finset.card_singleton a) hstep
  obtain ⟨y', yb', yt', -⟩ :=
    k.symm.exists_colouring 1 hδ hγ (Finset.card_singleton a) hstep.rev
  have v₁ := k.colourMatrix_eq 1 y
  have v₂ := k.symm.colourMatrix_eq 1 y'
  rw [yb, yt] at v₁
  rw [yb', yt'] at v₂
  have w := FoamCat.transferWeight_of_digon k 1 y hm (fun i j => by rw [yb]; exact flow i j) hpq 1
    y'
    (yb'.trans yt.symm) (yt'.trans yb.symm) (yb ▸ hg.isFillable γ hγ) (yt ▸ hT.isFillable δ hδ)
  erw [h.colourMatrix_pinch hD hA hB]
  rw [Matrix.mul_apply, Finset.sum_eq_single δ (fun δ' _ hne => ?_)
    fun hn => absurd (Finset.mem_univ _) hn]
  · erw [v₁, v₂]
    simpa only [OneMemClass.coe_one, map_one, one_mul] using w
  · refine mul_eq_zero_of_left (k.colourMatrix_eq_zero 1 fun z zb zt => hne ?_) _
    have one : ∀ x : Colouring N k.foam, (k.slab 1).bottomPigments x = γ →
        IsPigmentStep γ ((k.slab 1).topPigments x) {p} (D.bigonCycle A B) := fun x hx => by
      have e := k.isPigmentStep 1 x
      rwa [FoamCat.membrane_of_digon k 1 x hm fun i j => by rw [hx]; exact flow i j, hx] at e
    rw [← zt, ← yt]
    exact exchanged_colouring_unique (one z zb) (one y yb)

section Step

variable (hcc : c = A ∨ c = B) (hne : ∀ d, d ≠ c → r d = r' d) (hc : (r c : ℕ) = r' c + 1)
include hcc

open Classical in
/-- **The round trip is the identity**: zip at a smoothed crossing, close the digon, open it again
and unzip. -/
theorem roundMap_eq_id : h.roundMap N hD hA hB hne hc = LinearMap.id := by
  have hc1 : (r c : ℕ) = 1 := by rcases hcc with rfl | rfl <;> assumption
  have hc0 : (r' c : ℕ) = 0 := by omega
  have fill := fun s : D.State => (D.isDualWeb_resolution N s).isFillable
  have hg := D.isThinning_pieceThickness r
  have hne' : ∀ d, d ≠ c → r' d = r d := fun d hd => (hne d hd).symm
  set up := riseSlab hne hc
  set down := fallSlab hne hc
  have e : h.roundMap N hD hA hB hne hc = (up.stack ((h.pinch hD hA hB).stack down)).map
      (D.isDualWeb_resolution N r') (D.isDualWeb_resolution N r') := by
    rw [SlabFoam.map_stack _ (D.isDualWeb_resolution N r) _ up ((h.pinch hD hA hB).stack down),
      SlabFoam.map_stack _ (D.isDualWeb_resolution N r) _ (h.pinch hD hA hB) down,
      SlabFoam.map_toSlab, SlabFoam.map_toSlab]
    rfl
  rw [e]
  refine SlabFoam.map_eq_id _ fun γ γ' hγ hγ' => ?_
  rw [SlabFoam.colourMatrix_stack up _ (fill r),
    SlabFoam.colourMatrix_stack (h.pinch hD hA hB) down (fill r)]
  have U := (h.isPathMatrix_up (N := N) hD hA hB hcc hne' hc0 (D.isSquareStep_resolution hne hc))
  have V := (h.isPathMatrix_down (N := N) hD hA hB hcc hne' hc0
    (D.isSquareStep_resolution_symm hne hc))
  have Q := h.isPathMatrix_pinch (N := N) hD hA hB
  -- over the first colouring one goes straight on
  obtain ⟨κ, hκ, eκ, sκ⟩ := h.exists_above hD hA hB hcc hne' hc0
    ((isPieceColouring_webColour_iff (D.isThinning_pieceThickness r')).2 hγ)
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ : Fin (D.resolution r).numEdges → Finset (Fin N),
      (D.resolution r).IsColouring δ ∧ D.webColour (D.pieceThickness r) δ = κ :=
    hκ.exists_colouring hg
  have h₁ : SlabFoam.colourMatrix N up γ δ ≠ 0 := U.ne_zero γ δ hγ hδ ⟨eκ, sκ⟩
  have piece : ∀ {ε : Fin (D.resolution r).numEdges → Finset (Fin N)},
      (D.resolution r).IsColouring ε →
        D.IsPieceColouring (D.pieceThickness r) (D.webColour (D.pieceThickness r) ε) :=
    fun hε => (isPieceColouring_webColour_iff hg).2 hε
  have one : ∀ ε, SlabFoam.colourMatrix N up γ ε ≠ 0 → ε = δ := fun ε hε => by
    obtain ⟨-, kε, eε, sε⟩ := U.related γ ε hε
    exact webColour_injective (h.eq_of_straight hD hA hB hcc (piece kε) (piece hδ)
      (fun x hx => (eε.trans eκ.symm) hx) (iff_of_true sε sκ))
  have two : ∀ ε, SlabFoam.colourMatrix N (h.pinch hD hA hB) δ ε *
      SlabFoam.colourMatrix N down ε γ' ≠ 0 → ε = δ ∧ γ = γ' := fun ε hε => by
    obtain ⟨-, kε, eε⟩ := Q.related δ ε (left_ne_zero_of_mul hε)
    obtain ⟨-, kγ', e', sε⟩ := V.related ε γ' (right_ne_zero_of_mul hε)
    exact ⟨webColour_injective (h.eq_of_straight hD hA hB hcc (piece kε) (piece hδ)
      (fun x hx => (eε hx).symm) (iff_of_true sε sκ)),
      webColour_injective (h.eq_of_smooth hD hA hB hcc hne' hc0
        ((isPieceColouring_webColour_iff (D.isThinning_pieceThickness r')).2 hγ)
        ((isPieceColouring_webColour_iff (D.isThinning_pieceThickness r')).2 kγ')
        (eκ.symm.trans (eε.trans e')))⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single δ (fun ε _ hε =>
      mul_eq_zero_of_left (by_contra fun hn => hε (one ε hn)) _)
    fun hn => absurd (Finset.mem_univ _) hn, Matrix.mul_apply]
  split_ifs with hγγ
  swap
  · rw [Finset.sum_eq_zero fun ε _ => by_contra fun hn => hγγ (two ε hn).2, mul_zero]
  subst hγγ
  rw [Finset.sum_eq_single δ (fun ε _ hε => by_contra fun hn => hε (two ε hn).1)
    fun hn => absurd (Finset.mem_univ _) hn]
  -- the pigments at the crossing and in the digon
  obtain ⟨-, -, a, ha⟩ := (isPieceStep_riseSlab (N := N) hD hne hc).1.exists_of_ne_zero h₁
  have same : ∀ l : Fin 8, l = 0 ∨ l = 1 → D.pieceColour r δ (.inr (c, l)) =
      D.pieceColour r' γ (.inr (c, l)) := fun l hl => by
    erw [webColour_pieceThickness, webColour_pieceThickness] at ha
    refine ha.eq_of_eq ?_
    rcases hl with rfl | rfl <;>
      simp [pieceThickness_smooth hD hc0, pieceThickness_crossing hD hc1]
  have kδ := piece hδ
  rw [webColour_pieceThickness] at kδ sκ
  have h3 : ∀ d, (r d : ℕ) = 1 → D.pieceThickness r (.inr (d, 3)) = 0 := fun d hd => by
    simp [pieceThickness_crossing hD hd]
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 ((kδ.card (.inr (c, 1))).trans
    (pieceThickness_crossing hD hc1 1))
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 ((kδ.card (.inr (c, 0))).trans
    (pieceThickness_crossing hD hc1 0))
  obtain ⟨d01, d67, -, -, e2, e2'⟩ := kδ.disjoint (h3 c hc1)
  have hpq : p ≠ q := by
    rw [hp, hq, Finset.disjoint_singleton] at d01
    exact d01.symm
  have sides : D.pieceColour r δ (.inr (A, 6)) = {p} ∧ D.pieceColour r δ (.inr (A, 7)) = {q} := by
    rcases hcc with rfl | rfl
    · have h6 : D.pieceColour r δ (.inr (c, 6)) = {p} := (show _ = _ from sκ).symm.trans hp
      refine ⟨h6, ?_⟩
      rw [e2, hq, hp, h6] at e2'
      rw [h6, Finset.disjoint_singleton_left] at d67
      ext x
      have := Finset.ext_iff.1 e2' x
      simp only [Finset.mem_union, Finset.mem_singleton] at this ⊢
      constructor
      · intro hx
        exact (this.2 (.inr hx)).resolve_right fun e => d67 (e ▸ hx)
      · rintro rfl
        exact (this.1 (.inl rfl)).resolve_left hpq.symm
    · obtain ⟨e0, e1⟩ := h.side_ends hD hg kδ
      exact ⟨e1.symm.trans hp, e0.symm.trans hq⟩
  have hdiag : algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
      (MvPolynomial.X p - MvPolynomial.X q) = diagonal ℤ p q := rfl
  rw [h.colourMatrix_pinch_self hD hA hB hδ hpq sides.1 sides.2, mul_left_comm,
    KhovanovStudies.LasagnaBraid.roundTrip_membrane hD hne hc hc0 h₁
      ((same 1 (.inr rfl)).symm.trans hp) ((same 0 (.inl rfl)).symm.trans hq), hdiag,
    inv_mul_cancel₀ (diagonal_ne_zero hpq)]

end Step

section Corner

variable {p : ℕ} {D : DrawnDiagram} {A B : Fin D.numCrossings} (h : D.IsParallelBigon A B)
  (hD : ∀ x, D.colour x = 1) (e : Fin p ⊕ Fin 2 ≃ Fin D.numCrossings) (hA : e (.inr 0) = A)
  (hB : e (.inr 1) = B) (i : Fin 2) (o : Fin p → Fin 2)

/-- **The corner map up** is the zip, and the digon closed and opened. -/
theorem cornerUp_eq : h.cornerUp N hD e hA hB i o =
    (h.bigonPinchMap N hD (splitState_thick hD e hA hB o).1 (splitState_thick hD e hA hB o).2).comp
      (riseMap N (splitState_update hD e i o).1 (splitState_update hD e i o).2) := by
  rw [cornerUp, cornerRound, h.roundMap_eq_id hD _ _ (corner_eq e hA hB i), LinearMap.comp_id]

/-- **The corner map down** is the digon closed and opened, and the unzip. -/
theorem cornerDown_eq : h.cornerDown N hD e hA hB i o =
    (fallMap N (splitState_update hD e i o).1 (splitState_update hD e i o).2).comp
      (h.bigonPinchMap N hD (splitState_thick hD e hA hB o).1
        (splitState_thick hD e hA hB o).2) := by
  rw [cornerDown, cornerRound, h.roundMap_eq_id hD _ _ (corner_eq e hA hB i), LinearMap.id_comp]

end Corner

end GlFoam.DrawnDiagram.IsParallelBigon
