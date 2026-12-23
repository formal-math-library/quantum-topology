/-
Boxes on a band slide through a crossing of cables.
-/
import Canon.Lemmas.FurtherTheory.ColouredLink.SideBox
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.BaseMoves

/-!
# Boxes slide through crossings of cables

A disk with a crossing of cables and a box beside it is cut into two layers, one for the crossing
and one for the box, so its class is a product of classes of tangles.  A cap on the band slides
through the crossing, and a projector before the crossing kills it.  So a projector behind the
crossing is absorbed by one before it on the same band.

## Main results

* `FurtherTheory.ColouredLink.sideClass_attach`: a box beside a complex is a factor.
* `FurtherTheory.ColouredLink.nonempty_attach_attach_cabledCrossing`: one box absorbs the other.
-/

namespace FurtherTheory

namespace ColouredLink

open BarNatan BarNatan.ArcDiagram CategoryTheory

noncomputable section

attribute [local instance] additive_mapMat

/-- The side of the box on the band `b`: above the crossing on the way out, below on the way in. -/
def sidePoint (out : Bool) (b : Fin 2) : Fin 4 :=
  bif out then Fin.rev (b.castLE (by omega)) else b.castLE (by omega)

/-- The layers of the disk with a box, from the top. -/
def sideLayer (out : Bool) : Fin 2 ≃ Fin 1 ⊕ₗ Fin 1 where
  toFun s := if decide (s = 0) = out then toLex (Sum.inr 0) else toLex (Sum.inl 0)
  invFun i := match ofLex i with
    | Sum.inl _ => bif out then 1 else 0
    | Sum.inr _ => bif out then 0 else 1
  left_inv s := by revert s; cases out <;> decide
  right_inv i := by revert i; cases out <;> decide

/-- The points at the bottom of the layers. -/
def sideBottom (b : Fin 2) : ∀ i : Fin 1 ⊕ₗ Fin 1,
    Fin 2 → Option (Fin (cutSizes (fun _ : Fin 1 => 4) (fun _ : Fin 1 => 1) i))
  | Sum.inl _ => fun c => if (c : ℕ) = 0 then some (0 : Fin 4) else some (1 : Fin 4)
  | Sum.inr _ => fun c => if c = b then some (0 : Fin 2) else none

/-- The points at the top of the layers. -/
def sideAbove (b : Fin 2) : ∀ i : Fin 1 ⊕ₗ Fin 1,
    Fin 2 → Option (Fin (cutSizes (fun _ : Fin 1 => 4) (fun _ : Fin 1 => 1) i))
  | Sum.inl _ => fun c => if (c : ℕ) = 0 then some (3 : Fin 4) else some (2 : Fin 4)
  | Sum.inr _ => fun c => if c = b then some (1 : Fin 2) else none

/-- The disk with a box in layers. -/
def sidePlan (out : Bool) (b : Fin 2) :
    LayerPlan (Fin 1 ⊕ₗ Fin 1) (cutSizes (fun _ => 4) fun _ => 1) 2 2 where
  hole := sideLayer out
  bot s := sideBottom b (sideLayer out s)
  top s := sideAbove b (sideLayer out s)

set_option synthInstance.maxSize 4096 in
/-- The layers draw the disk with its box. -/
theorem draws_sidePlan (out : Bool) (b : Fin 2) : (sidePlan out b).Draws
    ((sideBox out (sidePoint out b)).castOuter (rfl : 4 = 2 + 2)) := by
  constructor <;> revert out b <;> decide +kernel

section Layers

variable {m : ℕ} (hN : m + m = m * 2)

/-- The numbers of points of the layers of the cable. -/
def sideSize (m : ℕ) : Fin 1 ⊕ₗ Fin 1 → ℕ
  | Sum.inl _ => (m + m) + (m + m)
  | Sum.inr _ => m + m

/-- They are those of the cable. -/
theorem sideSize_eq (m : ℕ) : ∀ i : Fin 1 ⊕ₗ Fin 1,
    sideSize m i = cutSizes (fun _ => 4) (fun _ => 1) i * m
  | Sum.inl _ => show (m + m) + (m + m) = 4 * m by omega
  | Sum.inr _ => show m + m = (1 + 1) * m by omega

/-- The diagrams of the layers of the cable. -/
def sideDiagram (b : Fin 2) : ∀ i : Fin 1 ⊕ₗ Fin 1,
    ArcDiagram (Fin 1) (fun _ => sideSize m i) ((m + m) + (m + m))
  | Sum.inl _ => radial ((m + m) + (m + m))
  | Sum.inr _ => padArcs (OrientedTangleDiagram.boxPlace hN b) (OrientedTangleDiagram.boxPlace hN b)

/-- They are planar. -/
theorem isDrawable_sideDiagram (b : Fin 2) : ∀ i, (sideDiagram hN b i).IsDrawable
  | Sum.inl _ => isDrawable_radial _
  | Sum.inr _ => OrientedTangleDiagram.isDrawable_boxPlace hN b

/-- A complex across both bands fits. -/
theorem fits_radial (hp : (m + m) + (m + m) = 4 * m) :
    LayerPlan.Fits (q := 4) hN hp (radial ((m + m) + (m + m)))
      (fun c => if (c : ℕ) = 0 then some 0 else some 1)
      (fun c => if (c : ℕ) = 0 then some 3 else some 2) where
  straight c t h := by
    split_ifs at h
  bottom c t u h := by
    have hu : (u : ℕ) = c := by
      split_ifs at h with hc <;> obtain rfl := Option.some_injective _ h
      · exact hc.symm
      · show 1 = (c : ℕ)
        omega
    refine congrArg Sum.inr (congrArg (Sigma.mk 0) (Fin.ext ?_))
    simp [boundaryEquiv, finProdFinEquiv, LayerPlan.val_column, hu]
  above c t u h := by
    have hu : (u : ℕ) + c = 3 := by
      split_ifs at h with hc <;> obtain rfl := Option.some_injective _ h
      · show 3 + (c : ℕ) = 3
        omega
      · show 2 + (c : ℕ) = 3
        omega
    refine congrArg Sum.inr (congrArg (Sigma.mk 0) (Fin.ext ?_))
    simp [boundaryEquiv, finProdFinEquiv, LayerPlan.val_column, Fin.val_rev]
    rcases show (c : ℕ) = 0 ∧ (u : ℕ) = 3 ∨ (c : ℕ) = 1 ∧ (u : ℕ) = 2 by omega with
      ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> rw [h₀, h₁] <;> omega
  loops := rfl

/-- The layers of the cable fit those of the diagram. -/
theorem fits_sideDiagram (b : Fin 2) : ∀ i, LayerPlan.Fits hN (sideSize_eq m i)
    (sideDiagram hN b i) (sideBottom b i) (sideAbove b i)
  | Sum.inl _ => fits_radial hN _
  | Sum.inr _ => fits_box hN (OrientedTangleDiagram.boxPlace hN b) b
      (fun i => by simp [OrientedTangleDiagram.boxPlace, bandSplit_inl]) _

/-- A complex on the four sides of a cabled crossing, as one between two edges. -/
def squared {R : Type} [CommRing R] (K : CochainComplex (Mat_ (ShiftedDotted R (4 * m))) ℤ) :
    CochainComplex (Mat_ (ShiftedDotted R ((m + m) + (m + m)))) ℤ :=
  four_mul_eq_add m ▸ K

/-- Its class. -/
def sideClass {R : Type} [CommRing R] (K : CochainComplex (Mat_ (ShiftedDotted R (4 * m))) ℤ)
    (hK : boundedAbove K) : StackClass R (m + m) :=
  StackClass.mk ⟨squared K, boundedAbove_rec (four_mul_eq_add m) hK⟩

/-- Renumbering the points does not change equivalences. -/
theorem nonempty_homotopyEquiv_rec {R : Type} [CommRing R] {c : ComplexShape ℤ} {k k' : ℕ}
    (h : k = k') {K K' : HomologicalComplex (Mat_ (ShiftedDotted R k)) c} :
    Nonempty (HomotopyEquiv (h ▸ K : HomologicalComplex (Mat_ (ShiftedDotted R k')) c) (h ▸ K')) ↔
      Nonempty (HomotopyEquiv K K') := by
  subst h
  rfl

/-- Classes are equal when the complexes are equivalent. -/
theorem sideClass_eq_sideClass {R : Type} [CommRing R]
    {K K' : CochainComplex (Mat_ (ShiftedDotted R (4 * m))) ℤ} (hK : boundedAbove K)
    (hK' : boundedAbove K') :
    sideClass K hK = sideClass K' hK' ↔ Nonempty (HomotopyEquiv K K') :=
  StackClass.mk_eq_mk.trans (nonempty_homotopyEquiv_rec (four_mul_eq_add m))

variable {R : Type} [CommRing R] (C : BddTangleComplex R m)
  (K : CochainComplex (Mat_ (ShiftedDotted R (4 * m))) ℤ) (hK : boundedAbove K)

/-- The contents of the layers. -/
def sideContent : ∀ i, CochainComplex (Mat_ (ShiftedDotted R (sideSize m i))) ℤ
  | Sum.inl _ => squared K
  | Sum.inr _ => C.1

include hK in
/-- They are bounded above. -/
theorem boundedAbove_sideContent : ∀ i, boundedAbove (sideContent C K i)
  | Sum.inl _ => boundedAbove_rec (four_mul_eq_add m) hK
  | Sum.inr _ => C.2

/-- A layer of the cable. -/
def sideSlot (b : Fin 2) (i : Fin 1 ⊕ₗ Fin 1) : BddTangleComplex R (m + m) :=
  ⟨((oneHoleOp (R := R) (sideDiagram hN b i)
    (isDrawable_sideDiagram hN b i)).mapMat_.mapHomologicalComplex _).obj (sideContent C K i),
    boundedAbove_mapMat _ (boundedAbove_sideContent C K hK i)⟩

/-- The classes of the layers. -/
theorem mk_sideSlot (b : Fin 2) : ∀ i, StackClass.mk (sideSlot hN C K hK b i) =
    Sum.elim (fun _ => sideClass K hK) (fun _ => bandBox hN C b) (ofLex i)
  | Sum.inl _ => StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso
      (mapSummandsIso (oneHoleRadialIso R _ _) _ ≪≫ mapSummandsIdIso _)⟩
  | Sum.inr _ => mk_placedComplex (o := m * b) _ (fun i => show
      (OrientedTangleDiagram.boxPlace hN b (Sum.inl i) : ℕ) = m * b + i by
        simp [OrientedTangleDiagram.boxPlace, bandSplit_inl]) _ C

/-- **A box beside a complex** is a factor. -/
theorem sideClass_attach (out : Bool) (b : Fin 2) :
    sideClass (attach (Or.inl rfl) out (sidePoint out b) K hK C.1 C.2)
        (boundedAbove_attach _ out _ hK C.2) =
      bif out then bandBox hN C b * sideClass K hK else sideClass K hK * bandBox hN C b := by
  have hk' : (2 + 2) * m = (m + m) + (m + m) := by omega
  have hsz := boxedCable_sizes (κ := Fin 1) (m := m) (ks := fun _ : Fin 1 => 4)
    (ksm := fun _ : Fin 1 => 4 * m) fun _ => rfl
  have hcast : (((sideBox out (sidePoint out b)).castOuter (rfl : 4 = 2 + 2)).cable m
      hsz).castOuter hk' = ((sideBox out (sidePoint out b)).cable m hsz).castOuter
        (four_mul_eq_add m) := castOuter_cable m hsz rfl _ hk' _
  have hD : ((((sideBox out (sidePoint out b)).castOuter (rfl : 4 = 2 + 2)).cable m
      hsz).castOuter hk').IsDrawable := by
    rw [hcast]
    exact (isDrawable_cable _ (isDrawable_turnedSideBox 0 out _)).castOuter _
  obtain ⟨e⟩ := (sidePlan out b).nonempty_iso_tower hsz hN hk'
    (fun s => sideSize_eq m (sideLayer out s)) (fun s => sideDiagram hN b (sideLayer out s))
    (fun s => fits_sideDiagram hN b (sideLayer out s)) (draws_sidePlan out b)
    (castOuter_loops _ _) (fun s => isDrawable_sideDiagram hN b (sideLayer out s)) hD
    (boxFill (fun _ => K) C.1) (boundedAbove_boxFill (fun _ => hK) C.2)
    (fun s => sideContent C K (sideLayer out s))
    (fun s => boundedAbove_sideContent C K hK (sideLayer out s))
    (fun s => by
      show HEq (sideContent C K (sideLayer out s)) (boxFill (fun _ => K) C.1 (sideLayer out s))
      generalize sideLayer out s = i
      rcases i with i | i
      · exact rec_heq_self (four_mul_eq_add m) K
      · exact HEq.rfl) two_pos (isDrawable_towerArcs 1)
  have h := mk_tower 1 fun s => sideSlot hN C K hK b (sideLayer out s)
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    mk_sideSlot] at h
  refine (StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso (eqToIso (eq_of_heq
    ((rec_heq_self (four_mul_eq_add m) _).trans ?_)) ≪≫ e)⟩).trans (h.trans ?_)
  · exact OrientedTangleDiagram.boundedAboveOperation_castOuter_heq (four_mul_eq_add m) _ _ hD
      hcast _ _
  · cases out <;> rfl

end Layers

section Kill

open HomologicalComplex

variable {R : Type} [CommRing R] {N : ℕ}

/-- **A cap slides through a crossing of cables** and kills what it kills below. -/
theorem killedAt_cableUnit_mul (hL : LetterMoves R N) {m k i j d s : ℕ} {w' : List ℕ}
    (hk : m * (k + 2) ≤ N) (S : TwistSlide.Slide N i (Braid.cableWord m k) w' j d s)
    {x : StackClass R N} (hx : x.KilledAt j) :
    StackClass.KilledAt ((hL.cableUnit m k true : StackClass R N) * x) i := by
  obtain ⟨X, rfl, hX⟩ := hx
  rw [← hL.mk_signedWord_cableLetters hk true, ← StackClass.mk_stack, StackClass.killedAt_mk]
  set W := finWord (N - 1) (Braid.cableWord m k) with hW
  have hlet : cableLetters N m k true = W.map fun x => (x, true) := by
    rw [hW, cableLetters, finWord, List.map_filterMap]
    refine List.filterMap_congr fun y _ => ?_
    split_ifs <;> rfl
  obtain ⟨W', -, f⟩ := upFamily_capMoves.slide (R := R) (Or.inl rfl) S W (map_val_finWord
    fun y hy => by have := Braid.le_of_mem_cableWord hy; omega)
  obtain ⟨hi, hj, -⟩ := S.range
  obtain ⟨e⟩ := f hi hj 0 0
  simp only [upFamily_word] at e
  have hWb := boundedAbove_braidWordComplex R W
  have hWb' := boundedAbove_braidWordComplex R W'
  have hcap := fun i (hi : i + 1 < N) (r t : ℤ) =>
    (boundedAbove_oneSummand r _ :
      boundedAbove (CrossingFamily.CapMoves.capComplex R (ComplexShape.up ℤ) i hi r t))
  obtain ⟨α₁⟩ := nonempty_stackComplex_assoc (hc := Or.inl rfl) (hcap i hi 0 0) hWb X.2
  obtain ⟨α₂⟩ := nonempty_stackComplex_assoc (hc := Or.inl rfl) hWb'
    (hcap j hj (0 - d) (0 + -1 * s)) X.2
  obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex (Or.inl rfl)
    (boundedAbove_stackComplex (Or.inl rfl) (hcap i hi 0 0) hWb) X.2
    (boundedAbove_stackComplex (Or.inl rfl) hWb' (hcap j hj (0 - d) (0 + -1 * s))) X.2 ⟨e⟩
    ⟨HomotopyEquiv.refl _⟩
  obtain ⟨H⟩ := isContractibleComplex_stack_right hWb'
    (boundedAbove_stackComplex (Or.inl rfl) (hcap j hj (0 - d) (0 + -1 * s)) X.2)
    (hX.shifted hj _ _)
  have ew : (signedWord R (cableLetters N m k true)).1 = braidWordComplex R W := by
    rw [hlet, signedWord_true]
  exact ⟨hi, ((IsContractibleOn.of_homotopy H Set.univ).of_homotopyEquiv
    ((HomotopyEquiv.ofIso α₂.symm).trans (E.symm.trans ((HomotopyEquiv.ofIso α₁).trans
      (HomotopyEquiv.ofIso (stackComplexMapIso (Or.inl rfl) (hcap i hi 0 0)
        (boundedAbove_stackComplex (Or.inl rfl) hWb X.2) (boundedAbove_diagramComplex R _ _)
        ((signedWord R (cableLetters N m k true)).stack X).2 (diagramIsoOneSummand _).symm
        (stackComplexMapIso (Or.inl rfl) hWb X.2 (signedWord R (cableLetters N m k true)).2 X.2
          (eqToIso ew.symm) (Iso.refl _)))))))).nonempty_homotopy⟩

end Kill

section Slide

variable {R : Type} [CommRing R] {m : ℕ}

/-- The class of a cabled crossing. -/
theorem sideClass_cabledCrossing (o : Bool) (hL : LetterMoves R (m + m)) :
    sideClass (cabledCrossing R m o) (boundedAbove_cabledCrossing R m o) =
      shiftClass R (m + m) (-((m * m : ℤ) * signedShift o)) * hL.cableUnit m 0 o := by
  let G : BddTangleComplex R (m + m) :=
    ⟨gridBrackets R m o, boundedAbove_boundedAboveOperation _ _ _ _ _⟩
  have h₁ : sideClass (cabledCrossing R m o) (boundedAbove_cabledCrossing R m o) =
      StackClass.mk G := congrArg StackClass.mk (Subtype.ext (gridBrackets_eq_cast R m o).symm)
  obtain ⟨e⟩ := nonempty_signedWord_gridArcs R m o
  have h₂ : StackClass.mk (signedWord R (cableLetters (m + m) m 0 o)) =
      StackClass.mk (G.shift ((m * m : ℤ) * signedShift o)) :=
    StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso e⟩
  rw [h₁, ← hL.mk_signedWord_cableLetters (by omega), h₂, mk_shift, ← mul_assoc, ← shiftClass_add,
    neg_add_cancel, shiftClass_zero, one_mul]

/-- **A box below a crossing of cables absorbs one above it** on the same band. -/
theorem bandBox_mul_cableUnit_mul (hN : m + m = m * 2) {C : BddTangleComplex R m}
    (hC : C.IsProjectorLike) (hL : LetterMoves R (m + m)) (b : Fin 2) :
    bandBox hN C b.rev * ((hL.cableUnit m 0 true : StackClass R (m + m)) * bandBox hN C b) =
      hL.cableUnit m 0 true * bandBox hN C b := by
  refine (isBox_bandBox hN hC b.rev).mul_eq fun i h₀ h₁ => ?_
  have hbox : ∀ j, m * b ≤ j → j + 1 < m * b + m → (bandBox hN C b).KilledAt j := fun j h h' =>
    mul_one (bandBox hN C b) ▸ (isBox_bandBox hN hC b).killedAt_mul h h' 1
  fin_cases b
  · obtain ⟨q, rfl⟩ : ∃ q, i = m + q := ⟨i - m, by simp at h₀; omega⟩
    refine killedAt_cableUnit_mul hL (by omega) ((TwistSlide.slide_gridWord_right (N := m + m)
      (n := m) (i := q) (by simp at h₁; omega) m le_rfl).congr rfl (cableWord_zero m).symm rfl rfl
        rfl rfl) (hbox q (by simp) (by simp at h₁ ⊢; omega))
  · refine killedAt_cableUnit_mul hL (by omega) ((TwistSlide.slide_gridWord_left (N := m + m)
      (n := m) (p := i) m (by simp at h₁; omega) le_rfl).congr rfl (cableWord_zero m).symm rfl rfl
        rfl rfl) (hbox (m + i) (by simp) (by simp at h₁ ⊢; omega))

/-- A crossing can be turned so that its strand of the kind `true` leaves at the top. -/
theorem exists_turn : ∀ (p : Fin 4) (o : Bool), ∃ (ρ : Fin 4) (b : Fin 2),
    true = (o != decide (ρ = 1 ∨ ρ = 3)) ∧ p + ρ = sidePoint true b.rev ∧
      p + 2 + ρ = sidePoint false b := by
  decide

/-- **A box before a crossing of cables absorbs one behind it** on the same band. -/
theorem nonempty_attach_attach_cabledCrossing {C : BddTangleComplex R m} (hC : C.IsProjectorLike)
    (p : Fin 4) (o : Bool) :
    Nonempty (HomotopyEquiv
      (attach (Or.inl rfl) true p
        (attach (Or.inl rfl) false (p + 2) (cabledCrossing R m o)
          (boundedAbove_cabledCrossing R m o) C.1 C.2) (boundedAbove_attach _ _ _ _ _) C.1 C.2)
      (attach (Or.inl rfl) false (p + 2) (cabledCrossing R m o)
        (boundedAbove_cabledCrossing R m o) C.1 C.2)) := by
  obtain ⟨ρ, b, ho, hp, hp'⟩ := exists_turn p o
  obtain ⟨e⟩ := nonempty_turnedRadial_cabledCrossing R m ρ o true ho
  have hX := boundedAbove_cabledCrossing R m true
  obtain ⟨e₁⟩ := nonempty_attach_turn (Or.inl rfl) ρ false (p + 2)
    (boundedAbove_cabledCrossing R m o) hX C.2 ⟨HomotopyEquiv.ofIso e.symm⟩
  obtain ⟨e₂⟩ := nonempty_attach_turn (Or.inl rfl) ρ true p (boundedAbove_attach _ _ _ _ _)
    (boundedAbove_attach _ _ _ _ _) C.2 ⟨e₁⟩
  refine ⟨e₂.trans (HomotopyEquiv.trans ?_ e₁.symm)⟩
  refine (nonempty_homotopyEquiv_aboveComplexOp _ _ _ _ _ fun _ => ?_).some
  rw [hp, hp']
  refine (sideClass_eq_sideClass (boundedAbove_attach _ _ _ _ _)
    (boundedAbove_attach _ _ _ _ _)).1 ?_
  have hN : m + m = m * 2 := (Nat.mul_two m).symm
  have hL := letterMoves R (m + m)
  rw [sideClass_attach hN C _ _ true, sideClass_attach hN C _ _ false,
    sideClass_cabledCrossing true hL]
  simp only [cond_true, cond_false]
  rw [mul_assoc, ← mul_assoc, ← (shiftClass_commute _ _).eq, mul_assoc,
    bandBox_mul_cableUnit_mul hN hC hL]

end Slide

end

end ColouredLink

end FurtherTheory
