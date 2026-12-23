import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.GluedClasses
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.LocalPieces

/-!
# The links of the three-cells are spheres

Assume that the flags at each vertex are joined by the changes of the edge, the two-cell and the
three-cell. Then the triangles at a vertex glue a closed oriented surface, whose genus bounds the
classes of flags under the changes of edge and two-cell by the pieces of the cut surface at the
vertex, and the two agree. So the three-cells, the classes of flags under the changes of vertex,
edge and two-cell, are the pieces of the cut surface, and by Euler's count all of their links
are spheres.

## Main results

* `LatticeConjectures.PlaquetteCurves.flagPiece_eq_iff`: the pieces at vertices as classes of
  flags.
* `LatticeConjectures.PlaquetteCurves.nonempty_homeomorph_link_sphere`: links are spheres.
-/

namespace LatticeConjectures

open CombinatorialMapB Function

/-- Two commuting involutions make classes of at most four flags. -/
theorem card_le_four_mul_classes {ι Φ : Type*} [Finite Φ] (c : ι → Φ → Φ) (a b : ι)
    (ha : Involutive (c a)) (hb : Involutive (c b)) (hab : ∀ f, c a (c b f) = c b (c a f)) :
    Nat.card Φ ≤ 4 * Nat.card (Quotient (SimplexGluing.changeSetoid c {a, b})) := by
  let Q := Quotient (SimplexGluing.changeSetoid c {a, b})
  let m : Bool × Bool → Φ → Φ := fun k f =>
    bif k.1 then (bif k.2 then c a (c b f) else c a f) else bif k.2 then c b f else f
  have hm : ∀ f g, SimplexGluing.changeSetoid c {a, b} f g → ∃ k, m k f = g := by
    intro f g h
    have := SimplexGluing.changeSetoid_induction c (fun g => ∃ k, m k f = g) ?_ h
    · exact this ▸ ⟨(false, false), rfl⟩
    · rintro i (rfl | rfl) g <;> refine propext ⟨?_, ?_⟩ <;> rintro ⟨⟨k, l⟩, h⟩
      · exact ⟨(!k, l), by rw [← ha g, ← h]; cases k <;> cases l <;> simp [m, ha _]⟩
      · exact ⟨(!k, l), by rw [← h]; cases k <;> cases l <;> simp [m, ha _]⟩
      · exact ⟨(k, !l), by rw [← hb g, ← h]; cases k <;> cases l <;> simp [m, hb _, hab]⟩
      · exact ⟨(k, !l), by rw [← h]; cases k <;> cases l <;> simp [m, hb _, hab]⟩
  have hs : Surjective fun p : Q × (Bool × Bool) => m p.2 p.1.out := fun g => by
    obtain ⟨k, hk⟩ := hm _ _ (Quotient.exact (Quotient.out_eq (Quotient.mk _ g : Q)))
    exact ⟨(Quotient.mk _ g, k), hk⟩
  have h := Nat.card_le_card_of_surjective _ hs
  rwa [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    mul_comm] at h

/-- An invariant with all values bounds the classes from below. -/
theorem card_le_classes {ι Φ α : Type*} [Finite Φ] (c : ι → Φ → Φ) (S : Set ι) (φ : Φ → α)
    (hφ : ∀ i ∈ S, ∀ f, φ (c i f) = φ f) (hs : Surjective φ) :
    Nat.card α ≤ Nat.card (Quotient (SimplexGluing.changeSetoid c S)) :=
  Nat.card_le_card_of_surjective
    (Quotient.lift φ fun _ _ h => SimplexGluing.changeSetoid_induction c φ hφ h) fun a => by
      obtain ⟨f, hf⟩ := hs a
      exact ⟨Quotient.mk _ f, hf⟩

namespace PlaquetteCurves

open SimplexGluing

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- The changes of edge and three-cell commute. -/
theorem change_one_three (f : L.Flag) :
    L.change 1 (L.change 3 f) = L.change 3 (L.change 1 f) := by
  change L.otherEdge (f.1, !f.2) = ((L.otherEdge f).1, !(L.otherEdge f).2)
  obtain ⟨k, hk, hend⟩ := L.exists_next_middle f
  rw [L.otherEdge_eq (f.1, !f.2) hk hend, L.otherEdge_eq f hk hend]
  exact Prod.ext rfl (((Function.Commute.refl not).iterate_left (k + 1)).eq f.2)

/-- The changes of vertex and two-cell commute. -/
theorem change_zero_two : ∀ f : L.Flag, L.change 0 (L.change 2 f) = L.change 2 (L.change 0 f)
  | (⟨⟨d, c, t, i⟩, hc⟩, s) => by
    obtain rfl : c = false := hc
    rw [show L.change 0 = L.otherEnd from rfl, show L.change 2 = L.otherCell from rfl]
    have he : ∀ t, L.mid (Γ.edge (Γ.flip d)) t = L.mid (Γ.edge d) t := fun t =>
      congrArg (fun e => L.mid e t) (Γ.edge_flip_apply d)
    have hi : (i : ℕ) < L.mid (Γ.edge d) t := i.isLt
    have hr : ((Fin.cast (congrArg (fun e => L.mid e t) (Γ.edge_flip_apply d).symm) i.rev :
        Fin (L.mid (Γ.edge (Γ.flip d)) t)) : ℕ) = L.mid (Γ.edge d) t - (i + 1) := Fin.val_rev i
    cases s
    · conv_lhs => simp only [otherCell]
      by_cases h : 0 < (i : ℕ)
      · rw [if_pos h]
        simp only [otherEnd, joinPoint, Bool.not_false, Bool.not_true, otherCell]
        rw [dif_pos (by simp [he]; omega)]
        exact L.flag_ext rfl rfl (by simp; omega) rfl
      · rw [if_neg h]
        by_cases h' : 0 < L.mid (Γ.edge d) (!t)
        · rw [dif_pos h']
          simp only [otherEnd, joinPoint, Bool.not_false, otherCell]
          rw [dif_neg (by simp [he]; omega), dif_pos (by rw [he]; exact h')]
          exact L.flag_ext rfl rfl (by simp [he]) rfl
        · rw [dif_neg h']
          simp only [otherEnd, joinPoint, Bool.not_false, Bool.not_true, otherCell]
          rw [dif_neg (by simp [he]; omega), dif_neg (by rw [he]; exact h')]
          exact L.flag_ext rfl rfl (by simp; omega) rfl
    · conv_lhs => simp only [otherCell]
      by_cases h : (i : ℕ) + 1 < L.mid (Γ.edge d) t
      · rw [dif_pos h]
        simp only [otherEnd, joinPoint, Bool.not_false, Bool.not_true, otherCell]
        rw [if_pos (by simp; omega)]
        exact L.flag_ext rfl rfl (by simp; omega) rfl
      · rw [dif_neg h]
        by_cases h' : 0 < L.mid (Γ.edge d) (!t)
        · rw [dif_pos h']
          simp only [otherEnd, joinPoint, Bool.not_true, otherCell]
          rw [if_neg (by simp; omega), dif_pos (by rw [he]; exact h')]
          exact L.flag_ext rfl rfl (by simp; omega) rfl
        · rw [dif_neg h']
          simp only [otherEnd, joinPoint, Bool.not_false, Bool.not_true, otherCell]
          rw [if_neg (by simp; omega), dif_neg (by rw [he]; exact h')]
          exact L.flag_ext rfl rfl (by simp [he]) rfl

/-- The sides of curves are kept by the changes of vertex and edge. -/
theorem card_le_curveSides :
    2 * Nat.card P ≤ Nat.card (Quotient (changeSetoid L.change {0, 1})) := by
  let F₀ : Γ.SidePoint L.mid L.corner × Bool → P × Bool := fun y =>
    sideFace L (if y.2 = !y.1.2.2.1 then y.1 else L.chord y.1)
  have hchord : ∀ y s, F₀ (L.chord y, !s) = F₀ (y, s) := fun y s => by
    simp only [F₀, L.chord_sheet, L.chord_chord]
    generalize y.2.2.1 = t
    cases t <;> cases s <;> rfl
  have hjoin : ∀ y, sideFace L (L.chord y) = sideFace L (joinPoint y) := fun y => by
    have h := sideFace_chord_join L (joinPoint y)
    rwa [joinPoint_joinPoint] at h
  have hstep : ∀ y, F₀ (L.cornerStep y) = F₀ y := fun y => by
    obtain ⟨⟨d, c, t, i⟩, s⟩ := y
    unfold cornerStep
    split_ifs with h
    · rw [hchord]
      obtain rfl : c = true := h
      simp only [F₀]
      cases s <;> cases t <;> first
        | exact hjoin _
        | exact (hjoin _).symm
        | exact sideFace_chord_join L _
        | exact (sideFace_chord_join L _).symm
    · rfl
  have hP : ∀ i ∈ ({0, 1} : Set (Fin 4)), ∀ f : L.Flag,
      F₀ ((L.change i f).1.1, (L.change i f).2) = F₀ (f.1.1, f.2) := by
    rintro i (rfl | rfl) f
    · obtain ⟨⟨⟨d, c, t, j⟩, hc⟩, s⟩ := f
      obtain rfl : c = false := hc
      rw [show L.change 0 = L.otherEnd from rfl, L.otherEnd_eq]
      simp only [F₀]
      have ht : (joinPoint (⟨d, false, t, j⟩ : Γ.SidePoint L.mid L.corner)).2.2.1 = t := rfl
      simp only [ht]
      cases s <;> cases t <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
          if_true, if_false] <;> first
        | exact hjoin _
        | exact (hjoin _).symm
        | exact sideFace_chord_join L _
    · obtain ⟨k, hk, hend⟩ := L.exists_next_middle f
      change F₀ ((L.otherEdge f).1.1, (L.otherEdge f).2) = _
      have key : ∀ n, F₀ (L.cornerStep^[n] (L.chord f.1.1, !f.2)) = F₀ (f.1.1, f.2) := fun n => by
        induction n with
        | zero => exact hchord _ _
        | succ n ih => rw [iterate_succ_apply', hstep, ih]
      have h := key k
      rw [L.iterate_cornerStep _ _ hk k le_rfl] at h
      rw [L.otherEdge_eq f hk hend]
      exact h
  have hsurj : Surjective fun f : L.Flag => F₀ (f.1.1, f.2) := by
    rintro ⟨p, b⟩
    have hp := IsCurveFamily.entersAt_start (α := L.chord) (β := joinPoint) (start := L.start) p
    cases b
    · refine ⟨(⟨L.start p, L.start_mid p⟩, (L.start p).2.2.1), ?_⟩
      have hc : Modular.pointCurve L (L.chord (L.start p)) = p :=
        Modular.eq_pointCurve (Or.inr ((L.chord_chord _).symm ▸ hp))
      simp [F₀, sideFace, hc, L.isCurveFamily.not_entersAt_chord hp]
    · refine ⟨(⟨L.start p, L.start_mid p⟩, !(L.start p).2.2.1), ?_⟩
      simp [F₀, sideFace, Modular.eq_pointCurve (Or.inl hp), hp]
  have h := card_le_classes L.change {0, 1} _ hP hsurj
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm] at h

/-- The changes of two-cell and three-cell keep the dart of a flag. -/
theorem dart_change {i : Fin 4} (hi : i ∈ ({2, 3} : Set (Fin 4))) (f : L.Flag) :
    (L.change i f).1.1.1 = f.1.1.1 := by
  rcases hi with rfl | rfl
  · exact L.otherCell_dart f
  · rfl

/-- The flags at every vertex are joined by the changes of edge, two-cell and three-cell. -/
def HasConnectedLinks : Prop :=
  ∀ f g : L.Flag, Γ.vert f.1.1.1 = Γ.vert g.1.1.1 → changeSetoid L.change {i | i ≠ 0} f g

variable {L}

/-- The classes of flags under the changes of edge and two-cell, mapped to pieces. -/
noncomputable def classPiece :
    Quotient (changeSetoid L.change {1, 2}) → Quotient L.vertexPieceSetoid :=
  Quotient.lift L.flagPiece fun _ _ h => changeSetoid_induction L.change L.flagPiece (by
    rintro i (rfl | rfl) f
    · exact L.flagPiece_otherEdge f
    · exact L.flagPiece_otherCell f) h

/-- The images of the three sets of two entries under the embedding of the first three. -/
theorem image_castSucc_ne :
    (Fin.castSucc '' {j : Fin 3 | j ≠ 0} = ({1, 2} : Set (Fin 4))) ∧
      (Fin.castSucc '' {j : Fin 3 | j ≠ 1} = ({0, 2} : Set (Fin 4))) ∧
      (Fin.castSucc '' {j : Fin 3 | j ≠ 2} = ({0, 1} : Set (Fin 4))) ∧
      (Fin.castSucc '' (Set.univ : Set (Fin 3)) = ({i | i ≠ 3} : Set (Fin 4))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [Fin.exists_fin_succ]

/-- The images of the three sets of two entries under the embedding of the last three. -/
theorem image_succ_ne :
    (Fin.succ '' {j : Fin 3 | j ≠ 0} = ({2, 3} : Set (Fin 4))) ∧
      (Fin.succ '' {j : Fin 3 | j ≠ 1} = ({1, 3} : Set (Fin 4))) ∧
      (Fin.succ '' {j : Fin 3 | j ≠ 2} = ({1, 2} : Set (Fin 4))) ∧
      (Fin.succ '' (Set.univ : Set (Fin 3)) = ({i | i ≠ 0} : Set (Fin 4))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [Fin.exists_fin_succ]

variable [Finite V] (hlink : L.HasConnectedLinks) (hmid : ∀ e, ∃ top, L.mid e top ≠ 0)

include hlink in
/-- With connected links there is at most one class of flags at each vertex. -/
theorem card_classes_le_card_vert :
    Nat.card (Quotient (changeSetoid L.change {i | i ≠ 0})) ≤ Nat.card V :=
  Nat.card_le_card_of_injective (fun q => Γ.vert q.out.1.1.1) fun p q hpq => by
    rw [← p.out_eq, ← q.out_eq]
    exact Quotient.sound (hlink _ _ hpq)

omit [Finite V] in
include hmid in
/-- Each dart has a class under the changes of two-cell and three-cell of its own. -/
theorem card_dart_le_classes :
    Nat.card D ≤ Nat.card (Quotient (changeSetoid L.change {2, 3})) := by
  classical
  refine card_le_classes L.change _ (fun f => f.1.1.1) (fun i hi f => L.dart_change hi f)
    fun d => ?_
  obtain ⟨t, ht⟩ := hmid (Γ.edge d)
  exact ⟨(⟨⟨d, false, t, ⟨0, Nat.pos_of_ne_zero ht⟩⟩, rfl⟩, true), rfl⟩

include hlink hmid in
/-- At vertices with connected links the classes are the pieces, one less than half the
passages. -/
theorem bijective_classPiece :
    Bijective (classPiece (L := L)) ∧
      4 * Nat.card (Quotient (changeSetoid L.change {1, 2})) + 4 * Nat.card V =
        Nat.card L.Flag := by
  classical
  have hsur : Surjective (classPiece (L := L)) := fun q => by
    obtain ⟨f, hf⟩ := L.flagPiece_surjective hmid q
    exact ⟨Quotient.mk _ f, hf⟩
  obtain ⟨h23, h13, h12, huniv⟩ := image_succ_ne
  have h := FlagSurface.sum_two_mul_card_corners_le (c := L.change) (ε := L.flagSign) Fin.succ
    huniv (fun i => L.involutive_change _) (fun i => L.flagSign_change _)
  rw [Fin.sum_univ_three, h23, h13, h12] at h
  have hV := card_classes_le_card_vert hlink
  have hD := card_dart_le_classes hmid
  have h4 := card_le_four_mul_classes L.change 1 3 (L.involutive_change 1) (L.involutive_change 3)
    L.change_one_three
  have hQ := L.card_flag_le_vertexPiece
  have h3 := card_darts_eq_three_mul (Γ := Γ) L.trivalent
  have hle := Nat.card_le_card_of_surjective _ hsur
  exact ⟨(Nat.bijective_iff_surjective_and_card _).2 ⟨hsur, by omega⟩, by omega⟩

include hlink hmid in
/-- Flags next to one piece at a vertex are joined by changes of edge and two-cell. -/
theorem flagPiece_eq_iff (f g : L.Flag) :
    L.flagPiece f = L.flagPiece g ↔ changeSetoid L.change {1, 2} f g :=
  ⟨fun h => Quotient.exact ((bijective_classPiece hlink hmid).1.1
      (a₁ := Quotient.mk _ f) (a₂ := Quotient.mk _ g) h),
    fun h => congrArg (classPiece (L := L)) (Quotient.sound h)⟩

omit [Finite V] in
include hmid in
/-- Across the middle of an edge two pieces are joined by the change of the vertex. -/
theorem exists_flagPiece_joinGap :
    ∀ a : L.Gap, a.2.1 = false → ∃ f : L.Flag, L.flagPiece f = L.vertexPiece a ∧
      L.flagPiece (L.change 0 f) = L.vertexPiece (L.joinGap a) := by
  have hjoin : ∀ f : L.Flag, L.flagPiece (L.change 0 f) =
      L.vertexPiece (L.joinGap (L.sidedGap (f.1.1, f.2))) := fun f => by
    change L.flagPiece (L.otherEnd f) = _
    rw [L.otherEnd_eq]
    obtain ⟨⟨x, hx⟩, s⟩ := f
    cases s
    · simp only [flagPiece, sidedGap, Bool.false_eq_true, if_false, Bool.not_false, if_true,
        joinGap_gapBefore, hx]
    · simp only [flagPiece, sidedGap, Bool.false_eq_true, if_false, Bool.not_true, if_true,
        joinGap_gapAfter, hx]
  rintro ⟨d, c, t, i⟩ hc
  obtain rfl : c = false := hc
  induction i using Fin.lastCases with
  | cast j => exact ⟨(⟨⟨d, false, t, j⟩, rfl⟩, false), rfl, hjoin _⟩
  | last =>
    obtain ⟨t', ht'⟩ := hmid (Γ.edge d)
    have hlt := Nat.sub_lt (Nat.pos_of_ne_zero ht') Nat.one_pos
    refine ⟨(⟨⟨d, false, t', ⟨_, hlt⟩⟩, rfl⟩, true), ?_, ?_⟩
    · refine (congrArg L.vertexPiece (gap_ext L rfl (by simp; omega) :
        _ = (⟨d, false, t', Fin.last _⟩ : L.Gap))).trans ?_
      rcases Bool.eq_or_eq_not t' t with rfl | rfl
      · rfl
      · exact L.vertexPiece_last d t
    · rw [hjoin]
      refine (congrArg (fun g => L.vertexPiece (L.joinGap g)) (gap_ext L rfl (by simp; omega) :
        _ = (⟨d, false, t', Fin.last _⟩ : L.Gap))).trans ?_
      rw [joinGap_mid_last, joinGap_mid_last]
      rcases Bool.eq_or_eq_not t' t with rfl | rfl
      · rfl
      · exact L.vertexPiece_zero _ t

variable [Fintype E]
  (hE : Nat.card V + Nat.card P = Nat.card E + Nat.card (Quot L.AreAdjacent))

include hlink hmid in
omit [Fintype E] in
/-- A map of the pieces of the cut surface onto the three-cells. -/
theorem exists_piece_map :
    ∃ e : Quot L.AreAdjacent → Quotient (changeSetoid L.change {i | i ≠ 3}), Surjective e ∧
      ∀ f : L.Flag, e (Quot.mk _ (L.sidedGap (f.1.1, f.2))) = Quotient.mk _ f := by
  classical
  have hsur := L.flagPiece_surjective hmid
  let ψ : L.Gap → Quotient (changeSetoid L.change {i | i ≠ 3}) := fun g =>
    Quotient.mk _ (surjInv hsur (L.vertexPiece g))
  have hψ : ∀ f g, L.flagPiece f = L.vertexPiece g → ψ g = Quotient.mk _ f := fun f g h =>
    Quotient.sound (changeSetoid_mono L.change (by rintro i (rfl | rfl) <;> decide)
      ((flagPiece_eq_iff hlink hmid _ _).1 ((surjInv_eq hsur _).trans h.symm)))
  have hvp : ∀ a b, L.vertexPiece a = L.vertexPiece b → ψ a = ψ b := fun a b h =>
    congrArg (fun q => Quotient.mk _ (surjInv hsur q)) h
  refine ⟨Quot.lift ψ ?_, ?_, fun f => hψ f _ rfl⟩
  · rintro a b (rfl | ⟨d, t, rfl, rfl⟩ | ⟨d, t, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    · rcases Bool.eq_false_or_eq_true a.2.1 with h | h
      · exact (hvp _ _ (L.vertexPiece_joinGap a h)).symm
      · obtain ⟨f, h1, h2⟩ := exists_flagPiece_joinGap hmid a h
        rw [hψ f a h1, hψ _ _ h2]
        exact Quotient.sound (changeSetoid_change L.change (S := {i | i ≠ 3})
          (show (0 : Fin 4) ≠ 3 by decide) f)
    · refine hvp _ _ ?_
      rw [← L.vertexPiece_gapNext ⟨d, false, t, Fin.last _⟩, gapNext_last]
      rfl
    · refine hvp _ _ ?_
      rw [← L.vertexPiece_gapNext ⟨d, true, t, Fin.last _⟩, gapNext_last]
      rfl
    · refine hvp _ _ ?_
      have h := gapNext_gapBefore L (L.chord x)
      rw [L.chord_chord] at h
      change L.vertexPiece (gapAfter L x) = L.vertexPiece (gapBefore L (L.chord x))
      rw [← h, L.vertexPiece_gapNext]
  · intro q
    induction q using Quotient.inductionOn with
    | h f => exact ⟨Quot.mk _ _, hψ f _ rfl⟩

include hlink hmid hE in
/-- The Euler count of all three-cells is twice the most that spheres allow. -/
theorem card_flag_add_le_corners :
    Nat.card L.Flag + 4 * Nat.card (Quot L.AreAdjacent) ≤
      2 * ∑ i, Nat.card (Quotient (changeSetoid L.change (Fin.castSucc '' {j | j ≠ i}))) := by
  obtain ⟨h12, h02, h01, -⟩ := image_castSucc_ne
  rw [Fin.sum_univ_three, h12, h02, h01]
  have h := (bijective_classPiece hlink hmid).2
  have h' := card_le_four_mul_classes L.change 0 2 (L.involutive_change 0) (L.involutive_change 2)
    L.change_zero_two
  have hP := L.card_le_curveSides
  have h3 := card_darts_eq_three_mul (Γ := Γ) L.trivalent
  have h2 := card_darts_eq_two_mul_edges Γ
  omega

include hlink hmid hE in
/-- The link of every three-cell is a sphere. -/
theorem nonempty_homeomorph_link_sphere (K : Quotient (changeSetoid L.change {i | i ≠ 3})) :
    Nonempty (Space (classChange L.change {i | i ≠ 3} K Fin.castSucc
        fun i => image_castSucc_ne.2.2.2 ▸ ⟨i, trivial, rfl⟩) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨e, he, -⟩ := exists_piece_map hlink hmid
  have hC := Nat.card_le_card_of_surjective e he
  have h := card_flag_add_le_corners hlink hmid hE
  exact FlagSurface.nonempty_sphere_of_sum (ε := L.flagSign) Fin.castSucc image_castSucc_ne.2.2.2
    (fun i => L.involutive_change _) (fun i => L.flagSign_change _) (by omega) K

end PlaquetteCurves

end LatticeConjectures
