/-
The degree of the foam of a step.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexReduce
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepsEuler
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepsFlow
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepEuler
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackDegreeDecorated
import Canon.LinkPoly.FoamEvaluation.Complex

/-!
# The differential keeps the degrees

In a colouring of the foam of a step the bichrome surface of the pigment of the membrane and
another one has the Euler characteristic given by the latter on the rungs and uprights of the
ladder: plus one for each rung and for the right upright, minus one for the left upright.  The
thicknesses make these numbers add up to minus one, so the foam has degree one, and where it has
no such colouring it acts as zero.

* `GlFoam.DrawnDiagram.degree_membrane_resolution`: the membrane in a ladder has degree one.
* `GlFoam.DrawnDiagram.map_chainPart_le`: the differential keeps the degrees.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open Triangulation

/-- The bichrome surface of the pigment of a membrane and another one: one, and the bichrome sides
less the corners on bichrome segments, in the first web. -/
theorem eulerChar_bichrome_membrane_self {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ} {N : ℕ}
    (h : IsSquareStep Γ Γ' P) (c : Colouring N (membraneFoam h)) {p j : Fin N} (hj : j ≠ p)
    (hp : c.pigments (membraneFan Γ Γ' (Sum.inr (Sum.inr ())) 0) = {p}) :
    eulerChar (membraneVertex Γ Γ' P) (c.bichrome p j) =
      1 + ((Γ.bichromePairs ((FoamBetween.membrane h).bottomPigments c) p j ∩
          polygonSides P).card : ℤ) -
        ∑ k, if P k ∈ pairEnds (Γ.bichromePairs ((FoamBetween.membrane h).bottomPigments c) p j)
          then 1 else 0 := by
  classical
  obtain ⟨σ, hσ⟩ := h.isPolygonStep.convex
  have hM : ¬ (p = p ↔ j = p) := fun e => hj (e.1 rfl)
  rw [eulerChar_bichrome_membrane h c hp, if_pos hM, if_pos hM]
  set E := Γ.bichromePairs ((FoamBetween.membrane h).bottomPigments c) p j with hE
  have hcurve : pairEuler E = 0 :=
    PlaneWeb.pairEuler_bichromePairs ((FoamBetween.membrane h).isColouring_bottomPigments c) p j
  have hsub : Γ'.bichromePairs ((FoamBetween.membrane h).topPigments c) p j ⊆
      E ∪ polygonSides P := by
    intro x hx
    induction x using Sym2.ind with
    | h a b =>
      rw [Finset.mem_union, or_iff_not_imp_right]
      intro hside
      have h₀ : ∀ u v, s(u, v) = s(a, b) →
          (Finset.univ.filter fun k => P k = u ∧ P (k + 1) = v) = ∅ := fun u v e =>
        Finset.filter_eq_empty_iff.2 fun k _ hk => hside (Finset.mem_image.2
          ⟨k, Finset.mem_univ _, by rw [hk.1, hk.2, e]⟩)
      rw [PlaneWeb.mem_bichromePairs, pigmentFlow_membrane h c, pigmentFlow_membrane h c,
        h₀ a b rfl, h₀ b a Sym2.eq_swap] at hx
      rw [hE, PlaneWeb.mem_bichromePairs]
      simpa using hx
  rw [show E ∪ Γ'.bichromePairs ((FoamBetween.membrane h).topPigments c) p j ∪
      Finset.univ.image (fun k => s(P k, P (k + 1))) = E ∪ polygonSides P by
    rw [Finset.union_right_comm]; exact Finset.union_eq_left.2 hsub]
  have hV := Finset.card_union_add_card_inter (pairEnds E) (Finset.univ.image P)
  have hE' := Finset.card_union_add_card_inter E (polygonSides P)
  have hk : (pairEnds E ∩ Finset.univ.image P).card =
      (Finset.univ.filter fun k => P k ∈ pairEnds E).card := by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.filter_image,
      Finset.card_image_of_injective _ hσ.injective]
  rw [hk, Finset.card_image_of_injective _ hσ.injective, Finset.card_univ,
    Fintype.card_fin] at hV
  rw [card_polygonSides hσ.injective (by norm_num)] at hE'
  rw [Finset.sum_boole]
  unfold pairEuler at hcurve ⊢
  rw [pairEnds_union, polygonSides, pairEnds_sides]
  rw [polygonSides] at hE'
  omega

/-- A sum over pairs of pigments of a symmetric function that lives on those with just `p`. -/
theorem sum_pigmentPairs_eq_sum_erase {N : ℕ} {M : Type*} [AddCommMonoid M] (p : Fin N)
    (f : Fin N → Fin N → M) (hsymm : ∀ i j, f i j = f j i)
    (hzero : ∀ i j, (i = p ↔ j = p) → f i j = 0) :
    ∑ x ∈ pigmentPairs N, f x.1 x.2 = ∑ j ∈ Finset.univ.erase p, f p j := by
  classical
  rw [← Finset.sum_subset (s₁ := (pigmentPairs N).filter fun x => ¬ (x.1 = p ↔ x.2 = p))
    (Finset.filter_subset _ _)
    fun x hx hn => hzero _ _ (by simpa [hx] using hn)]
  refine Finset.sum_nbij' (fun x => if x.1 = p then x.2 else x.1)
    (fun j => if p < j then (p, j) else (j, p)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, pigmentPairs] at hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    split_ifs with e <;> simp_all
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
    simp only [Finset.mem_filter, pigmentPairs, Finset.mem_univ, true_and]
    split_ifs with e
    · exact ⟨e, by simp [hj]⟩
    · exact ⟨lt_of_le_of_ne (not_lt.1 e) hj, by simp [hj]⟩
  · intro x hx
    simp only [Finset.mem_filter, pigmentPairs, Finset.mem_univ, true_and] at hx
    obtain ⟨i, j⟩ := x
    rcases eq_or_ne i p with rfl | hi
    · simp [hx.1]
    · obtain rfl : j = p := by tauto
      simp [hi, hx.1.not_gt]
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
    split_ifs <;> simp_all
  · intro x hx
    simp only [Finset.mem_filter, pigmentPairs, Finset.mem_univ, true_and] at hx
    obtain ⟨i, j⟩ := x
    rcases eq_or_ne i p with rfl | hi
    · simp
    · obtain rfl : j = p := by tauto
      simpa [hi] using hsymm i j

/-- A membrane foam has the degree of its foam without decorations. -/
theorem degree_membrane {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ} (h : IsSquareStep Γ Γ' P) (N : ℕ) :
    (FoamBetween.membrane h).toDecoratedFoam.degree N = (membraneFoam h).degree N := by
  show (membraneFoam h).degree N + ∑ᶠ f, 2 * (((1 :
    MvPolynomial.symmetricSubalgebra (Fin ((membraneFoam h).thickness f)) ℤ).1).totalDegree : ℤ) = _
  simp

/-- A membrane foam is homogeneous. -/
theorem isHomogeneous_membrane {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}
    (h : IsSquareStep Γ Γ' P) : (FoamBetween.membrane h).toDecoratedFoam.IsHomogeneous :=
  fun _ => ⟨0, MvPolynomial.isHomogeneous_one _ _⟩

/-- A foam without a colouring that is fillable at both ends has a zero colour matrix. -/
theorem FoamBetween.colourMatrix_eq_zero_of_not_fillable {Γ Γ' : PlaneWeb} {N : ℕ}
    (W : FoamBetween Γ Γ')
    (h : ∀ cW : Colouring N W.toFoam,
      ¬ (IsFillable (W.bottomPigments cW) ∧ IsFillable (W.topPigments cW))) :
    colourMatrix N W = 0 := by
  funext γ γ'
  refine Finset.sum_eq_zero fun cW _ => ?_
  suffices transferWeight W cW = 0 by rw [this, mul_zero]
  unfold transferWeight
  split_ifs with ht
  · rw [div_eq_zero_iff]
    refine Or.inl (by_contra fun hne => h cW ⟨?_, ht⟩)
    have hb := (upperWeight_ne_zero_iff _ _).1 hne
    rwa [bottomPigments_stack, (restrict_glueColouring W _ _ _ _).1] at hb
  · rfl

namespace DrawnDiagram

variable (D : DrawnDiagram) {N : ℕ} {r r' : D.State} {c : Fin D.numCrossings}

open Classical in
/-- The bichrome pairs of a coloured resolution come from its pieces. -/
theorem bichromePairs_pieces (γ : Fin (D.resolution r).numEdges → Finset (Fin N)) (i j : Fin N) :
    (D.resolution r).bichromePairs γ i j =
      (Finset.univ.filter fun x => ¬ (i ∈ D.pieceColour r γ x ↔ j ∈ D.pieceColour r γ x)).image
        fun x => s(D.pieceTail x, D.pieceHead x) := by
  ext v
  simp only [PlaneWeb.bichromePairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨D.pieceAt r e, by rwa [D.pieceColour_pieceAt γ e], rfl⟩
  · rintro ⟨x, hx, rfl⟩
    by_cases ha : D.pieceThickness r x = 0
    · simp [D.pieceColour_of_absent γ ha] at hx
    · obtain ⟨e, rfl⟩ := D.exists_pieceAt ha
      exact ⟨e, by rwa [D.pieceColour_pieceAt γ e] at hx, rfl⟩

/-- At a point inside a quadrilateral only the pieces of its ladder end. -/
theorem exists_ladder_of_end {k : Fin 8} (hk : 4 ≤ k) {x : D.Piece}
    (hx : D.pieceTail x = D.node c k ∨ D.pieceHead x = D.node c k) :
    ∃ l, x = .inr (c, l) ∧ (ladderSource l = k ∨ ladderTarget l = k) := by
  rcases x with e | ⟨c', l⟩
  · rcases hx with h | h
    exacts [absurd h.symm (D.inner_ne_end c hk e).1, absurd h.symm (D.inner_ne_end c hk e).2]
  · rcases hx with h | h
    · obtain ⟨rfl, hl⟩ := D.inner_inj hk h.symm
      exact ⟨l, rfl, Or.inl hl.symm⟩
    · obtain ⟨rfl, hl⟩ := D.inner_inj hk h.symm
      exact ⟨l, rfl, Or.inr hl.symm⟩

open Classical in
/-- A colouring of a resolution is conserved at the points inside the ladders. -/
theorem conservation_inside {γ : Fin (D.resolution r).numEdges → Finset (Fin N)}
    (hγ : (D.resolution r).IsColouring γ) (i : Fin N) {k : Fin 8} (hk : 4 ≤ k) :
    ∑ l, (if i ∈ D.pieceColour r γ (.inr (c, l)) then (1 : ℤ) else 0) *
      ((if ladderTarget l = k then 1 else 0) - if ladderSource l = k then 1 else 0) = 0 := by
  have hcard := D.card_pieceColour hγ.1
  have hg : (D.resolution r).IsColouring fun e => D.pieceColour r γ (D.pieceAt r e) := by
    simpa only [D.pieceColour_pieceAt γ] using hγ
  have h := (D.isColouring_pieces_iff hcard).1 hg (D.node c k) i
  refine Eq.trans ?_ h
  refine Fintype.sum_of_injective (fun l => (Sum.inr (c, l) : D.Piece))
    (fun a b e => by simpa using e) _ _ (fun x hx => ?_) fun l => ?_
  · have hne : ¬ (D.pieceTail x = D.node c k ∨ D.pieceHead x = D.node c k) := fun e => by
      obtain ⟨l, rfl, -⟩ := D.exists_ladder_of_end hk e
      exact hx ⟨l, rfl⟩
    rw [not_or] at hne
    simp [hne.1, hne.2]
  · simp only [pieceHead, pieceTail, Sum.elim_inr, (D.node_injective c).eq_iff]

open Classical in
/-- The ends of bichrome pieces inside a quadrilateral. -/
theorem node_mem_pairEnds (γ : Fin (D.resolution r).numEdges → Finset (Fin N)) (i j : Fin N)
    {k : Fin 8} (hk : 4 ≤ k) :
    D.node c k ∈ pairEnds ((D.resolution r).bichromePairs γ i j) ↔
      ∃ l, (ladderSource l = k ∨ ladderTarget l = k) ∧
        ¬ (i ∈ D.pieceColour r γ (.inr (c, l)) ↔ j ∈ D.pieceColour r γ (.inr (c, l))) := by
  rw [D.bichromePairs_pieces]
  simp only [mem_pairEnds, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨x, hb, rfl⟩, hx⟩
    obtain ⟨l, rfl, hl⟩ := D.exists_ladder_of_end hk
      ((Sym2.mem_iff.1 hx).imp Eq.symm Eq.symm)
    exact ⟨l, hl, hb⟩
  · rintro ⟨l, hl, hb⟩
    exact ⟨_, ⟨_, hb, rfl⟩, Sym2.mem_iff.2
      (hl.imp (fun e => by rw [← e]; rfl) fun e => by rw [← e]; rfl)⟩

open Classical in
/-- The corners of the square of a ladder, in either order. -/
theorem square_corners {P : Fin 4 → ℝ × ℝ}
    (hP : P = ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] ∨
      P = ![D.node c 6, D.node c 7, D.node c 4, D.node c 5]) :
    polygonSides P = ({2, 3, 4, 5} : Finset (Fin 8)).image
        (fun l => s(D.pieceTail (.inr (c, l)), D.pieceHead (.inr (c, l)))) ∧
      ∀ U : Finset (ℝ × ℝ), (∑ k, if P k ∈ U then (1 : ℤ) else 0) =
        (if D.node c 4 ∈ U then 1 else 0) + (if D.node c 5 ∈ U then 1 else 0) +
          (if D.node c 6 ∈ U then 1 else 0) + if D.node c 7 ∈ U then 1 else 0 := by
  have himg : ({2, 3, 4, 5} : Finset (Fin 8)).image
      (fun l => s(D.pieceTail (.inr (c, l)), D.pieceHead (.inr (c, l)))) =
      {s(D.node c 5, D.node c 4), s(D.node c 4, D.node c 7), s(D.node c 7, D.node c 6),
        s(D.node c 6, D.node c 5)} := by
    simp only [Finset.image_insert, Finset.image_singleton]
    show ({s(D.node c 4, D.node c 7), s(D.node c 5, D.node c 6), s(D.node c 5, D.node c 4),
      s(D.node c 7, D.node c 6)} : Finset (Sym2 (ℝ × ℝ))) = _
    rw [Sym2.eq_swap (a := D.node c 5) (b := D.node c 6)]
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hfour : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rcases hP with rfl | rfl <;> refine ⟨?_, fun U => ?_⟩
  · rw [himg, polygonSides, hfour]
    simp only [Finset.image_insert, Finset.image_singleton]
    rfl
  · rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val]
    by_cases h4 : D.node c 4 ∈ U <;> by_cases h5 : D.node c 5 ∈ U <;>
      by_cases h6 : D.node c 6 ∈ U <;> by_cases h7 : D.node c 7 ∈ U <;> simp [h4, h5, h6, h7]
  · rw [himg, polygonSides, hfour]
    simp only [Finset.image_insert, Finset.image_singleton]
    show ({s(D.node c 6, D.node c 7), s(D.node c 7, D.node c 4), s(D.node c 4, D.node c 5),
      s(D.node c 5, D.node c 6)} : Finset (Sym2 (ℝ × ℝ))) = _
    rw [Sym2.eq_swap (a := D.node c 6) (b := D.node c 7),
      Sym2.eq_swap (a := D.node c 7) (b := D.node c 4),
      Sym2.eq_swap (a := D.node c 4) (b := D.node c 5),
      Sym2.eq_swap (a := D.node c 5) (b := D.node c 6)]
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val]
    by_cases h4 : D.node c 4 ∈ U <;> by_cases h5 : D.node c 5 ∈ U <;>
      by_cases h6 : D.node c 6 ∈ U <;> by_cases h7 : D.node c 7 ∈ U <;> simp [h4, h5, h6, h7]

/-- The bichrome number of a colouring of a ladder for a pigment `x` that rises or falls with the
lower rung and any other `z`, from conservation at the four inner points. -/
theorem ladder_count : ∀ e z₂ z₄ z₅ z₃ z₀ z₁ z₆ z₇ : Bool,
    z₀.toNat + z₄.toNat = z₂.toNat → z₁.toNat = z₃.toNat + z₄.toNat →
      z₃.toNat + z₅.toNat = z₆.toNat → z₂.toNat = z₅.toNat + z₇.toNat →
      1 + ((e ^^ z₂).toNat + (!e ^^ z₃).toNat + (e ^^ z₄).toNat + (e ^^ z₅).toNat) + z₂.toNat =
        z₃.toNat + z₄.toNat + z₅.toNat +
          (((false ^^ z₀) || (e ^^ z₂) || (e ^^ z₄)).toNat +
            ((true ^^ z₁) || (!e ^^ z₃) || (e ^^ z₄)).toNat +
            ((!e ^^ z₃) || (e ^^ z₅) || (true ^^ z₆)).toNat +
            ((e ^^ z₂) || (e ^^ z₅) || (false ^^ z₇)).toNat) := by
  decide

open Classical in
/-- The surfaces of the pigment of the membrane in a ladder and another one. -/
theorem eulerChar_bichrome_ladder {P : Fin 4 → ℝ × ℝ}
    (hs : IsSquareStep (D.resolution r) (D.resolution r') P)
    (hP : P = ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] ∨
      P = ![D.node c 6, D.node c 7, D.node c 4, D.node c 5])
    (cW : Colouring N (membraneFoam hs)) {p j : Fin N} (hj : j ≠ p)
    (hp : cW.pigments (membraneFan _ _ (Sum.inr (Sum.inr ())) 0) = {p})
    (hΔ : ∃ e : Bool, ∀ l ∈ ({2, 3, 4, 5} : Finset (Fin 8)),
      (p ∈ D.pieceColour r ((FoamBetween.membrane hs).bottomPigments cW) (.inr (c, l)) ↔
        (if l = 3 then !e else e) = true)) :
    eulerChar (membraneVertex (D.resolution r) (D.resolution r') P) (cW.bichrome p j) =
      ∑ l, ((![0, 0, -1, 1, 1, 1, 0, 0] : Fin 8 → ℤ) l) *
        if j ∈ D.pieceColour r ((FoamBetween.membrane hs).bottomPigments cW) (.inr (c, l))
          then 1 else 0 := by
  obtain ⟨e, he⟩ := hΔ
  set γ := (FoamBetween.membrane hs).bottomPigments cW with hγdef
  have hγ : (D.resolution r).IsColouring γ :=
    (FoamBetween.membrane hs).isColouring_bottomPigments cW
  obtain ⟨hsides, hcorners⟩ := D.square_corners hP
  rw [eulerChar_bichrome_membrane_self hs cW hj hp, hsides, hcorners, ← hγdef]
  set g := fun l => D.pieceColour r γ (.inr (c, l))
  have hinj : Function.Injective fun l : Fin 8 =>
      s(D.pieceTail (.inr (c, l)), D.pieceHead (.inr (c, l))) := fun a b h => by
    have := D.piece_eq_of_ends (fun _ h => by simp at h) (fun _ h => by simp at h) h
    simpa using this
  have hint : ((D.resolution r).bichromePairs γ p j ∩ ({2, 3, 4, 5} : Finset (Fin 8)).image
      fun l => s(D.pieceTail (.inr (c, l)), D.pieceHead (.inr (c, l)))) =
      (({2, 3, 4, 5} : Finset (Fin 8)).filter fun l => ¬ (p ∈ g l ↔ j ∈ g l)).image
        fun l => s(D.pieceTail (.inr (c, l)), D.pieceHead (.inr (c, l))) := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, D.bichromePairs_pieces,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨x, hb, hxv⟩, l, hl, rfl⟩
      have hx : D.IsValidPiece x := D.isValidPiece_of_present (r := r) fun h0 => by
        simp [D.pieceColour_of_absent γ h0] at hb
      obtain rfl := D.piece_eq_of_ends hx (fun _ h => by simp at h) hxv
      exact ⟨l, ⟨hl, hb⟩, rfl⟩
    · rintro ⟨l, ⟨hl, hb⟩, rfl⟩
      exact ⟨⟨_, hb, rfl⟩, l, hl, rfl⟩
  rw [hint, Finset.card_image_of_injective _ hinj, Finset.card_filter]
  obtain ⟨z, hz⟩ : ∃ z : Fin 8 → Bool, ∀ l, j ∈ g l ↔ z l = true :=
    ⟨fun l => decide (j ∈ g l), fun l => by simp⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin 8 → Bool, ∀ l, p ∈ g l ↔ x l = true :=
    ⟨fun l => decide (p ∈ g l), fun l => by simp⟩
  have cons := fun (i : Fin N) (k : Fin 8) (hk : 4 ≤ k) =>
    D.conservation_inside (c := c) hγ i hk
  have hb : ∀ (w : Bool), (if w = true then (1 : ℤ) else 0) = w.toNat := by decide
  have hbn : ∀ (w : Bool), (if w = true then (1 : ℕ) else 0) = w.toNat := by decide
  have hp4 := cons p 4 le_rfl
  have hp5 := cons p 5 (by decide)
  have hp6 := cons p 6 (by decide)
  have hp7 := cons p 7 (by decide)
  have hj4 := cons j 4 le_rfl
  have hj5 := cons j 5 (by decide)
  have hj6 := cons j 6 (by decide)
  have hj7 := cons j 7 (by decide)
  simp only [g] at hz hx
  simp [Fin.sum_univ_eight, ladderSource, ladderTarget, hz, hx, hb]
    at hp4 hp5 hp6 hp7 hj4 hj5 hj6 hj7
  obtain ⟨x2, x3, x4, x5⟩ : x 2 = e ∧ x 3 = (!e) ∧ x 4 = e ∧ x 5 = e := by
    have := fun l hl => (hx l).symm.trans (he l hl)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Bool.eq_iff_iff.2
    exacts [by simpa using this 2 (by decide), by simpa using this 3 (by decide),
      by simpa using this 4 (by decide), by simpa using this 5 (by decide)]
  rw [x2, x4] at hp4
  rw [x3, x4] at hp5
  rw [x3, x5] at hp6
  rw [x2, x5] at hp7
  have hle := fun w : Bool => Bool.toNat_le w
  obtain ⟨x0, x1, x6, x7⟩ : x 0 = false ∧ x 1 = true ∧ x 6 = true ∧ x 7 = false := by
    have h01 : ∀ w : Bool, (w = false ↔ w.toNat = 0) ∧ (w = true ↔ w.toNat = 1) := by decide
    rw [(h01 _).1, (h01 _).2, (h01 _).2, (h01 _).1]
    have := hle (x 0); have := hle (x 1); have := hle (x 6); have := hle (x 7)
    cases e <;> simp only [Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true]
      at hp4 hp5 hp6 hp7 <;> omega
  have key := ladder_count e (z 2) (z 4) (z 5) (z 3) (z 0) (z 1) (z 6) (z 7) (by omega) (by omega)
    (by omega) (by omega)
  have hbi : ∀ l, ¬ (p ∈ g l ↔ j ∈ g l) ↔ (x l ^^ z l) = true := fun l => by
    simp only [g, hx, hz]
    cases x l <;> cases z l <;> simp
  have hn : ∀ k a b d : Fin 8, 4 ≤ k →
      (∀ l, (ladderSource l = k ∨ ladderTarget l = k) ↔ (l = a ∨ l = b ∨ l = d)) →
      (D.node c k ∈ pairEnds ((D.resolution r).bichromePairs γ p j) ↔
        ((x a ^^ z a) || (x b ^^ z b) || (x d ^^ z d)) = true) := by
    intro k a b d hk hl
    rw [D.node_mem_pairEnds γ p j hk, Bool.or_eq_true, Bool.or_eq_true, ← hbi, ← hbi, ← hbi,
      or_assoc]
    simp only [hl, or_and_right, exists_or, exists_eq_left, g]
  have hite : ∀ (Q : Prop) [Decidable Q] (w : Bool), (Q ↔ w = true) →
      (if Q then (1 : ℤ) else 0) = w.toNat := fun Q _ w hQ => by
    rw [← hb w]
    exact if_congr hQ rfl rfl
  rw [hite _ _ (hn 4 0 2 4 (by decide) (by decide)), hite _ _ (hn 5 1 3 4 (by decide) (by decide)),
    hite _ _ (hn 6 3 5 6 (by decide) (by decide)), hite _ _ (hn 7 2 5 7 (by decide) (by decide))]
  simp only [hbi, x0, x1, x2, x3, x4, x5, x6, x7, Finset.sum_insert, Finset.sum_singleton,
    Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_false, not_false_eq_true,
    Fin.sum_univ_eight, Matrix.cons_val, hz, hb, hbn] at key ⊢
  omega

open Classical in
/-- **The membrane in a ladder has degree one** between fillable colourings. -/
theorem degree_membrane_resolution {P : Fin 4 → ℝ × ℝ}
    (hs : IsSquareStep (D.resolution r) (D.resolution r') P)
    (hP : P = ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] ∨
      P = ![D.node c 6, D.node c 7, D.node c 4, D.node c 5])
    (hc : (r' c : ℕ) = r c + 1 ∨ (r c : ℕ) = r' c + 1)
    (cW : Colouring N (membraneFoam hs))
    (hb : FoamBetween.IsFillable ((FoamBetween.membrane hs).bottomPigments cW))
    (ht : FoamBetween.IsFillable ((FoamBetween.membrane hs).topPigments cW)) :
    (FoamBetween.membrane hs).toDecoratedFoam.degree N = 1 := by
  obtain ⟨p, hp⟩ := exists_membranePigment hs cW
  set γ := (FoamBetween.membrane hs).bottomPigments cW with hγdef
  have hγ : (D.resolution r).IsColouring γ :=
    (FoamBetween.membrane hs).isColouring_bottomPigments cW
  have hstep := D.isColourStep_of_membrane cW hp
  have hcard := D.card_pieceColour hγ.1
  have h1 := D.rung_le r c
  have h2 := D.le_rung r c
  have h1' := D.rung_le r' c
  have h2' := D.le_rung r' c
  have hlab : ∀ s : D.State, ∀ l : Fin 8, D.pieceThickness s (.inr (c, l)) =
      ladderLabel (D.leftColour c) (D.rightColour c) (D.rung s c) l := fun _ _ => rfl
  have hΔ : ∃ e : Bool, ∀ l ∈ ({2, 3, 4, 5} : Finset (Fin 8)),
      (p ∈ D.pieceColour r γ (.inr (c, l)) ↔ (if l = 3 then !e else e) = true) := by
    refine ⟨decide ((r c : ℕ) = r' c + 1), fun l hl => ?_⟩
    have e := hstep (.inr (c, l)) p
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    unfold rung at h1 h2 h1' h2'
    rcases hl with rfl | rfl | rfl | rfl <;> rw [if_pos rfl, hlab, hlab] at e <;>
      simp [ladderLabel, rung] at e <;> simp <;> split_ifs at e <;> simp_all <;> omega
  rw [degree_membrane hs N, show (membraneFoam hs).degree N =
    -∑ x ∈ pigmentPairs N, eulerChar (membraneVertex (D.resolution r) (D.resolution r') P)
      (cW.bichrome x.1 x.2) by
      exact (neg_eq_iff_eq_neg.2 (FoamBetween.sum_eulerChar_bichrome_of_fillable
        (FoamBetween.membrane hs) cW hb ht)).symm]
  rw [sum_pigmentPairs_eq_sum_erase p
    (fun i j => eulerChar (membraneVertex (D.resolution r) (D.resolution r') P) (cW.bichrome i j))
    (fun i j => by
      rw [show cW.bichrome i j = cW.bichrome j i by ext t; simp [cW.mem_bichrome, iff_comm]])
    fun i j hij => by
      have hsame : (D.resolution r').bichromePairs ((FoamBetween.membrane hs).topPigments cW) i j =
          (D.resolution r).bichromePairs ((FoamBetween.membrane hs).bottomPigments cW) i j :=
        PlaneWeb.bichromePairs_eq fun a b => by
          rw [pigmentFlow_membrane hs cW, pigmentFlow_membrane hs cW, hp]
          simp [hij]
      rw [eulerChar_bichrome_membrane hs cW hp, if_neg (not_not.2 hij), if_neg (not_not.2 hij),
        hsame, Finset.union_empty, Finset.union_self, ← hγdef,
        PlaneWeb.pairEuler_bichromePairs hγ]
      rfl]
  rw [Finset.sum_congr rfl fun j hj => D.eulerChar_bichrome_ladder hs hP cW
    (Finset.ne_of_mem_erase hj) hp hΔ, Finset.sum_comm]
  simp only [← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.erase_inter, Finset.univ_inter, ← hγdef]
  rw [show ∀ f : Fin 8 → ℤ, ∑ l, f l = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 from
    fun f => Fin.sum_univ_eight f]
  obtain ⟨e, he⟩ := hΔ
  have hpos : ∀ l, p ∈ D.pieceColour r γ (.inr (c, l)) →
      0 < ladderLabel (D.leftColour c) (D.rightColour c) (D.rung r c) l := fun l hl => by
    rw [← hlab, ← hcard]
    exact Finset.card_pos.2 ⟨p, hl⟩
  have q₃ := hpos 3
  have q₄ := hpos 4
  have q₅ := hpos 5
  rw [he 3 (by decide)] at q₃
  rw [he 4 (by decide)] at q₄
  rw [he 5 (by decide)] at q₅
  simp only [Finset.card_erase_eq_ite, hcard, he 2 (by decide), he 3 (by decide),
    he 4 (by decide), he 5 (by decide)]
  cases e <;> simp [hlab, ladderLabel] at q₃ q₄ q₅ ⊢ <;> omega

variable (k : Type) [CommRing k]

/-- The foam of a step raises the degree by one. -/
theorem foamMap_stepFoam_mem_part (N : ℕ) (h : D.IsStepAt c r r') {j : ℤ}
    {x : StateSpace N k (D.resolution r)} (hx : x ∈ StateSpace.part N k (D.resolution r) j) :
    StateSpace.foamMap N k (D.stepFoam h) x ∈
      StateSpace.part N k (D.resolution r') (j + 1) := by
  classical
  obtain ⟨P, hs, hP, hc, he⟩ : ∃ (P : Fin 4 → ℝ × ℝ)
      (hs : IsSquareStep (D.resolution r) (D.resolution r') P),
      (P = ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] ∨
        P = ![D.node c 6, D.node c 7, D.node c 4, D.node c 5]) ∧
      ((r' c : ℕ) = r c + 1 ∨ (r c : ℕ) = r' c + 1) ∧
      D.stepFoam h = FoamBetween.membrane hs := by
    unfold stepFoam
    split_ifs with hp
    · exact ⟨_, D.isSquareStep_resolution_symm (fun d hd => (h.1 d hd).symm)
        ((if_pos hp).mp h.2), Or.inr rfl, Or.inr ((if_pos hp).mp h.2), rfl⟩
    · exact ⟨_, D.isSquareStep_resolution h.1 ((if_neg hp).mp h.2),
        Or.inl rfl, Or.inl ((if_neg hp).mp h.2), rfl⟩
  rw [he]
  by_cases hf : ∃ cW : Colouring N (membraneFoam hs),
      FoamBetween.IsFillable ((FoamBetween.membrane hs).bottomPigments cW) ∧
        FoamBetween.IsFillable ((FoamBetween.membrane hs).topPigments cW)
  · obtain ⟨cW, hb, ht⟩ := hf
    rw [← D.degree_membrane_resolution hs hP hc cW hb ht]
    exact StateSpace.foamMap_mem_part N k _ (isHomogeneous_membrane hs) hx
  · rw [StateSpace.foamMap_eq_zero_of_colourMatrix _
      (FoamBetween.colourMatrix_eq_zero_of_not_fillable _ fun cW hcW => hf ⟨cW, hcW⟩)]
    exact zero_mem _

/-- A step at a crossing lowers the power of `q` by one. -/
theorem stateShift_step (N : ℕ) (h : D.IsStepAt c r r') :
    D.stateShift N r' = D.stateShift N r - 1 := by
  classical
  have key : (∑ d, D.crossingSign d * (D.baseShift N d + (r' d : ℕ))) -
      ∑ d, D.crossingSign d * (D.baseShift N d + (r d : ℕ)) =
      D.crossingSign c * (((r' c : ℕ) : ℤ) - (r c : ℕ)) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_eq_single c (fun d _ hd => by rw [h.1 d hd, sub_self]) (by simp)).trans ?_
    ring
  have hc := h.2
  simp only [stateShift] at key ⊢
  unfold crossingSign at key ⊢
  split_ifs at hc key with hp <;> rw [hc] at key <;> push_cast at key <;> linarith

/-- The part of the differential between two resolutions keeps the degrees. -/
theorem transition_mem_part (N : ℕ) (r r' : D.State) {j : ℤ}
    {x : StateSpace N k (D.resolution r)}
    (hx : x ∈ StateSpace.part N k (D.resolution r) (j - D.stateShift N r)) :
    D.transition N k r r' x ∈ StateSpace.part N k (D.resolution r') (j - D.stateShift N r') := by
  classical
  simp only [transition, LinearMap.coe_sum, Finset.sum_apply]
  refine sum_mem fun c _ => ?_
  split_ifs with h
  · rw [LinearMap.smul_apply, D.stateShift_step N h,
      show j - (D.stateShift N r - 1) = j - D.stateShift N r + 1 by ring]
    exact zsmul_mem (D.foamMap_stepFoam_mem_part k N h hx) _
  · exact zero_mem _

/-- **The differential keeps the degrees.** -/
theorem map_chainPart_le (N : ℕ) (i j : ℤ) :
    (D.chainPart N k i j).map ((D.differential N k i (i + 1)).restrictScalars k) ≤
      D.chainPart N k (i + 1) j := by
  rintro _ ⟨x, hx, rfl⟩ r' -
  simp only [differential, LinearMap.coe_restrictScalars, LinearMap.pi_apply, LinearMap.coe_sum,
    Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  exact sum_mem fun r _ => D.transition_mem_part k N r.1 r'.1 (hx r (Set.mem_univ r))

end DrawnDiagram

end GlFoam
