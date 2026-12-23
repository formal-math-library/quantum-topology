/-
Combinations of elementary foams in a frame as foams between words of rows.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.CompositeCells
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.DrawnDegrees
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.WordWebs
import Canon.Lemmas.FoamCategories.Sl2.Webs.FoamDegrees
import Canon.Lemmas.FoamCategories.Sl2.Webs.StripFoams
import Canon.Lemmas.FoamCategories.Sl2.Webs.Translate

/-!
# Foams in a frame

A web that is read level by level is seen in a frame of a closed web, with some columns on its left.
Composites of membranes at inner bricks of the frame and of dots in it are then foams between words
of rows, and these are drawn there as the given composites, unless a web with a label above `2`
appears: then there are no colourings, and the composite evaluates to zero. So every combination of
elementary foams in the frame evaluates like a foam between words of rows.

* `FoamCat.Sl2.AllWebs.place`, `FoamCat.Sl2.AllWebs.moveHom_place`: foams that are moved.
* `FoamCat.Sl2.AllWebs.localCells`: foams that are drawn at their place.
* `FoamCat.Sl2.AllWebs.exists_membraneCell`, `FoamCat.Sl2.AllWebs.exists_dotCell`: elementary foams.
* `FoamCat.Sl2.AllWebs.exists_cell`: composites.
* `FoamCat.Sl2.AllWebs.exists_cell_mem_degreeValues`: **combinations.**
-/

open CategoryTheory PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open FreeAlgebra (ι)
open MvPolynomial (X)
open scoped Polynomial

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K}

/-- An elementary foam moved by the vector `z`. -/
def _root_.FoamCat.Sl2.Move.add (z : ℤ × ℤ) : Move → Move
  | .membrane p c => .membrane (z + p) c
  | .dot s => .dot (z + s.1, s.2)

/-- Combinations of composites of elementary foams, moved by the vector `z`. -/
def place (z : ℤ × ℤ) :
    FreeAlgebra (SymPoly 2 ℤ) Move →ₐ[SymPoly 2 ℤ] FreeAlgebra (SymPoly 2 ℤ) Move :=
  FreeAlgebra.lift _ fun x => ι _ (x.add z)

/-- A moved elementary foam. -/
theorem place_ι (z : ℤ × ℤ) (x : Move) : place z (ι _ x) = ι _ (x.add z) :=
  FreeAlgebra.lift_ι_apply ..

/-- A moved pair of heights. -/
abbrev movePair (z : ℤ × ℤ) (b : Fin 2 → ℤ × ℤ →₀ ℤ) : Fin 2 → ℤ × ℤ →₀ ℤ :=
  fun x => moveHeight z (b x)

theorem raisePair_movePair (z p : ℤ × ℤ) (ε : ℤ) (S : Finset (Fin 2)) (b : Fin 2 → ℤ × ℤ →₀ ℤ) :
    raisePair (z + p) ε S (movePair z b) = movePair z (raisePair p ε S b) := by
  funext x
  exact (moveHeight_add_single z p (b x) _).symm

theorem isTame_movePair (z p : ℤ × ℤ) (b : Fin 2 → ℤ × ℤ →₀ ℤ) :
    IsTame (z + p) (movePair z b) ↔ IsTame p b := by
  have hj : ∀ x (s : Segment), jump (movePair z b x) (z + s.1, s.2) = jump (b x) s := fun x s =>
    jump_moveHeight z _ s
  constructor
  · intro h s hs x
    have := h (z + s.1, s.2) (by
      rwa [(leftBrick_rightBrick_add z s).1, (leftBrick_rightBrick_add z s).2, add_right_inj,
        add_right_inj]) x
    simpa only [jump_sum, hj] using this
  · intro h s hs x
    obtain ⟨s, rfl⟩ : ∃ t : Segment, (z + t.1, t.2) = s := ⟨(-z + s.1, s.2), by simp⟩
    rw [(leftBrick_rightBrick_add z _).1, (leftBrick_rightBrick_add z _).2, add_right_inj,
      add_right_inj] at hs
    simpa only [jump_sum, hj] using h s hs x

/-- **Moved foams** act on moved pairs of heights. -/
theorem moveHom_place (z : ℤ × ℤ) (F : FreeAlgebra (SymPoly 2 ℤ) Move)
    (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K) (b : Fin 2 → ℤ × ℤ →₀ ℤ) :
    moveHom φ (place z F) v (movePair z b) = moveHom φ F (fun a => v (movePair z a)) b := by
  classical
  induction F using FreeAlgebra.induction generalizing v b with
  | grade0 s =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, moveHom_smul, map_one]
    rfl
  | grade1 x =>
    rw [place, FreeAlgebra.lift_ι_apply, moveHom_ι, moveHom_ι]
    cases x with
    | membrane p c =>
      simp only [moveOp, Move.add, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, raisePair_movePair, isTame_movePair]
      refine Finset.sum_congr rfl fun S _ => congrArg (specialValue φ · • _) ?_
      exact stepWeight_congr (fun x => ⟨moveHeight_add_apply _ _ _, moveHeight_add_apply _ _ _⟩)
        fun x k => by
          rw [hexNeighbour_add]
          exact ⟨moveHeight_add_apply _ _ _, moveHeight_add_apply _ _ _⟩
    | dot s =>
      rw [Move.add, moveOp_dot_apply, moveOp_dot_apply]
      simp only [jump_moveHeight]
  | mul F G hF hG =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hF]
    exact congrArg (moveHom φ F · b) (funext fun a => hG v a)
  | add F G hF hG =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Pi.add_apply,
      Pi.add_apply, hF, hG]

/-- Combinations of foams that are drawn at their place, whatever rows are written above and below
them. Foams that repeat a level are not, as they move the rows below. -/
def localCells : Subalgebra ℤ Cell :=
  ⨅ s : List Row × List Row, AlgHom.equalizer (draw.comp (whisk ℤ s.1 s.2))
    (((place (0, s.1.length)).restrictScalars ℤ).comp draw)

/-- Where these foams are drawn. -/
theorem mem_localCells {σ : Cell} : σ ∈ localCells ↔
    ∀ s t : List Row, draw (whisk ℤ s t σ) = place (0, s.length) (draw σ) := by
  simp [localCells, Algebra.mem_iInf, AlgHom.mem_equalizer]

/-- Elementary foams that are drawn at their place. -/
theorem foamCell_mem_localCells (x : Option Level) {u v s t : List Row} {p : Piece s t}
    (hp : ∀ (n : ℕ) (w : List Row),
      p.draw (n + u.length) (v ++ w) = place (0, n) (p.draw u.length v)) :
    foamCell x u p v ∈ localCells := by
  unfold foamCell
  split
  · exact zero_mem _
  · split_ifs
    · refine mem_localCells.2 fun s t => ?_
      rw [whisk_ι, draw, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, List.length_append]
      push_cast
      exact hp _ t
    · exact zero_mem _

variable {h : Level} {u w : List Row} {W : ℤ × ℤ → ℤ}

/-- A word of rows ends at the heights above it, if its labels are at most `2`. -/
theorem wordAct_height (hW : IsPlaneWeb (height h w)) :
    wordAct Row.act w (some h) = some fun i => height h w (i, 0) := by
  have := (hasRows_height h w).wordAct_eq hW
  rwa [show (fun i => height h w (i, 0 + (w.length : ℤ))) = h from
    funext fun i => height_of_length_le _ _ (by omega)] at this

/-- The levels of a part of a word. -/
theorem wordAct_part {u v s : List Row} (hW : IsPlaneWeb (height h (u ++ s ++ v))) :
    wordAct Row.act v (some h) =
        some (fun i => height h (u ++ s ++ v) (i, (u.length : ℤ) + s.length)) ∧
      wordAct Row.act s (some fun i => height h (u ++ s ++ v) (i, (u.length : ℤ) + s.length)) =
        some fun i => height h (u ++ s ++ v) (i, u.length) := by
  obtain ⟨h₁, h₂⟩ := hasRows_append.1 (hasRows_height h (u ++ s ++ v))
  have h₃ := (hasRows_append.1 h₁).2.wordAct_eq hW
  have h₄ := h₂.wordAct_eq hW
  rw [List.length_append] at h₄
  push_cast at h₄
  simp only [zero_add] at h₃ h₄
  rw [show (fun i => height h (u ++ s ++ v) (i, (u.length : ℤ) + s.length + v.length)) = h from
    funext fun i => height_of_length_le _ _ (by simp; omega)] at h₄
  exact ⟨h₄, h₃⟩

/-- **A membrane** between two levels of a word of rows is an elementary foam. -/
theorem exists_membraneCell {q : ℤ × ℤ} {c : ℤ} (hW : IsPlaneWeb (height h w)) (hq : 0 < q.2)
    (hq' : q.2 < w.length) (hc : c.natAbs = 1 ∨ c.natAbs = 2)
    (hW' : IsPlaneWeb fun p => height h w p + if p = q then c else 0) :
    ∃ w' σ, w'.length = w.length ∧ (∀ p, height h w' p = height h w p + if p = q then c else 0) ∧
      σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) w w' ∧ σ ∈ localCells ∧
      draw σ = ι _ (.membrane q c) ∧
      ∀ (H : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) (k : ℤ),
        (∀ i, H (hexNeighbour p i) = k + height h w (hexNeighbour q i)) →
        σ ∈ PreCell.homogeneousPart ℤ Gen.degree (if |c| = 1 then thinDegree H p else 0) := by
  obtain ⟨i, j⟩ := q
  dsimp only at hq hq'
  obtain ⟨u, r', r, v, rfl, hu⟩ : ∃ u r' r v, w = u ++ [r', r] ++ v ∧ (u.length : ℤ) + 1 = j := by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n + 1 := ⟨(j - 1).toNat, by omega⟩
    have h₁ : n < w.length := by omega
    have h₂ : n + 1 < w.length := by omega
    refine ⟨w.take n, w[n], w[n + 1], w.drop (n + 2), ?_, by simp; omega⟩
    rw [List.append_assoc, List.cons_append, List.cons_append, List.nil_append,
      ← List.drop_eq_getElem_cons h₂, ← List.drop_eq_getElem_cons h₁, List.take_append_drop]
  subst hu
  have hht := height_membrane h u v r' r i c
  obtain ⟨e₁, e₂⟩ := wordAct_part hW
  obtain ⟨e₃, e₄⟩ := wordAct_part (h := h) (u := u) (s := [r' - single i c, r + single i c])
    (v := v) (by rwa [funext hht])
  have hne : ∀ i' (j' : ℤ), j' ≠ (u.length : ℤ) + 1 →
      height h (u ++ [r' - single i c, r + single i c] ++ v) (i', j') =
        height h (u ++ [r', r] ++ v) (i', j') := fun i' j' hj => by
    rw [hht, if_neg (by simp [hj]), add_zero]
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.cast_ofNat]
    at e₁ e₂ e₃ e₄
  simp only [hne _ _ (show (u.length : ℤ) + 2 ≠ u.length + 1 by omega),
    hne _ _ (show (u.length : ℤ) ≠ u.length + 1 by omega)] at e₃ e₄
  have hfoam : (Piece.membrane r' r i c).IsFoam
      fun i => height h (u ++ [r', r] ++ v) (i, (u.length : ℤ) + 2) :=
    ⟨by rw [e₂]; rfl, e₂.trans e₄.symm, hc⟩
  refine ⟨_, foamCell (some h) u (.membrane r' r i c) v, by simp, hht, foamCell_mem_cells u _ v,
    foamCell_mem_localCells _ fun n w => by simp [Piece.draw, place_ι, Move.add, add_assoc], ?_,
      fun H p k hH => foamCell_mem_homogeneousPart fun l hl => ?_⟩
  · rw [foamCell, e₁]
    dsimp only
    rw [dif_pos hfoam, draw, FreeAlgebra.lift_ι_apply]
    rfl
  · rw [e₁] at hl
    obtain rfl := Option.some.inj hl
    have hlev : ∀ (i : ℤ) (k : ℕ),
        height h (u ++ [r', r] ++ v) (i, (u.length : ℤ) + k) = height h ([r', r] ++ v) (i, k) :=
      fun i k => by rw [List.append_assoc, height_append]
    have hR : ∀ k', ring
        (fun j => height h (u ++ [r', r] ++ v) (j, (u.length : ℤ) + 2) + r j + r' j)
        (fun j => height h (u ++ [r', r] ++ v) (j, (u.length : ℤ) + 2) + r j)
        (fun j => height h (u ++ [r', r] ++ v) (j, (u.length : ℤ) + 2)) i k' =
          height h (u ++ [r', r] ++ v) (hexNeighbour (i, (u.length : ℤ) + 1) k') := fun k' => by
      have h₀ := fun i => hlev i 0
      have h₁ := fun i => hlev i 1
      have h₂ := fun i => hlev i 2
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero] at h₀ h₁ h₂
      have e : (u.length : ℤ) + 1 + 1 = u.length + 2 := by ring
      fin_cases k' <;> simp only [hexNeighbour, ring, Matrix.cons_val, Fin.reduceFinMk,
        add_sub_cancel_right, e, h₀, h₁, h₂] <;> simp [height, add_comm, add_left_comm]
    have habs : |c| = 1 ↔ c.natAbs = 1 := by rw [Int.abs_eq_natAbs]; norm_cast
    simp only [Piece.degree, hR, thinDegree, hH, add_sub_add_left_eq_sub, habs]

/-- **A dot** on an edge labelled `1` of a word of rows is an elementary foam. -/
theorem exists_dotCell {s : Segment} (hW : IsPlaneWeb (height h w)) (hl : 0 ≤ (leftBrick s).2)
    (hl' : (leftBrick s).2 ≤ w.length) (hr : 0 ≤ (rightBrick s).2)
    (hr' : (rightBrick s).2 ≤ w.length)
    (hs : (height h w (leftBrick s) - height h w (rightBrick s)).natAbs = 1) :
    ∃ σ, σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) w w ∧ σ ∈ localCells ∧
      draw σ = ι _ (.dot s) ∧ σ ∈ PreCell.homogeneousPart ℤ Gen.degree 2 := by
  obtain ⟨⟨i, j⟩, k⟩ := s
  have key : ∀ {u s v : List Row} {P : Piece s s} {x : Segment}, w = u ++ s ++ v →
      (∀ l, wordAct Row.act v (some h) = some l → P.IsFoam l) →
      (∀ (n : ℕ) v v', P.draw (n + u.length) v' = place (0, n) (P.draw u.length v)) →
      (∀ v, P.draw u.length v = -ι _ (.dot x)) → (∀ l, P.degree l = 2) →
      ∃ σ, σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) w w ∧ σ ∈ localCells ∧
        draw σ = ι _ (.dot x) ∧ σ ∈ PreCell.homogeneousPart ℤ Gen.degree 2 := by
    rintro u s v P x rfl hP hloc hx hd
    refine ⟨-foamCell (some h) u P v, neg_mem (foamCell_mem_cells u P v),
      neg_mem (foamCell_mem_localCells _ fun n w => hloc n _ _), ?_,
        neg_mem (foamCell_mem_homogeneousPart fun l _ => hd l)⟩
    obtain ⟨e, -⟩ := wordAct_part hW
    rw [map_neg, foamCell, e]
    dsimp only
    rw [dif_pos (hP _ e), draw, FreeAlgebra.lift_ι_apply, hx]
    exact neg_neg (ι (SymPoly 2 ℤ) (Move.dot x))
  have cut : ∀ n : ℕ, n < w.length → ∃ u r v, w = u ++ [r] ++ v ∧ u.length = n := fun n hn =>
    ⟨w.take n, w[n], w.drop (n + 1), by
      rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hn,
        List.take_append_drop], by simp; omega⟩
  have row : ∀ {u v : List Row} {r : Row} {l : Level}, w = u ++ [r] ++ v →
      wordAct Row.act v (some h) = some l → (wordAct Row.act [r] (some l)).isSome ∧
        ∀ i, height h w (i, u.length) = l i + r i ∧ height h w (i, (u.length : ℤ) + 1) = l i := by
    rintro u v r l rfl hl
    obtain ⟨e₁, e₂⟩ := wordAct_part hW
    obtain rfl := Option.some.inj (e₁.symm.trans hl)
    refine ⟨by rw [e₂]; rfl, fun i => ⟨?_, rfl⟩⟩
    have := eq_of_wordAct_eq e₂ i
    simpa using this
  have hfoam : ∀ {r : Row} {i : ℤ} {t : Bool} {l : Level}, (wordAct Row.act [r] (some l)).isSome →
      (if t then (l (i + 1) + r (i + 1) - l i).natAbs = 1 else (r i).natAbs = 1) →
        (Piece.rowDot r i t).IsFoam l := fun {_ _ t _} h₁ h₂ => by
    cases t
    exacts [⟨h₁, rfl, h₂⟩, ⟨h₁, rfl, h₂⟩]
  match k, hl, hl', hr, hr', hs with
  | 0, hl, hl', hr, hr', hs =>
    simp only [leftBrick, rightBrick] at hl hl' hr hr' hs
    obtain ⟨u, r, v, hw, hu⟩ := cut (j - 1).toNat (by omega)
    obtain rfl : j = u.length + 1 := by omega
    refine key (P := .rowDot r i false) hw (fun l hl => ?_) (fun n v v' => by
      simp [Piece.draw, place_ι, Move.add, add_assoc]) (fun _ => rfl) fun _ => rfl
    obtain ⟨h₁, h₂⟩ := row hw hl
    rw [add_sub_cancel_right, (h₂ i).1, (h₂ i).2] at hs
    exact hfoam h₁ (by simp only [Bool.false_eq_true, if_false]; omega)
  | 1, hl, hl', hr, hr', hs =>
    simp only [leftBrick, rightBrick] at hl hl' hr hr' hs
    obtain ⟨u, v, hw, rfl⟩ : ∃ u v, w = u ++ [] ++ v ∧ (u.length : ℤ) = j :=
      ⟨w.take j.toNat, w.drop j.toNat, by simp, by simp; omega⟩
    refine key (P := .dot i) hw (fun l hl => ⟨rfl, rfl, ?_⟩) (fun n v v' => by
      simp [Piece.draw, place_ι, Move.add]) (fun _ => rfl) fun _ => rfl
    subst hw
    obtain ⟨e, -⟩ := wordAct_part hW
    obtain rfl := Option.some.inj (e.symm.trans hl)
    simp only [List.length_nil, Nat.cast_zero, add_zero]
    omega
  | 2, hl, hl', hr, hr', hs =>
    simp only [leftBrick, rightBrick] at hl hl' hr hr' hs
    obtain ⟨u, r, v, hw, hu⟩ := cut j.toNat (by omega)
    obtain rfl : j = u.length := by omega
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by ring⟩
    refine key (P := .rowDot r i true) hw (fun l hl => ?_) (fun n v v' => by
      simp [Piece.draw, place_ι, Move.add]) (fun _ => rfl) fun _ => rfl
    obtain ⟨h₁, h₂⟩ := row hw hl
    rw [add_sub_cancel_right, (h₂ _).1, (h₂ i).2] at hs
    exact hfoam h₁ (by simp only [if_true]; omega)

/-- **Composites of elementary foams in a frame** are foams between words of rows with the same
surface, or they are zero on all colourings. -/
theorem exists_cell {M : ℕ} {H₀ H : ℤ × ℤ →₀ ℤ} {l : List Move} {T : Continuation H₀ H} {d k c : ℤ}
    (h0 : φ (X 0) + φ (X 1) = 0) (hT : IsComposite (ladderBricks M u.length) l T d)
    (hl : IsInner M u.length l) (hu : IsPlaneWeb (height h u))
    (hH₀ : ∀ i j : ℤ, 0 ≤ i → i ≤ M → 0 ≤ j → j ≤ u.length →
      H₀ (i, j) = c + height h u (i - k, j)) :
    (∃ w σ, w.length = u.length ∧ IsPlaneWeb (height h w) ∧
      (∀ i j : ℤ, height h w (i - k, j) = height h u (i - k, j) + (H (i, j) - H₀ (i, j))) ∧
      σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u w ∧ σ ∈ localCells ∧
      σ ∈ PreCell.homogeneousPart ℤ Gen.degree d ∧
      place (k, 0) (draw σ) = (l.map (ι _)).prod) ∨
    ∀ v (b : HeightFamily H₀ 2), moveHom φ (l.map (ι _)).prod v b.1 = 0 := by
  induction hT with
  | nil =>
    exact .inl ⟨u, 1, rfl, hu, fun i j => by ring, one_mem_cells _ _, one_mem _,
      one_mem_homogeneousPart, by simp⟩
  | @membrane l H H' T d S p c' hT hp hc hH' hS ih =>
    rcases ih fun q e hq => hl q e (List.mem_append_left _ hq) with
      ⟨w, σ, hlen, hw, hh, hσ, hσ', hd, hdr⟩ | h0
    swap
    · refine .inr fun v b => ?_
      simpa using h0 (moveHom φ (ι _ (.membrane p c')) v) b
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hl p c' (by simp)
    -- the heights of the web in the frame
    have hH : ∀ i j : ℤ, 0 ≤ i → i ≤ M → 0 ≤ j → j ≤ u.length →
        H (i, j) = c + height h w (i - k, j) := fun i j hi hi' hj hj' => by
      rw [hh, hH₀ i j hi hi' hj hj']
      ring
    have hn : ∀ i : Fin 6, H (hexNeighbour p i) =
        c + height h w (hexNeighbour (p.1 - k, p.2) i) := fun i => by
      fin_cases i <;> simp only [hexNeighbour, Fin.reduceFinMk, ← add_sub_right_comm,
        sub_right_comm _ k] <;> exact hH _ _ (by omega) (by omega) (by omega) (by omega)
    by_cases hW' : IsPlaneWeb fun x => height h w x + if x = (p.1 - k, p.2) then c' else 0
    · obtain ⟨w', τ, hlen', hh', hτ, hτ', hdr', hdeg⟩ := exists_membraneCell
        (q := (p.1 - k, p.2)) hw h₃ (by rwa [hlen]) (by rw [Int.abs_eq_natAbs] at hc; omega) hW'
      refine .inl ⟨w', σ * τ, hlen'.trans hlen, by rwa [funext hh'], fun i j => ?_,
        mul_mem_cells hσ hτ, mul_mem hσ' hτ', mul_mem_homogeneousPart hd (hdeg H p c hn), ?_⟩
      · rw [hh', hh, hH', Finsupp.add_apply, Finsupp.single_apply]
        simp only [Prod.ext_iff, sub_left_inj, eq_comm (a := p.1), eq_comm (a := p.2)]
        ring
      · simp [hdr, hdr', place_ι, Move.add]
    · -- the membrane leads to a web without colourings
      refine .inr fun v b => (hT.membrane hp hc hH' hS).moveHom_apply_eq_zero b
        fun a _ => (hW' fun s => ?_).elim
      by_cases hs : rightBrick s = (p.1 - k, p.2) ∨ leftBrick s = (p.1 - k, p.2)
      · have e : ∀ q : ℤ × ℤ, IsNearBrick q (p.1 - k, p.2) →
            (height h w q + if q = (p.1 - k, p.2) then c' else 0) = H' ((k, 0) + q) - c := by
          rintro ⟨i, j⟩ hq
          simp only [IsNearBrick] at hq
          have := hH (k + i) j (by omega) (by omega) (by omega) (by omega)
          rw [add_sub_cancel_left] at this
          rw [hH', Finsupp.add_apply, Prod.mk_add_mk, zero_add, this, Finsupp.single_apply]
          simp only [Prod.ext_iff, eq_sub_iff_add_eq', eq_comm (a := p.1), eq_comm (a := p.2)]
          ring
        have hn := isNearBrick_of_segment s
        have := natAbs_jump_le a ((k, 0) + s.1, s.2)
        rw [jump, (leftBrick_rightBrick_add _ _).1, (leftBrick_rightBrick_add _ _).2] at this
        beta_reduce
        rw [e _ ?_, e _ ?_, sub_sub_sub_cancel_right]
        · omega
        · rcases hs with hs | hs <;> simp only [IsNearBrick, hs] at hn ⊢ <;> omega
        · rcases hs with hs | hs <;> simp only [IsNearBrick, hs] at hn ⊢ <;> omega
      · rw [not_or] at hs
        simp only [if_neg hs.1, if_neg hs.2, add_zero]
        exact hw s
  | @dot l H T d hT e hel her ih =>
    rcases ih fun q e hq => hl q e (List.mem_append_left _ hq) with
      ⟨w, σ, hlen, hw, hh, hσ, hσ', hd, hdr⟩ | h0'
    swap
    · refine .inr fun v b => ?_
      simpa using h0' (moveHom φ (ι _ (.dot (segmentOf H e))) v) b
    obtain ⟨t, ht⟩ : ∃ t : Segment, ((k, 0) + t.1, t.2) = segmentOf H e :=
      ⟨(-(k, 0) + (segmentOf H e).1, (segmentOf H e).2), Prod.ext (add_neg_cancel_left _ _) rfl⟩
    have hjump := jump_segmentOf_ne H e
    rw [← ht] at hel her hjump ⊢
    rw [(leftBrick_rightBrick_add _ _).1] at hel
    rw [(leftBrick_rightBrick_add _ _).2] at her
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hel
    obtain ⟨h₅, h₆, h₇, h₈⟩ := her
    simp only [Prod.fst_add, Prod.snd_add, zero_add] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    have hH : ∀ q : ℤ × ℤ, 0 ≤ k + q.1 → k + q.1 ≤ M → 0 ≤ q.2 → q.2 ≤ u.length →
        H ((k, 0) + q) = c + height h w q := by
      rintro ⟨i, j⟩ hi hi' hj hj'
      have := hh (k + i) j
      rw [add_sub_cancel_left] at this
      rw [this, hH₀ _ _ hi hi' hj hj', add_sub_cancel_left, Prod.mk_add_mk, zero_add]
      ring
    have e : jump H ((k, 0) + t.1, t.2) = height h w (leftBrick t) - height h w (rightBrick t) := by
      rw [jump, (leftBrick_rightBrick_add _ _).1, (leftBrick_rightBrick_add _ _).2,
        hH _ h₁ h₂ h₃ h₄, hH _ h₅ h₆ h₇ h₈, add_sub_add_left_eq_sub]
    by_cases hs : (height h w (leftBrick t) - height h w (rightBrick t)).natAbs = 1
    · obtain ⟨τ, hτ, hτ', hdr', hd'⟩ := exists_dotCell hw h₃ (by rwa [hlen]) h₇ (by rwa [hlen]) hs
      exact .inl ⟨w, σ * τ, hlen, hw, hh, mul_mem_cells hσ hτ, mul_mem hσ' hτ',
        mul_mem_homogeneousPart hd hd', by simp [hdr, hdr', place_ι, Move.add]⟩
    · -- the dot is on an edge labelled `2`
      refine .inr fun v b => ?_
      have := hT.moveHom_apply_eq_zero (φ := φ) (v := moveOp φ (.dot ((k, 0) + t.1, t.2)) v) b
        fun a _ => ?_
      · simpa [moveHom_ι] using this
      have e₁ : jump (a.1 0) ((k, 0) + t.1, t.2) + jump (a.1 1) ((k, 0) + t.1, t.2) =
          jump H ((k, 0) + t.1, t.2) := by
        rw [← Fin.sum_univ_two (f := fun x => jump (a.1 x) _), ← jump_sum, a.2.1]
      have h₀ := a.2.2 0 ((k, 0) + t.1, t.2)
      have h₁ := a.2.2 1 ((k, 0) + t.1, t.2)
      have h₂ : (jump H ((k, 0) + t.1, t.2)).sign.natAbs = 1 := Int.natAbs_sign_of_ne_zero hjump
      rw [moveOp_dot_apply, Fin.sum_univ_two, if_neg (by omega), if_neg (by omega), h0, zero_mul]

/-- A homogeneous symmetric polynomial has the value of a multiple of spheres with three dots. -/
theorem exists_oppositeValue_eq_pow {s : SymPoly 2 ℤ} {k : ℕ} (hs : s.1.IsHomogeneous k) :
    ∃ (a : ℤ) (j : ℕ), oppositeValue s = a • oppositeValue sphereValue ^ j ∧
      (a = 0 ∨ 2 * j = k) := by
  obtain ⟨a, ha, h0⟩ := exists_oppositeValue_eq hs
  rcases k.even_or_odd' with ⟨j, rfl | rfl⟩
  · exact ⟨a, j, by rw [ha, oppositeValue_sphereValue, pow_mul, Polynomial.smul_eq_C_mul], .inr rfl⟩
  · exact ⟨a, j, by simp [ha, h0 ⟨j, rfl⟩], .inl (h0 ⟨j, rfl⟩)⟩

/-- Words with the same heights are equal. -/
theorem eq_of_height_eq {v : List Row} (huv : v.length = u.length) (hh : height h v = height h u) :
    v = u :=
  (hasRows_height h v).eq (hh ▸ hasRows_height h u) huv

/-- **Combinations of elementary foams in a frame** in which two webs are seen evaluate like foams
between the words of rows of these webs, of the same degree. -/
theorem exists_cell_mem_degreeValues {M k a : ℕ} {H₀ H : ℤ × ℤ →₀ ℤ} {v : List Row} {d : ℤ}
    (hu : IsPlaneWeb (height h u)) (hv : IsPlaneWeb (height h v)) (huv : v.length = u.length)
    (hseen : SeenAt M u.length a (k, 0) (height h u) (height h v) H₀ H) {F f}
    (hF : (F, f) ∈ degreeValues M u.length H₀ H d) :
    ∃ σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v, σ ∈ localCells ∧
      σ ∈ PreCell.homogeneousPart ℤ Gen.degree d ∧
        (place (k, 0) (draw σ), f) ∈ degreeValues M u.length H₀ H d := by
  obtain ⟨c, hc⟩ := hseen.seen
  have hH₀ : ∀ i j : ℤ, 0 ≤ i → i ≤ M → 0 ≤ j → j ≤ u.length →
      H₀ (i, j) = c + height h u (i - k, j) := fun i j hi hi' hj hj' => by
    simpa using hc i j hi hi' (by omega) (by omega)
  have hH : ∀ i j : ℤ, H (i, j) = H₀ (i, j) + (height h v (i - k, j) - height h u (i - k, j)) :=
    fun i j => by simpa using hseen.change (i - k, j)
  obtain ⟨K, _, θ, φ, hθ, hφθ, h0, hX⟩ := exists_opposite_variables
  obtain ⟨g, hg⟩ := exists_gauge 2
  have hφ : φ (X 0) ≠ φ (X 1) := fun h => zero_ne_one (injective_of_transcendental h0 hX h)
  suffices key : ∀ x ∈ degreeValues M u.length H₀ H d,
      ∃ σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v, σ ∈ localCells ∧
        σ ∈ PreCell.homogeneousPart ℤ Gen.degree d ∧
          (place (k, 0) (draw σ), x.2) ∈ degreeValues M u.length H₀ H d from key _ hF
  intro x hx
  have zero : ∀ f : FoamBetween PlaneWeb.empty (web H₀) → FoamBetween (web H) PlaneWeb.empty → ℤ[X],
      (∀ A B, f A B = 0) → ∃ σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v,
        σ ∈ localCells ∧ σ ∈ PreCell.homogeneousPart ℤ Gen.degree d ∧
          (place (k, 0) (draw σ), f) ∈ degreeValues M u.length H₀ H d := fun f hf =>
    ⟨0, zero_mem _, zero_mem _, zero_mem _, by
      rw [map_zero, map_zero, funext₂ hf]
      exact zero_mem _⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, T, e, s, n, hT, hl, hs, hd, rfl⟩ := hx
    rcases exists_cell h0 hT hl hu hH₀ with ⟨w, σ, hlen, hw, hh, hσ, hσ', hσd, hdr⟩ | h₀
    · obtain rfl : v = w := eq_of_height_eq (huv.trans hlen.symm) (funext fun ⟨i, j⟩ => by
        have e := hh (i + k) j
        rw [add_sub_cancel_right, hH, add_sub_cancel_right] at e
        rw [e]
        ring)
      obtain ⟨a, j, ha, hj⟩ := exists_oppositeValue_eq_pow hs
      rcases hj with rfl | hj
      · refine zero _ fun A B => ?_
        dsimp only
        rw [map_mul, ha, zero_smul, zero_mul]
      have hv₀ := wordAct_height hv
      have hsph : Piece.sphere.IsFoam fun i => height h v (i, 0) := ⟨rfl, rfl, trivial⟩
      have hτ : foamCell (some h) [] .sphere v ∈
          cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) v v := foamCell_mem_cells [] .sphere v
      have hdτ : draw (foamCell (some h) [] .sphere v) = algebraMap _ _ sphereValue := by
        rw [foamCell, hv₀]
        dsimp only
        rw [dif_pos hsph, draw, FreeAlgebra.lift_ι_apply]
        rfl
      have hτ' : foamCell (some h) [] .sphere v ∈ localCells :=
        foamCell_mem_localCells _ fun n w => ((place (0, n)).commutes sphereValue).symm
      have hpow : ∀ j : ℕ, foamCell (some h) [] .sphere v ^ j ∈
            cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) v v ∧
          foamCell (some h) [] .sphere v ^ j ∈ PreCell.homogeneousPart ℤ Gen.degree (4 * j) :=
        fun j => by
          induction j with
          | zero => exact ⟨one_mem_cells _ _, one_mem_homogeneousPart⟩
          | succ j ih =>
            rw [pow_succ]
            exact ⟨mul_mem_cells ih.1 hτ, mem_homogeneousPart_of_eq (mul_mem_homogeneousPart ih.2
              (foamCell_mem_homogeneousPart fun _ _ => rfl)) (by push_cast; ring)⟩
      refine ⟨a • (σ * foamCell (some h) [] .sphere v ^ j),
        Submodule.smul_mem _ a (mul_mem_cells hσ (hpow j).1),
        zsmul_mem (mul_mem hσ' (pow_mem hτ' j)) a, Submodule.smul_mem _ a
          (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart hσd (hpow j).2) (by omega)),
        Submodule.subset_span ⟨l, T, e, a • sphereValue ^ j, n, hT, hl, ?_, hd, Prod.ext ?_ ?_⟩⟩
      · rw [← hj]
        exact Submodule.smul_mem (MvPolynomial.homogeneousSubmodule _ _ _) a
          (isHomogeneous_sphereValue.pow j)
      · rw [map_zsmul, map_zsmul, map_mul, map_mul, map_pow, map_pow, hdr, hdτ, AlgHom.commutes,
          ← map_pow, ← Algebra.commutes, ← Algebra.smul_def, zsmul_eq_mul (sphereValue ^ j) a,
          mul_smul]
        exact (Int.cast_smul_eq_zsmul (SymPoly 2 ℤ) a _).symm
      · funext A B
        dsimp only
        rw [map_mul, map_mul, map_smul, map_pow, ha]
    · refine zero _ fun A B => hθ ?_
      rw [map_compositeValue hφθ hφ hg (Submodule.subset_span ⟨l, T, e, s, n, hT, hs, rfl, rfl⟩),
        map_zero, vectorSum_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [moveHom_smul, LinearMap.smul_apply, Pi.smul_apply, h₀, smul_zero, mul_zero]
  | zero => exact zero _ fun _ _ => rfl
  | add x y _ _ hx hy =>
    obtain ⟨σ, h₁, h₂, h₃, h₄⟩ := hx
    obtain ⟨τ, h₁', h₂', h₃', h₄'⟩ := hy
    exact ⟨σ + τ, add_mem h₁ h₁', add_mem h₂ h₂', add_mem h₃ h₃', by
      rw [map_add, map_add]
      exact add_mem h₄ h₄'⟩
  | smul a x _ hx =>
    obtain ⟨σ, h₁, h₂, h₃, h₄⟩ := hx
    exact ⟨a • σ, Submodule.smul_mem _ a h₁, zsmul_mem h₂ a, Submodule.smul_mem _ a h₃, by
      rw [map_zsmul, map_zsmul]
      exact Submodule.smul_mem _ a h₄⟩

/-- The same for combinations of several degrees. -/
theorem exists_cell_mem_frameValues {M k a : ℕ} {H₀ H : ℤ × ℤ →₀ ℤ} {v : List Row}
    (hu : IsPlaneWeb (height h u)) (hv : IsPlaneWeb (height h v)) (huv : v.length = u.length)
    (hseen : SeenAt M u.length a (k, 0) (height h u) (height h v) H₀ H) {F f}
    (hF : (F, f) ∈ frameValues M u.length H₀ H) :
    ∃ σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v, σ ∈ localCells ∧
      (place (k, 0) (draw σ), f) ∈ frameValues M u.length H₀ H := by
  change ∃ σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v, σ ∈ localCells ∧
    (place (k, 0) (draw σ), (F, f).2) ∈ frameValues M u.length H₀ H
  generalize (F, f) = x at hF
  rw [frameValues_eq_iSup] at hF
  induction hF using Submodule.iSup_induction' with
  | mem d x hx =>
    obtain ⟨σ, hσ, hσ', -, h⟩ := exists_cell_mem_degreeValues hu hv huv hseen hx
    exact ⟨σ, hσ, hσ', degreeValues_le_frameValues h⟩
  | zero =>
    refine ⟨0, zero_mem _, zero_mem _, ?_⟩
    rw [map_zero, map_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨σ, hσ, hσ', h⟩ := hx
    obtain ⟨τ, hτ, hτ', h'⟩ := hy
    exact ⟨σ + τ, add_mem hσ hτ, add_mem hσ' hτ', by
      rw [map_add, map_add]
      exact add_mem h h'⟩

end FoamCat.Sl2.AllWebs
