/-
The two foams at a square face and their composite.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SquareFace
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepEntries
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepTurns
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingResolution
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiAlgebra
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiCount
import Canon.Lemmas.LinkPoly.FoamEvaluation.LatticeRoundTrip
import Canon.Lemmas.LinkPoly.FoamEvaluation.SquareCycle

/-!
# There and back at a square face

For three pigments the foam from two circles to the web with a square face, followed by the foam
back, is diagonal on the colourings of the circles and squares to one: where the circles have two
pigments there is one term of square one, and where they have one the two terms are Lagrange
quotients, whose signs are equal as the sum is a polynomial.

* `GlFoam.SquareFace.exists_pigments`: the colourings of the two circles.
* `GlFoam.SquareFace.squareWeight_sq`: the squares of the numbers of the coloured steps.
* `GlFoam.SquareFace.roundTrip_sq`: there and back squares to one.
-/

namespace GlFoam.SquareFace

open Witness FoamBetween LinkPoly.FoamEvaluation PlaneWeb

/-- The middle square, in the plane. -/
noncomputable abbrev cycle : Fin 4 → ℝ × ℝ :=
  facePoint ∘ faceCorner

/-- One pigment on each of the two circles. -/
def sideColour {N : ℕ} (a b : Fin N) : Fin 8 → Finset (Fin N) :=
  fun e => if (e : ℕ) < 4 then {a} else {b}

/-- These pigments and `s` round the middle square. -/
def faceColour {N : ℕ} (a b s : Fin N) : Fin 10 → Finset (Fin N) :=
  ![{a}, {a, s}, {a}, {a}, {b}, {b}, {b}, {b, s}, {s}, {s}]

/-- The segment that follows on the two circles. -/
def nextSide : Fin 8 → Fin 8 :=
  ![1, 2, 3, 0, 5, 6, 7, 4]

/-- A colouring of the two circles is one pigment on each. -/
theorem exists_pigments {N : ℕ} {γ : Fin twoSquares.numEdges → Finset (Fin N)}
    (hγ : twoSquares.IsColouring γ) : ∃ a b, γ = sideColour a b := by
  have next : ∀ e : Fin 8, γ e = γ (nextSide e) := fun e => by
    ext i
    have hb := hγ.2.2.2 (facePoint (faceHead (Fin.castAdd 2 e))) i
    have hin : ∀ e f : Fin 8, faceHead (Fin.castAdd 2 f) = faceHead (Fin.castAdd 2 e) ↔ f = e := by
      decide
    have hout : ∀ e f : Fin 8,
        faceTail (Fin.castAdd 2 f) = faceHead (Fin.castAdd 2 e) ↔ f = nextSide e := by
      decide
    simp only [twoSquares, Function.comp_apply, facePoint_injective.eq_iff, hin, hout,
      exists_eq_left] at hb
    exact hb
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (hγ.1 (0 : Fin 8))
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (hγ.1 (4 : Fin 8))
  refine ⟨a, b, funext fun (e : Fin 8) => ?_⟩
  have h0 := next (0 : Fin 8)
  have h1 := next (1 : Fin 8)
  have h2 := next (2 : Fin 8)
  have h4 := next (4 : Fin 8)
  have h5 := next (5 : Fin 8)
  have h6 := next (6 : Fin 8)
  simp only [nextSide, Matrix.cons_val] at h0 h1 h2 h4 h5 h6
  fin_cases e
  · exact ha
  · exact h0.symm.trans ha
  · exact h1.symm.trans (h0.symm.trans ha)
  · exact h2.symm.trans (h1.symm.trans (h0.symm.trans ha))
  · exact hb
  · exact h4.symm.trans hb
  · exact h5.symm.trans (h4.symm.trans hb)
  · exact h6.symm.trans (h5.symm.trans (h4.symm.trans hb))

/-- Every pigment on either circle gives a colouring. -/
theorem isColouring_sideColour (a b : Fin 3) : twoSquares.IsColouring (sideColour a b) := by
  refine ⟨?_, ?_, ?_, fun p i => ?_⟩
  · revert a b
    decide +kernel
  · simp only [twoSquares, Function.comp_apply, facePoint_injective.eq_iff]
    revert a b
    decide +kernel
  · simp only [twoSquares, Function.comp_apply, facePoint_injective.eq_iff]
    revert a b
    decide +kernel
  · by_cases hp : ∃ v, facePoint v = p
    · obtain ⟨v, rfl⟩ := hp
      simp only [twoSquares, Function.comp_apply, facePoint_injective.eq_iff]
      revert a b v i
      decide +kernel
    · push Not at hp
      simp [twoSquares, hp]

/-- The changes of the pigments at the corners of the middle square. -/
theorem turnFlow_sideColour (a b x : Fin 3) (k : Fin 4) :
    turnFlow twoSquares (sideColour a b) cycle x k =
      ![-(if x = a then 1 else 0), if x = a then 1 else 0,
        -(if x = b then 1 else 0), if x = b then 1 else 0] k := by
  simp only [turnFlow, PlaneWeb.pigmentFlow, twoSquares, cycle, Function.comp_apply,
    facePoint_injective.eq_iff]
  revert a b x k
  decide +kernel

/-- The pigments round the middle square colour the web with the square face. -/
theorem isColouring_faceColour {a b s : Fin 3} (ha : s ≠ a) (hb : s ≠ b) :
    squareFace.IsColouring (faceColour a b s) := by
  refine ⟨?_, ?_, ?_, fun p i => ?_⟩
  · revert a b s
    decide +kernel
  · simp only [squareFace, Function.comp_apply, facePoint_injective.eq_iff]
    revert a b s
    decide +kernel
  · simp only [squareFace, Function.comp_apply, facePoint_injective.eq_iff]
    revert a b s
    decide +kernel
  · by_cases hp : ∃ v, facePoint v = p
    · obtain ⟨v, rfl⟩ := hp
      simp only [squareFace, Function.comp_apply, facePoint_injective.eq_iff]
      revert a b s v i
      decide +kernel
    · push Not at hp
      simp [squareFace, hp]

/-- They are a step from those of the two circles. -/
theorem isPigmentStep_faceColour {a b s : Fin 3} (ha : s ≠ a) (hb : s ≠ b) :
    IsPigmentStep (Γ := twoSquares) (Γ' := squareFace) (sideColour a b) (faceColour a b s) {s}
      cycle := by
  intro i p q
  by_cases hp : ∃ v, facePoint v = p
  · by_cases hq : ∃ v, facePoint v = q
    · obtain ⟨v, rfl⟩ := hp
      obtain ⟨w, rfl⟩ := hq
      simp only [polygonTurns, PlaneWeb.pigmentFlow, twoSquares, squareFace, cycle,
        Function.comp_apply, facePoint_injective.eq_iff]
      revert a b s v w i
      decide +kernel
    · push Not at hq
      simp [polygonTurns, PlaneWeb.pigmentFlow, twoSquares, squareFace, cycle, hq]
  · push Not at hp
    simp [polygonTurns, PlaneWeb.pigmentFlow, twoSquares, squareFace, cycle, hp]

/-- A web on the eight corners with at most two segments up and two down at each, in the height
`5 y - x`, has an integral splitting. -/
theorem hasIntegralSplitting (Γ : PlaneWeb) {N : ℕ} (hgl : Γ.IsGl N)
    (t h : Fin Γ.numEdges → Fin 8) (ht : Γ.tail = facePoint ∘ t) (hh : Γ.head = facePoint ∘ h)
    (hup : ∀ v : Fin 8, (Finset.univ.filter fun e =>
      t e = v ∧ ![(0 : ℤ), -1, 4, 5, -2, -3, 2, 3] v < ![(0 : ℤ), -1, 4, 5, -2, -3, 2, 3] (h e) ∨
      h e = v ∧ ![(0 : ℤ), -1, 4, 5, -2, -3, 2, 3] v <
        ![(0 : ℤ), -1, 4, 5, -2, -3, 2, 3] (t e)).card ≤ 2)
    (hdown : ∀ v : Fin 8, (Finset.univ.filter fun e =>
      t e = v ∧ ![(0 : ℤ), -1, 4, 5, -2, -3, 2, 3] (h e) < ![(0 : ℤ), -1, 4, 5, -2, -3, 2, 3] v ∨
      h e = v ∧ ![(0 : ℤ), -1, 4, 5, -2, -3, 2, 3] (t e) <
        ![(0 : ℤ), -1, 4, 5, -2, -3, 2, 3] v).card ≤ 2) :
    HasIntegralSplitting N Γ := by
  classical
  have hL : ∀ v, level (5 : ℝ)⁻¹ (facePoint v) =
      ((![(0 : ℤ), -1, 4, 5, -2, -3, 2, 3] v : ℤ) : ℝ) / 5 := fun v => by
    fin_cases v <;> norm_num [level, facePoint]
  have hlt : ∀ v w, level (5 : ℝ)⁻¹ (facePoint v) < level (5 : ℝ)⁻¹ (facePoint w) ↔
      ![(0 : ℤ), -1, 4, 5, -2, -3, 2, 3] v < ![(0 : ℤ), -1, 4, 5, -2, -3, 2, 3] w := fun v w => by
    rw [hL, hL, div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 5), Int.cast_lt]
  have hpts : ∀ p ∈ Γ.points, ∃ v, facePoint v = p := by
    intro p hp
    simp only [PlaneWeb.points, ht, hh, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Function.comp_apply] at hp
    rcases hp with ⟨e, he⟩ | ⟨e, he⟩ <;> exact ⟨_, he⟩
  have hs : Γ.IsSweep (5 : ℝ)⁻¹ := by
    refine ⟨fun p hp q hq e => ?_, fun p => ?_, fun p => ?_⟩
    · obtain ⟨v, rfl⟩ := hpts p hp
      obtain ⟨w, rfl⟩ := hpts q hq
      rw [hL, hL, div_left_inj' (by norm_num : (5 : ℝ) ≠ 0), Int.cast_inj] at e
      exact congrArg facePoint ((by decide : Function.Injective
        ![(0 : ℤ), -1, 4, 5, -2, -3, 2, 3]) e)
    · by_cases hp : ∃ v, facePoint v = p
      · obtain ⟨v, rfl⟩ := hp
        refine le_trans (le_of_eq (congrArg Finset.card ?_)) (hup v)
        ext e
        simp [PlaneWeb.mem_upperEnds, ht, hh, facePoint_injective.eq_iff, hlt]
      · push Not at hp
        simp [PlaneWeb.upperEnds, ht, hh, hp]
    · by_cases hp : ∃ v, facePoint v = p
      · obtain ⟨v, rfl⟩ := hp
        refine le_trans (le_of_eq (congrArg Finset.card ?_)) (hdown v)
        ext e
        simp [PlaneWeb.lowerEnds, ht, hh, facePoint_injective.eq_iff, hlt]
      · push Not at hp
        simp [PlaneWeb.lowerEnds, ht, hh, hp]
  obtain ⟨es, hes⟩ := hs.exists_hasSweep
  exact (Brick.brickMoves_hasIntegralSplitting N).of_hasSweep
    (isTraceInvariant_hasIntegralSplitting N) (by norm_num) hes hgl

/-- The colourings of the two circles can be filled, and have an integral splitting. -/
theorem hasIntegralSplitting_twoSquares : HasIntegralSplitting 3 twoSquares :=
  hasIntegralSplitting twoSquares (fun _ => show 1 ≤ 3 by decide) (faceTail ∘ Fin.castAdd 2)
    (faceHead ∘ Fin.castAdd 2) rfl rfl (by decide) (by decide)

/-- So do those of the square face. -/
theorem hasIntegralSplitting_squareFace : HasIntegralSplitting 3 squareFace :=
  hasIntegralSplitting squareFace (by unfold PlaneWeb.IsGl; decide) faceTail faceHead rfl rfl
    (by decide) (by decide)

variable {left : Bool} (k : IsCycleStep twoSquares squareFace 1 cycle left)

/-- The membrane carries neither pigment of the circles. -/
theorem exists_membrane (c : Colouring 3 k.foam) {a b : Fin 3}
    (hc : (k.slab 1).bottomPigments c = sideColour a b) :
    ∃ s, s ≠ a ∧ s ≠ b ∧ c.1 k.membraneFacet = {s} := by
  obtain ⟨s, hs⟩ := Finset.card_eq_one.1 (k.card_membrane c)
  have key : ∀ j x, twoSquares.pigmentFlow (sideColour a b) x (cycle j) (cycle (j + 1)) = 1 →
      0 ≤ squareFace.netFlow (cycle j) (cycle (j + 1)) → s ≠ x := by
    rintro j x hx hn rfl
    have e := k.pigmentFlow_side 1 c s j
    rw [hc, hs, if_pos (Finset.mem_singleton_self _), hx] at e
    rcases pigmentFlow_nonneg ((k.slab 1).isColouring_topPigments c) hn s with h | h <;>
      rw [h] at e <;> omega
  have hflow : ∀ a b : Fin 3,
      twoSquares.pigmentFlow (sideColour a b) a (cycle 0) (cycle (0 + 1)) = 1 ∧
      twoSquares.pigmentFlow (sideColour a b) b (cycle 2) (cycle (2 + 1)) = 1 ∧
      0 ≤ squareFace.netFlow (cycle 0) (cycle (0 + 1)) ∧
      0 ≤ squareFace.netFlow (cycle 2) (cycle (2 + 1)) := by
    simp only [PlaneWeb.pigmentFlow, PlaneWeb.netFlow, twoSquares, squareFace, cycle,
      Function.comp_apply, facePoint_injective.eq_iff]
    decide +kernel
  obtain ⟨ha, hb, ha', hb'⟩ := hflow a b
  exact ⟨s, key 0 a ha ha', key 2 b hb hb', hs⟩

/-- Every pigment off the circles gives a coloured step. -/
theorem exists_colouring {a b s : Fin 3} (ha : s ≠ a) (hb : s ≠ b)
    (hγ : twoSquares.IsColouring (sideColour a b)) :
    ∃ c : Colouring 3 k.foam, (k.slab 1).bottomPigments c = sideColour a b ∧
      c.1 k.membraneFacet = {s} := by
  obtain ⟨c, hc, -, hS⟩ := k.exists_colouring 1 hγ (isColouring_faceColour ha hb)
    (Finset.card_singleton s) (isPigmentStep_faceColour ha hb)
  exact ⟨c, hc, hS⟩

open Classical in
/-- **The surfaces.**  The pigment of the membrane and another give a surface of Euler
characteristic one less the number of circles that carry the other. -/
theorem eulerChar_bichrome (c : Colouring 3 k.foam) {a b s j : Fin 3}
    (hc : (k.slab 1).bottomPigments c = sideColour a b) (hs : c.1 k.membraneFacet = {s})
    (hsa : s ≠ a) (hsb : s ≠ b) (hj : j ≠ s) :
    eulerChar (k.slab 1).vertex (c.bichrome s j) =
      1 - (if j = a then 1 else 0) - if j = b then 1 else 0 := by
  have e := k.two_mul_eulerChar_bichrome 1 c s j
  rw [hs, if_neg (by simpa using hj), hc] at e
  simp only [turnFlow_sideColour] at e
  have hcard : ((Finset.univ.filter fun l : Fin 4 =>
      (![-(if s = a then 1 else 0), if s = a then 1 else 0,
          -(if s = b then 1 else 0), if s = b then (1 : ℤ) else 0] : Fin 4 → ℤ) l ≠
        (![-(if j = a then 1 else 0), if j = a then 1 else 0,
          -(if j = b then 1 else 0), if j = b then (1 : ℤ) else 0] : Fin 4 → ℤ) l).card : ℤ) =
      2 * (if j = a then 1 else 0) + 2 * if j = b then 1 else 0 := by
    clear hc hs e
    revert a b s j
    decide +kernel
  rw [hcard] at e
  omega

open Classical in
/-- **The squares of the numbers.** -/
theorem squareWeight_sq (c : Colouring 3 k.foam) {a b s : Fin 3}
    (hc : (k.slab 1).bottomPigments c = sideColour a b) (hs : c.1 k.membraneFacet = {s})
    (hsa : s ≠ a) (hsb : s ≠ b) :
    c.squareWeight ^ 2 = if a = b then (∏ j ∈ ({a, s} : Finset (Fin 3))ᶜ,
      diagonal ℤ s a / diagonal ℤ s j) ^ 2 else 1 := by
  rw [k.squareWeight_sq 1 c, hs, Finset.prod_singleton]
  rw [Finset.prod_congr rfl (g := fun j => diagonal ℤ s j ^
      (-((1 : ℤ) - (if j = a then 1 else 0) - if j = b then 1 else 0))) fun j hj => by
    rw [eulerChar_bichrome k c hc hs hsa hsb (by simpa using hj)]]
  split_ifs with hab
  · subst hab
    obtain ⟨t, ht⟩ : ∃ t, ({a, s} : Finset (Fin 3))ᶜ = {t} ∧ t ≠ a ∧
        ({s} : Finset (Fin 3))ᶜ = {a, t} := by
      clear hc hs hsb
      revert a s
      decide +kernel
    rw [ht.1, ht.2.2, Finset.prod_singleton, Finset.prod_pair ht.2.1.symm]
    simp [ht.2.1, div_eq_mul_inv]
  · rw [Finset.prod_eq_one fun j hj => ?_, one_pow]
    have : (1 : ℤ) - (if j = a then 1 else 0) - (if j = b then 1 else 0) = 0 := by
      clear hc hs
      simp only [Finset.mem_compl, Finset.mem_singleton] at hj
      revert a b s j
      decide +kernel
    rw [this, neg_zero, zpow_zero]

/-- The product of the entries of a coloured step and of the step back. -/
noncomputable def term {N : ℕ} (c : Colouring N k.foam) :
    FractionRing (MvPolynomial (Fin N) ℤ) :=
  SlabFoam.colourMatrix N (k.slab 1) ((k.slab 1).bottomPigments c) ((k.slab 1).topPigments c) *
    SlabFoam.colourMatrix N (k.symm.slab 1) ((k.slab 1).topPigments c)
      ((k.slab 1).bottomPigments c)

/-- Its square is that of the number of the coloured step. -/
theorem term_sq (c : Colouring 3 k.foam) : term k c ^ 2 = c.squareWeight ^ 2 := by
  obtain ⟨c', hb, ht, -⟩ := k.symm.exists_colouring 1
    ((k.slab 1).isColouring_topPigments c) ((k.slab 1).isColouring_bottomPigments c)
    (k.card_membrane c) (k.isPigmentStep 1 c).rev
  have e₁ := k.colourMatrix_eq 1 c
  have e₂ := k.symm.colourMatrix_eq 1 c'
  rw [hb, ht] at e₂
  rw [term, e₁, e₂]
  simp only [OneMemClass.coe_one, map_one, one_mul]
  exact k.transferWeight_mul_sq 1 1 hb ht
    (hasIntegralSplitting_twoSquares.isFillable ((k.slab 1).isColouring_bottomPigments c))
    (hasIntegralSplitting_squareFace.isFillable ((k.slab 1).isColouring_topPigments c))

open Classical in
/-- The coloured steps over a colouring of the two circles. -/
noncomputable def steps {N : ℕ} (γ : Fin twoSquares.numEdges → Finset (Fin N)) :
    Finset (Colouring N k.foam) :=
  Finset.univ.filter fun c => (k.slab 1).bottomPigments c = γ

open Classical in
/-- **There and back is diagonal**: the colouring of the square face fixes the step. -/
theorem block_eq_diagonal {N : ℕ} :
    colourBlock (SlabFoam.colourMatrix N (k.slab 1)) *
        colourBlock (SlabFoam.colourMatrix N (k.symm.slab 1)) =
      Matrix.diagonal fun γ => ∑ c ∈ steps k γ.1, term k c := by
  have mem : ∀ c c' : Colouring N k.foam,
      (k.slab 1).topPigments c = (k.slab 1).topPigments c' → c = c' := by
    intro c c' e
    have hz : ∀ (d : Colouring N k.foam) i, i ∈ d.1 k.membraneFacet ↔
        squareFace.pigmentFlow ((k.slab 1).topPigments d) i (cycle 1) (cycle (1 + 1)) = 1 := by
      intro d i
      have h0 := pigmentFlow_eq_zero_of_netFlow ((k.slab 1).isColouring_bottomPigments d)
        (p := cycle 1) (q := cycle (1 + 1)) (by
          simp only [PlaneWeb.netFlow, twoSquares, cycle, Function.comp_apply,
            facePoint_injective.eq_iff]
          decide) i
      rw [k.pigmentFlow_side 1 d i 1, h0]
      split_ifs with h <;> simp [h]
    have hS : c.1 k.membraneFacet = c'.1 k.membraneFacet := by
      ext i
      rw [hz, hz, e]
    exact k.colouring_ext 1 (exchanged_colouring_unique (k.isPigmentStep 1 c).rev
      (by rw [e, hS]; exact (k.isPigmentStep 1 c').rev)) e
  ext γ γ''
  rw [Matrix.mul_apply]
  simp only [colourBlock, Matrix.submatrix_apply]
  by_cases hγ : γ = γ''
  · subst hγ
    rw [Matrix.diagonal_apply_eq]
    refine Eq.symm (Finset.sum_bij_ne_zero
      (fun c _ _ => ⟨(k.slab 1).topPigments c,
        mem_of_isColouring ((k.slab 1).isColouring_topPigments c)⟩)
      (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_)
    · exact fun c _ _ c' _ _ e => mem c c' (congrArg Subtype.val e)
    · intro γ' _ hne
      by_cases hex : ∃ c : Colouring N k.foam,
          (k.slab 1).bottomPigments c = γ.1 ∧ (k.slab 1).topPigments c = γ'.1
      · obtain ⟨c, hb, ht⟩ := hex
        refine ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩, ?_, Subtype.ext ht⟩
        rw [term, hb, ht]
        exact hne
      · simp only [not_exists, not_and] at hex
        exact absurd (by rw [k.colourMatrix_eq_zero 1 hex, zero_mul]) hne
    · intro c hc _
      rw [term, (Finset.mem_filter.1 hc).2]
  · rw [Matrix.diagonal_apply_ne _ hγ]
    refine Finset.sum_eq_zero fun γ' _ => ?_
    by_contra hne
    obtain ⟨hne₁, hne₂⟩ := mul_ne_zero_iff.1 hne
    obtain ⟨c, hb, ht⟩ : ∃ c : Colouring N k.foam,
        (k.slab 1).bottomPigments c = γ.1 ∧ (k.slab 1).topPigments c = γ'.1 := by
      by_contra hex
      simp only [not_exists, not_and] at hex
      exact hne₁ (k.colourMatrix_eq_zero 1 hex)
    obtain ⟨c', hb', ht'⟩ : ∃ c' : Colouring N k.symm.foam,
        (k.symm.slab 1).bottomPigments c' = γ'.1 ∧ (k.symm.slab 1).topPigments c' = γ''.1 := by
      by_contra hex
      simp only [not_exists, not_and] at hex
      exact hne₂ (k.symm.colourMatrix_eq_zero 1 hex)
    have hstep := isPigmentStep_rev_iff.1 (k.symm.isPigmentStep 1 c')
    rw [hb', ht'] at hstep
    obtain ⟨c'', hb'', ht'', -⟩ := k.exists_colouring 1 (isColouring_of_mem γ''.2)
      (isColouring_of_mem γ'.2) (k.symm.card_membrane c') hstep
    have := mem c c'' (ht.trans ht''.symm)
    exact hγ (Subtype.ext (hb.symm.trans ((congrArg _ this).trans hb'')))

/-- The flows round the middle square give the steps the degree zero. -/
theorem two_mul_degree :
    (2 : ℤ) * 0 = 4 * ((0 : ℕ) : ℤ) - 2 * (((1 : ℕ) : ℤ) * ((3 : ℕ) - (1 : ℕ))) +
      ∑ j : Fin 4, legWeight 3 1 (twoSquares.netFlow (cycle (j - 1)) (cycle j))
        (twoSquares.netFlow (cycle j) (cycle (j + 1))) := by
  simp only [PlaneWeb.netFlow, twoSquares, cycle, Function.comp_apply,
    facePoint_injective.eq_iff]
  decide +kernel

open Classical in
/-- There and back is a pairing in degree, read on its diagonal. -/
theorem pairsInDegree_diagonal {N : ℕ}
    (hG : ∀ γ : Fin twoSquares.numEdges → Finset (Fin N), twoSquares.IsColouring γ →
      FoamBetween.IsFillable γ)
    (hr : ∀ γ : Fin squareFace.numEdges → Finset (Fin N), squareFace.IsColouring γ →
      FoamBetween.IsFillable γ) {d : ℤ}
    (hd : 2 * d = 4 * ((0 : ℕ) : ℤ) - 2 * (((1 : ℕ) : ℤ) * ((N : ℤ) - (1 : ℕ))) +
      ∑ j : Fin 4, legWeight N 1 (twoSquares.netFlow (cycle (j - 1)) (cycle j))
        (twoSquares.netFlow (cycle j) (cycle (j + 1)))) :
    PairsInDegree (Matrix.diagonal fun γ : {γ // γ ∈ twoSquares.colourings N} =>
      ∑ c ∈ steps k γ.1, term k c) (d + d) := by
  have hone : ((1 : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ) : MvPolynomial (Fin 1) ℤ)
      |>.IsHomogeneous 0 := MvPolynomial.isHomogeneous_one _ _
  have hpair := SlabFoam.pairsInDegree_colourBlock
    ((k.hasWeightDegree 1 hone hd).stack (k.hasWeightDegree_symm hone hd)) hG hG
  rwa [SlabFoam.colourMatrix_stack _ _ hr,
    colourBlock_mul fun γ γ' _ hγ' => k.colourMatrix_eq_zero 1 fun c _ ht =>
      hγ' (ht ▸ (k.slab 1).isColouring_topPigments c),
    block_eq_diagonal k] at hpair

open Classical in
/-- There and back squares to one if its diagonal entries do. -/
theorem block_sq_of_diagonal {N : ℕ}
    (h : ∀ γ : {γ // γ ∈ twoSquares.colourings N}, (∑ c ∈ steps k γ.1, term k c) ^ 2 = 1) :
    colourBlock (SlabFoam.colourMatrix N (k.slab 1)) *
        colourBlock (SlabFoam.colourMatrix N (k.symm.slab 1)) *
      (colourBlock (SlabFoam.colourMatrix N (k.slab 1)) *
        colourBlock (SlabFoam.colourMatrix N (k.symm.slab 1))) = 1 := by
  rw [block_eq_diagonal k, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun γ => ?_)
  rw [← pow_two]
  exact h γ

open Classical in
/-- The diagonal entries are polynomials. -/
theorem diagonal_mem_range {N : ℕ} (hspl : HasIntegralSplitting N twoSquares) {d : ℤ}
    (hpair : PairsInDegree (Matrix.diagonal fun γ : {γ // γ ∈ twoSquares.colourings N} =>
      ∑ c ∈ steps k γ.1, term k c) d) (γ : {γ // γ ∈ twoSquares.colourings N}) :
    (∑ c ∈ steps k γ.1, term k c) ∈
      (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))).range := by
  refine hpair.eigenvalue_mem_range hspl (v := Pi.single γ 1)
    (fun h' => one_ne_zero (α := FractionRing (MvPolynomial (Fin N) ℤ))
      (by simpa using congrFun h' γ)) (funext fun γ' => ?_)
  by_cases hγ' : γ' = γ <;> simp [Matrix.vecMul_diagonal, hγ', mul_comm]

open Classical in
/-- **The diagonal entries square to one.** -/
theorem diagonal_sq (γ : Fin twoSquares.numEdges → Finset (Fin 3)) (hcol : twoSquares.IsColouring γ)
    (hrange : (∑ c ∈ steps k γ, term k c) ∈
      (algebraMap (MvPolynomial (Fin 3) ℤ) (FractionRing (MvPolynomial (Fin 3) ℤ))).range) :
    (∑ c ∈ steps k γ, term k c) ^ 2 = 1 := by
  obtain ⟨a, b, hab⟩ := exists_pigments hcol
  have hγ : twoSquares.IsColouring (sideColour a b) := hab ▸ hcol
  by_cases e : a = b
  · subst e
    have col : ∀ f ∈ Finset.univ.erase a, ∃ s, s ≠ a ∧ s ≠ f ∧
        ∃ c : Colouring 3 k.foam, (k.slab 1).bottomPigments c = γ ∧
          c.1 k.membraneFacet = {s} := by
      intro f hf
      obtain ⟨s, hsa, hsf⟩ : ∃ s : Fin 3, s ≠ a ∧ s ≠ f := by
        clear hf hab hγ
        revert a f
        decide +kernel
      exact ⟨s, hsa, hsf, hab ▸ exists_colouring k hsa hsa hγ⟩
    choose σ hσa hσf C hCb hCm using col
    let L : Fin 3 → FractionRing (MvPolynomial (Fin 3) ℤ) := fun f =>
      (∏ j ∈ (Finset.univ.erase a).erase f, diagonal ℤ a j) /
        ∏ j ∈ (Finset.univ.erase a).erase f, diagonal ℤ f j
    let ε : Fin 3 → FractionRing (MvPolynomial (Fin 3) ℤ) := fun f =>
      if hf : f ∈ Finset.univ.erase a then term k (C f hf) / L f else 1
    have three : ∀ a f s : Fin 3, f ≠ a → s ≠ a → s ≠ f →
        (Finset.univ.erase a).erase f = {s} ∧ ({a, s} : Finset (Fin 3))ᶜ = {f} := by
      decide +kernel
    have hL : ∀ f ∈ Finset.univ.erase a, L f ≠ 0 := fun f hf => by
      simp only [L, (three a f _ (Finset.ne_of_mem_erase hf) (hσa f hf) (hσf f hf)).1,
        Finset.prod_singleton]
      exact div_ne_zero (diagonal_ne_zero (hσa f hf).symm) (diagonal_ne_zero (hσf f hf).symm)
    have hε : ∀ f ∈ Finset.univ.erase a, ε f ^ 2 = 1 := by
      intro f hf
      obtain ⟨h₁, h₂⟩ := three a f _ (Finset.ne_of_mem_erase hf) (hσa f hf) (hσf f hf)
      simp only [ε, dif_pos hf]
      rw [div_pow, term_sq, squareWeight_sq k _ ((hCb f hf).trans hab) (hCm f hf) (hσa f hf)
        (hσa f hf), if_pos rfl, h₂, Finset.prod_singleton]
      simp only [L, h₁, Finset.prod_singleton]
      have hswap : ∀ x y : Fin 3, diagonal ℤ x y = -diagonal ℤ y x := fun x y => by
        simp only [diagonal, ← map_neg, neg_sub]
      rw [hswap (σ f hf) a, hswap (σ f hf) f, neg_div_neg_eq, div_self]
      exact pow_ne_zero _ (div_ne_zero (diagonal_ne_zero (hσa f hf).symm)
        (diagonal_ne_zero (hσf f hf).symm))
    have hsum : ∑ c ∈ steps k γ, term k c = ∑ f ∈ Finset.univ.erase a, ε f * L f := by
      refine (Finset.sum_bij C (fun f hf => Finset.mem_filter.2 ⟨Finset.mem_univ _, hCb f hf⟩)
        (fun f hf f' hf' he => ?_) (fun c hc => ?_) fun f hf => ?_).symm
      · have hs : σ f hf = σ f' hf' :=
          Finset.singleton_injective ((hCm f hf).symm.trans
            ((congrArg (fun x : Colouring 3 k.foam => x.1 k.membraneFacet) he).trans (hCm f' hf')))
        have h₁ := (three a f _ (Finset.ne_of_mem_erase hf) (hσa f hf) (hσf f hf)).1
        have h₂ := Finset.ne_of_mem_erase hf'
        have h₃ := hσf f' hf'
        rw [← hs] at h₃
        by_contra hne
        have hmem : f' ∈ (Finset.univ.erase a).erase f := by simp [h₂, Ne.symm hne]
        rw [h₁, Finset.mem_singleton] at hmem
        exact h₃ hmem.symm
      · have hb := (Finset.mem_filter.1 hc).2
        obtain ⟨s, hsa, -, hm⟩ := exists_membrane k c (hb.trans hab)
        obtain ⟨f, hf, hfs⟩ := (by decide +kernel :
          ∀ a s : Fin 3, s ≠ a → ∃ f, f ∈ Finset.univ.erase a ∧ s ≠ f) a s hsa
        refine ⟨f, hf, k.colouring_eq_of_bottom 1 ((hCb f hf).trans hb.symm) ?_⟩
        rw [hCm, hm, Finset.singleton_inj]
        have h₁ := (three a f _ (Finset.ne_of_mem_erase hf) (hσa f hf) (hσf f hf)).1
        have hmem : s ∈ (Finset.univ.erase a).erase f := by simp [hsa, hfs]
        rw [h₁, Finset.mem_singleton] at hmem
        exact hmem.symm
      · simp only [ε, dif_pos hf]
        exact div_mul_cancel₀ _ (hL f hf)
    rw [hsum] at hrange ⊢
    obtain ⟨f₀, hf₀⟩ : (Finset.univ.erase a).Nonempty := Finset.card_pos.1 (by simp)
    rw [← interpolation_sign hε (by simp) rfl hrange hf₀]
    exact hε f₀ hf₀
  · obtain ⟨s, hsa, hsb, huniq⟩ : ∃ s : Fin 3, s ≠ a ∧ s ≠ b ∧
        ∀ t, t ≠ a → t ≠ b → t = s := by
      clear hab hγ
      revert a b
      decide +kernel
    obtain ⟨c, hcb, hcm⟩ := exists_colouring k hsa hsb hγ
    have hF : steps k γ = {c} := by
      refine Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hcb.trans hab.symm⟩, fun c' hc' => ?_⟩
      have hb' := (Finset.mem_filter.1 hc').2.trans hab
      obtain ⟨t, hta, htb, htm⟩ := exists_membrane k c' hb'
      exact k.colouring_eq_of_bottom 1 (hb'.trans hcb.symm)
        (by rw [htm, hcm, huniq t hta htb])
    rw [hF, Finset.sum_singleton, term_sq, squareWeight_sq k c hcb hcm hsa hsb, if_neg e]

open Classical in
/-- There and back by membrane foams, if both webs have splittings and the diagonal entries, which
are then polynomials, square to one. -/
theorem roundTrip_sq_of_entries {N : ℕ} (hspl : HasIntegralSplitting N twoSquares)
    (hspl' : HasIntegralSplitting N squareFace) {d : ℤ}
    (hd : 2 * d = 4 * ((0 : ℕ) : ℤ) - 2 * (((1 : ℕ) : ℤ) * ((N : ℤ) - (1 : ℕ))) +
      ∑ j : Fin 4, legWeight N 1 (twoSquares.netFlow (cycle (j - 1)) (cycle j))
        (twoSquares.netFlow (cycle j) (cycle (j + 1))))
    (h : ∀ {left : Bool} (k : IsCycleStep twoSquares squareFace 1 cycle left)
      (γ : Fin twoSquares.numEdges → Finset (Fin N)), twoSquares.IsColouring γ →
        (∑ c ∈ steps k γ, term k c) ∈
          (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))).range →
        (∑ c ∈ steps k γ, term k c) ^ 2 = 1) :
    colourBlock (FoamBetween.colourMatrix N ((FoamBetween.membrane isSquareStep_squareFace).stack
        (FoamBetween.membrane isSquareStep_squareFace.symm))) *
      colourBlock (FoamBetween.colourMatrix N ((FoamBetween.membrane isSquareStep_squareFace).stack
        (FoamBetween.membrane isSquareStep_squareFace.symm))) = 1 := by
  have hG := fun γ (h : twoSquares.IsColouring γ) => hspl.isFillable h
  have hr := fun γ (h : squareFace.IsColouring γ) => hspl'.isFillable h
  obtain ⟨left, k⟩ := isSquareStep_squareFace.exists_isCycleStep
  have ex : HasExits twoSquares squareFace cycle := by
    refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩, ⟨1, Or.inl ?_⟩⟩
    all_goals
      simp only [PlaneWeb.netFlow, twoSquares, squareFace, cycle, Function.comp_apply,
        facePoint_injective.eq_iff]
      decide +kernel
  have ex' : HasExits squareFace twoSquares (cycle ∘ Fin.rev) := by
    refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩, ⟨1, Or.inr ?_⟩⟩
    all_goals
      simp only [PlaneWeb.netFlow, twoSquares, squareFace, cycle, Function.comp_apply,
        facePoint_injective.eq_iff]
      decide +kernel
  rw [← SlabFoam.colourMatrix_toSlab _ hG hG, SlabFoam.toSlab_stack,
    SlabFoam.colourMatrix_stack _ _ hr,
    k.colourMatrix_membrane isSquareStep_squareFace (fun _ _ => rfl) ex,
    k.symm.colourMatrix_membrane isSquareStep_squareFace.symm (fun _ _ => rfl) ex',
    colourBlock_mul fun γ γ' _ hγ' => k.colourMatrix_eq_zero 1 fun c _ ht =>
      hγ' (ht ▸ (k.slab 1).isColouring_topPigments c)]
  exact block_sq_of_diagonal k fun γ => h k γ.1 (isColouring_of_mem γ.2)
    (diagonal_mem_range k hspl (pairsInDegree_diagonal k hG hr hd) γ)

open Classical in
/-- **Relation (7) for three pigments, up to sign.**  The foam to the square face and back acts on
the colourings of the two circles as an involution. -/
theorem roundTrip_sq :
    colourBlock (FoamBetween.colourMatrix 3 ((FoamBetween.membrane isSquareStep_squareFace).stack
        (FoamBetween.membrane isSquareStep_squareFace.symm))) *
      colourBlock (FoamBetween.colourMatrix 3 ((FoamBetween.membrane isSquareStep_squareFace).stack
        (FoamBetween.membrane isSquareStep_squareFace.symm))) = 1 :=
  roundTrip_sq_of_entries hasIntegralSplitting_twoSquares hasIntegralSplitting_squareFace
    two_mul_degree fun k γ => diagonal_sq k γ

end GlFoam.SquareFace
