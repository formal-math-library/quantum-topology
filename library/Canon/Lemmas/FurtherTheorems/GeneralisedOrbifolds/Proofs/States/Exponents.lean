/-
Balanced exponents of a pattern with strands.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.Pairs

/-!
# Balanced exponents of a pattern with strands

Two balanced choices of exponents on the cells of a pattern differ by weights of the lines of its
ten triangles: the weight of the line between two cells of one side leaves one of them and enters
the other, that of an outer line enters or leaves both of its cells.  So an identity of the labels
of the cells that is kept by automorphisms of the lines holds for all balanced exponents as soon as
it holds for one choice.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_weights`: two balanced choices of exponents differ by
  weights of the lines.
* `FurtherTheorems.GeneralisedOrbifolds.strandWeight_comp_strandPoint`: these weights carry the labels
  of one choice to those of the other.
* `FurtherTheorems.GeneralisedOrbifolds.exists_isBalanced`: exponents on the first side of a pattern
  extend to balanced ones.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject DefectTQFT.TetraSystem FieldTheoryResults.Orbifold

section Integers

/-- The middle one of the three places beside `x` and `y`. -/
def midPlace (x y : Fin 5) : Fin 5 := x.succAbove ((place x y).succAbove 1)

/-- The weight at the edge `x y` of the triangle that misses `l` and `l'`, seen from `l`. -/
def faceShare (s : Fin 5 → ℤ) (e : Fin 5 → Fin 5 → Fin 5 → ℤ) (l l' x y : Fin 5) : ℤ :=
  if l = midPlace x y then -(s l * s l') * e l' x y else if l' = midPlace x y then e l x y else 0

/-- **Exponents are totals of weights of the faces**, when their sum with the signs `s` vanishes at
every edge: the weights of a common face of two cells are equal up to the sign `-s l * s x`. -/
theorem exists_legWeights {s : Fin 5 → ℤ} (hs : ∀ l, s l = 1 ∨ s l = -1)
    {d : Fin 5 → Fin 4 → Fin 4 → ℤ}
    (hd : ∀ x y, x < y →
      ∑ l, (if l = x ∨ l = y then 0 else s l * d l (place l x) (place l y)) = 0) :
    ∃ v : Fin 5 → Fin 4 → Fin 3 → ℤ, (∀ l i j, i < j → legTotal (v l) i j = d l i j) ∧
      ∀ l x, l ≠ x → ∀ a, v l (place l x) a = -(s l * s x) * v x (place x l) a := by
  obtain ⟨e, he⟩ : ∃ e : Fin 5 → Fin 5 → Fin 5 → ℤ,
    ∀ l x y, d l (place l x) (place l y) = e l x y := ⟨_, fun _ _ _ => rfl⟩
  refine ⟨fun l j a => faceShare s e l (l.succAbove j) (l.succAbove (edgeStart j a))
    (l.succAbove (edgeEnd j a)), ?_, ?_⟩
  · intro l i j hij
    have hsq : ∀ l, s l * s l = 1 := fun l => by rcases hs l with h | h <;> rw [h] <;> rfl
    have hd' := hd (l.succAbove i) (l.succAbove j) (Fin.strictMono_succAbove l hij)
    rw [Fin.sum_univ_five] at hd'
    rw [show d l i j = e l (l.succAbove i) (l.succAbove j) by
      rw [← he, place_succAbove, place_succAbove]]
    simp only [he] at hd'
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := legTotal_apply fun j a =>
      faceShare s e l (l.succAbove j) (l.succAbove (edgeStart j a)) (l.succAbove (edgeEnd j a))
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
    all_goals
      first
        | refine h01.trans ?_
        | refine h02.trans ?_
        | refine h03.trans ?_
        | refine h12.trans ?_
        | refine h13.trans ?_
        | refine h23.trans ?_
      clear h01 h02 h03 h12 h13 h23
      fin_cases l <;>
        simp (decide := true) [faceShare, edgeStart, edgeEnd, Fin.succAbove] at hd' ⊢ <;>
        grind
  · intro l x hlx a
    simp only [edgeStart, edgeEnd, succAbove_place hlx.symm, succAbove_place hlx,
      succAbove_place_comm hlx.symm]
    generalize x.succAbove _ = u
    generalize x.succAbove _ = w
    simp only [faceShare]
    rcases hs l with h | h <;> rcases hs x with h' | h' <;> simp only [h, h'] <;> split_ifs <;>
      simp_all

/-- The share of an edge in a cell is the exponent at its places. -/
theorem cellShare_eq (e : Fin 4 → Fin 4 → ℕ) (l : Fin 5) {x y : Fin 5} (h : x < y) :
    cellShare e l x y = if l = x ∨ l = y then 0 else e (place l x) (place l y) := by
  split_ifs with hl
  · exact cellShare_eq_zero e hl
  rw [not_or] at hl
  have hx := succAbove_place (Ne.symm hl.1)
  have hy := succAbove_place (Ne.symm hl.2)
  have hlt : place l x < place l y := by rwa [← (Fin.strictMono_succAbove l).lt_iff_lt, hx, hy]
  refine (Finset.sum_eq_single (place l x, place l y) (fun c _ hc => if_neg fun h => hc ?_)
    fun h => absurd (Finset.mem_univ _) h).trans (if_pos ⟨hlt, hx, hy⟩)
  exact Prod.ext (Fin.succAbove_right_injective (h.2.1.trans hx.symm))
    (Fin.succAbove_right_injective (h.2.2.trans hy.symm))

/-- The sign of a side of a pattern. -/
def sideSign (P : Finset (Fin 5)) (l : Fin 5) : ℤ := if l ∈ P then -1 else 1

/-- The sum of the shares of an edge with the signs of the sides. -/
theorem sum_sideSign (P : Finset (Fin 5)) (m : Fin 5 → Fin 4 → Fin 4 → ℕ) {x y : Fin 5}
    (h : x < y) :
    ∑ l, (if l = x ∨ l = y then 0 else sideSign P l * (m l (place l x) (place l y) : ℤ)) =
      sideShare m Pᶜ x y - sideShare m P x y := by
  have e : ∀ l, (if l = x ∨ l = y then 0 else sideSign P l * (m l (place l x) (place l y) : ℤ)) =
      sideSign P l * (cellShare (m l) l x y : ℤ) := fun l => by
    rw [cellShare_eq _ _ h]
    split_ifs <;> simp
  simp only [e]
  rw [← Finset.sum_add_sum_compl P, sideShare, sideShare, Nat.cast_sum, Nat.cast_sum, add_comm,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ _ (Finset.sum_congr rfl fun l hl => ?_) (Finset.sum_congr rfl fun l hl => ?_)
  · rw [sideSign, if_neg (Finset.mem_compl.1 hl), one_mul]
  · rw [sideSign, if_pos hl, neg_one_mul]

/-- The sign of a face of a tetrahedron of sign `p`: `1` if its line leaves. -/
def faceSign (p : Bool) (j : Fin 4) : ℤ := if p = decide (Odd (j : ℕ)) then 1 else -1

theorem faceSign_cellPort (p top : Bool) (i : Fin 2) :
    faceSign p (cellPort p top i) = if top then 1 else -1 := by
  revert p top i
  decide

/-- The line between two cells of one side leaves one of them and enters the other, an outer line
leaves or enters both. -/
theorem faceSign_mul_faceSign (σ : Bool) (P : Finset (Fin 5)) {l x : Fin 5} (h : l ≠ x) :
    faceSign (cellPositive σ P l) (place l x) * faceSign (cellPositive σ P x) (place x l) =
      -(sideSign P l * sideSign P x) := by
  have key : ∀ (a b σ : Bool) (l x : Fin 5), l ≠ x →
      faceSign (xor σ (if a then decide (Even (l : ℕ)) else decide (Odd (l : ℕ)))) (place l x) *
        faceSign (xor σ (if b then decide (Even (x : ℕ)) else decide (Odd (x : ℕ)))) (place x l) =
      -((if a then -1 else 1) * (if b then -1 else 1) : ℤ) := by decide
  simpa [cellPositive, sideSign] using key (decide (l ∈ P)) (decide (x ∈ P)) σ l x h

/-- **Two balanced choices of exponents** differ by weights of the lines of the ten triangles. -/
theorem exists_weights (σ : Bool) {P : Finset (Fin 5)} {m m' : Fin 5 → Fin 4 → Fin 4 → ℕ}
    (hm : IsBalanced P m) (hm' : IsBalanced P m') :
    ∃ w : Fin 5 → Fin 4 → Fin 3 → ℤ, IsMatching w ∧ ∀ l x y, x < y →
      (m' l x y : ℤ) = m l x y +
        legTotal (fun j a => faceSign (cellPositive σ P l) j * w l j a) x y := by
  have hs : ∀ l, sideSign P l = 1 ∨ sideSign P l = -1 := fun l => by
    rw [sideSign]; split_ifs <;> simp
  have hf : ∀ p j, faceSign p j * faceSign p j = 1 := by decide
  obtain ⟨v, hv, hv'⟩ := exists_legWeights hs (d := fun l x y => (m' l x y : ℤ) - m l x y)
    fun x y h => by
      have e : ∀ l, (if l = x ∨ l = y then 0 else sideSign P l *
          ((m' l (place l x) (place l y) : ℤ) - m l (place l x) (place l y))) =
          (if l = x ∨ l = y then 0 else sideSign P l * (m' l (place l x) (place l y) : ℤ)) -
          (if l = x ∨ l = y then 0 else sideSign P l * (m l (place l x) (place l y) : ℤ)) :=
        fun l => by split_ifs <;> ring
      rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_sub_distrib, sum_sideSign P m' h,
        sum_sideSign P m h]
      have h1 := hm x y h
      have h2 := hm' x y h
      omega
  refine ⟨fun l j a => faceSign (cellPositive σ P l) j * v l j a, fun l x h => ?_,
    fun l x y h => ?_⟩
  · funext a
    have e := faceSign_mul_faceSign σ P h
    have e' := hf (cellPositive σ P l) (place l x)
    have e'' := hv' l x h a
    rw [← e] at e''
    dsimp only
    rw [e'']
    linear_combination (faceSign (cellPositive σ P x) (place x l) * v x (place x l) a) * e'
  · have e : (fun j a => faceSign (cellPositive σ P l) j *
        (faceSign (cellPositive σ P l) j * v l j a)) = v l := by
      funext j a
      rw [← mul_assoc, hf, one_mul]
    rw [e, hv l x y h]
    ring

/-- **Exponents on the first side of a pattern extend to balanced ones**, when no edge contains the
second side. -/
theorem exists_isBalanced {P : Finset (Fin 5)}
    (hP : ∀ x y : Fin 5, x < y → ∃ l ∈ Pᶜ, l ≠ x ∧ l ≠ y) (m₀ : Fin 5 → Fin 4 → Fin 4 → ℕ) :
    ∃ m, (∀ l ∈ P, m l = m₀ l) ∧ IsBalanced P m := by
  have hP' : ∀ x y : Fin 5, ∃ l, x < y → l ∈ Pᶜ ∧ l ≠ x ∧ l ≠ y := fun x y => by
    by_cases h : x < y
    · obtain ⟨l, hl⟩ := hP x y h
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using hP'
  let t : Fin 5 → Fin 5 → ℕ := fun x y => sideShare m₀ P x y + innerWeight P x y
  refine ⟨fun l => if l ∈ P then m₀ l else fun i j =>
    if l = c (l.succAbove i) (l.succAbove j) then t (l.succAbove i) (l.succAbove j) else 0,
    fun l hl => if_pos hl, fun x y h => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hc x y h
  have hin : innerWeight Pᶜ x y = 0 := if_neg fun hs => by
    have := hs h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.elim h2 h3
  have hleft : ∀ m : Fin 5 → Fin 4 → Fin 4 → ℕ,
      sideShare (fun l => if l ∈ P then m₀ l else m l) P x y = sideShare m₀ P x y := fun m =>
    Finset.sum_congr rfl fun l hl => by
      dsimp only
      rw [if_pos hl]
  rw [hin, hleft, add_zero, sideShare]
  refine (Finset.sum_eq_single (c x y) (fun l hl hne => ?_) fun h' => absurd h1 h').trans ?_
  · rw [cellShare_eq _ _ h, if_neg (Finset.mem_compl.1 hl)]
    split_ifs with hx h'
    · rfl
    · rw [not_or] at hx
      rw [succAbove_place (Ne.symm hx.1), succAbove_place (Ne.symm hx.2)] at h'
      exact absurd h' hne
    · rfl
  · rw [cellShare_eq _ _ h, if_neg (Finset.mem_compl.1 h1), if_neg (not_or.2 ⟨h2, h3⟩),
      succAbove_place (Ne.symm h2), succAbove_place (Ne.symm h3), if_pos rfl]

end Integers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory

/-- **Weights of the lines of a point** carry the label with one choice of exponents to that with
another. -/
theorem strandWeight_comp_strandPoint {p : Bool} {m m' : Fin 4 → Fin 4 → ℤ} {w : Fin 4 → Fin 3 → ℤ}
    (h : ∀ x y, x < y → m' x y = m x y + legTotal (fun j a => faceSign p j * w j a) x y)
    {X Y X' Y' : D.CrossingObject} (f : X ⊗ Y ⟶ X' ⊗ Y') :
    ((strandWeight X (w (cellPort p false 0))).hom ⊗ₘ
        (strandWeight Y (w (cellPort p false 1))).hom) ≫ strandPoint f p m' =
      strandPoint f p m ≫ ((strandWeight X' (w (cellPort p true 0))).hom ⊗ₘ
        (strandWeight Y' (w (cellPort p true 1))).hom) := by
  have hcancel : ∀ (Z : D.CrossingObject) (x : Fin 3 → ℤ),
      (strandWeight Z x).hom ≫ (strandWeight Z (-x)).hom = 𝟙 _ := fun Z x => by
    rw [← strandWeight_add_hom, add_neg_cancel, strandWeight_zero]
    rfl
  have hin : ∀ i, (fun a => faceSign p (cellPort p false i) * w (cellPort p false i) a) =
      -w (cellPort p false i) := fun i => by
    rw [faceSign_cellPort]
    funext a
    simp
  have hout : ∀ i, (fun a => faceSign p (cellPort p true i) * w (cellPort p true i) a) =
      w (cellPort p true i) := fun i => by
    rw [faceSign_cellPort]
    funext a
    simp
  rw [strandPoint_congr f p (m := m') (m' := m + legTotal fun j a => faceSign p j * w j a) h,
    ← strandLegs_strandPoint, strandLegs, hin, hin, hout, hout,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, hcancel, hcancel]
  simp

end FurtherTheorems.GeneralisedOrbifolds
