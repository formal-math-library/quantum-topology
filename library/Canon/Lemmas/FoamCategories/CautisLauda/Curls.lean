/-
The curls with several terms follow from the shorter list of relations.
-/
import Canon.Lemmas.FoamCategories.CautisLauda.Presentation
import Canon.Lemmas.KacMoody.Brundan.USide
import Canon.Lemmas.KacMoody.KhovanovLaudaGraded

/-!
# The curls in the diagrams of Cautis and Lauda

Cautis and Lauda list a curl on each side of a strand for every weight. Queffelec and Rose, whose
list `FoamCat.CautisLauda.Rel` follows, keep those with at most one term on the right of the
equation. This file derives the others.

* `FoamCat.CautisLauda.curlRight_add_mem`: the curl on the right of a strand, for every weight.
* `FoamCat.CautisLauda.curlLeft_sub_mem`: the curl on the left of a strand, for every weight.

## The calculation

Let `η` and `η'` be the cups from the identity to `F_i E_i` and to `E_i F_i`, let `x` be a dot on
`E_i`, and let `λ_i = -d ≤ 0`. A curl on the left of a strand with `d` dots on it is the identity,
so a sideways crossing above `η x^d` gives `η'`. With this the relation for the identity of
`F_i E_i`, put above `η x^d`, expresses a sideways crossing above `η'` by cups `η` with dots and
bubbles, and this is the curl on the right of a strand with its lower end bent up. The curl on the
left of a strand follows in the same way from the identity of `E_i F_i`.
-/

universe u v w

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat.CautisLauda

/-- A cup `n` with `d` dots on it, beneath the sum over all ways to put `d - 1` dots and bubbles
`w` on a cap `e` and a cup `n`, when the `w` are the inverse series of the bubbles made of `n` and
`e`. -/
theorem dots_mul_sum {B : Type*} [Ring B] (n x e : B) (d : ℕ) (w : ℕ → B) (h0 : w 0 = 1)
    (hw : ∀ m < d, w (m + 1) = -∑ a ∈ Finset.range (m + 1), n * x ^ (d + (m - a)) * e * w a) :
    n * x ^ d * ∑ f ∈ dotSplits (d - 1), ∑ g ∈ Finset.antidiagonal f.2,
        x ^ f.1 * e * w g.1 * n * x ^ g.2 =
      n * x ^ d - ∑ f ∈ dotSplits d, w f.2 * n * x ^ f.1 := by
  rw [KLGraded.sum_dotSplits_antidiagonal _ fun a b c => x ^ a * e * w b * n * x ^ c,
    KLGraded.sum_dotSplits _ fun a b => w b * n * x ^ a, sub_add_cancel,
    ← sum_range_sum_range_sub_reflect _ fun a b c => x ^ a * e * w b * n * x ^ c,
    show ((d : ℤ) + 1).toNat = d + 1 by omega, Int.toNat_natCast, Finset.sum_range_succ,
    Nat.add_sub_cancel, Nat.sub_self, h0, one_mul, sub_add_cancel_right, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨m, hm⟩ : ∃ m, d - c = m + 1 := ⟨d - c - 1, by have := Finset.mem_range.1 hc; omega⟩
  rw [hm, hw m (by omega), neg_mul, neg_mul, neg_neg, Finset.sum_mul, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show d - 1 - c - b = m - b by omega, pow_add]
  simp only [mul_assoc]

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {t : I → I → kˣ}

variable (k α) in
/-- The combinations of diagrams from the word `x` to the word `y`. -/
abbrev clCells (lam : X) (x y : List (Letter I)) :
    Submodule k (PreCell k (Letter I) (Piece I × X)) :=
  cells k (act α) Prod.snd (fun g => g.1.dom) (fun g => g.1.cod) lam x y

/-- The relations between the diagrams of Cautis and Lauda. -/
abbrev clIdeal (α : I → X) (h : I → X →+ ℤ) (t : I → I → kˣ) (lam : X) (x y : List (Letter I)) :
    Submodule k (PreCell k (Letter I) (Piece I × X)) :=
  ideal k (act α) Prod.snd (fun g => g.1.dom) (fun g => g.1.cod)
    (fun lam x y => {ρ | ∃ m n, Rel k α h t lam x y m n ∧ ρ = m - n}) lam x y

/-- A piece between two words of strands is a diagram. -/
theorem layer_mem_cells (lam : X) (u : List (Letter I)) (p : Piece I) (v : List (Letter I)) :
    layer k α lam u p v ∈ clCells k α lam (u ++ p.dom ++ v) (u ++ p.cod ++ v) :=
  ι_mem_cells ⟨rfl, by cases p <;> simp [Piece.dom, Piece.cod, add_right_comm, sub_right_comm],
    rfl, rfl⟩

/-- A relation of Cautis and Lauda. -/
theorem sub_mem_clIdeal {lam : X} {x y : List (Letter I)} {m n : PreCell k (Letter I) (Piece I × X)}
    (hr : Rel k α h t lam x y m n) (hm : m ∈ clCells k α lam x y) (hn : n ∈ clCells k α lam x y) :
    m - n ∈ clIdeal α h t lam x y :=
  mem_ideal_of_mem ⟨m, n, hr, rfl⟩ (sub_mem hm hn)

/-- The interchange law for combinations of diagrams. -/
theorem exchange_mem {lam : X} {x y p q : List (Letter I)}
    {m n : PreCell k (Letter I) (Piece I × X)} (hm : m ∈ clCells k α lam x y)
    (hn : n ∈ clCells k α (wordAct (act α) x lam) p q) :
    whisk k [] x n * whisk k q [] m - whisk k p [] m * whisk k [] y n ∈
      clIdeal α h t lam (p ++ x) (q ++ y) :=
  exchange_mem_ideal hm hn

/-- Writing a word before a piece. -/
@[simp]
theorem whisk_left_layer (lam : X) (u' u : List (Letter I)) (p : Piece I) (v : List (Letter I)) :
    whisk k u' [] (layer k α lam u p v) = layer k α lam (u' ++ u) p v := by
  simp [layer]

/-- Writing a word after a piece. -/
theorem whisk_right_layer {lam μ : X} {v' : List (Letter I)} (hμ : wordAct (act α) v' lam = μ)
    (u : List (Letter I)) (p : Piece I) (v : List (Letter I)) :
    whisk k [] v' (layer k α μ u p v) = layer k α lam u p (v ++ v') := by
  subst hμ
  simp [layer, wordAct_append]

/-- The weight of the region on the left of a strand `E_i`. -/
theorem wordAct_up (lam : X) (i : I) : wordAct (act α) [(1, i)] lam = lam + α i := by
  simp [wordAct, act]

/-- The counterclockwise bubble on the left of a strand `E_i`. -/
theorem whisk_ccw (lam : X) (i : I) (m : ℕ) :
    whisk k [] [(1, i)] (ccw k α (lam + α i) i m) =
      layer k α lam [] (.cupFE i) [(1, i)] * layer k α lam [(-1, i)] (.dotE i) [(1, i)] ^ m *
        layer k α lam [] (.capFE i) [(1, i)] := by
  simp [ccw, whisk_right_layer (wordAct_up lam i)]

/-- A combination of diagrams from `E_i` to itself slides past a piece on its left. -/
theorem slide_left {lam : X} {i : I} {Z : PreCell k (Letter I) (Piece I × X)}
    (hZ : Z ∈ clCells k α lam [(1, i)] [(1, i)]) (p : Piece I) :
    layer k α lam [] p [(1, i)] * whisk k p.cod [] Z -
      whisk k p.dom [] Z * layer k α lam [] p [(1, i)] ∈
        clIdeal α h t lam (p.dom ++ [(1, i)]) (p.cod ++ [(1, i)]) := by
  have e := exchange_mem (h := h) (t := t) hZ (layer_mem_cells _ [] p [])
  simpa [whisk_right_layer (wordAct_up lam i)] using e

variable (k α) in
/-- The curl on the left of a strand `E_i` with `m` dots on it. -/
def curlLeftDots (lam : X) (i : I) (m : ℕ) : PreCell k (Letter I) (Piece I × X) :=
  layer k α lam [] (.cupFE i) [(1, i)] * layer k α lam [(-1, i)] (.dotE i) [(1, i)] ^ m *
    layer k α lam [(-1, i)] (.crossE i i) [] * layer k α lam [] (.capFE i) [(1, i)]

variable (k α) in
/-- The curl on the right of a strand `E_i` with `m` dots on it. -/
def curlRightDots (lam : X) (i : I) (m : ℕ) : PreCell k (Letter I) (Piece I × X) :=
  layer k α lam [(1, i)] (.cupEF i) [] * layer k α lam [(1, i)] (.dotE i) [(-1, i)] ^ m *
    layer k α lam [] (.crossE i i) [(-1, i)] * layer k α lam [(1, i)] (.capEF i) []

/-- One more dot on the curl on the left of a strand. -/
theorem curlLeftDots_succ (lam : X) (i : I) (m : ℕ) :
    curlLeftDots k α lam i (m + 1) - (curlLeftDots k α lam i m * layer k α lam [] (.dotE i) [] +
      whisk k [] [(1, i)] (ccw k α (lam + α i) i m)) ∈ clIdeal α h t lam [(1, i)] [(1, i)] := by
  have c1 := mul_mem_cells (layer_mem_cells (k := k) (α := α) lam [] (.cupFE i) [(1, i)])
    (pow_mem_cells (layer_mem_cells lam [(-1, i)] (.dotE i) [(1, i)]) m)
  have c3 := layer_mem_cells (k := k) (α := α) lam [(-1, i)] (.crossE i i) []
  have c4 := layer_mem_cells (k := k) (α := α) lam [] (.capFE i) [(1, i)]
  have e1 := whisk_mem_ideal (a := lam) [(-1, i)] [] (sub_mem_clIdeal (k := k) (α := α) (t := t)
    (h := h) (.dot_cross_self i) (sub_mem (mul_mem_cells (layer_mem_cells lam [] (.dotE i) [(1, i)])
      (layer_mem_cells lam [] (.crossE i i) [])) (mul_mem_cells
      (layer_mem_cells lam [] (.crossE i i) []) (layer_mem_cells lam [(1, i)] (.dotE i) [])))
    (one_mem_cells lam _))
  have e2 := slide_left (h := h) (t := t) (layer_mem_cells (k := k) (α := α) lam [] (.dotE i) [])
    (.capFE i)
  have e3 := sub_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' c1 e1) c4)
    (mul_mem_ideal_of_mem_cells' (mul_mem_cells c1 c3) e2)
  refine Set.mem_of_eq_of_mem ?_ e3
  rw [whisk_ccw, curlLeftDots, curlLeftDots, pow_succ]
  simp only [map_sub, map_mul, map_one, whisk_left_layer, Piece.dom, Piece.cod, List.append_nil,
    List.cons_append, List.nil_append, wordAct_nil]
  noncomm_ring

/-- A combination of diagrams from `E_i` to itself slides past a piece on its right that begins and
ends in the same region. -/
theorem slide_right {lam : X} {i : I} {Z : PreCell k (Letter I) (Piece I × X)}
    (hZ : Z ∈ clCells k α lam [(1, i)] [(1, i)]) (p : Piece I)
    (hd : wordAct (act α) p.dom lam = lam) :
    whisk k [] p.dom Z * layer k α lam [(1, i)] p [] -
      layer k α lam [(1, i)] p [] * whisk k [] p.cod Z ∈
        clIdeal α h t lam ([(1, i)] ++ p.dom) ([(1, i)] ++ p.cod) := by
  have e := exchange_mem (h := h) (t := t) (layer_mem_cells (k := k) (α := α) lam [] p []) (n := Z)
    (p := [(1, i)]) (q := [(1, i)]) (by simpa [hd] using hZ)
  simpa using e

/-- One more dot on the curl on the right of a strand. -/
theorem curlRightDots_succ (lam : X) (i : I) (m : ℕ) :
    curlRightDots k α lam i (m + 1) - (curlRightDots k α lam i m * layer k α lam [] (.dotE i) [] -
      whisk k [(1, i)] [] (cw k α lam i m)) ∈ clIdeal α h t lam [(1, i)] [(1, i)] := by
  have hEF : wordAct (act α) [(1, i), (-1, i)] lam = lam := by simp [wordAct, act]
  have c1 := mul_mem_cells (layer_mem_cells (k := k) (α := α) lam [(1, i)] (.cupEF i) [])
    (pow_mem_cells (layer_mem_cells lam [(1, i)] (.dotE i) [(-1, i)]) m)
  have c3 := layer_mem_cells (k := k) (α := α) lam [] (.crossE i i) [(-1, i)]
  have c4 := layer_mem_cells (k := k) (α := α) lam [(1, i)] (.capEF i) []
  have e1 := whisk_mem_ideal (a := lam) [] [(-1, i)] (sub_mem_clIdeal (k := k) (α := α) (t := t)
    (h := h) (.cross_dot_self i) (sub_mem (mul_mem_cells
      (layer_mem_cells _ [] (.crossE i i) []) (layer_mem_cells _ [] (.dotE i) [(1, i)]))
      (mul_mem_cells (layer_mem_cells _ [(1, i)] (.dotE i) [])
        (layer_mem_cells _ [] (.crossE i i) [])))
    (one_mem_cells _ _))
  have e2 := slide_right (h := h) (t := t) (layer_mem_cells (k := k) (α := α) lam [] (.dotE i) [])
    (.capEF i) hEF
  have e3 := sub_mem (mul_mem_ideal_of_mem_cells' (mul_mem_cells c1 c3) e2)
    (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' c1 e1) c4)
  refine Set.mem_of_eq_of_mem ?_ e3
  rw [curlRightDots, curlRightDots, pow_succ, cw]
  simp only [map_sub, map_mul, map_one, map_pow, whisk_left_layer, whisk_right_layer rfl,
    whisk_right_layer hEF, whisk_nil, Piece.dom, Piece.cod, List.append_nil, List.cons_append,
    List.nil_append]
  noncomm_ring

/-- The curl on the left of a strand is a diagram. -/
theorem curlLeft_mem_cells (lam : X) (i : I) :
    curlLeft k α lam i ∈ clCells k α lam [(1, i)] [(1, i)] :=
  mul_mem_cells (mul_mem_cells (layer_mem_cells lam [] (.cupFE i) [(1, i)])
    (layer_mem_cells lam [(-1, i)] (.crossE i i) [])) (layer_mem_cells lam [] (.capFE i) [(1, i)])

/-- The curl on the right of a strand is a diagram. -/
theorem curlRight_mem_cells (lam : X) (i : I) :
    curlRight k α lam i ∈ clCells k α lam [(1, i)] [(1, i)] :=
  mul_mem_cells (mul_mem_cells (layer_mem_cells lam [(1, i)] (.cupEF i) [])
    (layer_mem_cells lam [] (.crossE i i) [(-1, i)])) (layer_mem_cells lam [(1, i)] (.capEF i) [])

/-- The clockwise bubble is a diagram. -/
theorem cw_mem_cells (lam : X) (i : I) (m : ℕ) : cw k α lam i m ∈ clCells k α lam [] [] :=
  mul_mem_cells (mul_mem_cells (layer_mem_cells lam [] (.cupEF i) [])
    (pow_mem_cells (layer_mem_cells lam [] (.dotE i) [(-1, i)]) m))
    (layer_mem_cells lam [] (.capEF i) [])

/-- The counterclockwise bubble is a diagram. -/
theorem ccw_mem_cells (lam : X) (i : I) (m : ℕ) : ccw k α lam i m ∈ clCells k α lam [] [] :=
  mul_mem_cells (mul_mem_cells (layer_mem_cells lam [] (.cupFE i) [])
    (pow_mem_cells (layer_mem_cells lam [(-1, i)] (.dotE i) []) m))
    (layer_mem_cells lam [] (.capFE i) [])

/-- A relation between closed diagrams, to the left of a strand `E_i`. -/
theorem whisk_up_mem {lam : X} {i : I} {ρ : PreCell k (Letter I) (Piece I × X)}
    (hρ : ρ ∈ clIdeal α h t (lam + α i) [] []) :
    whisk k [] [(1, i)] ρ ∈ clIdeal α h t lam [(1, i)] [(1, i)] := by
  rw [← wordAct_up (α := α) lam i] at hρ
  exact whisk_mem_ideal (x := []) (y := []) [] [(1, i)] hρ

/-- For `μ = λ + α i` with `μ_i < 0`, a curl on the left of a strand with fewer than `-μ_i` dots
vanishes. -/
theorem curlLeftDots_mem (lam : X) (i : I) (m : ℕ) (hm : (m : ℤ) < -h i (lam + α i)) :
    curlLeftDots k α lam i m ∈ clIdeal α h t lam [(1, i)] [(1, i)] := by
  induction m with
  | zero =>
    simpa [curlLeftDots, curlLeft] using sub_mem_clIdeal (t := t)
      (.curl_left_neg i (by omega)) (curlLeft_mem_cells (k := k) lam i) (zero_mem _)
  | succ m ih =>
    have e1 : curlLeftDots k α lam i m * layer k α lam [] (.dotE i) [] ∈
        clIdeal α h t lam [(1, i)] [(1, i)] :=
      mul_mem_ideal_of_mem_cells (ih (by omega)) (layer_mem_cells lam [] (.dotE i) [])
    have e2 := whisk_up_mem (sub_mem_clIdeal (k := k) (h := h) (t := t)
      (.ccw_neg (lam := lam + α i) i m (by omega)) (ccw_mem_cells _ i m) (zero_mem _))
    refine Set.mem_of_eq_of_mem ?_ (add_mem (curlLeftDots_succ (h := h) (t := t) lam i m)
      (add_mem e1 e2))
    rw [sub_zero]
    abel

/-- For `μ = λ + α i` with `μ_i ≤ 0`, the curl on the left of a strand with `-μ_i` dots is the
identity. -/
theorem curlLeftDots_sub_one_mem (lam : X) (i : I) (d : ℕ) (hd : h i (lam + α i) = -d) :
    curlLeftDots k α lam i d - 1 ∈ clIdeal α h t lam [(1, i)] [(1, i)] := by
  rcases d with _ | d
  · simpa [curlLeftDots, curlLeft] using sub_mem_clIdeal (t := t)
      (.curl_left_zero i (by omega)) (curlLeft_mem_cells (k := k) lam i) (one_mem_cells _ _)
  · have e1 : curlLeftDots k α lam i d * layer k α lam [] (.dotE i) [] ∈
        clIdeal α h t lam [(1, i)] [(1, i)] :=
      mul_mem_ideal_of_mem_cells (curlLeftDots_mem lam i d (by omega))
        (layer_mem_cells lam [] (.dotE i) [])
    have e2 := whisk_up_mem (sub_mem_clIdeal (k := k) (h := h) (t := t)
      (.ccw_zero (lam := lam + α i) i d (by omega)) (ccw_mem_cells _ i d) (one_mem_cells _ _))
    refine Set.mem_of_eq_of_mem ?_ (add_mem (curlLeftDots_succ (h := h) (t := t) lam i d)
      (add_mem e1 e2))
    rw [map_sub, map_one]
    abel

/-- For `λ_i > 0`, a curl on the right of a strand with fewer than `λ_i` dots vanishes. -/
theorem curlRightDots_mem (lam : X) (i : I) (m : ℕ) (hm : (m : ℤ) < h i lam) :
    curlRightDots k α lam i m ∈ clIdeal α h t lam [(1, i)] [(1, i)] := by
  induction m with
  | zero =>
    simpa [curlRightDots, curlRight] using sub_mem_clIdeal (t := t)
      (.curl_right_pos i (by omega)) (curlRight_mem_cells (k := k) lam i) (zero_mem _)
  | succ m ih =>
    have e1 : curlRightDots k α lam i m * layer k α lam [] (.dotE i) [] ∈
        clIdeal α h t lam [(1, i)] [(1, i)] :=
      mul_mem_ideal_of_mem_cells (ih (by omega)) (layer_mem_cells lam [] (.dotE i) [])
    have e2 : whisk k [(1, i)] [] (cw k α lam i m - 0) ∈ clIdeal α h t lam [(1, i)] [(1, i)] :=
      whisk_mem_ideal (x := []) (y := []) [(1, i)] [] (sub_mem_clIdeal
        (.cw_neg (lam := lam) i m (by omega)) (cw_mem_cells _ i m) (zero_mem _))
    refine Set.mem_of_eq_of_mem ?_ (add_mem (curlRightDots_succ (h := h) (t := t) lam i m)
      (sub_mem e1 e2))
    rw [sub_zero]
    abel

/-- For `λ_i ≥ 0`, the curl on the right of a strand with `λ_i` dots is minus the identity. -/
theorem curlRightDots_add_one_mem (lam : X) (i : I) (d : ℕ) (hd : h i lam = d) :
    curlRightDots k α lam i d + 1 ∈ clIdeal α h t lam [(1, i)] [(1, i)] := by
  rcases d with _ | d
  · simpa [curlRightDots, curlRight] using sub_mem_clIdeal (t := t) (.curl_right_zero i
      (by omega)) (curlRight_mem_cells (k := k) lam i) (neg_mem (one_mem_cells _ _))
  · have e1 : curlRightDots k α lam i d * layer k α lam [] (.dotE i) [] ∈
        clIdeal α h t lam [(1, i)] [(1, i)] :=
      mul_mem_ideal_of_mem_cells (curlRightDots_mem lam i d (by omega))
        (layer_mem_cells lam [] (.dotE i) [])
    have e2 : whisk k [(1, i)] [] (cw k α lam i d - 1) ∈ clIdeal α h t lam [(1, i)] [(1, i)] :=
      whisk_mem_ideal (x := []) (y := []) [(1, i)] [] (sub_mem_clIdeal
        (.cw_zero (lam := lam) i d (by omega)) (cw_mem_cells _ i d) (one_mem_cells _ _))
    refine Set.mem_of_eq_of_mem ?_ (add_mem (curlRightDots_succ (h := h) (t := t) lam i d)
      (sub_mem e1 e2))
    rw [map_sub, map_one]
    abel

/-- A closed-up cup may be drawn on either side of another. -/
theorem cups_exchange (lam : X) (i : I) {m n : PreCell k (Letter I) (Piece I × X)}
    (hm : m ∈ clCells k α lam [] [(1, i), (-1, i)])
    (hn : n ∈ clCells k α lam [] [(-1, i), (1, i)]) :
    n * whisk k [(-1, i), (1, i)] [] m - m * whisk k [] [(1, i), (-1, i)] n ∈
      clIdeal α h t lam [] [(-1, i), (1, i), (1, i), (-1, i)] := by
  have e := exchange_mem (h := h) (t := t) (x := []) (p := []) hm hn
  rw [whisk_nil, whisk_nil] at e
  exact e

/-- For `λ_i ≤ 0`, the cup `η` with `-λ_i` dots, followed by a sideways crossing, is the cup
`η'`. -/
theorem cupFE_crossFE (lam : X) (i : I) (d : ℕ) (hd : h i lam = -d) :
    layer k α lam [] (.cupFE i) [] * layer k α lam [(-1, i)] (.dotE i) [] ^ d *
        crossFE k α lam i i - layer k α lam [] (.cupEF i) [] ∈
      clIdeal α h t lam [] [(1, i), (-1, i)] := by
  have hEF : wordAct (act α) [(1, i), (-1, i)] lam = lam := by simp [wordAct, act]
  have e1 := cups_exchange (k := k) (α := α) (h := h) (t := t) lam i
    (layer_mem_cells lam [] (.cupEF i) [])
    (mul_mem_cells (layer_mem_cells lam [] (.cupFE i) [])
      (pow_mem_cells (layer_mem_cells lam [(-1, i)] (.dotE i) []) d))
  have e2 : _ ∈ clIdeal α h t lam [] [(1, i), (-1, i)] := mul_mem_ideal_of_mem_cells e1
    (mul_mem_cells (layer_mem_cells (k := k) (α := α) lam [(-1, i)] (.crossE i i) [(-1, i)])
      (layer_mem_cells lam [] (.capFE i) [(1, i), (-1, i)]))
  have e3 := whisk_mem_ideal (x := [(1, i)]) (y := [(1, i)]) (a := lam) [] [(-1, i)]
    (curlLeftDots_sub_one_mem (k := k) (α := α) (h := h) (t := t) _ i d
      (by simpa [wordAct, act] using hd))
  have e4 : _ ∈ clIdeal α h t lam [] [(1, i), (-1, i)] := mul_mem_ideal_of_mem_cells'
    (layer_mem_cells (k := k) (α := α) lam [] (.cupEF i) []) e3
  refine Set.mem_of_eq_of_mem ?_ (add_mem e2 e4)
  simp only [crossFE, curlLeftDots, map_sub, map_mul, map_one, map_pow, whisk_left_layer,
    whisk_right_layer rfl, whisk_right_layer hEF, List.append_nil, List.cons_append,
    List.nil_append]
  noncomm_ring

/-- For `λ_i ≥ 0`, the cup `η'` with `λ_i` dots, followed by a sideways crossing, is minus the cup
`η`. -/
theorem cupEF_crossEF (lam : X) (i : I) (d : ℕ) (hd : h i lam = d) :
    layer k α lam [] (.cupEF i) [] * layer k α lam [] (.dotE i) [(-1, i)] ^ d *
        crossEF k α lam i i + layer k α lam [] (.cupFE i) [] ∈
      clIdeal α h t lam [] [(-1, i), (1, i)] := by
  have hEF : wordAct (act α) [(1, i), (-1, i)] lam = lam := by simp [wordAct, act]
  have e1 := cups_exchange (h := h) (t := t) lam i
    (mul_mem_cells (layer_mem_cells (k := k) (α := α) lam [] (.cupEF i) [])
      (pow_mem_cells (layer_mem_cells lam [] (.dotE i) [(-1, i)]) d))
    (layer_mem_cells lam [] (.cupFE i) [])
  have e2 : _ ∈ clIdeal α h t lam [] [(-1, i), (1, i)] := mul_mem_ideal_of_mem_cells e1
    (mul_mem_cells (layer_mem_cells (k := k) (α := α) lam [(-1, i)] (.crossE i i) [(-1, i)])
      (layer_mem_cells lam [(-1, i), (1, i)] (.capEF i) []))
  have e3 := whisk_mem_ideal (x := [(1, i)]) (y := [(1, i)]) (a := lam) [(-1, i)] []
    (curlRightDots_add_one_mem (k := k) (α := α) (h := h) (t := t) _ i d hd)
  have e4 : _ ∈ clIdeal α h t lam [] [(-1, i), (1, i)] := mul_mem_ideal_of_mem_cells'
    (layer_mem_cells (k := k) (α := α) lam [] (.cupFE i) []) e3
  refine Set.mem_of_eq_of_mem ?_ (sub_mem e4 e2)
  simp only [crossEF, curlRightDots, map_add, map_mul, map_one, map_pow, whisk_left_layer,
    whisk_right_layer hEF, List.append_nil, List.cons_append, List.nil_append, wordAct_nil]
  noncomm_ring

/-- A combination of diagrams from `E_i` to itself vanishes when it does with a cup `η`
beneath. -/
theorem mem_of_cupFE_mul {lam : X} {i : I} {Z : PreCell k (Letter I) (Piece I × X)}
    (hZ : Z ∈ clCells k α lam [(1, i)] [(1, i)])
    (h0 : layer k α lam [] (.cupFE i) [] * whisk k [(-1, i)] [] Z ∈
      clIdeal α h t lam [] [(-1, i), (1, i)]) : Z ∈ clIdeal α h t lam [(1, i)] [(1, i)] := by
  have e1 := whisk_mem_ideal (x := []) (y := [(-1, i), (1, i)]) (a := lam) [(1, i)] [] h0
  have e2 : _ ∈ clIdeal α h t lam [(1, i)] [(1, i)] := mul_mem_ideal_of_mem_cells e1
    (layer_mem_cells (k := k) (α := α) lam [] (.capEF i) [(1, i)])
  have e3 : _ ∈ clIdeal α h t lam [(1, i)] [(1, i)] := mul_mem_ideal_of_mem_cells'
    (layer_mem_cells (k := k) (α := α) lam [(1, i)] (.cupFE i) [])
    (slide_left (h := h) (t := t) hZ (.capEF i))
  have e4 : _ ∈ clIdeal α h t lam [(1, i)] [(1, i)] := mul_mem_ideal_of_mem_cells
    (sub_mem_clIdeal (.zigzagE i) (mul_mem_cells (layer_mem_cells lam [(1, i)] (.cupFE i) [])
      (layer_mem_cells lam [] (.capEF i) [(1, i)])) (one_mem_cells _ _)) hZ
  refine Set.mem_of_eq_of_mem ?_ (sub_mem (add_mem e2 e3) e4)
  simp only [map_mul, whisk_whisk, whisk_left_layer, Piece.dom, Piece.cod, whisk_nil,
    List.append_nil, List.cons_append, List.nil_append]
  noncomm_ring

/-- A combination of diagrams from `E_i` to itself vanishes when it does with a cup `η'`
beneath. -/
theorem mem_of_cupEF_mul {lam : X} {i : I} {Z : PreCell k (Letter I) (Piece I × X)}
    (hZ : Z ∈ clCells k α lam [(1, i)] [(1, i)])
    (h0 : layer k α (lam + α i) [] (.cupEF i) [] * whisk k [] [(-1, i)] Z ∈
      clIdeal α h t (lam + α i) [] [(1, i), (-1, i)]) :
    Z ∈ clIdeal α h t lam [(1, i)] [(1, i)] := by
  rw [← wordAct_up (α := α) lam i] at h0
  have e1 := whisk_mem_ideal (x := []) (y := [(1, i), (-1, i)]) (a := lam) [] [(1, i)] h0
  have e2 : _ ∈ clIdeal α h t lam [(1, i)] [(1, i)] := mul_mem_ideal_of_mem_cells e1
    (layer_mem_cells (k := k) (α := α) lam [(1, i)] (.capFE i) [])
  have e3 : _ ∈ clIdeal α h t lam [(1, i)] [(1, i)] := mul_mem_ideal_of_mem_cells'
    (layer_mem_cells (k := k) (α := α) lam [] (.cupEF i) [(1, i)])
    (slide_right (h := h) (t := t) hZ (.capFE i) (by simp [wordAct, act, Piece.dom]))
  have e4 : _ ∈ clIdeal α h t lam [(1, i)] [(1, i)] := mul_mem_ideal_of_mem_cells
    (sub_mem_clIdeal (.zagzigE i) (mul_mem_cells (layer_mem_cells lam [] (.cupEF i) [(1, i)])
      (layer_mem_cells lam [(1, i)] (.capFE i) [])) (one_mem_cells _ _)) hZ
  refine Set.mem_of_eq_of_mem ?_ (sub_mem (sub_mem e2 e3) e4)
  simp only [map_mul, whisk_whisk, whisk_right_layer rfl, Piece.dom, Piece.cod, whisk_nil,
    List.append_nil, List.cons_append, List.nil_append]
  noncomm_ring

/-- The coefficients of the inverse of a series of closed diagrams are closed diagrams. -/
theorem inverseCoeff_mem_cells {lam : X} {q : ℕ → PreCell k (Letter I) (Piece I × X)}
    (hq : ∀ b, q b ∈ clCells k α lam [] []) (n : ℕ) : inverseCoeff q n ∈ clCells k α lam [] [] := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [KLGraded.inverseCoeff_zero]
      exact one_mem_cells _ _
    · rw [KLGraded.inverseCoeff_succ]
      exact neg_mem (Submodule.sum_mem _ fun a ha =>
        mul_mem_cells (hq _) (ih a (Finset.mem_range.1 ha)))

/-- The clockwise bubble of a given degree is a combination of diagrams. -/
theorem cwDeg_mem_cells (lam : X) (i : I) (n : ℕ) :
    cwDeg k α h lam i n ∈ clCells k α lam [] [] := by
  rw [cwDeg]
  split_ifs
  · exact cw_mem_cells _ _ _
  · exact inverseCoeff_mem_cells (fun _ => ccw_mem_cells _ _ _) _

/-- The counterclockwise bubble of a given degree is a combination of diagrams. -/
theorem ccwDeg_mem_cells (lam : X) (i : I) (n : ℕ) :
    ccwDeg k α h lam i n ∈ clCells k α lam [] [] := by
  rw [ccwDeg]
  split_ifs
  · exact ccw_mem_cells _ _ _
  · exact inverseCoeff_mem_cells (fun _ => cw_mem_cells _ _ _) _

/-- The sideways crossing from `E_i F_i` to `F_i E_i` is a diagram. -/
theorem crossEF_mem_cells (lam : X) (i : I) :
    crossEF k α lam i i ∈ clCells k α lam [(1, i), (-1, i)] [(-1, i), (1, i)] :=
  mul_mem_cells (mul_mem_cells (layer_mem_cells lam [] (.cupFE i) [(1, i), (-1, i)])
    (layer_mem_cells lam [(-1, i)] (.crossE i i) [(-1, i)]))
    (layer_mem_cells lam [(-1, i), (1, i)] (.capEF i) [])

/-- The sideways crossing from `F_i E_i` to `E_i F_i` is a diagram. -/
theorem crossFE_mem_cells (lam : X) (i : I) :
    crossFE k α lam i i ∈ clCells k α lam [(-1, i), (1, i)] [(1, i), (-1, i)] :=
  mul_mem_cells (mul_mem_cells (layer_mem_cells lam [(-1, i), (1, i)] (.cupEF i) [])
    (layer_mem_cells lam [(-1, i)] (.crossE i i) [(-1, i)]))
    (layer_mem_cells lam [] (.capFE i) [(1, i), (-1, i)])

/-- For `λ_i ≤ 0`, the cup `η'` followed by a sideways crossing is a sum of cups `η` with dots and
clockwise bubbles. -/
theorem cupEF_crossEF_add_mem (lam : X) (i : I) (d : ℕ) (hd : h i lam = -d) :
    layer k α lam [] (.cupEF i) [] * crossEF k α lam i i +
        ∑ f ∈ dotSplits d, cwDeg k α h lam i f.2 * layer k α lam [] (.cupFE i) [] *
          layer k α lam [(-1, i)] (.dotE i) [] ^ f.1 ∈
      clIdeal α h t lam [] [(-1, i), (1, i)] := by
  have hw (m : ℕ) (hm : m ≤ d) : cwDeg k α h lam i m =
      inverseCoeff (fun b => ccw k α lam i (-h i lam - 1 + b).toNat) m := if_neg (by omega)
  have e0 := dots_mul_sum (layer k α lam [] (.cupFE i) []) (layer k α lam [(-1, i)] (.dotE i) [])
    (layer k α lam [] (.capFE i) []) d (cwDeg k α h lam i)
    (by rw [hw 0 (by omega), KLGraded.inverseCoeff_zero]) fun m hm => by
      rw [hw (m + 1) hm, KLGraded.inverseCoeff_succ]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun a ha => ?_)
      have ha' := Finset.mem_range.1 ha
      rw [hw a (by omega), ccw, show (-h i lam - 1 + (m + 1 - a : ℕ)).toNat = d + (m - a) by omega]
  have cx := layer_mem_cells (k := k) (α := α) lam [(-1, i)] (.dotE i) []
  have cn := layer_mem_cells (k := k) (α := α) lam [] (.cupFE i) []
  have ce := layer_mem_cells (k := k) (α := α) lam [] (.capFE i) []
  have e1 : _ ∈ clIdeal α h t lam [] [(-1, i), (1, i)] := mul_mem_ideal_of_mem_cells'
    (mul_mem_cells cn (pow_mem_cells cx d)) (sub_mem_clIdeal (.idFE i) (one_mem_cells _ _)
      (add_mem (neg_mem (mul_mem_cells (crossFE_mem_cells lam i) (crossEF_mem_cells lam i)))
        (Submodule.sum_mem _ fun f _ => Submodule.sum_mem _ fun g _ => mul_mem_cells (mul_mem_cells
          (mul_mem_cells (mul_mem_cells (pow_mem_cells cx _) ce) (cwDeg_mem_cells _ _ _)) cn)
          (pow_mem_cells cx _))))
  have e2 := mul_mem_ideal_of_mem_cells
    (cupFE_crossFE (k := k) (α := α) (h := h) (t := t) lam i d hd) (crossEF_mem_cells lam i)
  refine Set.mem_of_eq_of_mem ?_ (sub_mem e1 e2)
  rw [hd, neg_neg, mul_sub, mul_add, e0]
  noncomm_ring

/-- For `λ_i ≥ 0`, the cup `η` followed by a sideways crossing is a sum of cups `η'` with dots and
counterclockwise bubbles. -/
theorem cupFE_crossFE_sub_mem (lam : X) (i : I) (d : ℕ) (hd : h i lam = d) :
    layer k α lam [] (.cupFE i) [] * crossFE k α lam i i -
        ∑ f ∈ dotSplits d, ccwDeg k α h lam i f.2 * layer k α lam [] (.cupEF i) [] *
          layer k α lam [] (.dotE i) [(-1, i)] ^ f.1 ∈
      clIdeal α h t lam [] [(1, i), (-1, i)] := by
  have hw (m : ℕ) (hm : m ≤ d) : ccwDeg k α h lam i m =
      inverseCoeff (fun a => cw k α lam i (h i lam - 1 + a).toNat) m := if_neg (by omega)
  have e0 := dots_mul_sum (layer k α lam [] (.cupEF i) []) (layer k α lam [] (.dotE i) [(-1, i)])
    (layer k α lam [] (.capEF i) []) d (ccwDeg k α h lam i)
    (by rw [hw 0 (by omega), KLGraded.inverseCoeff_zero]) fun m hm => by
      rw [hw (m + 1) hm, KLGraded.inverseCoeff_succ]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun a ha => ?_)
      have ha' := Finset.mem_range.1 ha
      rw [hw a (by omega), cw, show (h i lam - 1 + (m + 1 - a : ℕ)).toNat = d + (m - a) by omega]
  have cx := layer_mem_cells (k := k) (α := α) lam [] (.dotE i) [(-1, i)]
  have cn := layer_mem_cells (k := k) (α := α) lam [] (.cupEF i) []
  have ce := layer_mem_cells (k := k) (α := α) lam [] (.capEF i) []
  have e1 : _ ∈ clIdeal α h t lam [] [(1, i), (-1, i)] := mul_mem_ideal_of_mem_cells'
    (mul_mem_cells cn (pow_mem_cells cx d)) (sub_mem_clIdeal (.idEF i) (one_mem_cells _ _)
      (add_mem (neg_mem (mul_mem_cells (crossEF_mem_cells lam i) (crossFE_mem_cells lam i)))
        (Submodule.sum_mem _ fun f _ => Submodule.sum_mem _ fun g _ => mul_mem_cells (mul_mem_cells
          (mul_mem_cells (mul_mem_cells (pow_mem_cells cx _) ce) (ccwDeg_mem_cells _ _ _)) cn)
          (pow_mem_cells cx _))))
  have e2 := mul_mem_ideal_of_mem_cells
    (cupEF_crossEF (k := k) (α := α) (h := h) (t := t) lam i d hd) (crossFE_mem_cells lam i)
  refine Set.mem_of_eq_of_mem ?_ (sub_mem e2 e1)
  rw [hd, mul_sub, mul_add, e0]
  noncomm_ring

/-- A closed diagram passes from below a combination of diagrams to the right of its upper end. -/
theorem closed_slide_right {lam : X} {y : List (Letter I)}
    {w n : PreCell k (Letter I) (Piece I × X)} (hw : w ∈ clCells k α lam [] [])
    (hn : n ∈ clCells k α lam [] y) :
    n * whisk k y [] w - w * n ∈ clIdeal α h t lam [] y := by
  have e := exchange_mem (h := h) (t := t) (x := []) (y := []) (p := []) (q := y) hw hn
  rw [whisk_nil, whisk_nil, List.append_nil, List.append_nil] at e
  exact e

/-- A closed diagram passes from below a combination of diagrams to the left of its upper end. -/
theorem closed_slide_left {lam : X} {y : List (Letter I)}
    {w n : PreCell k (Letter I) (Piece I × X)} (hw : w ∈ clCells k α lam [] [])
    (hn : n ∈ clCells k α lam [] y) :
    w * n - n * whisk k [] y w ∈ clIdeal α h t lam [] y := by
  have e := exchange_mem (h := h) (t := t) (x := []) (y := y) (p := []) (q := []) hn hw
  rw [whisk_nil, whisk_nil] at e
  exact e

/-- The curl on the right of a strand, for all weights: the curls with several terms follow from
the relations. -/
theorem curlRight_add_mem (lam : X) (i : I) :
    curlRight k α lam i + ∑ f ∈ dotSplits (-h i lam), layer k α lam [] (.dotE i) [] ^ f.1 *
      whisk k [(1, i)] [] (cwDeg k α h lam i f.2) ∈ clIdeal α h t lam [(1, i)] [(1, i)] := by
  rcases lt_or_ge 0 (h i lam) with hi | hi
  · rw [dotSplits, if_neg (by omega), Finset.sum_empty, add_zero, ← sub_zero (curlRight k α lam i)]
    exact sub_mem_clIdeal (.curl_right_pos i hi) (curlRight_mem_cells lam i) (zero_mem _)
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, h i lam = -d := ⟨(-h i lam).toNat, by omega⟩
    have cx := layer_mem_cells (k := k) (α := α) lam [(-1, i)] (.dotE i) []
    have cn := layer_mem_cells (k := k) (α := α) lam [] (.cupFE i) []
    refine mem_of_cupFE_mul (add_mem (curlRight_mem_cells lam i) (Submodule.sum_mem _ fun f _ =>
      mul_mem_cells (pow_mem_cells (layer_mem_cells lam [] (.dotE i) []) _)
        (whisk_mem_cells (x := []) (y := []) [(1, i)] [] (cwDeg_mem_cells _ _ _)))) ?_
    have e1 : _ ∈ clIdeal α h t lam [] [(-1, i), (1, i)] := mul_mem_ideal_of_mem_cells
      (cups_exchange (h := h) (t := t) lam i (layer_mem_cells lam [] (.cupEF i) []) cn)
      (mul_mem_cells (layer_mem_cells lam [(-1, i)] (.crossE i i) [(-1, i)])
        (layer_mem_cells lam [(-1, i), (1, i)] (.capEF i) []))
    have e2 := Submodule.sum_mem (clIdeal α h t lam [] [(-1, i), (1, i)]) (t := dotSplits d)
      fun f _ => closed_slide_right (cwDeg_mem_cells (k := k) (α := α) (h := h) lam i f.2)
        (mul_mem_cells cn (pow_mem_cells cx f.1))
    refine Set.mem_of_eq_of_mem ?_ (add_mem (add_mem e1 e2)
      (cupEF_crossEF_add_mem (k := k) (α := α) (h := h) (t := t) lam i d hd))
    have hEF : wordAct (act α) [(1, i), (-1, i)] lam = lam := by simp [wordAct, act]
    rw [hd, neg_neg]
    simp only [curlRight, crossEF, map_add, map_sum, map_mul, map_pow, whisk_whisk, mul_add,
      whisk_left_layer, whisk_right_layer hEF, Finset.mul_sum, Finset.sum_sub_distrib, sub_mul,
      mul_assoc, List.append_nil, List.cons_append, List.nil_append]
    abel

/-- The curl on the left of a strand, for all weights: the curls with several terms follow from the
relations. -/
theorem curlLeft_sub_mem (lam : X) (i : I) :
    curlLeft k α lam i - ∑ g ∈ dotSplits (h i (lam + α i)),
      whisk k [] [(1, i)] (ccwDeg k α h (lam + α i) i g.2) * layer k α lam [] (.dotE i) [] ^ g.1 ∈
        clIdeal α h t lam [(1, i)] [(1, i)] := by
  rcases lt_or_ge (h i (lam + α i)) 0 with hi | hi
  · rw [dotSplits, if_neg (by omega), Finset.sum_empty]
    exact sub_mem_clIdeal (.curl_left_neg i hi) (curlLeft_mem_cells lam i) (zero_mem _)
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, h i (lam + α i) = d := ⟨(h i (lam + α i)).toNat, by omega⟩
    have hF : wordAct (act α) [(-1, i)] (lam + α i) = lam := by simp [wordAct, act]
    have hEF : wordAct (act α) [(1, i), (-1, i)] (lam + α i) = lam + α i := by simp [wordAct, act]
    have cw (n : ℕ) : whisk k [] [(1, i)] (ccwDeg k α h (lam + α i) i n) ∈
        clCells k α lam [(1, i)] [(1, i)] := by
      have e := ccwDeg_mem_cells (k := k) (α := α) (h := h) (lam + α i) i n
      rw [clCells, ← wordAct_up (α := α) lam i] at e
      rw [← wordAct_up (α := α) lam i]
      exact whisk_mem_cells (x := []) (y := []) [] [(1, i)] e
    have cx := layer_mem_cells (k := k) (α := α) (lam + α i) [] (.dotE i) [(-1, i)]
    have cn := layer_mem_cells (k := k) (α := α) (lam + α i) [] (.cupEF i) []
    refine mem_of_cupEF_mul (sub_mem (curlLeft_mem_cells lam i) (Submodule.sum_mem _ fun f _ =>
      mul_mem_cells (cw _) (pow_mem_cells (layer_mem_cells lam [] (.dotE i) []) _))) ?_
    have e1 : _ ∈ clIdeal α h t (lam + α i) [] [(1, i), (-1, i)] := mul_mem_ideal_of_mem_cells
      (cups_exchange (h := h) (t := t) (lam + α i) i cn
        (layer_mem_cells (k := k) (α := α) (lam + α i) [] (.cupFE i) []))
      (mul_mem_cells (layer_mem_cells (lam + α i) [(-1, i)] (.crossE i i) [(-1, i)])
        (layer_mem_cells (lam + α i) [] (.capFE i) [(1, i), (-1, i)]))
    have e2 := Submodule.sum_mem (clIdeal α h t (lam + α i) [] [(1, i), (-1, i)])
      (t := dotSplits d) fun f _ => mul_mem_ideal_of_mem_cells (closed_slide_left
        (ccwDeg_mem_cells (k := k) (α := α) (h := h) (lam + α i) i f.2) cn) (pow_mem_cells cx f.1)
    refine Set.mem_of_eq_of_mem ?_ (sub_mem (add_mem (cupFE_crossFE_sub_mem (k := k) (α := α)
      (h := h) (t := t) (lam + α i) i d hd) e2) e1)
    rw [hd]
    simp only [curlLeft, crossFE, map_sub, map_sum, map_mul, map_pow, whisk_whisk, mul_sub,
      whisk_left_layer, whisk_right_layer hF, whisk_right_layer hEF, Finset.mul_sum,
      Finset.sum_sub_distrib, sub_mul, mul_assoc, List.append_nil, List.cons_append,
      List.nil_append]
    abel

end FoamCat.CautisLauda
