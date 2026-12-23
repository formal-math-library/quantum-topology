import Canon.Graph.TuttePlane
import Canon.Lemmas.Complexity.NumberField.CoordinateMap
import Canon.Lemmas.Complexity.NumberField.InterpolationValue
import Canon.Lemmas.Complexity.NumberField.Write
import Canon.Lemmas.Complexity.QueryReducibleList
import Canon.Lemmas.Graph.Classed.GoodMove
import Canon.Lemmas.Graph.Classed.Models
import Canon.Lemmas.Graph.Classed.Questions
import Canon.Lemmas.Graph.Classed.Read
import Canon.Lemmas.Graph.Classed.Scale
import Canon.Lemmas.Graph.Classed.StretchPolynomial
import Canon.Lemmas.Graph.Classed.ThickenPolynomial
import Canon.Lemmas.Graph.Classed.TutteSum
import Canon.Lemmas.Graph.EdgeListRead
import Canon.Lemmas.Graph.TutteCoordinateSize
import Canon.Lemmas.JonesCounting.QueryReducible

/-!
# From a point of a hyperbola of the Tutte plane to fixed weights of the classes of edges

Let `(a, b)` be a point of a field `K` with a finite basis over `ℚ`, off the hyperbola
`(a - 1) * (b - 1) = 1` and not special. This file carries a reduction by questions about a
sum over the sets of edges of multigraphs with classes of edges, each class with a fixed
nonzero weight, to a reduction by questions about the value at `(a, b)` of the Tutte polynomial
of multigraphs: every edge of class `c` is replaced by `j c + 1` parallel edges, or by a path
of `j c + 1` edges, after which all edges are replaced uniformly so as to reach a point of the
hyperbola whose coordinate is no root of unity (`Graph.exists_moveWeight_good`); the values at
`(a, b)` of the Tutte polynomials of these graphs, `j` on a grid, are up to known factors the
values of one polynomial in the weights of the classes on a grid of powers
(`Graph.Classed.exists_mvPolynomial_thicken`, `Graph.Classed.exists_mvPolynomial_stretch`), and
the value of that polynomial at the given weights is found by interpolation
(`Complexity.exists_fieldPolyTime_eval_of_mvPolynomial`).

* `Graph.queryReducible_tutte_of_tutteSum`: questions about a factor, computed in polynomial
  time, times the Tutte sum at `(a, b)` with the weights `(ρ c, 1)` of the classes.
* `Graph.queryReducible_tutte_of_pottsConn`, `Graph.queryReducible_tutte_of_pottsForest`:
  questions about the cluster sum of the classes, normalised by the components (for `b ≠ 1`)
  or by the nullity (for `a ≠ 1`).
* `Graph.queryReducible_tutte_of_ringHom`: the point and the values may lie in a larger field.

The instances are restricted by a property kept by the two steps `Graph.Classed.double` and
`Graph.Classed.subdivide`, such as planarity.
-/

namespace Graph

open Complexity Computability MvPolynomial PCode

attribute [local instance] Complexity.instPCodeMachineLetter

variable {K : Type} [Field K] [Algebra ℚ K] {m : ℕ} {r : ℕ} {g : List Bool → ℕ}

/-- The size of a word over the machine alphabet is twice its length. -/
theorem size_machineWord (u : List Γ') : size u = 2 * u.length := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [size_cons, ih, List.length_cons]
    change 1 + 2 * u.length + 1 = _
    omega

omit [Algebra ℚ K] in
/-- The powers of a nonzero element of a field that is no root of unity are pairwise
different. -/
theorem pow_injective_of_not_isOfFinOrder {Y : K} (h0 : Y ≠ 0) (h : ¬ IsOfFinOrder Y)
    (j k : ℕ) (e : Y ^ j = Y ^ k) : j = k := by
  have key : ∀ j k : ℕ, j ≤ k → Y ^ j = Y ^ k → j = k := by
    intro j k hjk e
    by_contra hne
    refine h (isOfFinOrder_iff_pow_eq_one.2 ⟨k - j, by omega, ?_⟩)
    have h₁ : Y ^ j * Y ^ (k - j) = Y ^ j * 1 := by
      rw [← pow_add, mul_one, Nat.add_sub_cancel' hjk]
      exact e.symm
    exact mul_left_cancel₀ (pow_ne_zero j h0) h₁
  rcases le_total j k with hjk | hjk
  · exact key j k hjk e
  · exact (key k j hjk e.symm).symm

namespace Classed

/-- A property of multigraphs with classes that is kept by each of a family of steps is kept
when the steps are iterated along a list of places. -/
theorem foldl_iterate_induction {P : Classed r → Prop} {op : ℕ → Classed r → Classed r}
    (hop : ∀ (G : Classed r) (i : ℕ), P G → P (op i G)) (e : ℕ → ℕ) (l : List ℕ)
    (G : Classed r) (h : P G) : P (l.foldl (fun H i => (op i)^[e i] H) G) := by
  induction l generalizing G with
  | nil => exact h
  | cons i l ih =>
    rw [List.foldl_cons]
    refine ih _ ?_
    generalize e i = k
    induction k with
    | zero => exact h
    | succ k ihk =>
      rw [Function.iterate_succ_apply']
      exact hop _ i ihk

variable {P : (Σ n : ℕ, List (Sym2 (Fin n))) → Prop}

/-- A property of instances that is kept when an edge is doubled is kept when every edge is
replaced by parallel edges. -/
theorem toSym_thicken_of (hP₁ : ∀ (G : Classed r) (i : ℕ), P G.toSym → P (G.double i).toSym)
    (k : Fin r → ℕ) (G : Classed r) (h : P G.toSym) : P (G.thicken k).toSym :=
  foldl_iterate_induction (P := fun G => P G.toSym) hP₁ _ _ G h

/-- A property of instances that is kept when an edge is cut in two is kept when every edge is
replaced by a path. -/
theorem toSym_stretch_of (hP₂ : ∀ (G : Classed r) (i : ℕ), P G.toSym → P (G.subdivide i).toSym)
    (k : Fin r → ℕ) (G : Classed r) (h : P G.toSym) : P (G.stretch k).toSym :=
  foldl_iterate_induction (P := fun G => P G.toSym) hP₂ _ _ G h

/-- A property of instances that is kept by the two steps is kept by a list of uniform
moves. -/
theorem toSym_move_of (hP₁ : ∀ (G : Classed r) (i : ℕ), P G.toSym → P (G.double i).toSym)
    (hP₂ : ∀ (G : Classed r) (i : ℕ), P G.toSym → P (G.subdivide i).toSym)
    (L : List (Bool × ℕ)) (G : Classed r) (h : P G.toSym) : P (G.move L).toSym := by
  induction L generalizing G with
  | nil => exact h
  | cons op L ih =>
    rw [move, List.foldl_cons]
    refine ih _ ?_
    split_ifs
    · exact toSym_stretch_of hP₂ _ G h
    · exact toSym_thicken_of hP₁ _ G h

end Classed

/-- The edge-list codes, their bits written as letters of the machine alphabet, determine the
instances. -/
theorem injective_map_bit_edgeListCode :
    Function.Injective fun G : Σ n : ℕ, List (Sym2 (Fin n)) => (edgeListCode G).map Γ'.bit :=
  fun _ _ h => injective_edgeListCode
    (List.map_injective_iff.2 (fun b b' hb => by injection hb) h)

/-- **Interpolation along a family of questions.** Let `f` be a function of multigraphs with
classes, and let `op j` send a multigraph with classes to another one, for every `j` on the grid
of the points with coordinates at most the number of edges, such that the edge-list codes of the
graphs `op j G` are written in polynomial time from the word of `G`. Suppose that for every `G`
some polynomial `p`, of degree at most the number of edges in each variable, gives the value at
`(a, b)` of the Tutte polynomial of `op j G` as `F` to the power of the sum over the edges of
`j c + 1`, `c` the class of the edge, times the value of `p` at `(Y ^ j c)`, and gives `f G` as
a factor `s`, computed in polynomial time from the word of `G`, times its value at a fixed
point `τ`; here `F ≠ 0` and the powers of `Y` are pairwise different. Then a function computed
by questions about `f`, on the instances with a property `P` kept by the `op j`, is computed by
questions about the value at `(a, b)` of the Tutte polynomial of multigraphs with the property
`P`. -/
theorem queryReducible_tutte_of_grid (β : Module.Basis (Fin m) ℚ K) (a b : K)
    (P : (Σ n : ℕ, List (Sym2 (Fin n))) → Prop) {f : Classed r → K}
    (h : QueryReducible g (fun G : {G : Classed r // P G.toSym} => G.1.code) (coordinateCode β)
      fun G => f G.1)
    {s : List Γ' → K} (hs : FieldPolyTime β s) {Y : K} (hY : ∀ j k : ℕ, Y ^ j = Y ^ k → j = k)
    (τ : Fin r → K) {F : K} (hF : F ≠ 0) (op : (Fin r → ℕ) → Classed r → Classed r)
    (hop : ∀ (G : Classed r) (j : Fin r → ℕ), P G.toSym → P (op j G).toSym)
    {S : List Γ' → List (List Γ')} (hS : PolyTime S)
    (hS' : ∀ G : Classed r, S G.code = (gridPoints fun _ : Fin r => G.2.length).map fun j =>
      (edgeListCode (op j G).toSym).map Γ'.bit)
    (hp : ∀ G : Classed r, ∃ p : MvPolynomial (Fin r) K, (∀ c, p.degreeOf c ≤ G.2.length) ∧
      (∀ j : Fin r → ℕ, aeval ![a, b] (Code.toGraph (op j G).edges).tuttePolynomialB =
        F ^ ((List.range G.2.length).map fun i => G.weight (fun c => j c + 1) i).sum *
          MvPolynomial.eval (fun c => Y ^ j c) p) ∧
      s G.code * MvPolynomial.eval τ p = f G) :
    QueryReducible g
      (fun G : {G : Σ n : ℕ, List (Sym2 (Fin n)) // P G} => (edgeListCode G.1).map Γ'.bit)
      (coordinateCode β)
      fun G => aeval ![a, b] (Code.toGraph (G.1.2.map fun e => (e.inf, e.sup))).tuttePolynomialB := by
  obtain ⟨D, hD, hD'⟩ := Classed.exists_polyTime_length r
  obtain ⟨cF, hcF, hcF'⟩ := Classed.exists_fieldPolyTime_pow_sum_weight (r := r) β F⁻¹
  obtain ⟨I, hI, hI'⟩ := exists_fieldPolyTime_eval_of_mvPolynomial β (RingHom.id K) β
    (Y := fun _ : Fin r => Y) (fun _ => hY) τ (D := fun _ => D) (fun _ => hD)
    (c := fun x k => cF (x, k)) hcF
  obtain ⟨B, hB⟩ := exists_polynomial_length_coordinateCode_tutte_le β a b
  obtain ⟨qs, hqs⟩ := hS.size_le
  have hC : PolyTime fun y : List Γ' × List (List Γ') => coordinateCode β (s y.1 * I y) :=
    ((hs.comp PolyTime.fst').mul hI).coordinateCode
  refine h.transfer_list hS hC (B.comp (qs.comp (Polynomial.C 2 * Polynomial.X))) ?_ ?_ ?_
  · -- the questions are codes of instances with the property
    rintro ⟨G, hG⟩ q hq
    rw [hS'] at hq
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hq
    exact ⟨⟨(op j G).toSym, hop G j hG⟩, rfl⟩
  · -- the answers are short
    rintro ⟨G, hG⟩ a' ha'
    refine (hB a'.1).trans ?_
    rw [Polynomial.eval_comp]
    refine Polynomial.eval_mono_nat B ?_
    have h₁ := hqs G.code
    have h₂ : size ((edgeListCode a'.1).map Γ'.bit) ≤ size (S G.code) := size_le_of_mem ha'
    rw [size_machineWord] at h₁ h₂
    rw [List.length_map] at h₂
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change (edgeListCode a'.1).length ≤ Polynomial.eval (2 * G.code.length) qs
    omega
  · -- the value of the polynomial at `τ`, from the answers along the grid
    rintro ⟨G, hG⟩ l hl
    obtain ⟨p, hdeg, hval, hτ⟩ := hp G
    have hl₁ : l.map Subtype.val = (gridPoints fun _ : Fin r => G.2.length).map fun j =>
        (op j G).toSym := by
      refine List.map_injective_iff.2 injective_map_bit_edgeListCode ?_
      rw [List.map_map, List.map_map]
      exact hl.trans (hS' G)
    have hl₂ : (l.map fun G' : {G : Σ n : ℕ, List (Sym2 (Fin n)) // P G} => coordinateCode β
        (aeval ![a, b] (Code.toGraph (G'.1.2.map fun e => (e.inf, e.sup))).tuttePolynomialB)) =
        (gridPoints fun _ : Fin r => D G.code).map fun k => coordinateCode β
          (aeval ![a, b] (Code.toGraph (op k G).edges).tuttePolynomialB) := by
      have e : (l.map fun G' : {G : Σ n : ℕ, List (Sym2 (Fin n)) // P G} => coordinateCode β
          (aeval ![a, b] (Code.toGraph (G'.1.2.map fun e => (e.inf, e.sup))).tuttePolynomialB)) =
          (l.map Subtype.val).map fun G' : Σ n : ℕ, List (Sym2 (Fin n)) => coordinateCode β
            (aeval ![a, b] (Code.toGraph (G'.2.map fun e => (e.inf, e.sup))).tuttePolynomialB) := by
        rw [List.map_map]
        rfl
      rw [e, hl₁, List.map_map, hD' G]
      refine List.map_congr_left fun k _ => ?_
      change coordinateCode β (aeval ![a, b]
        (Code.toGraph ((op k G).toSym.2.map fun e => (e.inf, e.sup))).tuttePolynomialB) = _
      rw [Classed.tuttePolynomialB_toSym]
    change coordinateCode β (s G.code * I (G.code, _)) = coordinateCode β (f G)
    rw [hl₂, hI' G.code (fun k => aeval ![a, b] (Code.toGraph (op k G).edges).tuttePolynomialB) p
      (fun c => (hdeg c).trans (hD' G).ge) ?_, hτ]
    intro k hk
    have hk' : ∀ c, k c ≤ G.2.length := fun c => (hk c).trans (hD' G).le
    rw [RingHom.id_apply, RingHom.id_apply, hcF' G k hk', hval k, inv_pow,
      inv_mul_cancel_left₀ (pow_ne_zero _ hF)]

/-- **From the Tutte sum with weights of the classes to the Tutte polynomial.** Let `(a, b)` be
a point of a field `K` with a finite basis over `ℚ`, off the hyperbola
`(a - 1) * (b - 1) = 1` and not special, `ρ` nonzero weights of the classes, `s` a factor
computed in polynomial time from the word of a multigraph with classes, and `P` a property of
instances that is kept when an edge is doubled and when an edge is cut in two. If `g` is
computed by questions about `s` times the Tutte sum at `(a, b)` with the weights `(ρ c, 1)`, of
multigraphs with classes with the property `P`, then `g` is computed by questions about the
value at `(a, b)` of the Tutte polynomial of multigraphs with the property `P`. -/
theorem queryReducible_tutte_of_tutteSum (β : Module.Basis (Fin m) ℚ K) (ι : K →+* ℂ) (a b : K)
    (hq : (a - 1) * (b - 1) ≠ 1) (hs : (ι a, ι b) ∉ tutteSpecialPoints) (ρ : Fin r → K)
    (hρ : ∀ c, ρ c ≠ 0) {s : List Γ' → K} (hsc : FieldPolyTime β s)
    (P : (Σ n : ℕ, List (Sym2 (Fin n))) → Prop)
    (hP₁ : ∀ (G : Classed r) (i : ℕ), P G.toSym → P (G.double i).toSym)
    (hP₂ : ∀ (G : Classed r) (i : ℕ), P G.toSym → P (G.subdivide i).toSym)
    (h : QueryReducible g (fun G : {G : Classed r // P G.toSym} => G.1.code) (coordinateCode β)
      fun G => s G.1.code * tutteSum a b G.1.edges (G.1.weight fun c => (ρ c, 1))) :
    QueryReducible g
      (fun G : {G : Σ n : ℕ, List (Sym2 (Fin n)) // P G} => (edgeListCode G.1).map Γ'.bit)
      (coordinateCode β)
      fun G => aeval ![a, b] (Code.toGraph (G.1.2.map fun e => (e.inf, e.sup))).tuttePolynomialB := by
  obtain ⟨L, hP0, hF0, hcase⟩ := exists_moveWeight_good ι a b hq hs
  rcases hcase with ⟨hb, hb', hfin⟩ | ⟨ha, ha', hfin⟩
  · -- interpolation in the numbers of parallel edges
    obtain ⟨S, hS, hS'⟩ := Classed.exists_polyTime_questions_thicken r L
    refine queryReducible_tutte_of_grid β a b P
      (f := fun G => s G.code * tutteSum a b G.edges (G.weight fun c => (ρ c, 1))) h hsc
      (pow_injective_of_not_isOfFinOrder hb' hfin)
      (fun c => (1 + (b - 1) * ρ c) /
        (1 + (b - 1) * (moveWeight a b L).1 / (moveWeight a b L).2)) hF0
      (fun j G => (G.thicken fun c => j c + 1).move L)
      (fun G j hG => Classed.toSym_move_of hP₁ hP₂ L _ (Classed.toSym_thicken_of hP₁ _ G hG))
      hS hS' fun G => ?_
    obtain ⟨p, h₁, h₂, h₃⟩ := Classed.exists_mvPolynomial_thicken a b hb L hF0 hb' G
    exact ⟨p, h₁, h₂, by rw [h₃]⟩
  · -- interpolation in the lengths of the paths
    obtain ⟨S, hS, hS'⟩ := Classed.exists_polyTime_questions_stretch r L
    obtain ⟨cρ, hcρ, hcρ'⟩ := Classed.exists_fieldPolyTime_prod_weight (r := r) β ρ
    refine queryReducible_tutte_of_grid β a b P
      (f := fun G => s G.code * tutteSum a b G.edges (G.weight fun c => (ρ c, 1))) h
      (s := fun x => s x * cρ x) (hsc.mul hcρ)
      (pow_injective_of_not_isOfFinOrder ha' hfin)
      (fun c => (1 + (a - 1) / ρ c) /
        (1 + (a - 1) * (moveWeight a b L).2 / (moveWeight a b L).1)) hP0
      (fun j G => (G.stretch fun c => j c + 1).move L)
      (fun G j hG => Classed.toSym_move_of hP₁ hP₂ L _ (Classed.toSym_stretch_of hP₂ _ G hG))
      hS hS' fun G => ?_
    obtain ⟨p, h₁, h₂, h₃⟩ := Classed.exists_mvPolynomial_stretch a b ha L hP0 ha' G
    exact ⟨p, h₁, h₂, by rw [hcρ', mul_assoc, h₃ ρ hρ]⟩

/-- **From the cluster sum normalised by the components to the Tutte polynomial.** Let `(a, b)`
be a point of a field `K` with a finite basis over `ℚ`, off the hyperbola
`(a - 1) * (b - 1) = 1`, not special, with `b ≠ 1`, and let `v` be nonzero weights of the
classes. If `g` is computed by questions about the cluster sum `Graph.Classed.pottsConn` at
`q = (a - 1) * (b - 1)` with the weights `v`, of multigraphs with classes with a property `P`
kept when an edge is doubled and when an edge is cut in two, then `g` is computed by questions
about the value at `(a, b)` of the Tutte polynomial of multigraphs with the property `P`. On
the line `a = 1` the cluster sum is the sum over the sets of edges with as many components as
the whole graph. -/
theorem queryReducible_tutte_of_pottsConn (β : Module.Basis (Fin m) ℚ K) (ι : K →+* ℂ) (a b : K)
    (hq : (a - 1) * (b - 1) ≠ 1) (hs : (ι a, ι b) ∉ tutteSpecialPoints) (hb : b ≠ 1)
    (v : Fin r → K) (hv : ∀ c, v c ≠ 0) (P : (Σ n : ℕ, List (Sym2 (Fin n))) → Prop)
    (hP₁ : ∀ (G : Classed r) (i : ℕ), P G.toSym → P (G.double i).toSym)
    (hP₂ : ∀ (G : Classed r) (i : ℕ), P G.toSym → P (G.subdivide i).toSym)
    (h : QueryReducible g (fun G : {G : Classed r // P G.toSym} => G.1.code) (coordinateCode β)
      fun G => G.1.pottsConn ((a - 1) * (b - 1)) v) :
    QueryReducible g
      (fun G : {G : Σ n : ℕ, List (Sym2 (Fin n)) // P G} => (edgeListCode G.1).map Γ'.bit)
      (coordinateCode β)
      fun G => aeval ![a, b] (Code.toGraph (G.1.2.map fun e => (e.inf, e.sup))).tuttePolynomialB := by
  have hb1 : b - 1 ≠ 0 := sub_ne_zero.2 hb
  obtain ⟨rk, hrk, hrk'⟩ := Classed.exists_polyTime_rank r
  have hsc : FieldPolyTime β fun x : List Γ' => (b - 1) ^ (rk x).length :=
    (FieldPolyTime.const β (b - 1)).pow (hrk.congr fun x => eq_replicate_length_unit _)
  refine queryReducible_tutte_of_tutteSum β ι a b hq hs (fun c => v c / (b - 1))
    (fun c => div_ne_zero (hv c) hb1) hsc P hP₁ hP₂ ?_
  have e : (fun G : {G : Classed r // P G.toSym} => (b - 1) ^ (rk G.1.code).length *
      tutteSum a b G.1.edges (G.1.weight fun c => (v c / (b - 1), 1))) =
      fun G => G.1.pottsConn ((a - 1) * (b - 1)) v := by
    funext G
    rw [hrk', List.length_replicate, Classed.pow_mul_tutteSum_eq_pottsConn]
    congr 1
    funext c
    exact mul_div_cancel₀ _ hb1
  rw [e]
  exact h

/-- **From the cluster sum in its nullity form to the Tutte polynomial.** Let `(a, b)` be a
point of a field `K` with a finite basis over `ℚ`, off the hyperbola `(a - 1) * (b - 1) = 1`,
not special, with `a ≠ 1`, and let `w` be nonzero weights of the classes. If `g` is computed by
questions about the cluster sum `Graph.Classed.pottsForest` at `q = (a - 1) * (b - 1)` with the
weights `w`, of multigraphs with classes with a property `P` kept when an edge is doubled and
when an edge is cut in two, then `g` is computed by questions about the value at `(a, b)` of
the Tutte polynomial of multigraphs with the property `P`. On the line `b = 1` the cluster sum
is the sum over the forests. -/
theorem queryReducible_tutte_of_pottsForest (β : Module.Basis (Fin m) ℚ K) (ι : K →+* ℂ)
    (a b : K) (hq : (a - 1) * (b - 1) ≠ 1) (hs : (ι a, ι b) ∉ tutteSpecialPoints) (ha : a ≠ 1)
    (w : Fin r → K) (hw : ∀ c, w c ≠ 0) (P : (Σ n : ℕ, List (Sym2 (Fin n))) → Prop)
    (hP₁ : ∀ (G : Classed r) (i : ℕ), P G.toSym → P (G.double i).toSym)
    (hP₂ : ∀ (G : Classed r) (i : ℕ), P G.toSym → P (G.subdivide i).toSym)
    (h : QueryReducible g (fun G : {G : Classed r // P G.toSym} => G.1.code) (coordinateCode β)
      fun G => G.1.pottsForest ((a - 1) * (b - 1)) w) :
    QueryReducible g
      (fun G : {G : Σ n : ℕ, List (Sym2 (Fin n)) // P G} => (edgeListCode G.1).map Γ'.bit)
      (coordinateCode β)
      fun G => aeval ![a, b] (Code.toGraph (G.1.2.map fun e => (e.inf, e.sup))).tuttePolynomialB := by
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.2 ha
  obtain ⟨rk, hrk, hrk'⟩ := Classed.exists_polyTime_rank r
  have hsc : FieldPolyTime β fun x : List Γ' => (a - 1)⁻¹ ^ (rk x).length :=
    (FieldPolyTime.const β (a - 1)⁻¹).pow (hrk.congr fun x => eq_replicate_length_unit _)
  refine queryReducible_tutte_of_tutteSum β ι a b hq hs (fun c => (a - 1) * w c)
    (fun c => mul_ne_zero ha1 (hw c)) hsc P hP₁ hP₂ ?_
  have e : (fun G : {G : Classed r // P G.toSym} => (a - 1)⁻¹ ^ (rk G.1.code).length *
      tutteSum a b G.1.edges (G.1.weight fun c => ((a - 1) * w c, 1))) =
      fun G => G.1.pottsForest ((a - 1) * (b - 1)) w := by
    funext G
    rw [hrk', List.length_replicate, Classed.tutteSum_eq_pow_mul_pottsForest, inv_pow,
      inv_mul_cancel_left₀ (pow_ne_zero _ ha1)]
  rw [e]
  exact h

/-- **The point may lie in a larger field.** Let `φ` be a homomorphism from `K` to a field `M`,
both with finite bases over `ℚ`. If `g` is computed by questions about the value at
`(φ a, φ b)` of the Tutte polynomial of the multigraphs with a property `P`, the values written
in the basis of `M`, then it is computed by questions about the value at `(a, b)`, the values
written in the basis of `K`: the word of the image under `φ` of a value is computed from the
word of the value. -/
theorem queryReducible_tutte_of_ringHom {M : Type} [Field M] [Algebra ℚ M] {d : ℕ}
    (β : Module.Basis (Fin m) ℚ K) (bM : Module.Basis (Fin d) ℚ M) (φ : K →+* M) (a b : K)
    (P : (Σ n : ℕ, List (Sym2 (Fin n))) → Prop)
    (h : QueryReducible g
      (fun G : {G : Σ n : ℕ, List (Sym2 (Fin n)) // P G} => (edgeListCode G.1).map Γ'.bit)
      (coordinateCode bM)
      fun G => aeval ![φ a, φ b]
        (Code.toGraph (G.1.2.map fun e => (e.inf, e.sup))).tuttePolynomialB) :
    QueryReducible g
      (fun G : {G : Σ n : ℕ, List (Sym2 (Fin n)) // P G} => (edgeListCode G.1).map Γ'.bit)
      (coordinateCode β)
      fun G => aeval ![a, b] (Code.toGraph (G.1.2.map fun e => (e.inf, e.sup))).tuttePolynomialB := by
  obtain ⟨C, hC, hC'⟩ := exists_polyTime_coordinateCode_map β bM φ
  obtain ⟨B, hB⟩ := exists_polynomial_length_coordinateCode_tutte_le β a b
  have hmap : ∀ T : MvPolynomial (Fin 2) ℤ, φ (aeval ![a, b] T) = aeval ![φ a, φ b] T := by
    intro T
    have h₁ := comp_aeval_apply (f := ![a, b]) φ.toIntAlgHom T
    have h₂ : (fun i => φ.toIntAlgHom (![a, b] i)) = ![φ a, φ b] := by
      funext i
      fin_cases i <;> rfl
    rw [h₂] at h₁
    exact h₁
  refine h.transfer (S := fun q => q) polyTime_id (C := fun y => C y.2)
    (hC.comp PolyTime.snd') B (fun G => ⟨G, rfl⟩) ?_ ?_
  · intro G G' e
    refine (hB G'.1).trans (le_of_eq ?_)
    rw [← e, List.length_map]
  · intro G G' e
    obtain rfl : G' = G := Subtype.ext (injective_map_bit_edgeListCode e)
    change C (coordinateCode β _) = _
    rw [hC', hmap]

end Graph
