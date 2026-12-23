import Canon.Lemmas.Jacobi.Wheeling.DoublingWheel
import Canon.Lemmas.Jacobi.Wheeling.Graft
import Canon.Lemmas.RingTheory.FreeAlgebraWords
import Mathlib.Algebra.BigOperators.Fin

/-!
# Wheels of noncommutative polynomials

For two plain colours `col 0` and `col 1`, a word `x_{u_1} ⋯ x_{u_n}` in two letters gives the
wheel with `n` spokes whose legs are coloured, along the rim, by the letters of the word. With the
sign `(-1) ^ n`, and the value zero on the empty word, this extends to a linear map `whPoly` from
the noncommutative polynomials in two letters to the space of diagrams: the trace of a word in
the adjoint representation. It vanishes on commutators, keeps the degree, and takes values
without legs on the strands. On the powers of a letter it gives the wheels of one colour, and on
the powers of the sum of the two letters the doublings of these wheels.

## Main definitions

* `Jacobi.TangleSpace.wheelList k κ col l`: the signed wheel of a list of letters.
* `Jacobi.TangleSpace.whPoly k κ col`: the map of wheels on `FreeAlgebra k (Fin 2)`.
-/

noncomputable section

/-- A power of a finite sum in a semiring is the sum, over all words of that length in the index
set, of the ordered products of the corresponding terms. -/
theorem Finset.sum_pow_eq_sum_prod_ofFn {R J : Type*} [Semiring R] [Fintype J] (a : J → R)
    (n : ℕ) : (∑ j, a j) ^ n = ∑ w : Fin n → J, (List.ofFn fun i => a (w i)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ => J) _ _ fun p => ?_
    rw [List.ofFn_succ, List.prod_cons]
    rfl

namespace Jacobi

open TangleDiagram

variable {S : Type} [DecidableEq S]

/-- Two coloured wheels whose colourings correspond under an equality of the numbers of spokes
are the same diagram. -/
theorem colouredWheel_congr {n m : ℕ} (h : n = m) (c : Fin n → S) (c' : Fin m → S)
    (hc : ∀ i, c i = c' (Fin.cast h i)) : colouredWheel c = colouredWheel c' := by
  subst h
  exact congrArg colouredWheel (funext hc)

namespace TangleSpace

variable (k : Type*) [CommRing k] (κ : S → SiteKind) (col : Fin 2 → S)

/-- The signed wheel of a list of letters: for a list of `n ≥ 1` letters, `(-1) ^ n` times the
class of the wheel with `n` spokes whose legs have, along the rim, the colours of the letters;
zero for the empty list. -/
def wheelList (l : List (Fin 2)) : TangleSpace k κ :=
  if l = [] then 0
  else (-1 : k) ^ l.length • of k κ (colouredWheel fun i : Fin l.length => col (l.get i))

/-- The signed wheel of the empty list is zero. -/
theorem wheelList_nil : wheelList k κ col [] = 0 :=
  if_pos rfl

/-- The signed wheel of a list of `n ≥ 1` letters, read as a word `w` of length `n`. -/
theorem wheelList_eq {n : ℕ} (l : List (Fin 2)) (hl : l.length = n) (hn : n ≠ 0)
    (w : Fin n → Fin 2) (hw : ∀ i, l.get i = w (Fin.cast hl i)) :
    wheelList k κ col l = (-1 : k) ^ n • of k κ (colouredWheel (col ∘ w)) := by
  subst hl
  have hne : l ≠ [] := fun h => hn (by rw [h]; rfl)
  rw [wheelList, if_neg hne]
  exact congrArg (fun c => (-1 : k) ^ l.length • of k κ (colouredWheel c))
    (funext fun i => congrArg col (hw i))

/-- The signed wheel of the list of the letters of a word of length `n ≥ 1`. -/
theorem wheelList_ofFn {n : ℕ} (hn : n ≠ 0) (w : Fin n → Fin 2) :
    wheelList k κ col (List.ofFn w) = (-1 : k) ^ n • of k κ (colouredWheel (col ∘ w)) :=
  wheelList_eq k κ col (List.ofFn w) List.length_ofFn hn w fun i => List.get_ofFn w i

variable {col}

/-- Moving the first letter of a list to its end does not change its signed wheel, for plain
colours: the two wheels differ by a rotation. -/
theorem wheelList_cons (hcol : ∀ j, κ (col j) = SiteKind.asterisk) (x : Fin 2)
    (l : List (Fin 2)) : wheelList k κ col (x :: l) = wheelList k κ col (l ++ [x]) := by
  have hl : (l ++ [x]).length = l.length + 1 := by simp
  have h1 : wheelList k κ col (x :: l)
      = (-1 : k) ^ (l.length + 1) • of k κ (colouredWheel (col ∘ fun i => (x :: l).get i)) :=
    wheelList_eq k κ col (x :: l) rfl (Nat.succ_ne_zero _) _ fun _ => rfl
  have h2 : wheelList k κ col (l ++ [x])
      = (-1 : k) ^ (l.length + 1) •
        of k κ (colouredWheel (col ∘ fun i => (l ++ [x]).get (Fin.cast hl.symm i))) :=
    wheelList_eq k κ col (l ++ [x]) hl (Nat.succ_ne_zero _) _ fun _ => rfl
  have hrot : ∀ j : Fin (l.length + 1),
      (l ++ [x]).get (Fin.cast hl.symm j) = (x :: l).get (finRotate (l.length + 1) j) := by
    intro j
    by_cases hj : j = Fin.last l.length
    · subst hj
      rw [finRotate_last]
      simp [List.get_eq_getElem]
    · have hj' : j.val < l.length := by
        have := j.isLt
        have : j.val ≠ l.length := fun h => hj (Fin.ext h)
        omega
      have hv : (finRotate (l.length + 1) j).val = j.val + 1 := coe_finRotate_of_ne_last hj
      rw [List.get_eq_getElem, List.get_eq_getElem]
      simp only [Fin.val_cast, hv, List.getElem_cons_succ]
      exact List.getElem_append_left hj'
  have hc : (col ∘ fun i => (x :: l).get i)
      = (col ∘ fun i => (l ++ [x]).get (Fin.cast hl.symm i)) ∘ (finRotate (l.length + 1)).symm := by
    funext i
    change col ((x :: l).get i)
      = col ((l ++ [x]).get (Fin.cast hl.symm ((finRotate (l.length + 1)).symm i)))
    rw [hrot, Equiv.apply_symm_apply]
  rw [h1, h2, hc]
  exact congrArg _ (of_colouredWheel_rotate κ
    (col ∘ fun i => (l ++ [x]).get (Fin.cast hl.symm i)) fun i => Or.inl (hcol _))

/-- The signed wheel of a concatenation of two lists does not depend on their order, for plain
colours. -/
theorem wheelList_append_comm (hcol : ∀ j, κ (col j) = SiteKind.asterisk)
    (u v : List (Fin 2)) : wheelList k κ col (u ++ v) = wheelList k κ col (v ++ u) := by
  induction u generalizing v with
  | nil => rw [List.nil_append, List.append_nil]
  | cons x u ih =>
    rw [List.cons_append, wheelList_cons k κ hcol, List.append_assoc, ih (v ++ [x]),
      List.append_assoc, List.singleton_append]

variable (col)

/-- The signed wheel of a list of letters is homogeneous of degree the length of the list. -/
theorem wheelList_mem_degreePart (l : List (Fin 2)) :
    wheelList k κ col l ∈ degreePart k κ l.length := by
  unfold wheelList
  split_ifs
  · exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    have h := of_mem_degreePart k κ (colouredWheel fun i : Fin l.length => col (l.get i))
    rwa [colouredWheel_degree] at h

/-- The map of wheels on the noncommutative polynomials in two letters: the word
`x_{u_1} ⋯ x_{u_n}` with `n ≥ 1` goes to `(-1) ^ n` times the class of the wheel with `n` spokes
whose legs have, along the rim, the colours `col u_1, …, col u_n`, and the empty word goes to
zero. With this sign it is the trace of the word in the adjoint representation. -/
def whPoly : FreeAlgebra k (Fin 2) →ₗ[k] TangleSpace k κ :=
  (FreeAlgebra.basisFreeMonoid k (Fin 2)).constr k
    fun u => wheelList k κ col (FreeMonoid.toList u)

/-- The map of wheels on the product of the letters of a list. -/
theorem whPoly_prod_map_ι (l : List (Fin 2)) :
    whPoly k κ col (l.map (FreeAlgebra.ι k)).prod = wheelList k κ col l := by
  have h : (l.map (FreeAlgebra.ι k)).prod
      = FreeAlgebra.basisFreeMonoid k (Fin 2) (FreeMonoid.ofList l) := by
    rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, FreeMonoid.toList_ofList]
  rw [h, whPoly, Module.Basis.constr_basis, FreeMonoid.toList_ofList]

/-- The map of wheels on a word in the basis of words. -/
theorem whPoly_basisFreeMonoid (u : FreeMonoid (Fin 2)) :
    whPoly k κ col (FreeAlgebra.basisFreeMonoid k (Fin 2) u)
      = wheelList k κ col (FreeMonoid.toList u) :=
  Module.Basis.constr_basis _ _ _ _

/-- The map of wheels vanishes on the unit. -/
theorem whPoly_one : whPoly k κ col 1 = 0 := by
  have h := whPoly_prod_map_ι k κ col []
  rwa [List.map_nil, List.prod_nil, wheelList_nil] at h

/-- The map of wheels on a word of length `n ≥ 1`: the wheel coloured by the word, with the sign
`(-1) ^ n`. -/
theorem whPoly_ofFn {n : ℕ} (hn : n ≠ 0) (w : Fin n → Fin 2) :
    whPoly k κ col (List.ofFn fun i => FreeAlgebra.ι k (w i)).prod
      = (-1 : k) ^ n • of k κ (colouredWheel (col ∘ w)) := by
  have h : (List.ofFn fun i => FreeAlgebra.ι k (w i)) = (List.ofFn w).map (FreeAlgebra.ι k) := by
    rw [List.map_ofFn]
    rfl
  rw [h, whPoly_prod_map_ι, wheelList_ofFn k κ col hn]

/-- The map of wheels on a word followed by one more letter. -/
theorem whPoly_prod_map_ι_mul_ι (l : List (Fin 2)) (j : Fin 2) :
    whPoly k κ col ((l.map (FreeAlgebra.ι k)).prod * FreeAlgebra.ι k j)
      = wheelList k κ col (l ++ [j]) := by
  rw [← whPoly_prod_map_ι, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton]

/-- The map of wheels keeps the degree. -/
theorem whPoly_mem_degreePart (d : ℕ) {p : FreeAlgebra k (Fin 2)}
    (hp : p ∈ FreeAlgebra.gradedPart k (Fin 2) d) : whPoly k κ col p ∈ degreePart k κ d := by
  have key : FreeAlgebra.gradedPart k (Fin 2) d
      ≤ (degreePart k κ d).comap (whPoly k κ col) := by
    rw [FreeAlgebra.gradedPart_eq_span_basis]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    change whPoly k κ col (FreeAlgebra.basisFreeMonoid k (Fin 2) u) ∈ degreePart k κ d
    rw [whPoly_basisFreeMonoid]
    have hu' : (FreeMonoid.toList u).length = d := hu
    rw [← hu']
    exact wheelList_mem_degreePart k κ col _
  exact key hp

variable {col}

/-- The map of wheels is a trace: it takes the same value on `p * q` and on `q * p`, for plain
colours. -/
theorem whPoly_mul_comm (hcol : ∀ j, κ (col j) = SiteKind.asterisk)
    (p q : FreeAlgebra k (Fin 2)) : whPoly k κ col (p * q) = whPoly k κ col (q * p) := by
  have key : (LinearMap.mul k (FreeAlgebra k (Fin 2))).compr₂ (whPoly k κ col)
      = ((LinearMap.mul k (FreeAlgebra k (Fin 2))).compr₂ (whPoly k κ col)).flip := by
    apply (FreeAlgebra.basisFreeMonoid k (Fin 2)).ext
    intro u
    apply (FreeAlgebra.basisFreeMonoid k (Fin 2)).ext
    intro v
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.flip_apply,
      FreeAlgebra.basisFreeMonoid_mul, whPoly_basisFreeMonoid, FreeMonoid.toList_mul]
    exact wheelList_append_comm k κ hcol _ _
  exact LinearMap.congr_fun (LinearMap.congr_fun key p) q

section freeLegged

variable [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- The signed wheel of a list of letters is a combination of diagrams without legs on the
strands, for plain colours. -/
theorem wheelList_mem_freeLegged (hcol : ∀ j, κ (col j) = SiteKind.asterisk)
    (l : List (Fin 2)) : wheelList k κ col l ∈ freeLegged (k := k) κ := by
  unfold wheelList
  split_ifs
  · exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun t ht => ?_, rfl⟩)
    refine colouredWheel_legs_eq_nil _ fun i h => ?_
    have h1 := hcol (l.get i)
    rw [h, ht] at h1
    cases h1

/-- The values of the map of wheels are combinations of diagrams without legs on the strands,
for plain colours. -/
theorem whPoly_mem_freeLegged (hcol : ∀ j, κ (col j) = SiteKind.asterisk)
    (p : FreeAlgebra k (Fin 2)) : whPoly k κ col p ∈ freeLegged (k := k) κ := by
  have key : LinearMap.range (whPoly k κ col) ≤ freeLegged (k := k) κ := by
    rw [whPoly, Module.Basis.constr_range]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, rfl⟩
    exact wheelList_mem_freeLegged k κ hcol _
  exact key ⟨p, rfl⟩

end freeLegged

variable [Invertible (2 : k)]
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- The map of wheels on the `m`-th power of a letter, `m ≥ 1`: the wheel with `m` spokes with
its legs at the colour of the letter, with the sign `(-1) ^ m`. -/
theorem whPoly_ι_pow (hcol : ∀ j, κ (col j) = SiteKind.asterisk) (j : Fin 2) {m : ℕ}
    (hm : m ≠ 0) :
    whPoly k κ col (FreeAlgebra.ι k j ^ m)
      = (-1 : k) ^ m • colourHom k κ (col j) (hcol j) (wheel k m) := by
  have h : FreeAlgebra.ι k j ^ m = (List.ofFn fun _ : Fin m => FreeAlgebra.ι k j).prod := by
    rw [List.ofFn_const, List.prod_replicate]
  rw [h, whPoly_ofFn k κ col hm fun _ => j, colourHom_wheel]
  rfl

/-- The map of wheels on the `m`-th power of the sum of the two letters, `m ≥ 1`: the doubling of
the wheel with `m` spokes with its legs at the first colour, with the sign `(-1) ^ m`. -/
theorem whPoly_add_pow (hcol : ∀ j, κ (col j) = SiteKind.asterisk) (h01 : col 0 ≠ col 1)
    {m : ℕ} (hm : m ≠ 0) :
    whPoly k κ col ((FreeAlgebra.ι k 0 + FreeAlgebra.ι k 1) ^ m)
      = (-1 : k) ^ m • doubling κ (col 0) (col 1) (hcol 0) (hcol 1)
          (colourHom k κ (col 0) (hcol 0) (wheel k m)) := by
  have h : FreeAlgebra.ι k (0 : Fin 2) + FreeAlgebra.ι k 1 = ∑ j : Fin 2, FreeAlgebra.ι k j :=
    (Fin.sum_univ_two _).symm
  rw [h, Finset.sum_pow_eq_sum_prod_ofFn, map_sum,
    doubling_colourHom_wheel k κ col (hcol 0) (hcol 1) h01, Finset.smul_sum]
  exact Finset.sum_congr rfl fun w _ => whPoly_ofFn k κ col hm w

end TangleSpace

end Jacobi

end
