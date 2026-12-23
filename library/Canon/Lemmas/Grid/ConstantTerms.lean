/-
Constant terms of the chains of the grid complex: the reduction of the grid τ-invariant through
`Ĉ(G)` to the complex with all variables set to zero.
-/
import Canon.Lemmas.Grid.Complex
import Canon.Lemmas.Grid.CountOpHomotopy
import Canon.Lemmas.Grid.HatTau

/-!
# Constant terms in the grid complex

Let `G` be a grid diagram and `C⁻(G)` its grid complex over the field `F` with two elements,
with the differential `∂` that counts all empty rectangles.  Let `C̃(G)` be the vector space
over `F` on the grid states.

* `Grid.Diagram.coeffMap n m`: the coefficient of the monomial `U^m` of a chain, an element of
  `C̃(G)`; `Grid.Diagram.constLift n`: a combination of states as a chain with constant
  coefficients.
* `Grid.Diagram.rectCount G s`: the endomorphism of `C̃(G)` counting the empty rectangles whose
  `O`s are exactly those of the columns in `s`.  For `s = ∅` this is the differential of the
  complex with all variables set to zero.
* `Grid.Diagram.coeffMap_zero_differential`, `Grid.Diagram.coeffMap_single_differential`: the
  constant term and the linear terms of `∂c`.
* `Grid.Diagram.not_hasHatCycle_of_rectCount`: for a diagram of a knot, every chain of the level
  `k` of the Alexander filtration that is a cycle modulo `U_i` is a boundary modulo `U_i`
  (`Grid.Diagram.HasHatCycle G i k` fails: the map from the homology of `F̂(G, k)` to the
  homology of `Ĉ(G) = C⁻(G) / U_i C⁻(G)` is zero) as soon as a statement about `C̃(G)` holds:
  every `v` supported in the states of Alexander grading at most `k` that is a cycle of `C̃(G)`
  and whose images under the maps counting the rectangles with one `O`, in a column other than
  `i`, are boundaries, is a boundary.
* `Grid.Diagram.hasHatCycle_of_rectCount`: `Grid.Diagram.HasHatCycle G i k` holds as soon as
  some combination `v` of states of Alexander grading at most `k` is killed by all the maps
  counting the rectangles without the `O` of the column `i` and is not a boundary of `C̃(G)`.
-/

open Finset

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The coefficient of the monomial `U^m` in a chain of the grid complex over the field with two
elements: the combination of grid states whose coefficient at `x` is the coefficient of `U^m`
in the coordinate of the chain at `x`. -/
noncomputable def coeffMap (n : ℕ) (m : Fin n →₀ ℕ) :
    (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →ₗ[ZMod 2]
      (Equiv.Perm (Fin n) →₀ ZMod 2) :=
  Finsupp.mapRange.linearMap (MvPolynomial.lcoeff (ZMod 2) m)

/-- A combination of grid states over the field with two elements, as a chain of the grid
complex with constant coefficients. -/
noncomputable def constLift (n : ℕ) :
    (Equiv.Perm (Fin n) →₀ ZMod 2) →ₗ[ZMod 2]
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :=
  Finsupp.mapRange.linearMap (Algebra.linearMap (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))

/-- The value of `Grid.Diagram.coeffMap` at a state. -/
theorem coeffMap_apply (m : Fin n →₀ ℕ)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) (x : Equiv.Perm (Fin n)) :
    coeffMap n m c x = MvPolynomial.coeff m (c x) :=
  rfl

/-- `Grid.Diagram.coeffMap` on a multiple of a grid state. -/
theorem coeffMap_single (m : Fin n →₀ ℕ) (x : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin n) (ZMod 2)) :
    coeffMap n m (Finsupp.single x p) = Finsupp.single x (MvPolynomial.coeff m p) := by
  unfold coeffMap
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
  rfl

/-- `Grid.Diagram.constLift` on a multiple of a grid state. -/
theorem constLift_single (x : Equiv.Perm (Fin n)) (a : ZMod 2) :
    constLift n (Finsupp.single x a) = Finsupp.single x (MvPolynomial.C a) := by
  unfold constLift
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
  rfl

/-- The constant term of a chain with constant coefficients. -/
theorem coeffMap_zero_constLift (v : Equiv.Perm (Fin n) →₀ ZMod 2) :
    coeffMap n 0 (constLift n v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single x a => rw [constLift_single, coeffMap_single, MvPolynomial.coeff_zero_C]

/-- The constant term of a multiple `p · c` is the constant term of `p` times that of `c`. -/
theorem coeffMap_zero_smul (p : MvPolynomial (Fin n) (ZMod 2))
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    coeffMap n 0 (p • c) = MvPolynomial.coeff 0 p • coeffMap n 0 c := by
  ext x
  rw [coeffMap_apply, Finsupp.smul_apply, Finsupp.smul_apply, coeffMap_apply, smul_eq_mul,
    smul_eq_mul, ← MvPolynomial.constantCoeff_eq, map_mul]

/-- A multiple of the variable `U_i` has no term in a monomial without `U_i`. -/
theorem coeffMap_X_smul_eq_zero {i : Fin n} {m : Fin n →₀ ℕ} (hm : m i = 0)
    (e : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    coeffMap n m ((MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • e) = 0 := by
  classical
  ext x
  rw [coeffMap_apply, Finsupp.smul_apply, smul_eq_mul, MvPolynomial.coeff_X_mul', if_neg,
    Finsupp.zero_apply]
  rw [Finsupp.mem_support_iff]
  exact fun h => h hm

variable (G : Diagram n)

/-- The set of the columns whose `O` lies in the rectangle `r`. -/
def rectContent (r : RectB n) : Finset (Fin n) :=
  univ.filter fun j => r.chain (j, G.O j) = 1

/-- The exponent of the variable `U_j` in the monomial of a rectangle is `1` when the `O` of
the column `j` lies in the rectangle and `0` otherwise. -/
theorem oExponent_apply_eq_ite (r : RectB n) (j : Fin n) :
    G.oExponent r j = if j ∈ G.rectContent r then 1 else 0 := by
  simp only [oExponent_apply, rectContent, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases RectB.chain_eq_zero_or_eq_one r (j, G.O j) with h | h <;> simp [h]

/-- The monomial of a rectangle is `1` exactly when the rectangle contains no `O`. -/
theorem oExponent_eq_zero_iff (r : RectB n) : G.oExponent r = 0 ↔ G.rectContent r = ∅ := by
  constructor
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    have h1 := G.oExponent_apply_eq_ite r j
    rw [h, if_pos hj] at h1
    exact zero_ne_one h1
  · intro h
    ext j
    rw [G.oExponent_apply_eq_ite r j, h]
    simp

/-- The monomial of a rectangle is the variable `U_j` exactly when the rectangle contains the
`O` of the column `j` and no other `O`. -/
theorem oExponent_eq_single_iff (r : RectB n) (j : Fin n) :
    G.oExponent r = Finsupp.single j 1 ↔ G.rectContent r = {j} := by
  constructor
  · intro h
    ext l
    have h1 := G.oExponent_apply_eq_ite r l
    rw [h] at h1
    rw [Finset.mem_singleton]
    by_cases hl : l = j
    · subst hl
      rw [Finsupp.single_eq_same] at h1
      by_contra hc
      rw [if_neg (fun h' => hc ((iff_true_right rfl).2 h'))] at h1
      exact one_ne_zero h1
    · rw [Finsupp.single_eq_of_ne hl] at h1
      constructor
      · intro hc
        rw [if_pos hc] at h1
        exact absurd h1 zero_ne_one
      · intro hc
        exact absurd hc hl
  · intro h
    ext l
    rw [G.oExponent_apply_eq_ite r l]
    by_cases hl : l = j
    · subst hl
      simp [h]
    · simp [h, hl]

/-- The endomorphism of the vector space on the grid states, over the field with two elements,
that counts the empty rectangles whose `O`s are exactly those of the columns in `s`: a state
`x` is sent to the sum of the states where these rectangles from `x` end. -/
noncomputable def rectCount (s : Finset (Fin n)) :
    (Equiv.Perm (Fin n) →₀ ZMod 2) →ₗ[ZMod 2] (Equiv.Perm (Fin n) →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun x =>
    ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
      if G.rectContent r.rect = s then Finsupp.single r.tgt 1 else 0

/-- `Grid.Diagram.rectCount` on a grid state. -/
theorem rectCount_single (s : Finset (Fin n)) (x : Equiv.Perm (Fin n)) :
    G.rectCount s (Finsupp.single x 1) =
      ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
        if G.rectContent r.rect = s then Finsupp.single r.tgt 1 else 0 := by
  rw [rectCount, Finsupp.linearCombination_single, one_smul]

/-- The coefficient of `U^m` in the differential of `U^(m₀) · x`: the sum of the states where
the empty rectangles from `x` with monomial `U^(m - m₀)` end. -/
theorem coeffMap_differential_single_monomial (m m₀ : Fin n →₀ ℕ) (x : Equiv.Perm (Fin n)) :
    coeffMap n m (G.differential (ZMod 2) (fun _ => 1)
        (Finsupp.single x (MvPolynomial.monomial m₀ 1))) =
      ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
        if m₀ + G.oExponent r.rect = m then Finsupp.single r.tgt 1 else 0 := by
  classical
  rw [differential_single_monomial, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Units.val_one, Int.cast_one, one_smul, coeffMap_single, MvPolynomial.coeff_monomial]
  split_ifs
  · rfl
  · rw [Finsupp.single_zero]

/-- An element of the field with two elements is `0` or `1`. -/
theorem zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- **The constant term of a differential.**  The constant term of `∂c` is the image of the
constant term of `c` under the map counting the empty rectangles without `O`. -/
theorem coeffMap_zero_differential
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    coeffMap n 0 (G.differential (ZMod 2) (fun _ => 1) c) = G.rectCount ∅ (coeffMap n 0 c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | single x p =>
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => simp only [Finsupp.single_add, map_add, hp, hq]
    | monomial m₀ a =>
      rcases zmod_two_eq_zero_or_one a with rfl | rfl
      · simp only [map_zero, Finsupp.single_zero]
      · rw [coeffMap_differential_single_monomial, coeffMap_single, MvPolynomial.coeff_monomial]
        by_cases h0 : m₀ = 0
        · subst h0
          rw [if_pos rfl, rectCount_single]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [zero_add]
          exact if_congr (G.oExponent_eq_zero_iff r.rect) rfl rfl
        · rw [if_neg h0, Finsupp.single_zero, map_zero]
          refine Finset.sum_eq_zero fun r _ => if_neg fun h => h0 ?_
          exact (add_eq_zero.1 h).1

/-- **The linear terms of a differential.**  The coefficient of `U_j` in `∂c` is the image of
the coefficient of `U_j` in `c` under the map counting the empty rectangles without `O`, plus
the image of the constant term of `c` under the map counting the empty rectangles whose only `O`
is the one of the column `j`. -/
theorem coeffMap_single_differential (j : Fin n)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    coeffMap n (Finsupp.single j 1) (G.differential (ZMod 2) (fun _ => 1) c) =
      G.rectCount ∅ (coeffMap n (Finsupp.single j 1) c) + G.rectCount {j} (coeffMap n 0 c) := by
  classical
  have hj0 : (Finsupp.single j 1 : Fin n →₀ ℕ) ≠ 0 := by
    intro h
    have := congrArg (fun f : Fin n →₀ ℕ => f j) h
    simp at this
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero, add_zero]
  | add f g hf hg =>
    simp only [map_add, hf, hg]
    abel
  | single x p =>
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq =>
      simp only [Finsupp.single_add, map_add, hp, hq]
      abel
    | monomial m₀ a =>
      rcases zmod_two_eq_zero_or_one a with rfl | rfl
      · simp only [map_zero, Finsupp.single_zero, add_zero]
      · rw [coeffMap_differential_single_monomial, coeffMap_single, coeffMap_single,
          MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        by_cases h0 : m₀ = 0
        · subst h0
          rw [if_neg hj0.symm, if_pos rfl, Finsupp.single_zero, map_zero, zero_add,
            rectCount_single]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [zero_add]
          exact if_congr (G.oExponent_eq_single_iff r.rect j) rfl rfl
        · by_cases h1 : m₀ = Finsupp.single j 1
          · subst h1
            rw [if_pos rfl, if_neg hj0, Finsupp.single_zero, map_zero, add_zero,
              rectCount_single]
            refine Finset.sum_congr rfl fun r _ => ?_
            refine if_congr ?_ rfl rfl
            rw [← G.oExponent_eq_zero_iff r.rect]
            exact add_eq_left
          · rw [if_neg h1, if_neg h0]
            simp only [Finsupp.single_zero, map_zero, add_zero]
            refine Finset.sum_eq_zero fun r _ => if_neg fun h => ?_
            have hle : ∀ l, m₀ l ≤ (Finsupp.single j 1 : Fin n →₀ ℕ) l := fun l => by
              rw [← h, Finsupp.add_apply]
              exact Nat.le_add_right _ _
            have hl : ∀ l, l ≠ j → m₀ l = 0 := fun l hl => by
              have := hle l
              rwa [Finsupp.single_eq_of_ne hl, Nat.le_zero] at this
            have hjj : m₀ j ≤ 1 := by
              have := hle j
              rwa [Finsupp.single_eq_same] at this
            rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hjj with hz | ho
            · refine h0 (Finsupp.ext fun l => ?_)
              by_cases hlj : l = j
              · rw [hlj, hz, Finsupp.zero_apply]
              · rw [hl l hlj, Finsupp.zero_apply]
            · refine h1 (Finsupp.ext fun l => ?_)
              by_cases hlj : l = j
              · rw [hlj, ho, Finsupp.single_eq_same]
              · rw [hl l hlj, Finsupp.single_eq_of_ne hlj]

/-- A chain whose constant term is a boundary of the complex with all variables set to zero
differs from a boundary by a chain whose coefficients have no constant term. -/
theorem exists_constantCoeff_sub_differential_eq_zero
    {z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (h : coeffMap n 0 z ∈ LinearMap.range (G.rectCount ∅)) :
    ∃ w, ∀ x, MvPolynomial.constantCoeff
      ((z - G.differential (ZMod 2) (fun _ => 1) w) x) = 0 := by
  obtain ⟨w, hw⟩ := h
  refine ⟨constLift n w, fun x => ?_⟩
  rw [MvPolynomial.constantCoeff_eq, ← coeffMap_apply, map_sub, coeffMap_zero_differential,
    coeffMap_zero_constLift, hw, sub_self, Finsupp.zero_apply]

/-- The constant term of a chain of the level `s` of the Alexander filtration is a combination
of grid states whose Alexander gradings are at most `s`. -/
theorem coeffMap_zero_mem_supported {s : G.Component → ℚ}
    {z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hz : z ∈ G.alexanderFiltration (ZMod 2) s) :
    coeffMap n 0 z ∈ Finsupp.supported (ZMod 2) (ZMod 2)
      {x | ∀ comp, G.alexander x comp ≤ s comp} := by
  classical
  unfold alexanderFiltration at hz
  induction hz using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, m, hm, rfl⟩ := hc
    rw [coeffMap_single, MvPolynomial.coeff_monomial]
    by_cases h0 : m = 0
    · subst h0
      rw [if_pos rfl]
      refine Finsupp.single_mem_supported _ _ fun comp => ?_
      have := hm comp
      simpa using this
    · rw [if_neg h0, Finsupp.single_zero]
      exact Submodule.zero_mem _
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  | smul p c _ hc =>
    rw [coeffMap_zero_smul]
    exact Submodule.smul_mem _ _ hc

/-- A combination of grid states whose Alexander gradings are at most `s`, seen as a chain with
constant coefficients, lies in the level `s` of the Alexander filtration. -/
theorem constLift_mem_alexanderFiltration {s : G.Component → ℚ}
    {v : Equiv.Perm (Fin n) →₀ ZMod 2}
    (hv : v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | ∀ comp, G.alexander x comp ≤ s comp}) :
    constLift n v ∈ G.alexanderFiltration (ZMod 2) s := by
  rw [← Finsupp.sum_single v, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hx' : ∀ comp, G.alexander x comp ≤ s comp := hv hx
  have h1 : (Finsupp.single x (MvPolynomial.C (v x)) :
      Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) =
      (MvPolynomial.C (v x) : MvPolynomial (Fin n) (ZMod 2)) •
        Finsupp.single x (MvPolynomial.monomial 0 1) := by
    rw [Finsupp.smul_single, smul_eq_mul]
    simp
  rw [constLift_single, h1]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, 0, fun comp => ?_, rfl⟩)
  simpa using hx' comp

/-- The exponent vector with `1` at the columns of `s` and `0` elsewhere. -/
noncomputable def contentExponent (s : Finset (Fin n)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => if j ∈ s then 1 else 0

/-- The exponents of the monomial of a rectangle are given by the set of its `O`s. -/
theorem oExponent_eq_contentExponent (r : RectB n) :
    G.oExponent r = contentExponent (G.rectContent r) := by
  ext j
  rw [G.oExponent_apply_eq_ite r j]
  rfl

/-- **The differential of a chain with constant coefficients.**  For a combination `v` of grid
states, the differential of the chain `v` is the sum, over the sets `s` of columns, of the
monomial of `s` times the image of `v` under the map counting the empty rectangles whose `O`s
are those of `s`. -/
theorem differential_constLift (v : Equiv.Perm (Fin n) →₀ ZMod 2) :
    G.differential (ZMod 2) (fun _ => 1) (constLift n v) =
      ∑ s : Finset (Fin n), (MvPolynomial.monomial (contentExponent s) 1 :
        MvPolynomial (Fin n) (ZMod 2)) • constLift n (G.rectCount s v) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero, smul_zero, Finset.sum_const_zero]
  | add f g hf hg => simp only [map_add, hf, hg, smul_add, Finset.sum_add_distrib]
  | single x a =>
    rcases zmod_two_eq_zero_or_one a with rfl | rfl
    · simp only [Finsupp.single_zero, map_zero, smul_zero, Finset.sum_const_zero]
    · have h1 : constLift n (Finsupp.single x 1) =
          Finsupp.single x (MvPolynomial.monomial 0 1) := by
        rw [constLift_single]
        rfl
      rw [h1, differential_single_monomial]
      simp only [rectCount_single, map_sum, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Units.val_one, Int.cast_one, one_smul, zero_add, G.oExponent_eq_contentExponent]
      rw [Finset.sum_eq_single (G.rectContent r.rect)]
      · rw [if_pos rfl, constLift_single, Finsupp.smul_single, smul_eq_mul, MvPolynomial.C_1,
          mul_one]
      · intro s _ hs
        rw [if_neg (Ne.symm hs), map_zero, smul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h

/-- A combination of grid states that is killed by the maps counting the empty rectangles
without the `O` of the column `i` is, as a chain with constant coefficients, a cycle of the grid
complex modulo `U_i`. -/
theorem exists_differential_constLift_eq_X_smul (i : Fin n)
    {v : Equiv.Perm (Fin n) →₀ ZMod 2}
    (hv : ∀ s : Finset (Fin n), i ∉ s → G.rectCount s v = 0) :
    ∃ f, G.differential (ZMod 2) (fun _ => 1) (constLift n v) =
      (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • f := by
  obtain ⟨N, hN⟩ := exists_submodule_forall_mem_iff n i
  have hmem : G.differential (ZMod 2) (fun _ => 1) (constLift n v) ∈ N := by
    rw [differential_constLift]
    refine Submodule.sum_mem _ fun s _ => ?_
    by_cases hs : i ∈ s
    · have hdvd : (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ∣
          MvPolynomial.monomial (contentExponent s) 1 := by
        rw [MvPolynomial.X_dvd_monomial]
        right
        change (if i ∈ s then 1 else 0) ≠ 0
        rw [if_pos hs]
        exact one_ne_zero
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, mul_smul]
      exact (hN _).2 ⟨_, rfl⟩
    · rw [hv s hs, map_zero, smul_zero]
      exact Submodule.zero_mem _
  exact ((hN _).1 hmem).imp fun _ hf => hf.symm

/-- **The lower bound, reduced to the complex with all variables set to zero.**  Let `G` be a
grid diagram all of whose columns lie on the component of the column `i`, and let `k` be an
integer.  Suppose that every combination `v` of grid states of Alexander grading at most `k`
that is killed by the map counting the empty rectangles without `O`, and whose image under the
map counting the empty rectangles with the `O` of the column `j` only is, for every `j ≠ i`, in
the range of the former map, is itself in that range.  Then every chain of the level `k` of the
Alexander filtration that is a cycle modulo `U_i` is a boundary modulo `U_i`. -/
theorem not_hasHatCycle_of_rectCount (i : Fin n)
    (hG : ∀ j, G.comp j = G.comp i) (k : ℤ)
    (hFS : ∀ v ∈ Finsupp.supported (ZMod 2) (ZMod 2)
        {x | ∀ comp, G.alexander x comp ≤ (k : ℚ)},
      G.rectCount ∅ v = 0 →
      (∀ j, j ≠ i → G.rectCount {j} v ∈ LinearMap.range (G.rectCount ∅)) →
      v ∈ LinearMap.range (G.rectCount ∅)) :
    ¬ G.HasHatCycle i k := by
  rintro ⟨c, hc, ⟨f₀, hdc⟩, hce⟩
  have h0 : G.rectCount ∅ (coeffMap n 0 c) = 0 := by
    rw [← coeffMap_zero_differential, hdc]
    exact coeffMap_X_smul_eq_zero (by simp) f₀
  have h1 : ∀ j, j ≠ i → G.rectCount {j} (coeffMap n 0 c) ∈ LinearMap.range (G.rectCount ∅) := by
    intro j hj
    have h2 := G.coeffMap_single_differential j c
    rw [hdc, coeffMap_X_smul_eq_zero (Finsupp.single_eq_of_ne hj.symm) f₀] at h2
    refine ⟨-coeffMap n (Finsupp.single j 1) c, ?_⟩
    rw [map_neg]
    exact neg_eq_of_add_eq_zero_right h2.symm
  have h3 := hFS _ (G.coeffMap_zero_mem_supported hc) h0 h1
  obtain ⟨e, f, hef⟩ := G.exists_sub_differential_eq_X_smul (ZMod 2) (by decide)
    (fun j j' => (hG j).trans (hG j').symm) i ⟨f₀, hdc⟩
    (G.exists_constantCoeff_sub_differential_eq_zero h3)
  exact hce e f hef

/-- **The upper bound, reduced to the complex with all variables set to zero.**  Let `v` be a
combination of grid states of Alexander grading at most `k` that is killed by the maps counting
the empty rectangles without the `O` of the column `i`, and that is not in the range of the map
counting the empty rectangles without `O`.  Then `v`, as a chain with constant coefficients, is
a chain of the level `k` of the Alexander filtration that is a cycle and not a boundary modulo
`U_i`. -/
theorem hasHatCycle_of_rectCount (i : Fin n) (k : ℤ)
    (v : Equiv.Perm (Fin n) →₀ ZMod 2)
    (hv : v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | ∀ comp, G.alexander x comp ≤ (k : ℚ)})
    (hcyc : ∀ s : Finset (Fin n), i ∉ s → G.rectCount s v = 0)
    (hnb : v ∉ LinearMap.range (G.rectCount ∅)) :
    G.HasHatCycle i k := by
  refine ⟨constLift n v, G.constLift_mem_alexanderFiltration hv,
    G.exists_differential_constLift_eq_X_smul i hcyc, fun e f hef => hnb ?_⟩
  have h1 := congrArg (coeffMap n 0) hef
  rw [coeffMap_X_smul_eq_zero (by simp) f, map_sub, coeffMap_zero_constLift,
    coeffMap_zero_differential, sub_eq_zero] at h1
  exact ⟨_, h1.symm⟩

end Diagram

end Grid
