import Canon.Lemmas.JonesDichotomy.CodeRealise
import Canon.Lemmas.JonesDichotomy.Gadget
import Canon.Lemmas.JonesDichotomy.Route
import Canon.Lemmas.JonesDichotomy.SitePoly
import Canon.Lemmas.JonesDichotomy.Swap
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The site word of a network at the point of its operators

At the point `JonesDichotomy.targets` the matrix of polynomials of the site word of a code
operator acts on the code as the operator, and that of the site word of a list of code operators
as the matrix of the list: the matrices of the sites are then the operators of the generic path
model that `Canon/Lemmas/JonesDichotomy/CodeRealise.lean` studies.

* A twist site is `q + τ p` or `p + τ q` for the idempotent `p = e_i / δ` of its generator and
  `q = 1 - p` (`sitePoly_twist_true_map_eval`, `sitePoly_twist_false_map_eval`); at the four
  values of `targets` these are the operators of one block.
* The full twist site at the value `0` is the projection to the walks with the vertex `1` at the
  place `4`, so the five sites of `gadgetSites` multiply to the gadget of the first two blocks
  (`prod_gadgetSites_map_eval`), which is local and acts on the code as the equality or the
  disjunction of the blocks `0`, `1` (`isLocal_gadget`, `actsOnCode_gadget`).
* A swap site is the normal form of the swap word divided by `z⁸`; it has one entry `1` in the
  column of every code walk of two blocks (`normWordNat_swapNat_codeWalk`), it is local
  (`isLocal_normWordNat`), and it acts on the code as the exchange of two blocks
  (`actsOnCode_swapSite`).
* The gadget between the swap sites of a route acts on the code as the equality or the
  disjunction of any two blocks (`actsOnCode_route_gadget`).

## Main statements

* `JonesRep.Generic.actsOnCode_siteWordPoly_opSites`: the site word of a code operator.
* `JonesRep.Generic.actsOnCode_siteWordPoly_netSites`: the site word of a list of code
  operators; `JonesRep.Generic.siteWordPoly_netSites_apply_codeWalk` is its entry at the code
  walk of the zero word.
-/

namespace JonesRep.Generic

open Matrix JonesApproximation JonesDichotomy

variable {r n ℓ : ℕ}

/-! ### The matrices of the sites at a point -/

/-- A matrix of constant polynomials at a point is the matrix. -/
theorem constPoly_map_eval (τ : Fin 4 → ℂ) (M : Matrix (Path r n ℓ) (Path r n ℓ) ℂ) :
    (constPoly M).map ⇑(MvPolynomial.eval τ) = M := by
  ext P P'
  rw [Matrix.map_apply, constPoly, Matrix.map_apply, MvPolynomial.eval_C]

/-- The matrix of polynomials of a site word at a point is the product of the matrices of its
sites at the point. -/
theorem siteWordPoly_map_eval (z : ℂ) (r n ℓ : ℕ) (τ : Fin 4 → ℂ) (W : List Site) :
    (siteWordPoly z r n ℓ W).map ⇑(MvPolynomial.eval τ) =
      (W.map fun s => (sitePoly z r n ℓ s).map ⇑(MvPolynomial.eval τ)).prod := by
  unfold siteWordPoly
  induction W with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil,
      Matrix.map_one _ (map_zero _) (map_one _)]
  | cons s W ih =>
    rw [List.map_cons, List.prod_cons, Matrix.map_mul, ih, List.map_cons, List.prod_cons]

/-- The matrix of polynomials of a concatenation of site words is the product. -/
theorem siteWordPoly_append (z : ℂ) (r n ℓ : ℕ) (W W' : List Site) :
    siteWordPoly z r n ℓ (W ++ W') = siteWordPoly z r n ℓ W * siteWordPoly z r n ℓ W' := by
  unfold siteWordPoly
  rw [List.map_append, List.prod_append]

/-- The matrix of a swap site at a point: the normal form of its word divided by `z⁸`. -/
theorem sitePoly_swap_map_eval (z : ℂ) (r n ℓ : ℕ) (τ : Fin 4 → ℂ) (t : ℕ) (sg : Bool)
    (v : Fin 4) :
    (sitePoly z r n ℓ (0, t, sg, v)).map ⇑(MvPolynomial.eval τ) =
      z⁻¹ ^ 8 • normWordNat z r n ℓ (swapNat t) :=
  constPoly_map_eval τ _

/-- The matrix of a positive twist site at a point: `q + τ p` for the idempotent `p` of its
generator and `q = 1 - p`. -/
theorem sitePoly_twist_true_map_eval (z : ℂ) (r n ℓ : ℕ) (τ : Fin 4 → ℂ) (i : ℕ) (v : Fin 4) :
    (sitePoly z r n ℓ (1, i, true, v)).map ⇑(MvPolynomial.eval τ) =
      1 - proj (-z - z⁻¹) r n ℓ i + τ v • proj (-z - z⁻¹) r n ℓ i := by
  ext P P'
  simp [sitePoly, constPoly, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply]

/-- The matrix of a negative twist site at a point: `p + τ q` for the idempotent `p` of its
generator and `q = 1 - p`. -/
theorem sitePoly_twist_false_map_eval (z : ℂ) (r n ℓ : ℕ) (τ : Fin 4 → ℂ) (i : ℕ) (v : Fin 4) :
    (sitePoly z r n ℓ (1, i, false, v)).map ⇑(MvPolynomial.eval τ) =
      proj (-z - z⁻¹) r n ℓ i + τ v • (1 - proj (-z - z⁻¹) r n ℓ i) := by
  ext P P'
  simp [sitePoly, constPoly, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply]

/-- The matrix of the full twist site at the point where its variable vanishes: the projection
to the walks with the vertex `1` at the place `4`. -/
theorem sitePoly_fullTwist_map_eval (z : ℂ) (r n ℓ : ℕ) {τ : Fin 4 → ℂ} (i : ℕ) (sg : Bool)
    {v : Fin 4} (hv : τ v = 0) :
    (sitePoly z r n ℓ (2, i, sg, v)).map ⇑(MvPolynomial.eval τ) = bench r n ℓ := by
  ext P P'
  unfold bench
  by_cases h : P = P'
  · subst h
    by_cases h1 : P.vertex 4 = 1
    · simp [sitePoly, Matrix.map_apply, h1]
    · by_cases h3 : P.vertex 4 = 3
      · simp [sitePoly, Matrix.map_apply, h3, hv]
      · simp [sitePoly, Matrix.map_apply, h1, h3, hv]
  · simp [sitePoly, Matrix.map_apply, Matrix.diagonal_apply_ne _ h]

/-! ### The gadget of the first two blocks -/

/-- At a point where the variable `0` vanishes, the product of the matrices of the sites of the
gadget is the gadget. -/
theorem prod_gadgetSites_map_eval (z : ℂ) (r n ℓ : ℕ) {τ : Fin 4 → ℂ} (hτ : τ 0 = 0) (o : Bool) :
    ((gadgetSites o).map fun s => (sitePoly z r n ℓ s).map ⇑(MvPolynomial.eval τ)).prod =
      gadget (-z - z⁻¹) r n ℓ o := by
  unfold gadgetSites gadget
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [sitePoly_fullTwist_map_eval z r n ℓ 0 false hτ, sitePoly_twist_false_map_eval,
    sitePoly_twist_false_map_eval, hτ, zero_smul, zero_smul, add_zero, add_zero]
  cases o
  · rw [sitePoly_twist_false_map_eval, hτ, zero_smul, add_zero]
    simp only [Matrix.mul_assoc, Bool.false_eq_true, if_false]
  · rw [sitePoly_twist_true_map_eval, hτ, zero_smul, add_zero]
    simp only [Matrix.mul_assoc, if_true]

/-- **Locality of the gadget.** The gadget on the walks of `N` steps is local at the first `m`
strands, `m ≥ 6`, with the gadget on the walks of `m` steps as its small form. -/
theorem isLocal_gadget (δ : ℂ) {N m ℓ ℓ' : ℕ} (hsm : 0 + m ≤ N) (hm : 6 ≤ m) (o : Bool) :
    IsLocal hsm (gadget δ r N ℓ o) (gadget δ r m ℓ' o) := by
  have hb : IsLocal (r := r) (ℓ := ℓ) (ℓ' := ℓ') hsm (bench r N ℓ) (bench r m ℓ') :=
    isLocal_diagonal_vertex hsm (by omega : 4 ≤ m) fun a => if a = 1 then 1 else 0
  have hp : ∀ i, i < m - 1 →
      IsLocal (r := r) (ℓ := ℓ) (ℓ' := ℓ') hsm (proj δ r N ℓ i) (proj δ r m ℓ' i) := by
    intro i hi
    have h := (isLocal_tlOrZero (r := r) (ℓ := ℓ) (ℓ' := ℓ') δ hsm hi).smul δ⁻¹
    rwa [Nat.zero_add] at h
  have h4 : IsLocal (r := r) (ℓ := ℓ) (ℓ' := ℓ') hsm
      (if o then 1 - proj δ r N ℓ 4 else proj δ r N ℓ 4)
      (if o then 1 - proj δ r m ℓ' 4 else proj δ r m ℓ' 4) := by
    cases o
    · exact hp 4 (by omega)
    · exact (IsLocal.one hsm).sub (hp 4 (by omega))
  exact (((hb.mul (hp 3 (by omega))).mul (hp 2 (by omega))).mul h4).mul (hp 3 (by omega))

/-- **The gadget acts on the code.** On a register of at least two blocks the gadget acts on
the code as the diagonal operator of the blocks `0`, `1` with the weight of the equality
(`o = false`) or of the disjunction (`o = true`). -/
theorem actsOnCode_gadget (δ : ℂ) {B : ℕ} (h4 : 4 ≤ r) (hr : 8 < r)
    (hw : ∀ j, 0 < j → j < r → weight δ j ≠ 0) (hB : 2 ≤ B) (o : Bool) :
    ActsOnCode h4 (gadget δ r (4 * B) 1 o) (placeDiag B 0 1 (if o then gO δ else gE δ)) := by
  have hsm : 4 * 0 + 4 * 2 ≤ 4 * B := by omega
  have hX : IsLocal hsm (gadget δ r (4 * B) 1 o) (gadget δ r (4 * 2) 1 o) :=
    isLocal_gadget δ (by omega) (by omega) o
  refine hX.actsOnCode_placeDiag h4 (by omega : 0 + 2 ≤ B) _ fun q β' => ?_
  rw [gadget_apply_codeWalk δ hr hw o q β']
  cases o <;> rfl

/-! ### The swap sites -/

/-- **Locality of the normal form of a letter.** The normal form of the letter at the generator
`s + i` on `N` strands is local at the strands `s, …, s + m - 1`, with the normal form of the
letter at the generator `i` on `m` strands as its small form. -/
theorem isLocal_normLetterNat (z : ℂ) {N m s ℓ ℓ' : ℕ} (hsm : s + m ≤ N) {x : ℕ × Bool}
    (hx : x.1 < m - 1) :
    IsLocal hsm (normLetterNat z r N ℓ (s + x.1, x.2)) (normLetterNat z r m ℓ' x) := by
  obtain ⟨i, b⟩ := x
  have h := isLocal_tlOrZero (r := r) (ℓ := ℓ) (ℓ' := ℓ') (-z - z⁻¹) hsm hx
  unfold normLetterNat
  cases b
  · simp only [Bool.false_eq_true, if_false, ← neg_smul]
    exact ((IsLocal.one hsm).smul _).sub (h.smul z)
  · simp only [if_true]
    exact (IsLocal.one hsm).add (h.smul z)

/-- **Locality of the normal form of a word.** The normal form of a word on `m` strands moved to
the strands `s, …, s + m - 1` of `N` strands is local, with the normal form of the word on `m`
strands as its small form. -/
theorem isLocal_normWordNat (z : ℂ) {N m s ℓ ℓ' : ℕ} (hsm : s + m ≤ N) (W : List (ℕ × Bool))
    (hW : ∀ x ∈ W, x.1 < m - 1) :
    IsLocal hsm (normWordNat z r N ℓ (W.map fun x => (s + x.1, x.2)))
      (normWordNat z r m ℓ' W) := by
  unfold normWordNat
  induction W with
  | nil => exact IsLocal.one hsm
  | cons x W ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    exact (isLocal_normLetterNat z hsm (hW x List.mem_cons_self)).mul
      (ih fun y hy => hW y (List.mem_cons_of_mem _ hy))

/-- The swap word of the blocks `t`, `t + 1` is the swap word of the first two blocks moved by
`4 t` strands. -/
theorem swapNat_eq_map (t : ℕ) : swapNat t = (swapNat 0).map fun x => (4 * t + x.1, x.2) := by
  simp [swapNat]

/-- **A swap site acts on the code.** On a register of `B` blocks the matrix of the swap site of
the blocks `t`, `t + 1` acts on the code as the exchange of the two blocks. -/
theorem actsOnCode_swapSite {z : ℂ} (hz0 : z ≠ 0) {B : ℕ} (h4 : 4 ≤ r) (hr : 8 < r)
    (hw : ∀ j, 0 < j → j < r → weight (-z - z⁻¹) j ≠ 0) {t : ℕ} (ht : t + 2 ≤ B) :
    ActsOnCode h4 (z⁻¹ ^ 8 • normWordNat z r (4 * B) 1 (swapNat t)) (swapMatrix B t) := by
  have hsm : 4 * t + 4 * 2 ≤ 4 * B := by omega
  have hX : IsLocal hsm (z⁻¹ ^ 8 • normWordNat z r (4 * B) 1 (swapNat t))
      (z⁻¹ ^ 8 • normWordNat z r (4 * 2) 1 (swapNat 0)) := by
    rw [swapNat_eq_map t]
    exact (isLocal_normWordNat z hsm (swapNat 0) (by decide)).smul _
  have h := hX.actsOnCode_swapMatrix h4 ht 1 fun q β' =>
    normWordNat_swapNat_codeWalk hz0 hr hw β' q
  rwa [one_smul] at h

/-! ### The gadget between the swaps of a route -/

/-- The exchange of two neighbouring blocks as a matrix on the bit strings, written with the
transposition of the two places. -/
theorem swapMatrix_eq_of {B t : ℕ} (ht : t + 1 < B) :
    swapMatrix B t = Matrix.of fun s' s : Fin B → Bool =>
      if s' = s ∘ Equiv.swap (⟨t, by omega⟩ : Fin B) ⟨t + 1, ht⟩ then (1 : ℂ) else 0 := by
  have e : ∀ s : Fin B → Bool,
      swapBits t s = s ∘ Equiv.swap (⟨t, by omega⟩ : Fin B) ⟨t + 1, ht⟩ := by
    intro s
    funext j
    rw [show j = ⟨(j : ℕ), j.isLt⟩ from rfl, swapBits_apply ht s j.isLt, Function.comp_apply]
    congr 1
    apply Fin.ext
    simp only [Equiv.swap_apply_def, Fin.mk.injEq]
    split_ifs <;> rfl
  ext s' s
  unfold swapMatrix
  rw [Matrix.of_apply, e]

/-- The matrix of polynomials, at a point where the variable `0` vanishes, of the site word of
the gadget between the swap sites of a list and the same swap sites in the opposite order. -/
theorem siteWordPoly_route_map_eval (z : ℂ) (r n ℓ : ℕ) {τ : Fin 4 → ℂ} (hτ : τ 0 = 0)
    (cs : List ℕ) (o : Bool) :
    (siteWordPoly z r n ℓ (cs.map (fun t => ((0, t, true, 0) : Site)) ++ gadgetSites o ++
        (cs.map fun t => ((0, t, true, 0) : Site)).reverse)).map ⇑(MvPolynomial.eval τ) =
      (cs.map fun t => z⁻¹ ^ 8 • normWordNat z r n ℓ (swapNat t)).prod *
          gadget (-z - z⁻¹) r n ℓ o *
        (cs.reverse.map fun t => z⁻¹ ^ 8 • normWordNat z r n ℓ (swapNat t)).prod := by
  have e : ((fun s => (sitePoly z r n ℓ s).map ⇑(MvPolynomial.eval τ)) ∘
      fun t => ((0, t, true, 0) : Site)) =
      fun t => z⁻¹ ^ 8 • normWordNat z r n ℓ (swapNat t) :=
    funext fun t => sitePoly_swap_map_eval z r n ℓ τ t true 0
  rw [siteWordPoly_map_eval, List.map_append, List.map_append, List.prod_append,
    List.prod_append, prod_gadgetSites_map_eval z r n ℓ hτ o, ← List.map_reverse, List.map_map,
    List.map_map, e]

/-- **The routed gadget acts on the code.** On a register of `B` blocks, the gadget between the
swap sites of the route of two blocks `a ≠ b` and the same swap sites in the opposite order acts
on the code as the diagonal operator of the blocks `a`, `b` with the weight of the equality
(`o = false`) or of the disjunction (`o = true`). -/
theorem actsOnCode_route_gadget {z : ℂ} (hz0 : z ≠ 0) {B : ℕ} (h4 : 4 ≤ r) (hr : 8 < r)
    (hw : ∀ j, 0 < j → j < r → weight (-z - z⁻¹) j ≠ 0) {a b : ℕ} (ha : a < B) (hb : b < B)
    (hab : a ≠ b) (o : Bool) :
    ActsOnCode h4
      (((routeSwaps B a b).map fun t => z⁻¹ ^ 8 • normWordNat z r (4 * B) 1 (swapNat t)).prod *
          gadget (-z - z⁻¹) r (4 * B) 1 o *
        ((routeSwaps B a b).reverse.map fun t =>
          z⁻¹ ^ 8 • normWordNat z r (4 * B) 1 (swapNat t)).prod)
      (placeDiag B a b (if o then gO (-z - z⁻¹) else gE (-z - z⁻¹))) := by
  rw [placeDiag_eq_conj_swaps ha hb hab _ (swapMatrix B) fun t ht => swapMatrix_eq_of ht]
  have hS : ∀ t ∈ routeSwaps B a b,
      ActsOnCode h4 (z⁻¹ ^ 8 • normWordNat z r (4 * B) 1 (swapNat t)) (swapMatrix B t) :=
    fun t ht => actsOnCode_swapSite hz0 h4 hr hw (succ_lt_of_mem_routeSwaps ha hb ht)
  refine ((ActsOnCode.list_prod ?_).mul
    (actsOnCode_gadget (-z - z⁻¹) h4 hr hw (by omega) o)).mul (ActsOnCode.list_prod ?_)
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact hS
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun t ht => hS t (List.mem_reverse.1 ht)

/-! ### The operators of a network -/

/-- **The site word of a code operator acts on the code as the operator.** At the point
`targets`, the matrix of polynomials of the site word of a code operator on `B` blocks acts on
the code as the matrix of the operator. -/
theorem actsOnCode_siteWordPoly_opSites {z : ℂ} (hz0 : z ≠ 0) {B : ℕ} (h4 : 4 ≤ r)
    (hr : 4 * B < r) (hw : ∀ j, 0 < j → j < r → weight (-z - z⁻¹) j ≠ 0) (op : CodeOp)
    (hop : op.2.1 < B ∧ (6 ≤ op.1.val → op.2.2 < B ∧ op.2.1 ≠ op.2.2)) :
    ActsOnCode h4
      ((siteWordPoly z r (4 * B) 1 (opSites B op)).map
        ⇑(MvPolynomial.eval (targets (-z - z⁻¹))))
      (opMatrix (-z - z⁻¹) B op) := by
  obtain ⟨k, a, b⟩ := op
  have hδ : -z - z⁻¹ ≠ 0 := by
    have h := hw 2 (by omega) (by omega)
    rwa [weight_two] at h
  have ha : a < B := hop.1
  have h0 : targets (-z - z⁻¹) 0 = 0 := rfl
  fin_cases k
  · change ActsOnCode h4 ((siteWordPoly z r (4 * B) 1 [(1, 4 * a + 1, false, 0)]).map
      ⇑(MvPolynomial.eval (targets (-z - z⁻¹)))) (placeOne B a (mP (-z - z⁻¹)))
    rw [siteWordPoly_map_eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, sitePoly_twist_false_map_eval, h0, zero_smul, add_zero]
    exact actsOnCode_projTwo hδ h4 ha
  · change ActsOnCode h4 ((siteWordPoly z r (4 * B) 1 [(1, 4 * a + 1, true, 0)]).map
      ⇑(MvPolynomial.eval (targets (-z - z⁻¹)))) (placeOne B a (mQ (-z - z⁻¹)))
    rw [siteWordPoly_map_eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, sitePoly_twist_true_map_eval, h0, zero_smul, add_zero]
    exact actsOnCode_one_sub_projTwo hδ h4 ha
  · change ActsOnCode h4 ((siteWordPoly z r (4 * B) 1 [(1, 4 * a, false, 0)]).map
      ⇑(MvPolynomial.eval (targets (-z - z⁻¹)))) (placeOne B a m0)
    rw [siteWordPoly_map_eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, sitePoly_twist_false_map_eval, h0, zero_smul, add_zero]
    exact actsOnCode_projOne hδ h4 ha
  · change ActsOnCode h4 ((siteWordPoly z r (4 * B) 1 [(1, 4 * a, true, 1)]).map
      ⇑(MvPolynomial.eval (targets (-z - z⁻¹)))) (placeOne B a (mLam ((-z - z⁻¹) ^ 2 - 1)))
    rw [siteWordPoly_map_eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, sitePoly_twist_true_map_eval]
    exact actsOnCode_lamOne hδ h4 ha _
  · change ActsOnCode h4 ((siteWordPoly z r (4 * B) 1 [(1, 4 * a, true, 2)]).map
      ⇑(MvPolynomial.eval (targets (-z - z⁻¹))))
      (placeOne B a (mLam (1 - ((-z - z⁻¹) ^ 2 - 1)⁻¹)))
    rw [siteWordPoly_map_eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, sitePoly_twist_true_map_eval]
    exact actsOnCode_lamOne hδ h4 ha _
  · change ActsOnCode h4 ((siteWordPoly z r (4 * B) 1 [(1, 4 * a + 1, true, 3)]).map
      ⇑(MvPolynomial.eval (targets (-z - z⁻¹)))) (placeOne B a (mNeg (-z - z⁻¹)))
    rw [siteWordPoly_map_eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, sitePoly_twist_true_map_eval]
    exact actsOnCode_negTwo hδ h4 ha
  · obtain ⟨hb, hab⟩ := hop.2 (show (6 : ℕ) ≤ 6 from le_rfl)
    change ActsOnCode h4 ((siteWordPoly z r (4 * B) 1
      ((routeSwaps B a b).map (fun t => ((0, t, true, 0) : Site)) ++ gadgetSites false ++
        ((routeSwaps B a b).map fun t => ((0, t, true, 0) : Site)).reverse)).map
      ⇑(MvPolynomial.eval (targets (-z - z⁻¹)))) (placeDiag B a b (gE (-z - z⁻¹)))
    rw [siteWordPoly_route_map_eval z r (4 * B) 1 h0]
    exact actsOnCode_route_gadget hz0 h4 (by omega) hw ha hb hab false
  · obtain ⟨hb, hab⟩ := hop.2 (show (6 : ℕ) ≤ 7 by omega)
    change ActsOnCode h4 ((siteWordPoly z r (4 * B) 1
      ((routeSwaps B a b).map (fun t => ((0, t, true, 0) : Site)) ++ gadgetSites true ++
        ((routeSwaps B a b).map fun t => ((0, t, true, 0) : Site)).reverse)).map
      ⇑(MvPolynomial.eval (targets (-z - z⁻¹)))) (placeDiag B a b (gO (-z - z⁻¹)))
    rw [siteWordPoly_route_map_eval z r (4 * B) 1 h0]
    exact actsOnCode_route_gadget hz0 h4 (by omega) hw ha hb hab true

/-- **The site word of a network acts on the code as the network.** At the point `targets`, the
matrix of polynomials of the site word of a list of code operators on `B` blocks acts on the
code as the matrix of the list. -/
theorem actsOnCode_siteWordPoly_netSites {z : ℂ} (hz0 : z ≠ 0) {B : ℕ} (h4 : 4 ≤ r)
    (hr : 4 * B < r) (hw : ∀ j, 0 < j → j < r → weight (-z - z⁻¹) j ≠ 0) (ops : List CodeOp)
    (hops : ∀ op ∈ ops, op.2.1 < B ∧ (6 ≤ op.1.val → op.2.2 < B ∧ op.2.1 ≠ op.2.2)) :
    ActsOnCode h4
      ((siteWordPoly z r (4 * B) 1 (netSites B ops)).map
        ⇑(MvPolynomial.eval (targets (-z - z⁻¹))))
      (netMatrix (-z - z⁻¹) B ops) := by
  have e : ∀ l : List CodeOp,
      (siteWordPoly z r (4 * B) 1 (l.flatMap (opSites B))).map
          ⇑(MvPolynomial.eval (targets (-z - z⁻¹))) =
        (l.map fun op => (siteWordPoly z r (4 * B) 1 (opSites B op)).map
          ⇑(MvPolynomial.eval (targets (-z - z⁻¹)))).prod := by
    intro l
    induction l with
    | nil =>
      rw [List.flatMap_nil, List.map_nil, List.prod_nil, siteWordPoly_map_eval, List.map_nil,
        List.prod_nil]
    | cons op l ih =>
      rw [List.flatMap_cons, siteWordPoly_append, Matrix.map_mul, ih, List.map_cons,
        List.prod_cons]
  unfold netSites
  rw [e]
  exact actsOnCode_netMatrix (-z - z⁻¹) _ ops fun op hop =>
    actsOnCode_siteWordPoly_opSites hz0 h4 hr hw op (hops op hop)

/-- **The entry of the site word of a network at the zero word.** At the point `targets`, the
entry of the matrix of polynomials of the site word of a list of code operators at the code walk
of the zero word is the entry of the matrix of the list at the zero word. -/
theorem siteWordPoly_netSites_apply_codeWalk {z : ℂ} (hz0 : z ≠ 0) {B : ℕ} (h4 : 4 ≤ r)
    (hr : 4 * B < r) (hw : ∀ j, 0 < j → j < r → weight (-z - z⁻¹) j ≠ 0) (ops : List CodeOp)
    (hops : ∀ op ∈ ops, op.2.1 < B ∧ (6 ≤ op.1.val → op.2.2 < B ∧ op.2.1 ≠ op.2.2)) :
    MvPolynomial.eval (targets (-z - z⁻¹))
        (siteWordPoly z r (4 * B) 1 (netSites B ops) (codeWalk h4 fun _ => false)
          (codeWalk h4 fun _ => false)) =
      netMatrix (-z - z⁻¹) B ops (fun _ => false) fun _ => false :=
  (actsOnCode_siteWordPoly_netSites hz0 h4 hr hw ops hops).apply_codeWalk _ _

end JonesRep.Generic
