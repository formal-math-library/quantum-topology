/-
The filtered tilde complex of a grid diagram.
-/
import Canon.Lemmas.Grid.FilteredMonomial
import Canon.Lemmas.Grid.TotalAlexander

/-!
# The filtered tilde complex

The grid complex with all variables set to zero: the vector space over the field with two
elements on the grid states, with the differential that counts the empty rectangles without `O`,
whether or not they contain an `X`.  The Maslov function grades it and the Alexander function
filters it.

## Main results

* `GridConcordance.setVarsZero_differential`: it is the quotient of `C⁻(G)` by the variables.
* `GridConcordance.tildeDifferential_tildeDifferential`: the differential squares to zero.
* `GridConcordance.maslov_tgt_of_tildeCond`, `GridConcordance.totalAlexander_tgt_le_of_tildeCond`:
  its degree and the levels.
-/

namespace GridConcordance

open Grid Finset MvPolynomial

variable {n : ℕ}

/-- An empty rectangle counted by the tilde complex: it contains no `O`. -/
def TildeCond (G : Diagram n) (r : EmptyRectB n) : Prop :=
  ∀ i, r.rect.chain (i, G.O i) = 0

instance (G : Diagram n) (r : EmptyRectB n) : Decidable (TildeCond G r) :=
  inferInstanceAs (Decidable (∀ i, r.rect.chain (i, G.O i) = 0))

/-- The differential of the filtered tilde complex: a grid state goes to the sum of the final
states of the empty rectangles without `O` that leave it. -/
noncomputable def tildeDifferential (G : Diagram n) :
    (Equiv.Perm (Fin n) →₀ ZMod 2) →ₗ[ZMod 2] (Equiv.Perm (Fin n) →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun x =>
    ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x ∧ TildeCond G r), Finsupp.single r.tgt 1

/-- The tilde differential at a grid state. -/
theorem tildeDifferential_single (G : Diagram n) (x : Equiv.Perm (Fin n)) :
    tildeDifferential G (Finsupp.single x 1) =
      ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x ∧ TildeCond G r),
        Finsupp.single r.tgt 1 := by
  simp [tildeDifferential]

/-- The coefficient of the tilde differential from `x` to `y` is the number of empty rectangles
without `O` from `x` to `y`, modulo two. -/
theorem tildeDifferential_single_apply (G : Diagram n) (x y : Equiv.Perm (Fin n)) :
    tildeDifferential G (Finsupp.single x 1) y =
      ((univ.filter fun r : EmptyRectB n => r.src = x ∧ r.tgt = y ∧ TildeCond G r).card :
        ZMod 2) := by
  rw [tildeDifferential_single, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Finset.sum_boole, Finset.filter_filter]
  refine congrArg (fun s : Finset (EmptyRectB n) => (s.card : ZMod 2)) (Finset.filter_congr ?_)
  exact fun r _ => by rw [and_assoc, and_comm (a := TildeCond G r)]

/-- The chains with all variables set to zero. -/
noncomputable def setVarsZero (n : ℕ) :
    (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →ₗ[ZMod 2]
      (Equiv.Perm (Fin n) →₀ ZMod 2) :=
  Finsupp.mapRange.linearMap (Finsupp.lapply (0 : Fin n →₀ ℕ) ∘ₗ
    (basisMonomials (Fin n) (ZMod 2)).repr.toLinearMap)

/-- Setting the variables to zero at a monomial chain. -/
theorem setVarsZero_single_monomial (x : Equiv.Perm (Fin n)) (a : Fin n →₀ ℕ) (c : ZMod 2) :
    setVarsZero n (Finsupp.single x (monomial a c)) =
      if a = 0 then Finsupp.single x c else 0 := by
  have h : (Finsupp.lapply (0 : Fin n →₀ ℕ) ∘ₗ
      (basisMonomials (Fin n) (ZMod 2)).repr.toLinearMap) (monomial a c) =
      if a = 0 then c else 0 := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply]
    exact MvPolynomial.coeff_monomial 0 a c
  simp only [setVarsZero, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
  rw [h]
  split_ifs <;> simp

/-- Setting the variables to zero is surjective. -/
theorem setVarsZero_surjective (n : ℕ) : Function.Surjective (setVarsZero n) := fun z => by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a + b, map_add _ _ _⟩
  | single x c =>
    exact ⟨Finsupp.single x (monomial 0 c), by rw [setVarsZero_single_monomial, if_pos rfl]⟩

/-- The exponent of a rectangle vanishes exactly when it contains no `O`. -/
theorem oExponent_eq_zero_iff (G : Diagram n) (r : EmptyRectB n) :
    G.oExponent r.rect = 0 ↔ TildeCond G r := by
  refine ⟨fun h i => ?_, fun h => Finsupp.ext fun i => ?_⟩
  · rw [← G.coe_oExponent, h]; rfl
  · have := G.coe_oExponent r.rect i
    rw [h i] at this
    exact_mod_cast this

/-- **Setting all the variables to zero carries the differential of `C⁻(G)` to the tilde
differential.** -/
theorem setVarsZero_differential (G : Diagram n)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    setVarsZero n (G.differential (ZMod 2) (fun _ => 1) c) =
      tildeDifferential G (setVarsZero n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x p =>
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => simp only [Finsupp.single_add, map_add, hp, hq]
    | monomial a c =>
      have hac : Finsupp.single x (monomial a c) =
          c • Finsupp.single x (monomial a (1 : ZMod 2)) := by
        rw [Finsupp.smul_single, smul_monomial, smul_eq_mul, mul_one]
      rw [hac, LinearMap.map_smul_of_tower, map_smul, map_smul, map_smul,
        G.differential_single_monomial, map_sum, setVarsZero_single_monomial]
      congr 1
      by_cases ha : a = 0
      · rw [if_pos ha, tildeDifferential_single, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [map_smul, setVarsZero_single_monomial, ha, zero_add, oExponent_eq_zero_iff]
        by_cases hr : TildeCond G r <;> simp [hr]
      · rw [if_neg ha, map_zero]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [map_smul, setVarsZero_single_monomial, if_neg, smul_zero]
        exact fun h => ha (add_eq_zero.1 h).1

/-- **The tilde differential squares to zero.** -/
theorem tildeDifferential_tildeDifferential (G : Diagram n) (z : Equiv.Perm (Fin n) →₀ ZMod 2) :
    tildeDifferential G (tildeDifferential G z) = 0 := by
  obtain ⟨c, rfl⟩ := setVarsZero_surjective n z
  rw [← setVarsZero_differential, ← setVarsZero_differential]
  have h := LinearMap.congr_fun
    (G.differential_comp_differential_of_two_eq_zero (ZMod 2) (by decide) fun _ => 1) c
  rw [LinearMap.comp_apply] at h
  rw [h]
  simp

/-- A rectangle without `O` lowers the Maslov grading by one. -/
theorem maslov_tgt_of_tildeCond (G : Diagram n) {r : EmptyRectB n} (hr : TildeCond G r) :
    G.maslov r.tgt = G.maslov r.src - 1 := by
  have h := G.maslov_src r
  rw [Finset.sum_eq_zero fun i _ => hr i] at h
  omega

/-- A rectangle without `O` does not raise the Alexander grading. -/
theorem totalAlexander_tgt_le_of_tildeCond (G : Diagram n) {r : EmptyRectB n}
    (hr : TildeCond G r) : G.totalAlexander r.tgt ≤ G.totalAlexander r.src := by
  have h : (G.totalAlexander r.src : ℚ) - G.totalAlexander r.tgt =
      ((∑ c, ∑ i ∈ G.columns c, r.rect.chain (i, G.X i) : ℤ) : ℚ) := by
    rw [G.totalAlexander_cast, G.totalAlexander_cast, ← Finset.sum_sub_distrib, Int.cast_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [G.alexander_src_sub_tgt r c]
    simp [hr _]
  have h0 : (0 : ℤ) ≤ ∑ c, ∑ i ∈ G.columns c, r.rect.chain (i, G.X i) :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun i _ => by
      rcases r.rect.chain_eq_zero_or_eq_one (i, G.X i) with h | h <;> simp [h]
  have h1 : (0 : ℚ) ≤ (G.totalAlexander r.src : ℚ) - G.totalAlexander r.tgt := by
    rw [h]; exact_mod_cast h0
  exact_mod_cast sub_nonneg.1 h1

/-- The tilde differential carries states of grading `d` and level at most `a` to chains of
grading `d - 1` and level at most `a`. -/
theorem tildeDifferential_mem_supported (G : Diagram n) {d a : ℤ}
    {z : Equiv.Perm (Fin n) →₀ ZMod 2}
    (hz : z ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | G.maslov x = d ∧ G.totalAlexander x ≤ a}) :
    tildeDifferential G z ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {x | G.maslov x = d - 1 ∧ G.totalAlexander x ≤ a} := by
  rw [Finsupp.supported_eq_span_single] at hz
  induction hz using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, hx, rfl⟩ := hc
    rw [tildeDifferential_single]
    refine Submodule.sum_mem _ fun r hr => Finsupp.single_mem_supported _ _ ?_
    obtain ⟨rfl, hT⟩ := (Finset.mem_filter.1 hr).2
    exact ⟨by rw [maslov_tgt_of_tildeCond G hT, hx.1],
      (totalAlexander_tgt_le_of_tildeCond G hT).trans hx.2⟩
  | zero => simp
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | smul c p _ hp => rw [map_smul]; exact Submodule.smul_mem _ _ hp

end GridConcordance
