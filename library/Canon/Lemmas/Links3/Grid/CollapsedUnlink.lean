/-
The collapsed grid homology of the unlink of two components.
-/
import Canon.Lemmas.Grid.HopfFourVariables
import Canon.Lemmas.Grid.UnlinkFour
import Canon.Lemmas.Links3.Grid.CollapsedGrading

/-!
# The collapsed grid homology of the unlink

For the grid diagram `Grid.Diagram.unlinkFour` of the unlink of two components the collapsed grid
homology has two linearly independent elements of bidegrees `(0, 0)` and `(-1, 0)`.  They are the
classes of two grid states.  No power of the variable kills them: a function `c` on the grid states
whose sum over the ends of the counted rectangles that leave any given state vanishes defines, with
the values of the coefficients at `V = (1, …, 1)`, a functional that vanishes on boundaries.

## Main results

* `Published3.Grid.X_pow_smul_ne_zero`: classes that no power of the variable kills.
* `Published3.Grid.unlinkFour_exists_linearIndependent`: the unlink of two components.
-/

namespace Published3

namespace Grid

open MvPolynomial

variable {n l : ℕ}

/-- A function `c` on the grid states that sums to zero over the ends of the empty rectangles
without `X` that leave any given state: the sum of `c` times the coefficients at `V = (1, …, 1)`
vanishes on boundaries. -/
theorem sum_mul_eval_minusDifferential (G : Grid.Diagram n) (c : Equiv.Perm (Fin n) → ZMod 2)
    (hc : ∀ y : Equiv.Perm (Fin n), (∑ a : Fin n, ∑ b : Fin n,
      if a ≠ b ∧ (∀ i, Grid.InOpenArc a b i → ¬ Grid.InOpenArc (y a) (y b) (y i)) ∧
          ∀ i, ¬ (Grid.InArc a b i ∧ Grid.InArc (y a) (y b) (G.X i)) then
        c (y * Equiv.swap a b) else 0) = 0)
    (v : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    ∑ x, c x * eval 1 (G.minusDifferential (ZMod 2) (fun _ => 1) v x) = 0 := by
  rw [G.minusDifferential_eq (ZMod 2) _ (Grid.isSignFunction_of_two_eq_zero (by decide) _)]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    simp only [map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib, hv, hw, add_zero]
  | single y p =>
    have hp : Finsupp.single y p = p • Finsupp.single y (1 : MvPolynomial (Fin n) (ZMod 2)) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have key : ∑ x, c x * eval 1 (G.gradedDifferential (ZMod 2) (fun _ => 1)
        (Finsupp.single y 1) x) = 0 := by
      refine Eq.trans ?_ (hc y)
      unfold Grid.Diagram.gradedDifferential
      rw [Grid.linearCombination_sum_emptyRect_poly_single]
      simp only [Finsupp.finsetSum_apply, map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : a ≠ b ∧ (∀ i, Grid.InOpenArc a b i → ¬ Grid.InOpenArc (y a) (y b) (y i)) ∧
          ∀ i, ¬ (Grid.InArc a b i ∧ Grid.InArc (y a) (y b) (G.X i))
      · simp only [if_pos h, Grid.Diagram.colSign_mvPolynomial_zmod_two _ y a b h.1 h.2.1, one_mul]
        rw [Finset.sum_eq_single (y * Equiv.swap a b)]
        · rw [Finsupp.single_eq_same, map_prod, Finset.prod_eq_one, mul_one]
          intro i _
          rw [map_pow, eval_X, Pi.one_apply, one_pow]
        · intro x _ hx
          rw [Finsupp.single_eq_of_ne hx, map_zero, mul_zero]
        · exact fun h' => absurd (Finset.mem_univ _) h'
      · simp only [if_neg h, Finsupp.zero_apply, map_zero, mul_zero, Finset.sum_const_zero]
    rw [hp, map_smul]
    simp only [Finsupp.smul_apply, smul_eq_mul, map_mul]
    rw [← mul_zero (eval 1 p), ← key, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

/-- A cycle whose coefficients at `V = (1, …, 1)` have, with such a function `c`, the sum one
defines a class of the collapsed grid homology that no power of the variable kills. -/
theorem X_pow_smul_ne_zero (G : Grid.Diagram n) (marked : Fin (l + 1) → Fin n)
    (c : Equiv.Perm (Fin n) → ZMod 2)
    (hc : ∀ y : Equiv.Perm (Fin n), (∑ a : Fin n, ∑ b : Fin n,
      if a ≠ b ∧ (∀ i, Grid.InOpenArc a b i → ¬ Grid.InOpenArc (y a) (y b) (y i)) ∧
          ∀ i, ¬ (Grid.InArc a b i ∧ Grid.InArc (y a) (y b) (G.X i)) then
        c (y * Equiv.swap a b) else 0) = 0)
    {v : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hv : collapsedDifferential G marked ((collapseRelations marked).mkQ v) = 0)
    (h : ∑ x, c x * eval 1 (v x) = 1) (k : ℕ) :
    (Polynomial.X : Polynomial (ZMod 2)) ^ k •
      (show collapsedHomology G marked from Submodule.Quotient.mk ⟨_, hv⟩) ≠ 0 := by
  intro h0
  rw [collapsedHomology_smul, map_pow, Polynomial.aeval_X] at h0
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  have h1 := (mem_collapseRelations_iff marked _).1 ((Submodule.Quotient.eq _).1 hw)
  have h2 := sum_mul_eval_minusDifferential G c hc u
  have h3 : ∀ x, eval 1 (G.minusDifferential (ZMod 2) (fun _ => 1) u x) = eval 1 (v x) := by
    intro x
    have h4 := congrArg (eval (1 : Fin n → ZMod 2)) (h1 x)
    rw [eval_rename, map_zero, Finsupp.sub_apply, map_sub, sub_eq_zero] at h4
    refine h4.trans ?_
    change eval 1 (((X (marked 0) : MvPolynomial (Fin n) (ZMod 2)) ^ k • v) x) = _
    rw [Finsupp.smul_apply, smul_eq_mul, map_mul, map_pow, eval_X, Pi.one_apply, one_pow, one_mul]
  simp only [h3] at h2
  exact one_ne_zero (h.symm.trans h2)

/-- A monomial lowers the bidegree by a multiple of `(2, 1)`. -/
theorem monomial_smul_mem_collapsedHomologyPiece (G : Grid.Diagram n) (marked : Fin (l + 1) → Fin n)
    {d s : ℤ} {ξ : collapsedHomology G marked} (hξ : ξ ∈ collapsedHomologyPiece G marked d s)
    (k : ℕ) (a : ZMod 2) : Polynomial.monomial k a • ξ ∈
      collapsedHomologyPiece G marked (d - 2 * k) (s - k) := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by
    revert a
    decide
  · rw [Polynomial.monomial_zero_right, zero_smul]
    exact zero_mem _
  · rw [Polynomial.monomial_one_right_eq_X_pow]
    induction k with
    | zero => simpa using hξ
    | succ k ih =>
      have h := X_smul_mem_collapsedHomologyPiece G marked ih
      rw [← mul_smul, ← pow_succ'] at h
      have h1 : d - 2 * ((k + 1 : ℕ) : ℤ) = d - 2 * k - 2 := by push_cast; ring
      have h2 : s - ((k + 1 : ℕ) : ℤ) = s - k - 1 := by push_cast; ring
      rwa [h1, h2]

/-- Two homogeneous elements that no power of the variable kills and whose multiples never have the
same bidegree are linearly independent. -/
theorem linearIndependent_pair (G : Grid.Diagram n) (marked : Fin (l + 1) → Fin n) {d s d' s' : ℤ}
    (hd : ∀ k k' : ℕ, (d - 2 * k, s - (k : ℤ)) ≠ (d' - 2 * k', s' - (k' : ℤ)))
    {ξ η : collapsedHomology G marked} (hξ : ξ ∈ collapsedHomologyPiece G marked d s)
    (hη : η ∈ collapsedHomologyPiece G marked d' s')
    (hξ0 : ∀ k : ℕ, (Polynomial.X : Polynomial (ZMod 2)) ^ k • ξ ≠ 0)
    (hη0 : ∀ k : ℕ, (Polynomial.X : Polynomial (ZMod 2)) ^ k • η ≠ 0) :
    LinearIndependent (Polynomial (ZMod 2)) ![ξ, η] := by
  have key : ∀ {d s d' s' : ℤ}
      (_ : ∀ k k' : ℕ, (d - 2 * k, s - (k : ℤ)) ≠ (d' - 2 * k', s' - (k' : ℤ)))
      {ξ η : collapsedHomology G marked} (_ : ξ ∈ collapsedHomologyPiece G marked d s)
      (_ : η ∈ collapsedHomologyPiece G marked d' s')
      (_ : ∀ k : ℕ, (Polynomial.X : Polynomial (ZMod 2)) ^ k • ξ ≠ 0) (p q : Polynomial (ZMod 2)),
      p • ξ + q • η = 0 → p = 0 := by
    intro d s d' s' hd ξ η hξ hη hξ0 p q h
    ext k
    let M : ℤ × ℤ → AddSubgroup (collapsedHomology G marked) :=
      fun p => collapsedHomologyPiece G marked p.1 p.2
    let _ : DirectSum.Decomposition M :=
      (collapsedHomologyPiece_isInternal G marked).chooseDecomposition
    let π : collapsedHomology G marked →+ collapsedHomology G marked :=
      (M (d - 2 * k, s - k)).subtype.comp ((DFinsupp.evalAddMonoidHom (d - 2 * k, s - (k : ℤ))).comp
        (DirectSum.decomposeAddEquiv M).toAddMonoidHom)
    have hsame : ∀ ζ ∈ M (d - 2 * k, s - k), π ζ = ζ := fun ζ hζ =>
      DirectSum.decompose_of_mem_same M hζ
    have hne : ∀ g, g ≠ (d - 2 * k, s - (k : ℤ)) → ∀ ζ ∈ M g, π ζ = 0 := fun g hg ζ hζ =>
      DirectSum.decompose_of_mem_ne M hζ hg
    have h1 := congrArg π h
    rw [p.as_sum_support, q.as_sum_support, Finset.sum_smul, Finset.sum_smul, map_add, map_sum,
      map_sum, map_zero, Finset.sum_eq_zero (s := q.support) fun i _ => hne _ (hd k i).symm _
        (monomial_smul_mem_collapsedHomologyPiece G marked hη i _), add_zero,
      Finset.sum_eq_single k] at h1
    · rw [hsame _ (monomial_smul_mem_collapsedHomologyPiece G marked hξ k _)] at h1
      have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rw [Polynomial.coeff_zero]
      refine (hcases (p.coeff k)).resolve_right fun hk => hξ0 k ?_
      rwa [hk, Polynomial.monomial_one_right_eq_X_pow] at h1
    · intro i _ hi
      refine hne (d - 2 * i, s - i) (fun he => hi ?_) _
        (monomial_smul_mem_collapsedHomologyPiece G marked hξ i _)
      have := congrArg Prod.snd he
      simpa using this
    · intro hk
      rw [Polynomial.notMem_support_iff.1 hk, Polynomial.monomial_zero_right, zero_smul, map_zero]
  exact LinearIndependent.pair_iff.2 fun p q h => ⟨key hd hξ hη hξ0 p q h,
    key (fun k k' => (hd k' k).symm) hη hξ hη0 q p (by rwa [add_comm])⟩

/-- Over the field with two elements a grid state is a cycle if the empty rectangles without `X`
that leave it come in pairs of complementary ones, with the same `O`s. -/
theorem minusDifferential_single_eq_zero (G : Grid.Diagram n) (x : Equiv.Perm (Fin n))
    (h : ∀ a b, a ≠ b ∧ (∀ i, Grid.InOpenArc a b i → ¬ Grid.InOpenArc (x a) (x b) (x i)) ∧
        (∀ i, ¬ (Grid.InArc a b i ∧ Grid.InArc (x a) (x b) (G.X i))) →
      (b ≠ a ∧ (∀ i, Grid.InOpenArc b a i → ¬ Grid.InOpenArc (x b) (x a) (x i)) ∧
        (∀ i, ¬ (Grid.InArc b a i ∧ Grid.InArc (x b) (x a) (G.X i)))) ∧
      ∀ i, (Grid.InArc a b i ∧ Grid.InArc (x a) (x b) (G.O i)) ↔
        (Grid.InArc b a i ∧ Grid.InArc (x b) (x a) (G.O i))) :
    G.minusDifferential (ZMod 2) (fun _ => 1) (Finsupp.single x 1) = 0 := by
  rw [G.minusDifferential_eq (ZMod 2) _ (Grid.isSignFunction_of_two_eq_zero (by decide) _)]
  unfold Grid.Diagram.gradedDifferential
  rw [Grid.linearCombination_sum_emptyRect_poly_single, ← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp he => hp ?_)
    (fun p _ => Finset.mem_univ _) fun p _ => Prod.swap_swap p
  · obtain ⟨a, b⟩ := p
    by_cases hab : a ≠ b ∧ (∀ i, Grid.InOpenArc a b i → ¬ Grid.InOpenArc (x a) (x b) (x i)) ∧
        (∀ i, ¬ (Grid.InArc a b i ∧ Grid.InArc (x a) (x b) (G.X i)))
    · obtain ⟨hba, hO⟩ := h a b hab
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [if_pos hab, if_pos hba, Grid.Diagram.colSign_mvPolynomial_zmod_two _ x a b hab.1 hab.2.1,
        Grid.Diagram.colSign_mvPolynomial_zmod_two _ x b a hba.1 hba.2.1, Equiv.swap_comm b a,
        ← Finsupp.single_add]
      simp only [hO, CharTwo.add_self_eq_zero, Finsupp.single_zero]
    · have hba : ¬ (b ≠ a ∧ (∀ i, Grid.InOpenArc b a i → ¬ Grid.InOpenArc (x b) (x a) (x i)) ∧
          (∀ i, ¬ (Grid.InArc b a i ∧ Grid.InArc (x b) (x a) (G.X i)))) := fun hba =>
        hab (h b a hba).1
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [if_neg hab, if_neg hba, add_zero]
  · refine if_neg fun hab => hab.1 ?_
    exact (congrArg Prod.snd he)

set_option maxRecDepth 100000 in
/-- **The unlink of two components.** For its grid diagram of grid number four, with the `O`s of the
columns `0` and `1` chosen, the collapsed grid homology has two elements that are linearly
independent over `𝔽₂[U]`, of bidegrees `(0, 0)` and `(-1, 0)`. -/
theorem unlinkFour_exists_linearIndependent :
    ∃ ξ ∈ collapsedHomologyPiece Grid.Diagram.unlinkFour ![0, 1] 0 0,
      ∃ η ∈ collapsedHomologyPiece Grid.Diagram.unlinkFour ![0, 1] (-1) 0,
        LinearIndependent (Polynomial (ZMod 2)) ![ξ, η] := by
  have hcycle : ∀ x : Equiv.Perm (Fin 4), x = Equiv.swap 1 3 ∨ x = 1 →
      Grid.Diagram.unlinkFour.minusDifferential (ZMod 2) (fun _ => 1) (Finsupp.single x 1) = 0 := by
    intro x hx
    refine minusDifferential_single_eq_zero _ x ?_
    revert x
    decide +kernel
  have hcycle' : ∀ x : Equiv.Perm (Fin 4), x = Equiv.swap 1 3 ∨ x = 1 →
      collapsedDifferential Grid.Diagram.unlinkFour ![0, 1]
        ((collapseRelations ![0, 1]).mkQ (Finsupp.single x 1)) = 0 := fun x hx => by
    refine (Submodule.mapQ_apply _ _ _ _).trans ?_
    rw [hcycle x hx, Submodule.Quotient.mk_zero]
  have hpiece : ∀ x : Equiv.Perm (Fin 4), (hx : x = Equiv.swap 1 3 ∨ x = 1) →
      (show collapsedHomology Grid.Diagram.unlinkFour ![0, 1] from
        Submodule.Quotient.mk ⟨_, hcycle' x hx⟩) ∈
        collapsedHomologyPiece Grid.Diagram.unlinkFour ![0, 1]
          (Grid.Diagram.unlinkFour.maslov x) 0 := by
    intro x hx
    rw [collapsedHomologyPiece_eq]
    refine ⟨⟨_, hcycle' x hx⟩,
      ⟨Finsupp.single x 1, Submodule.subset_span ⟨x, 0, ?_, ?_, rfl⟩, rfl⟩, rfl⟩
    · simp
    · rcases hx with rfl | rfl
      · simp [Grid.Diagram.unlinkFour_alexander_swap]
      · simp [Grid.Diagram.unlinkFour_alexander_one]
  have hξ := hpiece _ (Or.inl rfl)
  have hη := hpiece _ (Or.inr rfl)
  rw [Grid.Diagram.unlinkFour_maslov_swap] at hξ
  rw [Grid.Diagram.unlinkFour_maslov_one] at hη
  have hsum : ∀ (c : Equiv.Perm (Fin 4) → ZMod 2) (x : Equiv.Perm (Fin 4)), c x = 1 →
      ∑ y, c y * eval 1
        ((Finsupp.single x 1 : Equiv.Perm (Fin 4) →₀ MvPolynomial (Fin 4) (ZMod 2)) y) = 1 :=
      fun c x hc => by
    rw [Finset.sum_eq_single x, Finsupp.single_eq_same, hc, map_one, one_mul]
    · intro y _ hy
      rw [Finsupp.single_eq_of_ne hy, map_zero, mul_zero]
    · exact fun h => absurd (Finset.mem_univ x) h
  refine ⟨_, hξ, _, hη, linearIndependent_pair _ _ (fun k k' h => ?_) hξ hη
    (X_pow_smul_ne_zero _ _ (fun x =>
      if x = Equiv.swap 2 3 ∨ x = Equiv.swap 1 3 ∨ x = Equiv.swap 0 3 then 1 else 0)
      (by decide +kernel) _ (hsum _ _ (by decide)))
    (X_pow_smul_ne_zero _ _ (fun x => if x = 1 then 1 else 0) (by decide +kernel) _
      (hsum _ _ (by decide)))⟩
  have := congrArg Prod.fst h
  simp only at this
  omega

end Grid

end Published3
