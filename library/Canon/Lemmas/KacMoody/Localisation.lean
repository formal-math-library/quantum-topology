/-
The 2-Kac–Moody algebra is a localisation of the 2-category `A₁`.
-/
import Canon.KacMoody.RightDualCrossing
import Canon.Lemmas.Bicategory.PresentedRestrict
import Canon.Lemmas.CategoryTheory.BorderedMatrix
import Canon.Lemmas.KacMoody.Brundan.Subst
import Canon.Lemmas.KacMoody.CandidateUnit

/-!
# The 2-Kac–Moody algebra as a localisation

Rouquier deduces the 2-Kac–Moody algebra `KacMoody.A` from the 2-category `KacMoody.A1` by
inverting the 2-morphisms `σ_st` for `s ≠ t` and the maps `ρ_{s,μ}` between direct sums. In
`KacMoody.A` the entries of the inverse matrices are further generators. This file shows that it
has the universal property of the localisation: a strict `k`-linear 2-functor from `A₁` extends to
`A`, and then uniquely, if and only if it makes `σ_st` and `ρ_{s,μ}` invertible.

## Main definitions

* `KacMoody.A1.inclusion`: the strict 2-functor from `A₁` to `A`.

## Main results

* `KacMoody.A1.existsUnique_comp_inclusion_eq_iff`: the universal property.
* `KacMoody.satisfies_invRel_iff`: the relations `KacMoody.invRel` for the further generators say
  that their values are inverse to those of `σ_ij` and `ρ_{i,λ}`.
* `KacMoody.ext_of_coreValues_eq` and `KacMoody.exists_coreValues_eq`: values of the dots,
  crossings, units and counits extend in at most one way to the further generators, and do so if
  `σ_ij` and `ρ_{i,λ}` have invertible values.
-/

noncomputable section

open CategoryTheory Bicategory PresentedBicategory

namespace KacMoody

universe u v w w' w₁ v₁ u₁

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {B : Type u₁} [Bicategory.{w₁, v₁} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)]

section Values

/-- The word `E_i F_i` preserves the weight. -/
theorem wordAct_EF (i : I) (lam : X) : wordAct (act α) [(1, i), (-1, i)] lam = lam := by
  simp [wordAct]

/-- The word `F_i E_i` preserves the weight. -/
theorem wordAct_FE (i : I) (lam : X) : wordAct (act α) [(-1, i), (1, i)] lam = lam := by
  simp [wordAct]

variable {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}

variable (k) in
/-- The value of the matrix `ρ_{i,λ}`. -/
def rhoValue (h : I → X →+ ℤ) (E : Values (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) B)
    (i : I) (lam : X) :=
  Mat_.bordered (E.eval (wordAct_EF i lam) (wordAct_FE i lam) (sigma k α lam i i))
    (fun n : Fin (-h i lam).toNat => E.eval (wordAct_nil lam) (wordAct_FE i lam)
      (gen k α lam [] (Gen.unit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [] ^ (n : ℕ)))
    (fun n : Fin (h i lam).toNat => E.eval (wordAct_EF i lam) (wordAct_nil lam)
      (gen k α lam [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) * gen k α lam [] (Gen.counit i) []))

end Values

section Inverse

variable {h : I → X →+ ℤ}
  (E : Values (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) B)

variable (k) in
/-- The matrix of the values of the generators `ψ_{ii}`, `φ_n` and `χ_n`. -/
def invValue (i : I) (lam : X) :=
  Mat_.bordered (E.eval (wordAct_FE i lam) (wordAct_EF i lam) (psi k h lam i i))
    (fun n : Fin (h i lam).toNat => E.eval (wordAct_nil lam) (wordAct_EF i lam) (phi k h lam i n))
    (fun n : Fin (-h i lam).toNat => E.eval (wordAct_FE i lam) (wordAct_nil lam) (chi k h lam i n))

/-- The relations for the further generators of Rouquier's 2-category say that their values are
inverse to those of `σ_ij` and `ρ_{i,λ}`. -/
theorem satisfies_invRel_iff : E.Satisfies (fun lam x y => invRel k α h lam x y) ↔
    (∀ {i j : I} {lam b : X} (hx : wordAct (act α) [(1, i), (-1, j)] lam = b)
      (hy : wordAct (act α) [(-1, j), (1, i)] lam = b), i ≠ j →
      E.eval hx hy (sigma k α lam i j) ≫ E.eval hy hx (psi k h lam i j) = 𝟙 _ ∧
        E.eval hy hx (psi k h lam i j) ≫ E.eval hx hy (sigma k α lam i j) = 𝟙 _) ∧
    ∀ i lam, rhoValue k h E i lam ≫ invValue k E i lam = 𝟙 _ ∧
      invValue k E i lam ≫ rhoValue k h E i lam = 𝟙 _ := by
  constructor
  · intro hE
    have rel {lam b x y} (hx : wordAct (act α) x lam = b) (hy : wordAct (act α) y lam = b) {m}
        (hm : m ∈ invRel k α h lam x y) : E.eval hx hy m = 0 :=
      hE hx hy hm (invRel_subset_cells h lam x y hm)
    refine ⟨fun {i j lam b} hx hy hij => ⟨?_, ?_⟩, fun i lam => ⟨?_, ?_⟩⟩
    · have := rel hx hx (.inl ⟨i, j, hij, rfl, rfl, rfl⟩)
      rwa [map_sub, sub_eq_zero, Values.eval_one,
        E.eval_mul hx hy hx (sigma_mem_cells lam i j) (psi_mem_cells h lam i j)] at this
    · have := rel hy hy (.inr (.inl ⟨i, j, hij, rfl, rfl, rfl⟩))
      rwa [map_sub, sub_eq_zero, Values.eval_one,
        E.eval_mul hy hx hy (psi_mem_cells h lam i j) (sigma_mem_cells lam i j)] at this
    · refine (Mat_.bordered_comp_eq_id_iff _ _ _ _ _ _).2
        ⟨?_, fun n => ?_, fun n => ?_, fun m n => ?_⟩
      · have := rel (wordAct_EF i lam) (wordAct_EF i lam) (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩)))
        rw [map_sub, sub_eq_zero, Values.eval_one, map_add, map_sum, E.eval_mul _ (wordAct_FE i lam)
          _ (sigma_mem_cells lam i i) (psi_mem_cells h lam i i)] at this
        rw [← this]
        refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
        exact (E.eval_mul _ (wordAct_nil lam) _ (dot_pow_mul_counit_mem_cells lam i n)
          (phi_mem_cells h lam i n)).symm
      · rw [← E.eval_mul _ _ (wordAct_nil lam) (sigma_mem_cells lam i i)
          (chi_mem_cells h lam i n)]
        exact rel _ (wordAct_nil lam) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
          ⟨i, n, rfl, rfl, rfl⟩)))))))))
      · rw [← E.eval_mul (wordAct_nil lam) _ _ (unit_mul_dot_pow_mem_cells lam i n)
          (psi_mem_cells h lam i i)]
        exact rel (wordAct_nil lam) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
          ⟨i, n, rfl, rfl, rfl⟩))))))))))
      · rw [← E.eval_mul (wordAct_nil lam) _ (wordAct_nil lam) (unit_mul_dot_pow_mem_cells lam i m)
          (chi_mem_cells h lam i n)]
        split_ifs with hmn
        · subst hmn
          have := rel (wordAct_nil lam) (wordAct_nil lam) (.inr (.inr (.inr (.inr (.inr (.inr (.inr
            (.inr (.inr (.inr (.inr ⟨i, m, rfl, rfl, rfl⟩)))))))))))
          rwa [map_sub, sub_eq_zero, Values.eval_one] at this
        · exact rel (wordAct_nil lam) (wordAct_nil lam) (.inr (.inr (.inr (.inr (.inr (.inr (.inr
            (.inr (.inr (.inr (.inl ⟨i, m, n, hmn, rfl, rfl, rfl⟩)))))))))))
    · refine (Mat_.bordered_comp_eq_id_iff _ _ _ _ _ _).2
        ⟨?_, fun n => ?_, fun n => ?_, fun m n => ?_⟩
      · have := rel (wordAct_FE i lam) (wordAct_FE i lam)
          (.inr (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩))))
        rw [map_sub, sub_eq_zero, Values.eval_one, map_add, map_sum, E.eval_mul _ (wordAct_EF i lam)
          _ (psi_mem_cells h lam i i) (sigma_mem_cells lam i i)] at this
        rw [← this]
        refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
        rw [mul_assoc]
        exact (E.eval_mul _ (wordAct_nil lam) _ (chi_mem_cells h lam i n)
          (unit_mul_dot_pow_mem_cells lam i n)).symm
      · rw [← E.eval_mul _ _ (wordAct_nil lam) (psi_mem_cells h lam i i)
          (dot_pow_mul_counit_mem_cells lam i n), ← mul_assoc]
        exact rel _ (wordAct_nil lam) (.inr (.inr (.inr (.inr (.inl ⟨i, n, rfl, rfl, rfl⟩)))))
      · rw [← E.eval_mul (wordAct_nil lam) _ _ (phi_mem_cells h lam i n) (sigma_mem_cells lam i i)]
        exact rel (wordAct_nil lam) _
          (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, n, rfl, rfl, rfl⟩))))))
      · rw [← E.eval_mul (wordAct_nil lam) _ (wordAct_nil lam) (phi_mem_cells h lam i m)
          (dot_pow_mul_counit_mem_cells lam i n), ← mul_assoc]
        split_ifs with hmn
        · subst hmn
          have := rel (wordAct_nil lam) (wordAct_nil lam) (.inr (.inr (.inr (.inr (.inr (.inr (.inr
            (.inl ⟨i, m, rfl, rfl, rfl⟩))))))))
          rwa [map_sub, sub_eq_zero, Values.eval_one] at this
        · exact rel (wordAct_nil lam) (wordAct_nil lam) (.inr (.inr (.inr (.inr (.inr (.inr (.inl
            ⟨i, n, m, Ne.symm hmn, rfl, rfl, rfl⟩)))))))
  · rintro ⟨hne, hmat⟩ lam b x y hx hy m hm -
    have hmat' (i) := (Mat_.bordered_comp_eq_id_iff _ _ _ _ _ _).1 (hmat i lam).1
    have hmat'' (i) := (Mat_.bordered_comp_eq_id_iff _ _ _ _ _ _).1 (hmat i lam).2
    rcases hm with ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
      ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
      ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩
    · have hz : wordAct (act α) [(-1, j), (1, i)] lam = b := by
        rw [← hx]
        simp [wordAct, sub_add_eq_add_sub]
      rw [map_sub, sub_eq_zero, Values.eval_one,
        E.eval_mul hx hz hx (sigma_mem_cells lam i j) (psi_mem_cells h lam i j)]
      exact (hne hx hz hij).1
    · have hz : wordAct (act α) [(1, i), (-1, j)] lam = b := by
        rw [← hx]
        simp [wordAct, sub_add_eq_add_sub]
      rw [map_sub, sub_eq_zero, Values.eval_one,
        E.eval_mul hx hz hx (psi_mem_cells h lam i j) (sigma_mem_cells lam i j)]
      exact (hne hz hx hij).2
    · obtain rfl : lam = b := (wordAct_EF i lam).symm.trans hx
      rw [map_sub, sub_eq_zero, Values.eval_one, map_add, map_sum, E.eval_mul _ (wordAct_FE i lam) _
        (sigma_mem_cells lam i i) (psi_mem_cells h lam i i), ← (hmat' i).1]
      refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
      exact E.eval_mul _ (wordAct_nil lam) _ (dot_pow_mul_counit_mem_cells lam i n)
        (phi_mem_cells h lam i n)
    · obtain rfl : lam = b := (wordAct_FE i lam).symm.trans hx
      rw [map_sub, sub_eq_zero, Values.eval_one, map_add, map_sum, E.eval_mul _ (wordAct_EF i lam) _
        (psi_mem_cells h lam i i) (sigma_mem_cells lam i i), ← (hmat'' i).1]
      refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
      rw [mul_assoc]
      exact E.eval_mul _ (wordAct_nil lam) _ (chi_mem_cells h lam i n)
        (unit_mul_dot_pow_mem_cells lam i n)
    · obtain rfl : lam = b := (wordAct_nil lam).symm.trans hy
      rw [mul_assoc, E.eval_mul _ (wordAct_EF i lam) _ (psi_mem_cells h lam i i)
        (dot_pow_mul_counit_mem_cells lam i n)]
      exact (hmat'' i).2.1 n
    · obtain rfl : lam = b := (wordAct_nil lam).symm.trans hx
      rw [E.eval_mul _ (wordAct_EF i lam) _ (phi_mem_cells h lam i n) (sigma_mem_cells lam i i)]
      exact (hmat'' i).2.2.1 n
    · obtain rfl : lam = b := (wordAct_nil lam).symm.trans hx
      rw [mul_assoc, E.eval_mul _ (wordAct_EF i lam) _ (phi_mem_cells h lam i n)
        (dot_pow_mul_counit_mem_cells lam i m)]
      exact ((hmat'' i).2.2.2 n m).trans (if_neg (Ne.symm hmn))
    · obtain rfl : lam = b := (wordAct_nil lam).symm.trans hx
      rw [map_sub, sub_eq_zero, Values.eval_one, mul_assoc, E.eval_mul _ (wordAct_EF i lam) _
        (phi_mem_cells h lam i n) (dot_pow_mul_counit_mem_cells lam i n)]
      exact ((hmat'' i).2.2.2 n n).trans (if_pos rfl)
    · obtain rfl : lam = b := (wordAct_nil lam).symm.trans hy
      rw [E.eval_mul _ (wordAct_FE i lam) _ (sigma_mem_cells lam i i) (chi_mem_cells h lam i n)]
      exact (hmat' i).2.1 n
    · obtain rfl : lam = b := (wordAct_nil lam).symm.trans hx
      rw [E.eval_mul _ (wordAct_FE i lam) _ (unit_mul_dot_pow_mem_cells lam i n)
        (psi_mem_cells h lam i i)]
      exact (hmat' i).2.2.1 n
    · obtain rfl : lam = b := (wordAct_nil lam).symm.trans hx
      rw [E.eval_mul _ (wordAct_FE i lam) _ (unit_mul_dot_pow_mem_cells lam i m)
        (chi_mem_cells h lam i n)]
      exact ((hmat' i).2.2.2 m n).trans (if_neg hmn)
    · obtain rfl : lam = b := (wordAct_nil lam).symm.trans hx
      rw [map_sub, sub_eq_zero, Values.eval_one, E.eval_mul _ (wordAct_FE i lam) _
        (unit_mul_dot_pow_mem_cells lam i n) (chi_mem_cells h lam i n)]
      exact ((hmat' i).2.2.2 n n).trans (if_pos rfl)

end Inverse

section Restrict

universe w''

variable [BicategoryLinear k B] {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}

variable (k) in
/-- Values of the dots, crossings, units and counits alone. -/
abbrev coreValues (E : Values (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) B) :
    Values (act α) (Gen.reg (PEmpty.elim.{_, w'' + 1} : PEmpty → X)) (Gen.dom PEmpty.elim)
      (Gen.cod PEmpty.elim) B :=
  E.restrict (Gen.substEx (PEmpty.elim : PEmpty → PreCell k (Letter I) (Gen I X Ex)))

variable (E : Values (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) B)

/-- The value of a diagram of dots, crossings, units and counits. -/
theorem eval_coreValues {lam b : X} {x y : List (Letter I)} (hx : wordAct (act α) x lam = b)
    (hy : wordAct (act α) y lam = b) {m : PreCell k (Letter I) (Gen I X PEmpty)}
    (hm : m ∈ cells k (act α) (Gen.reg (PEmpty.elim.{_, w'' + 1} : PEmpty → X))
      (Gen.dom PEmpty.elim) (Gen.cod PEmpty.elim) lam x y) :
    (coreValues k E).eval hx hy m = E.eval hx hy (subst (Gen.substEx PEmpty.elim) m) :=
  (E.eval_subst (substEx_mem_cells _ fun e => e.elim) hx hy hm).symm

/-- The value of the matrix `ρ_{i,λ}` depends on the dots, crossings, units and counits alone. -/
theorem rhoValue_coreValues (h : I → X →+ ℤ) (i : I) (lam : X) :
    rhoValue k h (coreValues k E) i lam = rhoValue k h E i lam := by
  rw [rhoValue, rhoValue]
  congr 1
  · rw [eval_coreValues _ _ _ (sigma_mem_cells lam i i), subst_substEx_sigma]
  · funext n
    rw [eval_coreValues _ _ _ (unit_mul_dot_pow_mem_cells lam i n)]
    simp
  · funext n
    rw [eval_coreValues _ _ _ (dot_pow_mul_counit_mem_cells lam i n)]
    simp

variable {E} in
/-- The value of a diagram of dots, crossings, units and counits, for given values of these. -/
theorem eval_heq_of_coreValues_eq
    {E' : Values (act α) (Gen.reg (PEmpty.elim.{_, w'' + 1} : PEmpty → X)) (Gen.dom PEmpty.elim)
      (Gen.cod PEmpty.elim) B} (hE : coreValues k E = E') {lam b : X}
    {x y : List (Letter I)} (hx : wordAct (act α) x lam = b) (hy : wordAct (act α) y lam = b)
    {m : PreCell k (Letter I) (Gen I X PEmpty)}
    (hm : m ∈ cells k (act α) (Gen.reg (PEmpty.elim.{_, w'' + 1} : PEmpty → X))
      (Gen.dom PEmpty.elim) (Gen.cod PEmpty.elim) lam x y) :
    E.eval hx hy (subst (Gen.substEx PEmpty.elim) m) ≍ E'.eval hx hy m := by
  subst hE
  exact heq_of_eq (eval_coreValues E hx hy hm).symm

variable {E} in
/-- The value of the matrix `ρ_{i,λ}`, for given values of the dots, crossings, units and
counits. -/
theorem rhoValue_heq_of_coreValues_eq
    {E' : Values (act α) (Gen.reg (PEmpty.elim.{_, w'' + 1} : PEmpty → X)) (Gen.dom PEmpty.elim)
      (Gen.cod PEmpty.elim) B} (hE : coreValues k E = E') (h : I → X →+ ℤ) (i : I) (lam : X) :
    rhoValue k h E i lam ≍ rhoValue k h E' i lam := by
  subst hE
  exact heq_of_eq (rhoValue_coreValues E h i lam).symm

/-- Every common relation comes from the common relation of the same shape between the dots,
crossings, units and counits alone. -/
theorem exists_subst_eq_of_mem_coreRel {Ex' : Type w''}
    (θ : Ex' → PreCell k (Letter I) (Gen I X Ex)) (Q : I → I → MvPolynomial (Fin 2) k) {lam : X}
    {x y : List (Letter I)} {ρ : PreCell k (Letter I) (Gen I X Ex)}
    (hρ : ρ ∈ coreRel k α Q lam x y) :
    ∃ ρ' ∈ coreRel k α Q lam x y, subst (Gen.substEx θ) ρ' = ρ := by
  rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, hil, rfl, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩
  · exact ⟨_, .inl ⟨i, j, rfl, rfl, rfl⟩, by simp [KLRAlgebra.map_evalTwo]⟩
  · exact ⟨_, .inr (.inl ⟨i, j, hij, rfl, rfl, rfl⟩), by simp⟩
  · exact ⟨_, .inr (.inr (.inl ⟨i, j, hij, rfl, rfl, rfl⟩)), by simp⟩
  · exact ⟨_, .inr (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩))), by simp⟩
  · exact ⟨_, .inr (.inr (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩)))), by simp⟩
  · exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inl ⟨i, j, l, hil, rfl, rfl, rfl⟩))))), by simp⟩
  · exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, j, rfl, rfl, rfl⟩)))))),
      by simp [KLRAlgebra.map_divDiff]⟩
  · exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩))))))), by simp⟩
  · exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨i, rfl, rfl, rfl⟩))))))), by simp⟩

/-- The common relations only concern the dots, crossings, units and counits. -/
theorem satisfies_coreRel_iff (Q : I → I → MvPolynomial (Fin 2) k) :
    E.Satisfies (fun lam x y => coreRel k α Q lam x y) ↔
      (coreValues k E).Satisfies fun lam x y => coreRel k α Q lam x y := by
  constructor
  · intro hE lam b x y hx hy m hm hmc
    rw [eval_coreValues E hx hy hmc]
    exact hE hx hy (subst_substEx_mem_coreRel _ Q hm)
      (subst_mem_cells (substEx_mem_cells _ fun e => e.elim) hmc)
  · intro hE lam b x y hx hy m hm hmc
    obtain ⟨n, hn, rfl⟩ := exists_subst_eq_of_mem_coreRel PEmpty.elim Q hm
    have hnc := coreRel_subset_cells (regEx := (PEmpty.elim : PEmpty → X)) (domEx := PEmpty.elim)
      (codEx := PEmpty.elim) Q lam x y hn
    rw [← eval_coreValues E hx hy hnc]
    exact hE hx hy hn hnc

end Restrict

section Unique

/-- A left inverse and a right inverse are equal. -/
private theorem eq_of_comp_eq_id {C : Type*} [Category* C] {P Q : C} {f f' : Q ⟶ P} {g : P ⟶ Q}
    (h : f ≫ g = 𝟙 Q) (h' : g ≫ f' = 𝟙 P) : f = f' := by
  rw [← Category.comp_id f, ← h', ← Category.assoc, h, Category.id_comp]

variable [BicategoryLinear k B] {h : I → X →+ ℤ}

/-- The coefficients of a generator of the free algebra. -/
private theorem coeff_equivMonoidAlgebra_ι {S : Type*} (x : S) :
    ((FreeAlgebra.equivMonoidAlgebraFreeMonoid :
      FreeAlgebra k S ≃ₐ[k] MonoidAlgebra k (FreeMonoid S)) (FreeAlgebra.ι k x)).coeff =
      Finsupp.single (FreeMonoid.of x) 1 := by
  change (FreeAlgebra.lift k (fun y : S => MonoidAlgebra.of k (FreeMonoid S) (FreeMonoid.of y))
    (FreeAlgebra.ι k x)).coeff = _
  rw [FreeAlgebra.lift_ι_apply]
  rfl

/-- A 2-morphism that is another one up to equalities of its ends is invertible if and only if that
one is. -/
private theorem isIso_iff_of_eq_eqToHom {D : Type*} [Category* D] {P P' R R' : D} {g : P ⟶ R'}
    {f : P' ⟶ R} {p : P = P'} {q : R = R'} (e : g = eqToHom p ≫ f ≫ eqToHom q) :
    IsIso g ↔ IsIso f := by
  subst p q e
  simp

/-- Whiskering with an identity on the left changes nothing. -/
private theorem id_whiskerLeft_heq {D : Type u₁} [Bicategory.{w₁, v₁} D] [Bicategory.Strict D]
    {a b : D} {f f' : a ⟶ b} (η : f ⟶ f') : HEq (𝟙 a ◁ η) η := by
  simp only [Bicategory.id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- Whiskering with an identity on the right changes nothing. -/
private theorem whiskerRight_id_heq {D : Type u₁} [Bicategory.{w₁, v₁} D] [Bicategory.Strict D]
    {a b : D} {f f' : a ⟶ b} (η : f ⟶ f') : HEq (η ▷ 𝟙 b) η := by
  simp only [Bicategory.whiskerRight_id, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- The value of a generator with nothing beside it is its cell. -/
private theorem _root_.PresentedBicategory.Values.eval_gen
    (E : Values (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) B)
    {g : Gen I X (InvGen h)}
    (hg : wordAct (act α) (Gen.dom (invDom h) g) (Gen.reg (invReg h) g) =
      wordAct (act α) (Gen.cod (invCod h) g) (Gen.reg (invReg h) g)) :
    E.eval hg rfl (Gen.substEx (fun e : InvGen h => match e with
      | .inl (i, j, lam) => psi k h lam i j
      | .inr (.inl ⟨(i, lam), n⟩) => phi k h lam i n
      | .inr (.inr ⟨(i, lam), n⟩) => chi k h lam i n) g) = E.cell g hg := by
  have key : ∀ m : PreCell k (Letter I) (Gen I X (InvGen h)),
      m = FreeAlgebra.ι k (([] : List (Letter I)), g, ([] : List (Letter I))) →
        E.eval hg rfl m = E.cell g hg := by
    intro m hm
    have hnil (mu : X) : wordAct (act α) ([] : List (Letter I)) mu = mu := rfl
    rw [hm]
    simp [Values.eval, coeff_equivMonoidAlgebra_ι, Values.evalList, hnil, hg]
    apply eq_of_heq
    unfold Values.layer
    repeat first
      | refine HEq.trans (eqToHom_comp_heq _ _) ?_
      | refine HEq.trans (comp_eqToHom_heq _ _) ?_
      | refine HEq.trans (id_whiskerLeft_heq _) ?_
      | refine HEq.trans (whiskerRight_id_heq _) ?_
    exact HEq.rfl
  refine key _ ?_
  clear key
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ |
    ⟨⟨i, lam⟩, n⟩ <;>
  first
  | rfl
  | (simp [Gen.substEx, psi, phi, chi] <;> rfl)

/-- Values of all generators that satisfy the relations of the inverses are determined by those of
the dots, crossings, units and counits. -/
theorem ext_of_coreValues_eq
    {E₁ E₂ : Values (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) B}
    (h₁ : E₁.Satisfies fun lam x y => invRel k α h lam x y)
    (h₂ : E₂.Satisfies fun lam x y => invRel k α h lam x y)
    (he : coreValues k E₁ = coreValues k E₂) : E₁ = E₂ := by
  obtain ⟨obj, map, c₁⟩ := E₁
  obtain ⟨obj₂, map₂, c₂⟩ := E₂
  obtain rfl : obj = obj₂ := congrArg Values.obj he
  obtain rfl : map = map₂ := by injection he
  set E₁ : Values (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) B :=
    ⟨obj, map, c₁⟩ with hE₁
  set E₂ : Values (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) B :=
    ⟨obj, map, c₂⟩ with hE₂
  have hcore {lam b x y} (hx : wordAct (act α) x lam = b) (hy : wordAct (act α) y lam = b)
      {m : PreCell k (Letter I) (Gen I X PEmpty)}
      (hm : m ∈ cells k (act α) (Gen.reg (PEmpty.elim : PEmpty → X)) (Gen.dom PEmpty.elim)
        (Gen.cod PEmpty.elim) lam x y) :
      E₁.eval hx hy (subst (Gen.substEx PEmpty.elim) m) =
        E₂.eval hx hy (subst (Gen.substEx PEmpty.elim) m) :=
    eq_of_heq ((eval_heq_of_coreValues_eq he hx hy hm).trans
      (eval_heq_of_coreValues_eq rfl hx hy hm).symm)
  have hsigma {i j lam b} (hx : wordAct (act α) [(1, i), (-1, j)] lam = b)
      (hy : wordAct (act α) [(-1, j), (1, i)] lam = b) :
      E₁.eval hx hy (sigma k α lam i j) = E₂.eval hx hy (sigma k α lam i j) := by
    simpa using hcore hx hy (sigma_mem_cells lam i j)
  have hrho (i lam) : rhoValue k h E₁ i lam = rhoValue k h E₂ i lam := by
    rw [rhoValue, rhoValue]
    congr 1
    · exact hsigma _ _
    · funext n
      simpa using hcore (wordAct_nil lam) (wordAct_FE i lam) (unit_mul_dot_pow_mem_cells lam i n)
    · funext n
      simpa using hcore (wordAct_EF i lam) (wordAct_nil lam) (dot_pow_mul_counit_mem_cells lam i n)
  have h₁' := (satisfies_invRel_iff _).1 h₁
  have h₂' := (satisfies_invRel_iff _).1 h₂
  have hpsi {i j lam b} (hx : wordAct (act α) [(1, i), (-1, j)] lam = b)
      (hy : wordAct (act α) [(-1, j), (1, i)] lam = b) (hij : i ≠ j) :
      E₁.eval hy hx (psi k h lam i j) = E₂.eval hy hx (psi k h lam i j) := by
    have e₁ := (h₁'.1 hx hy hij).2
    rw [hsigma] at e₁
    exact eq_of_comp_eq_id e₁ (h₂'.1 hx hy hij).1
  have hinv (i lam) : invValue k E₁ i lam = invValue k E₂ i lam := by
    have e₁ := (h₁'.2 i lam).2
    rw [hrho] at e₁
    exact eq_of_comp_eq_id e₁ (h₂'.2 i lam).1
  have move {lam b b' x y} (hb : b = b') (hx : wordAct (act α) x lam = b)
      (hy : wordAct (act α) y lam = b) (hx' : wordAct (act α) x lam = b')
      (hy' : wordAct (act α) y lam = b') {m : PreCell k (Letter I) (Gen I X (InvGen h))}
      (hm : E₁.eval hx hy m = E₂.eval hx hy m) : E₁.eval hx' hy' m = E₂.eval hx' hy' m := by
    subst hb
    exact hm
  refine Values.ext_of_heq (fun _ => rfl) (fun _ _ => HEq.rfl) fun g hg => heq_of_eq ?_
  rw [← E₁.eval_gen (k := k) hg, ← E₂.eval_gen (k := k) hg]
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ |
    ⟨⟨i, lam⟩, n⟩
  · exact (congrArg _ (subst_substEx_gen_dot _ lam [] i [])).symm.trans
      ((hcore hg rfl (gen_dot_mem_cells lam [] i [])).trans
        (congrArg _ (subst_substEx_gen_dot _ lam [] i [])))
  · exact (congrArg _ (subst_substEx_gen_cross _ lam [] i j [])).symm.trans
      ((hcore hg rfl (gen_cross_mem_cells lam [] i j [])).trans
        (congrArg _ (subst_substEx_gen_cross _ lam [] i j [])))
  · exact (congrArg _ (subst_substEx_gen_unit _ lam [] i [])).symm.trans
      ((hcore hg rfl (gen_unit_mem_cells lam [] i [])).trans
        (congrArg _ (subst_substEx_gen_unit _ lam [] i [])))
  · exact (congrArg _ (subst_substEx_gen_counit _ lam [] i [])).symm.trans
      ((hcore hg rfl (gen_counit_mem_cells lam [] i [])).trans
        (congrArg _ (subst_substEx_gen_counit _ lam [] i [])))
  · change E₁.eval hg rfl (psi k h lam i j) = E₂.eval hg rfl (psi k h lam i j)
    rcases eq_or_ne i j with rfl | hij
    · exact move (wordAct_EF i lam).symm _ _ hg rfl (congrFun (congrFun (hinv i lam) none) none)
    · exact hpsi rfl hg hij
  · exact move (wordAct_EF i lam).symm _ _ hg rfl (congrFun (congrFun (hinv i lam) (some n)) none)
  · exact move (wordAct_nil lam).symm _ _ hg rfl (congrFun (congrFun (hinv i lam) none) (some n))

end Unique

section Exists

variable [BicategoryLinear k B] {h : I → X →+ ℤ}

/-- Values of the dots, crossings, units and counits for which `σ_ij` and `ρ_{i,λ}` are invertible
extend to all generators. -/
theorem exists_coreValues_eq
    (E : Values (act α) (Gen.reg (PEmpty.elim : PEmpty → X)) (Gen.dom PEmpty.elim)
      (Gen.cod PEmpty.elim) B)
    (hσ : ∀ {i j : I} {lam b : X} (hx : wordAct (act α) [(1, i), (-1, j)] lam = b)
      (hy : wordAct (act α) [(-1, j), (1, i)] lam = b), i ≠ j →
      IsIso (E.eval hx hy (sigma k α lam i j)))
    (hρ : ∀ i lam, IsIso (rhoValue k h E i lam)) :
    ∃ E' : Values (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) B,
      coreValues k E' = E ∧ E'.Satisfies fun lam x y => invRel k α h lam x y := by
  have move {lam b b' x y} (hb : b = b') {hx : wordAct (act α) x lam = b}
      {hy : wordAct (act α) y lam = b} (f : E.word x hx ⟶ E.word y hy)
      (hx' : wordAct (act α) x lam = b') (hy' : wordAct (act α) y lam = b') :
      ∃ f' : E.word x hx' ⟶ E.word y hy', f' ≍ f := by
    subst hb
    exact ⟨f, HEq.rfl⟩
  have hψ (i j lam) (he : wordAct (act α) [(-1, j), (1, i)] lam =
      wordAct (act α) [(1, i), (-1, j)] lam) :
      ∃ f : E.word [(-1, j), (1, i)] he ⟶ E.word [(1, i), (-1, j)] rfl,
        (i ≠ j → E.eval rfl he (sigma k α lam i j) ≫ f = 𝟙 _ ∧
          f ≫ E.eval rfl he (sigma k α lam i j) = 𝟙 _) ∧
        (i = j → f ≍ inv (rhoValue k h E i lam) none none) := by
    rcases eq_or_ne i j with rfl | hij
    · obtain ⟨f, hf⟩ := move (wordAct_EF i lam).symm (inv (rhoValue k h E i lam) none none) he rfl
      exact ⟨f, fun hij => (hij rfl).elim, fun _ => hf⟩
    · obtain ⟨f, hf⟩ := hσ rfl he hij
      exact ⟨f, fun _ => hf, fun hij' => (hij hij').elim⟩
  have hφ (i lam) (n : Fin (h i lam).toNat) (he : wordAct (act α) [] lam =
      wordAct (act α) [(1, i), (-1, i)] lam) :=
    move (wordAct_EF i lam).symm (inv (rhoValue k h E i lam) (some n) none) he rfl
  have hχ (i lam) (n : Fin (-h i lam).toNat) (he : wordAct (act α) [(-1, i), (1, i)] lam =
      wordAct (act α) [] lam) :=
    move (wordAct_nil lam).symm (inv (rhoValue k h E i lam) none (some n)) he rfl
  choose ψ hψ hψ' using hψ
  choose φ hφ using hφ
  choose χ hχ using hχ
  let E' : Values (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) B :=
    { obj := E.obj
      map := E.map
      cell := fun
        | .inl p, hg => E.cell (.inl p) hg
        | .inr (.inl p), hg => E.cell (.inr (.inl p)) hg
        | .inr (.inr (.inl p)), hg => E.cell (.inr (.inr (.inl p))) hg
        | .inr (.inr (.inr (.inl p))), hg => E.cell (.inr (.inr (.inr (.inl p)))) hg
        | .inr (.inr (.inr (.inr (.inl (i, j, lam))))), hg => ψ i j lam hg
        | .inr (.inr (.inr (.inr (.inr (.inl ⟨(i, lam), n⟩))))), hg => φ i lam n hg
        | .inr (.inr (.inr (.inr (.inr (.inr ⟨(i, lam), n⟩))))), hg => χ i lam n hg }
  have hE' : coreValues k E' = E := by
    refine Values.ext_of_heq (fun _ => rfl) (fun _ _ => HEq.rfl) fun g hg => heq_of_eq ?_
    rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | e
    · exact E'.eval_gen (g := .inl (i, lam)) hg
    · exact E'.eval_gen (g := .inr (.inl (i, j, lam))) hg
    · exact E'.eval_gen (g := .inr (.inr (.inl (i, lam)))) hg
    · exact E'.eval_gen (g := .inr (.inr (.inr (.inl (i, lam))))) hg
    · exact e.elim
  refine ⟨E', hE', (satisfies_invRel_iff E').2 ⟨fun {i j lam b} hx hy hij => ?_, fun i lam => ?_⟩⟩
  · subst hx
    have h₁ : E'.eval rfl hy (sigma k α lam i j) = E.eval rfl hy (sigma k α lam i j) := by
      have := eq_of_heq (eval_heq_of_coreValues_eq hE' rfl hy (sigma_mem_cells lam i j))
      rwa [subst_substEx_sigma] at this
    have h₂ : E'.eval hy rfl (psi k h lam i j) = ψ i j lam hy :=
      E'.eval_gen (g := Gen.extra (.inl (i, j, lam))) hy
    rw [h₁, h₂]
    exact hψ i j lam hy hij
  · have h₁ : rhoValue k h E' i lam = rhoValue k h E i lam :=
      eq_of_heq (rhoValue_heq_of_coreValues_eq hE' h i lam)
    have e₁ {b} (hx : wordAct (act α) [(-1, i), (1, i)] lam = b)
        (hy : wordAct (act α) [(1, i), (-1, i)] lam = b) :
        E'.eval hx hy (psi k h lam i i) ≍ ψ i i lam (hx.trans hy.symm) := by
      subst hy
      exact heq_of_eq (E'.eval_gen (g := Gen.extra (.inl (i, i, lam))) hx)
    have e₂ {b} (n) (hx : wordAct (act α) [] lam = b)
        (hy : wordAct (act α) [(1, i), (-1, i)] lam = b) :
        E'.eval hx hy (phi k h lam i n) ≍ φ i lam n (hx.trans hy.symm) := by
      subst hy
      exact heq_of_eq (E'.eval_gen (g := Gen.extra (.inr (.inl ⟨(i, lam), n⟩))) hx)
    have e₃ {b} (n) (hx : wordAct (act α) [(-1, i), (1, i)] lam = b)
        (hy : wordAct (act α) [] lam = b) :
        E'.eval hx hy (chi k h lam i n) ≍ χ i lam n (hx.trans hy.symm) := by
      subst hy
      exact heq_of_eq (E'.eval_gen (g := Gen.extra (.inr (.inr ⟨(i, lam), n⟩))) hx)
    have h₂ : invValue k E' i lam = inv (rhoValue k h E i lam) := by
      rw [Mat_.eq_bordered (by omega) (inv (rhoValue k h E i lam)), invValue]
      congr 1
      · exact eq_of_heq ((e₁ _ _).trans (hψ' i i lam _ rfl))
      · funext n
        exact eq_of_heq ((e₂ n _ _).trans (hφ i lam n _))
      · funext n
        exact eq_of_heq ((e₃ n _ _).trans (hχ i lam n _))
    rw [h₁, h₂]
    exact ⟨IsIso.hom_inv_id _, IsIso.inv_hom_id _⟩

end Exists

section Functor

variable (k α) (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k)

/-- The strict 2-functor from Rouquier's 2-category `A₁` to the 2-Kac–Moody algebra `A` that keeps
the weights, the words, the dots, the crossings, the units and the counits. -/
def A1.inclusion : StrictPseudofunctor (A1 k α Q) (A k α h Q) :=
  substFunctor (Gen.substEx PEmpty.elim) (substEx_mem_cells _ fun e => e.elim) fun lam x y _ hm _ =>
    mem_ideal_of_mem (.inl (subst_substEx_mem_coreRel _ Q hm))
      (coreRel_subset_cells Q lam x y (subst_substEx_mem_coreRel _ Q hm))

variable {k α h Q} {C : Type u₁} [Bicategory.{max u v w, v₁} C] [Bicategory.Strict C]

/-- The values of the weights, letters and generators of `A₁` under a strict 2-functor. -/
abbrev A1.values (Φ : StrictPseudofunctor (A1 k α Q) C) :
    Values (act α) (Gen.reg (PEmpty.elim : PEmpty → X)) (Gen.dom PEmpty.elim)
      (Gen.cod PEmpty.elim) C :=
  valuesOf (k := k) (R := fun lam x y => coreRel k α Q lam x y) Φ

/-- The values of the weights, letters and generators of `A` under a strict 2-functor. -/
abbrev A.values (Ψ : StrictPseudofunctor (A k α h Q) C) :
    Values (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) C :=
  valuesOf (k := k) (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) Ψ

variable [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  {Φ : StrictPseudofunctor (A1 k α Q) C}

/-- The image of `σ_st` is invertible if and only if its value is. -/
theorem isIso_eval_sigma_iff (hΦ : Φ.toPseudofunctor.IsLinear k) {s t : I} {mu nu : X}
    (hw : mu + α s - α t = nu) (hx : wordAct (act α) [(1, s), (-1, t)] mu = nu)
    (hy : wordAct (act α) [(-1, t), (1, s)] mu = nu) :
    IsIso ((A1.values Φ).eval hx hy (sigma k α mu s t)) ↔
      IsIso (Φ.map₂ (A1.sigma k α Q s t mu nu hw)) :=
  (isIso_iff_of_eq_eqToHom (eval_valuesOf hΦ hx hy (sigma_mem_cells mu s t))).trans
    (iff_of_eq (congrArg (fun f => IsIso (Φ.map₂ f)) (Presented.cellOf_eq_cell _).symm))

/-- The image of the matrix `ρ_{s,μ}` is invertible if and only if its value is. -/
theorem isIso_rhoValue_iff [∀ a b, (Φ.mapFunctor a b).Additive]
    (hΦ : Φ.toPseudofunctor.IsLinear k) (s : I) (mu : X) :
    IsIso (rhoValue k h (A1.values Φ) s mu) ↔
      IsIso ((Φ.mapFunctor (A1.obj k α Q mu) (A1.obj k α Q mu)).mapMat_.map
        (A1.rho k α h Q s mu)) := by
  have word {x : List (Letter I)} (hx : wordAct (act α) x mu = mu) :
      (A1.values Φ).word x hx = Φ.map (A1.ofWord k α Q x mu mu hx) :=
    word_valuesOf (k := k) (R := fun lam x y => coreRel k α Q lam x y) Φ x hx
  refine Iff.trans (iff_of_eq (congrArg _ (Mat_.hom_ext _ _ fun i j => ?_)))
    (Mat_.isIso_eqToHom_iff (C := Φ.obj (A1.obj k α Q mu) ⟶ Φ.obj (A1.obj k α Q mu))
      (P := fun i : Option (Fin (-h s mu).toNat) => Φ.map ((A1.rhoSource k α h Q s mu).X i))
      (P' := fun i => i.elim ((A1.values Φ).word [(1, s), (-1, s)] (wordAct_EF s mu))
        fun _ => (A1.values Φ).word [] (wordAct_nil mu))
      (Q := fun i : Option (Fin (h s mu).toNat) => Φ.map ((A1.rhoTarget k α h Q s mu).X i))
      (Q' := fun i => i.elim ((A1.values Φ).word [(-1, s), (1, s)] (wordAct_FE s mu))
        fun _ => (A1.values Φ).word [] (wordAct_nil mu))
      (Option.rec (word _) fun _ => word _) (Option.rec (word _).symm fun _ => (word _).symm)
      ((Φ.mapFunctor (A1.obj k α Q mu) (A1.obj k α Q mu)).mapMat_.map (A1.rho k α h Q s mu)))
  rcases i with _ | i <;> rcases j with _ | j
  · exact (eval_valuesOf hΦ (wordAct_EF s mu) (wordAct_FE s mu) (sigma_mem_cells mu s s)).trans
      (congrArg (fun f => eqToHom _ ≫ Φ.map₂ f ≫ eqToHom _) (Presented.cellOf_eq_cell _).symm)
  · exact (eval_valuesOf hΦ (wordAct_EF s mu) (wordAct_nil mu)
      (dot_pow_mul_counit_mem_cells mu s j)).trans
        (congrArg (fun f => eqToHom _ ≫ Φ.map₂ f ≫ eqToHom _) (Presented.cellOf_eq_cell _).symm)
  · exact (eval_valuesOf hΦ (wordAct_nil mu) (wordAct_FE s mu)
      (unit_mul_dot_pow_mem_cells mu s i)).trans
        (congrArg (fun f => eqToHom _ ≫ Φ.map₂ f ≫ eqToHom _) (Presented.cellOf_eq_cell _).symm)
  · have e : Φ.map₂ (0 : 𝟙 (A1.obj k α Q mu) ⟶ 𝟙 (A1.obj k α Q mu)) = 0 :=
      (Φ.mapFunctor (A1.obj k α Q mu) (A1.obj k α Q mu)).map_zero _ _
    refine Eq.trans ?_ (congrArg (fun f => eqToHom _ ≫ f ≫ eqToHom _) e.symm)
    exact ((congrArg _ Limits.zero_comp).trans Limits.comp_zero).symm

variable [BicategoryLinear k C]

/-- **The 2-Kac–Moody algebra `A` is the localisation of `A₁` at `σ_st`, for `s ≠ t`, and
`ρ_{s,μ}`.** A strict `k`-linear 2-functor `Φ` from `A₁` is the restriction of exactly one strict
`k`-linear 2-functor from `A` if and only if it makes these 2-morphisms invertible. -/
theorem A1.existsUnique_comp_inclusion_eq_iff (Φ : StrictPseudofunctor (A1 k α Q) C)
    [∀ a b, (Φ.mapFunctor a b).Additive] [∀ a b, Functor.Linear k (Φ.mapFunctor a b)] :
    (∃! Ψ : StrictPseudofunctor (A k α h Q) C,
      Ψ.toPseudofunctor.IsLinear k ∧ (A1.inclusion k α h Q).comp Ψ = Φ) ↔
    (∀ s t, s ≠ t → ∀ mu nu hw, IsIso (Φ.map₂ (A1.sigma k α Q s t mu nu hw))) ∧
      ∀ s mu, IsIso ((Φ.mapFunctor (A1.obj k α Q mu) (A1.obj k α Q mu)).mapMat_.map
        (A1.rho k α h Q s mu)) := by
  have hΦ : Φ.toPseudofunctor.IsLinear k := ⟨fun _ _ => inferInstance, fun _ _ => inferInstance⟩
  have core {Ψ : StrictPseudofunctor (A k α h Q) C} (hΨ : Ψ.toPseudofunctor.IsLinear k)
      (hc : (A1.inclusion k α h Q).comp Ψ = Φ) : coreValues k (A.values Ψ) = A1.values Φ := by
    subst hc
    exact (valuesOf_substFunctor_comp _ _ hΨ).symm
  have inv {Ψ : StrictPseudofunctor (A k α h Q) C} (hΨ : Ψ.toPseudofunctor.IsLinear k) :
      (A.values Ψ).Satisfies fun lam x y => invRel k α h lam x y := by
    intro _ _ _ _ hx hy _ hm
    exact satisfies_valuesOf hΨ hx hy (.inr hm)
  constructor
  · rintro ⟨Ψ, ⟨hΨ, hc⟩, -⟩
    have hv := core hΨ hc
    have hi := (satisfies_invRel_iff _).1 (inv hΨ)
    refine ⟨fun s t hst mu nu hw => ?_, fun s mu => ?_⟩
    · have hx : wordAct (act α) [(1, s), (-1, t)] mu = nu := by
        simp [wordAct, ← hw, sub_add_eq_add_sub]
      have hy : wordAct (act α) [(-1, t), (1, s)] mu = nu := by
        simp [wordAct, ← hw, sub_eq_add_neg]
      rw [← isIso_eval_sigma_iff hΦ hw hx hy, ← hv,
        eval_coreValues _ hx hy (sigma_mem_cells mu s t), subst_substEx_sigma]
      exact ⟨_, hi.1 hx hy hst⟩
    · rw [← isIso_rhoValue_iff hΦ, ← hv, rhoValue_coreValues]
      exact ⟨_, hi.2 s mu⟩
  · rintro ⟨hσ, hρ⟩
    obtain ⟨E, hE, hi⟩ := exists_coreValues_eq (h := h) (A1.values Φ)
      (fun {i j lam b} hx hy hij => by
        have hw : lam + α i - α j = b := by simpa [wordAct, sub_eq_add_neg] using hy
        exact (isIso_eval_sigma_iff hΦ hw hx hy).2 (hσ i j hij lam b hw))
      fun i lam => (isIso_rhoValue_iff hΦ i lam).2 (hρ i lam)
    have hc : E.Satisfies fun lam x y => coreRel k α Q lam x y := by
      rw [satisfies_coreRel_iff, hE]
      exact satisfies_valuesOf hΦ
    have hS : E.Satisfies fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y := by
      intro _ _ _ _ hx hy _ hm hmc
      exact hm.elim (hc hx hy · hmc) (hi hx hy · hmc)
    refine ⟨hS.functor, ⟨hS.isLinear_functor, ?_⟩, fun Ψ hΨ => ?_⟩
    · exact valuesOf_injOn (isLinear_substFunctor_comp _ _ hS.isLinear_functor) hΦ
        ((valuesOf_substFunctor_comp _ _ hS.isLinear_functor).trans
          ((congrArg (coreValues k) hS.valuesOf_functor).trans hE))
    · exact valuesOf_injOn hΨ.1 hS.isLinear_functor ((ext_of_coreValues_eq (inv hΨ.1) hi
        ((core hΨ.1 hΨ.2).trans hE.symm)).trans hS.valuesOf_functor.symm)

end Functor

end KacMoody
