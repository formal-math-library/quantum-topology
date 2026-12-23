/-
The nilHecke ring in the Grothendieck ring: `[a]! [P_{i^(a)}] = [P_i]^a`.
-/
import Canon.KLR.GrothendieckRing
import Canon.Lemmas.KLR.K0.Ring
import Canon.Lemmas.KLR.NilHeckeFactorial
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# The class of a divided power: `[a]! [P_{i^(a)}] = [P_i]^a`

If all strands of `ν` have the colour `i`, the algebra `R(ν)` is a nilHecke ring and its regular
module is the direct sum of `n!` shifted copies of `R(ν) τ_{w_0} x_1^{n-1} ⋯ x_{n-1}`
(`KLRAlgebra.K0.exists_ofIdem_one_eq_sum`, from the dual families of polynomials of
`KLRAlgebra.IsNilHecke.exists_dual_bases`).  The power `[P_i]^a` is the class of this regular
module for `ν = a i` (`KLRAlgebra.K0.divClass_single_pow`).  For a form with `i · i = 2` the
shifts add up to the balanced quantum factorial, and in the Grothendieck ring `K₀(R)`

`[a]! [P_{i^(a)}] = [P_i]^a`

(`KLRAlgebra.K0.qFactorial_smul_divClass`; for the algebras of a graph,
`KLRAlgebra.K0.qFactorial_smul_divClass_graph`), the relation `[a]! θ_i^(a) = θ_i^a` of
Lusztig's algebra for the classes of the divided power sequences (Khovanov–Lauda, §2.2).
-/

universe u v

open scoped DirectSum TensorProduct

namespace KLRAlgebra

open KTheory.GradedK0 IdemModule LaurentPolynomial

section Quantum

/-- The powers of the unit `T` of `ℤ[T, T⁻¹]`, written out. -/
private theorem val_unit_T_zpow (z : ℤ) :
    (((isUnit_T (R := ℤ) 1).unit ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T z := by
  have hinv : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [IsUnit.unit_spec, ← T_add, add_neg_cancel, T_zero]
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]
  | pred n ih => rw [zpow_sub_one, Units.val_mul, ih, hinv, ← T_add, sub_eq_add_neg]

/-- The balanced quantum factorial `[a]!` in the variable `T`, times `T ^ (-a (a - 1) / 2)`, is
the product of the `1 + T ^ (-2) + ⋯ + T ^ (-2 j)` for `j < a`. -/
theorem qFactorial_unit_T_mul (a : ℕ) :
    QuantumGroup.qFactorial (isUnit_T (R := ℤ) 1).unit a * T (-((a.choose 2 : ℕ) : ℤ)) =
      ∏ j ∈ Finset.range a, ∑ s ∈ Finset.range (j + 1), (T (-2) : ℤ[T;T⁻¹]) ^ s := by
  induction a with
  | zero => simp [QuantumGroup.qFactorial]
  | succ a ih =>
    have h1 : QuantumGroup.qFactorial (isUnit_T (R := ℤ) 1).unit (a + 1) =
        QuantumGroup.qFactorial (isUnit_T (R := ℤ) 1).unit a *
          QuantumGroup.qInt (isUnit_T (R := ℤ) 1).unit ((a : ℤ) + 1) := by
      unfold QuantumGroup.qFactorial
      rw [Finset.prod_range_succ]
    have h2 : QuantumGroup.qInt (isUnit_T (R := ℤ) 1).unit ((a : ℤ) + 1) * T (-(a : ℤ)) =
        ∑ s ∈ Finset.range (a + 1), (T (-2) : ℤ[T;T⁻¹]) ^ s := by
      have h3 := QuantumGroup.qInt_natCast (isUnit_T (R := ℤ) 1).unit (a + 1)
      push_cast at h3
      rw [h3, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [val_unit_T_zpow, ← T_add, T_pow]
      congr 1
      ring
    have h4 : (T (-(((a + 1).choose 2 : ℕ) : ℤ)) : ℤ[T;T⁻¹]) =
        T (-((a.choose 2 : ℕ) : ℤ)) * T (-(a : ℤ)) := by
      rw [← T_add, Nat.choose_succ_succ' a 1, Nat.choose_one_right]
      congr 1
      push_cast
      ring
    rw [Finset.prod_range_succ, ← ih, ← h2, h1, h4]
    ring

end Quantum

section Divided

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- `0 + 1 + ⋯ + (n - 1) = n (n - 1) / 2`, as integers. -/
theorem sum_range_cast_eq_choose_two (n : ℕ) :
    (∑ j ∈ Finset.range n, (j : ℤ)) = ((n.choose 2 : ℕ) : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    push_cast
    ring

/-- If all strands of `ν + ν'` have the same colour, the idempotent `1_{ν,ν'}` is `1`. -/
theorem splitIdem_eq_one_of_forall_eq {ν ν' : Multiset I}
    (h : ∀ x ∈ ν + ν', ∀ y ∈ ν + ν', x = y) : splitIdem Q ν ν' = 1 := by
  have hν : ∀ x ∈ ν, ∀ y ∈ ν, x = y := fun x hx y hy =>
    h x (Multiset.mem_add.2 (Or.inl hx)) y (Multiset.mem_add.2 (Or.inl hy))
  have hν' : ∀ x ∈ ν', ∀ y ∈ ν', x = y := fun x hx y hy =>
    h x (Multiset.mem_add.2 (Or.inr hx)) y (Multiset.mem_add.2 (Or.inr hy))
  have := Seq.subsingleton_of_forall_eq hν
  have := Seq.subsingleton_of_forall_eq hν'
  obtain ⟨s⟩ := Seq.nonempty ν
  obtain ⟨s'⟩ := Seq.nonempty ν'
  unfold splitIdem
  rw [Fintype.sum_subsingleton _ s, Fintype.sum_subsingleton _ s',
    idem_eq_one_of_forall_eq Q h]

/-- The strands of the sequence `i^(n) ⋯ i^(n)` all have the colour `i`. -/
theorem eq_of_mem_divContent_replicate (i : I) (a n : ℕ) :
    ∀ x ∈ divContent (List.replicate a (i, n)), x = i := by
  induction a with
  | zero =>
    intro x hx
    exact absurd hx (Multiset.notMem_zero x)
  | succ a ih =>
    intro x hx
    change x ∈ n • ({i} : Multiset I) + divContent (List.replicate a (i, n)) at hx
    rcases Multiset.mem_add.1 hx with h | h
    · rw [Multiset.nsmul_singleton] at h
      exact Multiset.eq_of_mem_replicate h
    · exact ih x h

/-- The sequences `i ⋯ i` with `a` entries and `i^(a)` have the same content. -/
theorem divContent_replicate_one (i : I) (a : ℕ) :
    divContent (List.replicate a (i, 1)) = divContent [(i, a)] := by
  induction a with
  | zero => simp [divContent]
  | succ a ih =>
    change (1 : ℕ) • ({i} : Multiset I) + divContent (List.replicate a (i, 1)) =
      (a + 1) • ({i} : Multiset I) + 0
    rw [ih]
    change (1 : ℕ) • ({i} : Multiset I) + (a • ({i} : Multiset I) + 0) = _
    rw [add_zero, add_zero, add_smul, add_comm]

/-- `⟨i^(a)⟩ = a (a - 1) / 2`. -/
theorem divShift_singleton (i : I) (a : ℕ) : divShift [(i, a)] = ((a.choose 2 : ℕ) : ℤ) := by
  simp [divShift, Nat.choose_two_right]

/-- The idempotent of the sequence `i ⋯ i` is `1`. -/
theorem divIdem_replicate_one (i : I) (a : ℕ) : divIdem Q (List.replicate a (i, 1)) = 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have h : ∀ x ∈ (1 : ℕ) • ({i} : Multiset I) + divContent (List.replicate a (i, 1)),
        ∀ y ∈ (1 : ℕ) • ({i} : Multiset I) + divContent (List.replicate a (i, 1)), x = y :=
      fun x hx y hy => (eq_of_mem_divContent_replicate i (a + 1) 1 x hx).trans
        (eq_of_mem_divContent_replicate i (a + 1) 1 y hy).symm
    change juxt Q ((1 : ℕ) • ({i} : Multiset I)) (divContent (List.replicate a (i, 1)))
      (nilIdem Q i 1 ⊗ₜ[k] divIdem Q (List.replicate a (i, 1))) = 1
    rw [nilIdem_one, ih, ← Algebra.TensorProduct.one_def, juxt_one,
      splitIdem_eq_one_of_forall_eq Q h]

/-- The flip of the idempotent of the sequence `i^(a)` is `τ_{w_0} x_1^{a-1} ⋯ x_{a-1}`. -/
theorem psi_divIdem_singleton (i : I) (a : ℕ) :
    psi Q (divContent [(i, a)]) (divIdem Q [(i, a)]) =
      longCross Q (divContent [(i, a)]) * stairDots Q (divContent [(i, a)]) := by
  have h' : ∀ x ∈ divContent [(i, a)], ∀ y ∈ divContent [(i, a)], x = y := fun x hx y hy =>
    (eq_of_mem_divContent_replicate i 1 a x hx).trans
      (eq_of_mem_divContent_replicate i 1 a y hy).symm
  have h0 : divIdem Q [(i, a)] =
      congr Q (add_zero (a • ({i} : Multiset I))).symm (nilIdem Q i a) := by
    have h := juxt_tmul_one Q (ν := a • ({i} : Multiset I)) (nilIdem Q i a)
    change juxt Q _ _ (nilIdem Q i a ⊗ₜ[k] (1 : KLRAlgebra Q 0)) = _
    rw [← congr_symm_apply Q (add_zero (a • ({i} : Multiset I)))]
    exact (AlgEquiv.eq_symm_apply _).2 h
  have h1 : congr Q (add_zero (a • ({i} : Multiset I))).symm (nilIdem Q i a) =
      stairDots Q (a • ({i} : Multiset I) + 0) * longCross Q (a • ({i} : Multiset I) + 0) := by
    change congr Q _ (stairDots Q _ * longCross Q _) = _
    rw [map_mul, congr_stairDots, congr_longCross]
  exact (congrArg (psi Q (a • ({i} : Multiset I) + 0)) (h0.trans h1)).trans
    (psi_stairDots_mul_longCross Q (ν := a • ({i} : Multiset I) + 0) h')

namespace K0

variable [Fact (IsHomogeneous c Q)]

/-- If all strands of `ν` have the colour `i`, the regular module `R(ν){m}` is the direct sum
of `n!` copies of `R(ν) τ_{w_0} x_1^{n-1} ⋯ x_{n-1}`, shifted by `m - e_j (i · i)`, where the
generating function of the `e_j` is the product of the `1 + q + ⋯ + q ^ j` for `j < n`. -/
theorem exists_ofIdem_one_eq_sum {ν : Multiset I} {i : I} (h : ∀ x ∈ ν, x = i) (m : ℤ) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ),
      (ofIdem (Datum.single (1 : KLRAlgebra Q ν) (one_mul 1) (one_mem_grading c Q ν) m) :
          K₀ c Q ν) =
        ∑ j, ofIdem (Datum.single (longCross Q ν * stairDots Q ν)
          (longCross_mul_stairDots_mul_self Q fun x hx y hy => (h x hx).trans (h y hy).symm)
          (longCross_mul_stairDots_mem_grading Q c h) (m - e j * c i i)) ∧
      ∀ (S : Type) [CommSemiring S] (q : S),
        ∑ j, q ^ e j = ∏ j ∈ Finset.range (Multiset.card ν),
          ∑ s ∈ Finset.range (j + 1), q ^ s := by
  have h' : ∀ x ∈ ν, ∀ y ∈ ν, x = y := fun x hx y hy => (h x hx).trans (h y hy).symm
  have hN := isNilHecke Q h'
  have hX : ∀ a, a < Multiset.card ν →
      dotAt Q ν a ∈ (fun d : ℤ => (grading c Q ν d).toAddSubgroup) (c i i) := fun a ha => by
    rw [dotAt_of_lt Q ha]
    exact dotSum_mem_grading_of_forall_eq Q c h _
  obtain ⟨ι, hι, _, u, v, e, ho, hs, hu, hv, hc⟩ :=
    hN.exists_dual_bases (fun d : ℤ => (grading c Q ν d).toAddSubgroup) (c i i)
      (one_mem_grading c Q ν) (fun _ _ _ _ hx hy => mul_mem_grading c Q ν hx hy) hX
      (n := Multiset.card ν) le_rfl
  rw [← longCross_eq] at ho hs
  have hu' : ∀ j, u j ∈ grading c Q ν (e j * c i i) := hu
  have hv' : ∀ j, v j ∈ grading c Q ν
      ((((Multiset.card ν).choose 2 : ℕ) - (e j : ℤ)) * c i i) := hv
  have hL : longCross Q ν ∈ grading c Q ν (-(((Multiset.card ν).choose 2 : ℕ) * c i i)) := by
    have := longCross_mem_grading Q c h
    rwa [sum_range_cast_eq_choose_two] at this
  have hS : stairDots Q ν ∈ grading c Q ν (((Multiset.card ν).choose 2 : ℕ) * c i i) := by
    have := stairDots_mem_grading Q c h
    rwa [sum_range_cast_eq_choose_two] at this
  have hLSL := longCross_mul_stairDots_mul_longCross Q h'
  refine ⟨ι, hι, e, ?_, hc⟩
  -- the orthogonal idempotents `u j * L * v j`
  have hp : ∀ j, u j * longCross Q ν * v j * (u j * longCross Q ν * v j) =
      u j * longCross Q ν * v j := fun j => by
    have := ho j j
    rw [if_pos rfl] at this
    calc u j * longCross Q ν * v j * (u j * longCross Q ν * v j)
        = u j * (longCross Q ν * v j * u j * longCross Q ν) * v j := by simp only [mul_assoc]
      _ = u j * longCross Q ν * v j := by rw [this]
  have horth : ∀ j l, j ≠ l → u j * longCross Q ν * v j * (u l * longCross Q ν * v l) = 0 :=
    fun j l hjl => by
      have := ho j l
      rw [if_neg hjl] at this
      calc u j * longCross Q ν * v j * (u l * longCross Q ν * v l)
          = u j * (longCross Q ν * v j * u l * longCross Q ν) * v l := by simp only [mul_assoc]
        _ = 0 := by rw [this, mul_zero, zero_mul]
  have hdeg : ∀ j, u j * longCross Q ν * v j ∈ grading c Q ν 0 := fun j => by
    have := mul_mem_grading c Q ν (mul_mem_grading c Q ν (hu' j) hL) (hv' j)
    convert this using 2
    ring
  have hsum : (∑ j ∈ Finset.univ, u j * longCross Q ν * v j) = 1 := hs
  have h1 : (∑ j ∈ Finset.univ, u j * longCross Q ν * v j) *
      (∑ j ∈ Finset.univ, u j * longCross Q ν * v j) =
      ∑ j ∈ Finset.univ, u j * longCross Q ν * v j := by rw [hsum, one_mul]
  have h2 : (∑ j ∈ Finset.univ, u j * longCross Q ν * v j) ∈ grading c Q ν 0 := by
    rw [hsum]
    exact one_mem_grading c Q ν
  rw [ofIdem_single_congr hsum.symm (one_mul 1) (one_mem_grading c Q ν) h1 h2 m,
    ofIdem_single_sum (fun j => u j * longCross Q ν * v j) hp horth hdeg m Finset.univ h1 h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine ofIdem_eq_of_equivalent
    ⟨Matrix.of fun _ _ => u j * longCross Q ν * stairDots Q ν,
      Matrix.of fun _ _ => longCross Q ν * v j, fun _ _ => ?_, fun _ _ => ?_, ?_, ?_⟩
  · have h3 := mul_mem_grading c Q ν (mul_mem_grading c Q ν (hu' j) hL) hS
    change u j * longCross Q ν * stairDots Q ν ∈ grading c Q ν (m - (m - e j * c i i))
    convert h3 using 2
    ring
  · have h3 := mul_mem_grading c Q ν hL (hv' j)
    change longCross Q ν * v j ∈ grading c Q ν (m - e j * c i i - m)
    convert h3 using 2
    ring
  · have h3 : u j * longCross Q ν * stairDots Q ν * (longCross Q ν * v j) =
        u j * longCross Q ν * v j := by
      calc u j * longCross Q ν * stairDots Q ν * (longCross Q ν * v j)
          = u j * (longCross Q ν * stairDots Q ν * longCross Q ν) * v j := by
            simp only [mul_assoc]
        _ = _ := by rw [hLSL]
    exact Matrix.ext fun _ _ => by simpa [Matrix.mul_apply, Datum.single] using h3
  · have h3 : longCross Q ν * v j * (u j * longCross Q ν * stairDots Q ν) =
        longCross Q ν * stairDots Q ν := by
      have := ho j j
      rw [if_pos rfl] at this
      calc longCross Q ν * v j * (u j * longCross Q ν * stairDots Q ν)
          = longCross Q ν * v j * u j * longCross Q ν * stairDots Q ν := by
            simp only [mul_assoc]
        _ = _ := by rw [this]
    exact Matrix.ext fun _ _ => by simpa [Matrix.mul_apply, Datum.single] using h3

/-- If all strands of `ν + ν'` have the same colour, the product in `K₀(R)` of the classes of the
regular modules `R(ν)` and `R(ν')` is the class of the regular module `R(ν + ν')`. -/
theorem of_ofIdem_one_mul [DecidableEq I] {ν ν' : Multiset I}
    (h : ∀ x ∈ ν + ν', ∀ y ∈ ν + ν', x = y) :
    DirectSum.of (K₀ c Q) ν
        (ofIdem (Datum.single (1 : KLRAlgebra Q ν) (one_mul 1) (one_mem_grading c Q ν) 0)) *
      DirectSum.of (K₀ c Q) ν'
        (ofIdem (Datum.single (1 : KLRAlgebra Q ν') (one_mul 1) (one_mem_grading c Q ν') 0)) =
      DirectSum.of (K₀ c Q) (ν + ν')
        (ofIdem (Datum.single (1 : KLRAlgebra Q (ν + ν')) (one_mul 1)
          (one_mem_grading c Q (ν + ν')) 0)) := by
  have he : juxt Q ν ν' ((1 : KLRAlgebra Q ν) ⊗ₜ[k] (1 : KLRAlgebra Q ν')) = 1 := by
    rw [← Algebra.TensorProduct.one_def, juxt_one, splitIdem_eq_one_of_forall_eq Q h]
  have he' : juxt Q ν ν' ((1 : KLRAlgebra Q ν) ⊗ₜ[k] (1 : KLRAlgebra Q ν')) *
      juxt Q ν ν' ((1 : KLRAlgebra Q ν) ⊗ₜ[k] (1 : KLRAlgebra Q ν')) =
      juxt Q ν ν' ((1 : KLRAlgebra Q ν) ⊗ₜ[k] (1 : KLRAlgebra Q ν')) := by
    rw [he, one_mul]
  have hdeg : juxt Q ν ν' ((1 : KLRAlgebra Q ν) ⊗ₜ[k] (1 : KLRAlgebra Q ν')) ∈
      grading c Q (ν + ν') 0 := by
    rw [he]
    exact one_mem_grading c Q (ν + ν')
  rw [DirectSum.of_mul_of]
  refine congrArg (DirectSum.of (K₀ c Q) (ν + ν')) ?_
  refine (K0.ind_ofMatrix_unit c Q 0 0 1 1 (single_mul_single (one_mul 1))
    (IsHomog.single (one_mem_grading c Q ν) 0) (single_mul_single (one_mul 1))
    (IsHomog.single (one_mem_grading c Q ν') 0) (single_mul_single he')
    (IsHomog.single hdeg _)).trans ?_
  rw [ofIdem_eq_ofMatrix]
  exact ofMatrix_congr (funext fun _ => add_zero 0) (by rw [he]; rfl) _ _ _ _

variable [DecidableEq I] [hc : Fact (∀ i j, c i j = c j i)] [hd : Fact (∀ i, c i i = 2)]

/-- `[P_i]^a` is the class of `P_{i ⋯ i} = R(a i)`, the regular module. -/
theorem divClass_single_pow (i : I) (a : ℕ) :
    K0.divClass c Q [(i, 1)] ^ a = DirectSum.of (K₀ c Q) (divContent [(i, a)])
      (ofIdem (Datum.single (1 : KLRAlgebra Q (divContent [(i, a)])) (one_mul 1)
        (one_mem_grading c Q _) 0)) := by
  have hcast : ∀ {ν μ : Multiset I} (_ : ν = μ), DirectSum.of (K₀ c Q) ν
      (ofIdem (Datum.single (1 : KLRAlgebra Q ν) (one_mul 1) (one_mem_grading c Q ν) 0)) =
      DirectSum.of (K₀ c Q) μ
        (ofIdem (Datum.single (1 : KLRAlgebra Q μ) (one_mul 1) (one_mem_grading c Q μ) 0)) := by
    intro ν μ h
    subst h
    rfl
  have h1 : K0.divClass c Q [(i, 1)] = DirectSum.of (K₀ c Q) (divContent [(i, 1)])
      (ofIdem (Datum.single (1 : KLRAlgebra Q (divContent [(i, 1)])) (one_mul 1)
        (one_mem_grading c Q _) 0)) := by
    refine congrArg (DirectSum.of (K₀ c Q) (divContent [(i, 1)])) ?_
    rw [ofIdem_eq_ofMatrix]
    exact ofMatrix_congr (funext fun _ => by simp [divShift, Datum.single])
      (by rw [show divIdem Q [(i, 1)] = 1 from divIdem_replicate_one Q i 1, psi_one]; rfl)
      _ _ _ _
  have key : K0.divClass c Q [(i, 1)] ^ a =
      DirectSum.of (K₀ c Q) (divContent (List.replicate a (i, 1)))
        (ofIdem (Datum.single (1 : KLRAlgebra Q (divContent (List.replicate a (i, 1))))
          (one_mul 1) (one_mem_grading c Q _) 0)) := by
    induction a with
    | zero => rfl
    | succ a ih =>
      have h : ∀ x ∈ divContent [(i, 1)] + divContent (List.replicate a (i, 1)),
          ∀ y ∈ divContent [(i, 1)] + divContent (List.replicate a (i, 1)), x = y := by
        have h2 : ∀ x ∈ divContent [(i, 1)] + divContent (List.replicate a (i, 1)), x = i :=
          fun x hx => (Multiset.mem_add.1 hx).elim (eq_of_mem_divContent_replicate i 1 1 x)
            (eq_of_mem_divContent_replicate i a 1 x)
        exact fun x hx y hy => (h2 x hx).trans (h2 y hy).symm
      rw [pow_succ', ih, h1, of_ofIdem_one_mul c Q h]
      refine hcast ?_
      change (1 : ℕ) • ({i} : Multiset I) + 0 + divContent (List.replicate a (i, 1)) =
        (1 : ℕ) • ({i} : Multiset I) + divContent (List.replicate a (i, 1))
      rw [add_zero]
  rw [key]
  exact hcast (divContent_replicate_one i a)

/-- `[a]! [P_{i^(a)}] = [P_i]^a` in the Grothendieck ring `K₀(R)`, for a form with `i · i = 2`:
the module `P_{i ⋯ i} = R(a i)` is the direct sum of `a!` shifted copies of `P_{i^(a)}`, whose
shifts have the balanced quantum factorial `[a]!` as generating function. -/
theorem qFactorial_smul_divClass (i : I) (a : ℕ) :
    (QuantumGroup.qFactorial (isUnit_T (R := ℤ) 1).unit a : ℤ[T;T⁻¹]) •
        K0.divClass c Q [(i, a)] = K0.divClass c Q [(i, 1)] ^ a := by
  have hν : ∀ x ∈ divContent [(i, a)], x = i := eq_of_mem_divContent_replicate i 1 a
  have h' : ∀ x ∈ divContent [(i, a)], ∀ y ∈ divContent [(i, a)], x = y := fun x hx y hy =>
    (hν x hx).trans (hν y hy).symm
  have hcard : Multiset.card (divContent [(i, a)]) = a := by simp [divContent]
  have hLS := longCross_mul_stairDots_mul_self Q h'
  have hLS0 := longCross_mul_stairDots_mem_grading Q c hν
  -- the class of `P_{i^(a)}`
  have e1 : K0.divClass c Q [(i, a)] = DirectSum.of (K₀ c Q) (divContent [(i, a)])
      ((T (-((a.choose 2 : ℕ) : ℤ)) : ℤ[T;T⁻¹]) •
        ofIdem (Datum.single (longCross Q (divContent [(i, a)]) *
          stairDots Q (divContent [(i, a)])) hLS hLS0 0)) := by
    refine congrArg (DirectSum.of (K₀ c Q) (divContent [(i, a)])) ?_
    rw [T_smul_ofIdem_single hLS hLS0, ofIdem_eq_ofMatrix]
    exact ofMatrix_congr (funext fun _ => by rw [divShift_singleton]; rfl)
      (by rw [psi_divIdem_singleton]; rfl) _ _ _ _
  obtain ⟨ι, hι, e, hsum, hgen⟩ := exists_ofIdem_one_eq_sum c Q hν 0
  have hT : ∀ j, ofIdem (Datum.single (longCross Q (divContent [(i, a)]) *
      stairDots Q (divContent [(i, a)])) hLS hLS0 (0 - e j * c i i)) =
      ((T (-2) : ℤ[T;T⁻¹]) ^ e j) • ofIdem (Datum.single (longCross Q (divContent [(i, a)]) *
        stairDots Q (divContent [(i, a)])) hLS hLS0 0) := fun j => by
    rw [← T_smul_ofIdem_single hLS hLS0 (0 - e j * c i i), T_pow, hd.out i]
    congr 2
    ring
  rw [e1, divClass_single_pow, hsum, Finset.sum_congr rfl fun j _ => hT j, ← Finset.sum_smul,
    hgen ℤ[T;T⁻¹] (T (-2)), hcard, ← qFactorial_unit_T_mul, ← DirectSum.of_smul, smul_smul]

end K0

end Divided

section Graph

variable {I : Type u} [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k]

open QuantumGroup in
/-- `[a]! [P_{i^(a)}] = [P_i]^a` in the Grothendieck ring `K₀(R)` of the algebras of a graph
(Khovanov–Lauda, §2.2): the relation `[a]! θ_i^(a) = θ_i^a` between a divided power and the
power, for the classes of the divided power sequences. -/
theorem K0.qFactorial_smul_divClass_graph (i : I) (a : ℕ) :
    (qFactorial (LaurentPolynomial.isUnit_T 1).unit a : LaurentPolynomial ℤ) •
        K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, a)] =
      K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 1)] ^ a :=
  K0.qFactorial_smul_divClass (graphForm G) (graphDatum (k := k) G) i a

end Graph

end KLRAlgebra
