import Canon.KLR.Flip
import Canon.Lemmas.KLR.Examples
import Canon.Lemmas.KLR.Flip
import Canon.Lemmas.KLR.GrothendieckRing
import Canon.Lemmas.KLR.NilIdempotent
import Canon.Lemmas.KTheory.IdemSingle
import Canon.Lemmas.KTheory.RepTrace

/-!
# The class of `R(ν)` for strands of one colour

If all strands of `ν` have the colour `i`, the element `τ_a x_a` of `R(ν)` is an idempotent of
degree `0` with complement `1 - τ_a x_a = -x_{a+1} τ_a`, and right multiplication by
`-x_{a+1} τ_a x_a` and by `τ_a` are inverse isomorphisms between the summands
`R(ν) (1 - τ_a x_a)` and `R(ν) τ_a x_a {-(i · i)}` of `R(ν)`. Hence
`[R(ν)] = [R(ν) τ_a x_a] + q ^ (-(i · i)) [R(ν) τ_a x_a]` in `K₀(R(ν))`
(`KLRAlgebra.K0.ofMatrix_one_eq_add`). Likewise `R(ν) x_a τ_a {i · i}` is isomorphic to
`R(ν) τ_a x_a` (`KLRAlgebra.K0.ofMatrix_dotSum_mul_crossSum`). For two strands
`x_1 τ_1 = e_{i,2}` and `τ_1 x_1 = ψ(e_{i,2})` (`KLRAlgebra.congr_nilIdem_two`,
`KLRAlgebra.psi_congr_nilIdem_two`): the first statement is the decomposition
`P_{ii} ≅ P_{i^(2)}{1} ⊕ P_{i^(2)}{-1}` of Khovanov and Lauda, and the second one shows that
`P_{i^(2)}` is isomorphic to its dual.

The representation `KLRAlgebra.nilRep` of `R(2i)` on `k²` is graded, the basis vectors having
the degrees `0` and `i · i`. Its graded trace `KLRAlgebra.K0.nilTrace` on `K₀(R(2i))` sends the
class of `R(2i) e {m}` to `ρ(e)₀₀ T ^ m + ρ(e)₁₁ T ^ (m - i · i)`; the idempotents `τ_1 x_1` and
`x_1 τ_1` act as the projections to the two basis vectors, so that the classes of the shifts
of `R(2i) τ_1 x_1` are pairwise different.
-/

universe u v

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

section OneColour

variable {ν : Multiset I} (h : ∀ x ∈ ν, ∀ y ∈ ν, x = y) (a : Fin (Multiset.card ν - 1))

include h

/-- If all strands have the same colour, `τ_a x_a` is an idempotent of `R(ν)`. -/
theorem crossSum_mul_dotSum_lo_mul_self :
    crossSum Q a * dotSum Q (lo a) * (crossSum Q a * dotSum Q (lo a)) =
      crossSum Q a * dotSum Q (lo a) := by
  have h1 := dotSum_mul_crossSum_lo_of_forall_eq Q h a
  have h2 := crossSum_sq_of_forall_eq Q h a
  calc crossSum Q a * dotSum Q (lo a) * (crossSum Q a * dotSum Q (lo a))
      = crossSum Q a * (dotSum Q (lo a) * crossSum Q a) * dotSum Q (lo a) := by
        simp only [mul_assoc]
    _ = crossSum Q a * crossSum Q a * dotSum Q (hi a) * dotSum Q (lo a) +
        crossSum Q a * dotSum Q (lo a) := by
        rw [h1, mul_add, mul_one, add_mul, ← mul_assoc]
    _ = crossSum Q a * dotSum Q (lo a) := by
        rw [h2, zero_mul, zero_mul, zero_add]

/-- If all strands have the same colour, `x_a τ_a` is an idempotent of `R(ν)`. -/
theorem dotSum_lo_mul_crossSum_mul_self :
    dotSum Q (lo a) * crossSum Q a * (dotSum Q (lo a) * crossSum Q a) =
      dotSum Q (lo a) * crossSum Q a := by
  have h1 := crossSum_mul_dotSum_lo_of_forall_eq Q h a
  have h2 := crossSum_sq_of_forall_eq Q h a
  calc dotSum Q (lo a) * crossSum Q a * (dotSum Q (lo a) * crossSum Q a)
      = dotSum Q (lo a) * (crossSum Q a * dotSum Q (lo a)) * crossSum Q a := by
        simp only [mul_assoc]
    _ = dotSum Q (lo a) * dotSum Q (hi a) * (crossSum Q a * crossSum Q a) +
        dotSum Q (lo a) * crossSum Q a := by
        rw [h1, mul_add, mul_one, add_mul]
        simp only [mul_assoc]
    _ = dotSum Q (lo a) * crossSum Q a := by
        rw [h2, mul_zero, zero_add]

/-- If all strands have the same colour, `1 - τ_a x_a = -x_{a+1} τ_a`. -/
theorem one_sub_crossSum_mul_dotSum_lo :
    1 - crossSum Q a * dotSum Q (lo a) = -(dotSum Q (hi a) * crossSum Q a) := by
  rw [crossSum_mul_dotSum_lo_of_forall_eq Q h a]
  abel

/-- If all strands have the same colour, `(-x_{a+1} τ_a x_a) τ_a = 1 - τ_a x_a`. -/
theorem neg_dotSum_mul_crossSum_mul_dotSum_mul_crossSum :
    -(dotSum Q (hi a) * crossSum Q a * dotSum Q (lo a)) * crossSum Q a =
      1 - crossSum Q a * dotSum Q (lo a) := by
  have h1 := dotSum_mul_crossSum_lo_of_forall_eq Q h a
  have h2 := crossSum_sq_of_forall_eq Q h a
  rw [one_sub_crossSum_mul_dotSum_lo Q h a, neg_mul, neg_inj]
  calc dotSum Q (hi a) * crossSum Q a * dotSum Q (lo a) * crossSum Q a
      = dotSum Q (hi a) * crossSum Q a * (dotSum Q (lo a) * crossSum Q a) := by
        simp only [mul_assoc]
    _ = dotSum Q (hi a) * (crossSum Q a * crossSum Q a) * dotSum Q (hi a) +
        dotSum Q (hi a) * crossSum Q a := by
        rw [h1, mul_add, mul_one]
        simp only [mul_assoc]
    _ = dotSum Q (hi a) * crossSum Q a := by
        rw [h2, mul_zero, zero_mul, zero_add]

/-- If all strands have the same colour, `τ_a (-x_{a+1} τ_a x_a) = τ_a x_a`. -/
theorem crossSum_mul_neg_dotSum_mul_crossSum_mul_dotSum :
    crossSum Q a * -(dotSum Q (hi a) * crossSum Q a * dotSum Q (lo a)) =
      crossSum Q a * dotSum Q (lo a) := by
  have h1 := dotSum_mul_crossSum_lo_of_forall_eq Q h a
  have h2 := crossSum_sq_of_forall_eq Q h a
  have h3 : crossSum Q a * dotSum Q (hi a) = dotSum Q (lo a) * crossSum Q a - 1 := by
    rw [h1]
    abel
  calc crossSum Q a * -(dotSum Q (hi a) * crossSum Q a * dotSum Q (lo a))
      = -(crossSum Q a * dotSum Q (hi a) * crossSum Q a * dotSum Q (lo a)) := by
        rw [mul_neg]
        simp only [mul_assoc]
    _ = -(dotSum Q (lo a) * (crossSum Q a * crossSum Q a) * dotSum Q (lo a)) +
        crossSum Q a * dotSum Q (lo a) := by
        rw [h3, sub_mul, sub_mul, one_mul, neg_sub, sub_eq_neg_add]
        simp only [mul_assoc]
    _ = crossSum Q a * dotSum Q (lo a) := by
        rw [h2, mul_zero, zero_mul, neg_zero, zero_add]

end OneColour

/-- For two strands of the colour `i`, `e_{i,2} = x_1 τ_1`, also after the identification of
`R(2i)` with `R(μ)` for `μ = 2i`. -/
theorem congr_nilIdem_two (i : I) {μ : Multiset I} (h : 2 • ({i} : Multiset I) = μ)
    (a : Fin (Multiset.card μ - 1)) :
    congr Q h (nilIdem Q i 2) = dotSum Q (lo a) * crossSum Q a := by
  subst h
  have ha : a.1 = 0 := by
    have h1 : a.1 < Multiset.card (2 • ({i} : Multiset I)) - 1 := a.2
    have h2 := card_nsmul_singleton i 2
    omega
  rw [congr_rfl, AlgEquiv.coe_refl, id_eq, nilIdem_eq, ← crossAt_val, ← dotAt_val, ha]
  simp [nilStair_succ, nilLong_succ, nilCyc_succ, nilDots_succ, lo, ha]

/-- For two strands of the colour `i`, `ψ(e_{i,2}) = τ_1 x_1`, also after the identification
of `R(2i)` with `R(μ)` for `μ = 2i`. -/
theorem psi_congr_nilIdem_two (i : I) {μ : Multiset I} (h : 2 • ({i} : Multiset I) = μ)
    (a : Fin (Multiset.card μ - 1)) :
    psi Q μ (congr Q h (nilIdem Q i 2)) = crossSum Q a * dotSum Q (lo a) := by
  rw [congr_nilIdem_two Q i h a, psi_mul, psi_dotSum, psi_crossSum]

section Grading

variable (c : I → I → ℤ) {ν : Multiset I} {i : I} (h : ∀ x ∈ ν, x = i)
  (a : Fin (Multiset.card ν - 1))

include h

/-- If all strands have the colour `i`, `τ_a x_a` has degree `0`. -/
theorem crossSum_mul_dotSum_lo_mem_grading :
    crossSum Q a * dotSum Q (lo a) ∈ grading c Q ν 0 := by
  have h1 := mul_mem_grading c Q ν (crossSum_mem_grading_of_forall_eq Q c h a)
    (dotSum_mem_grading_of_forall_eq Q c h (lo a))
  rwa [neg_add_cancel] at h1

/-- If all strands have the colour `i`, `x_a τ_a` has degree `0`. -/
theorem dotSum_lo_mul_crossSum_mem_grading :
    dotSum Q (lo a) * crossSum Q a ∈ grading c Q ν 0 := by
  have h1 := mul_mem_grading c Q ν (dotSum_mem_grading_of_forall_eq Q c h (lo a))
    (crossSum_mem_grading_of_forall_eq Q c h a)
  rwa [add_neg_cancel] at h1

/-- If all strands have the colour `i`, `-x_{a+1} τ_a x_a` has degree `i · i`. -/
theorem neg_dotSum_mul_crossSum_mul_dotSum_mem_grading :
    -(dotSum Q (hi a) * crossSum Q a * dotSum Q (lo a)) ∈ grading c Q ν (c i i) := by
  have h1 := mul_mem_grading c Q ν (mul_mem_grading c Q ν
    (dotSum_mem_grading_of_forall_eq Q c h (hi a)) (crossSum_mem_grading_of_forall_eq Q c h a))
    (dotSum_mem_grading_of_forall_eq Q c h (lo a))
  rw [add_neg_cancel, zero_add] at h1
  exact Submodule.neg_mem _ h1

end Grading

section NilTrace

variable (c : I → I → ℤ) (i : I)

/-- The weights of the representation `nilRep` of `R(2i)` on `k²`: the two basis vectors have
the degrees `0` and `i · i`. -/
def nilWeight : Fin 2 → ℤ := ![0, c i i]

/-- The matrix of a generator of `R(2i)` in the representation `nilRep` has an entry at `r`,
`s` only if the degree of the generator is the difference of the weights of `r` and `s`. -/
theorem nilRep_gen_apply_eq_zero (g : Gen ({i, i} : Multiset I)) (r s : Fin 2)
    (h : genDegree c g ≠ nilWeight c i r - nilWeight c i s) :
    nilRep Q i (mk Q (FreeAlgebra.ι k g)) r s = 0 := by
  have hmem : ∀ x ∈ ({i, i} : Multiset I), x = i := fun x hx =>
    forall_eq_pair i x hx i (by simp)
  rcases g with t | ⟨a, t⟩ | ⟨a, t⟩
  · change nilRep Q i (idem Q t) r s = 0
    rw [nilRep_idem, Matrix.one_apply, if_neg]
    rintro rfl
    exact h (by simp [genDegree])
  · change nilRep Q i (dot Q a t) r s = 0
    have h' : c i i ≠ nilWeight c i r - nilWeight c i s := by
      have h2 : genDegree c (Sum3.in₁ (a, t)) = c i i := by
        change c (t a) (t a) = c i i
        rw [hmem _ (t.mem a)]
      rwa [h2] at h
    rw [nilRep_dot]
    fin_cases r <;> fin_cases s <;> split_ifs <;> simp [nilX, nilWeight] at h' ⊢
  · change nilRep Q i (cross Q a t) r s = 0
    have h' : -c i i ≠ nilWeight c i r - nilWeight c i s := by
      have h2 : genDegree c (Sum3.in₂ (a, t)) = -c i i := by
        change -c (t (lo a)) (t (hi a)) = -c i i
        rw [hmem _ (t.mem _), hmem _ (t.mem _)]
      rwa [h2] at h
    rw [nilRep_cross]
    fin_cases r <;> fin_cases s <;> simp [nilT, nilWeight] at h' ⊢

/-- The representation `nilRep` of `R(2i)` on `k²` is graded: the matrix of an element of
degree `m` has an entry at `r`, `s` only if `m` is the difference of the weights of `r` and
`s`. -/
theorem nilRep_apply_eq_zero_of_mem_grading (m : ℤ) (x : KLRAlgebra Q ({i, i} : Multiset I))
    (hx : x ∈ grading c Q {i, i} m) (r s : Fin 2)
    (h : m ≠ nilWeight c i r - nilWeight c i s) : nilRep Q i x r s = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    rw [map_list_prod, List.map_map]
    exact Matrix.list_prod_apply_eq_zero _ (genDegree c) (nilWeight c i)
      (fun g r s hg => nilRep_gen_apply_eq_zero Q c i g r s hg) l r s (by rwa [hl])
  | zero => rw [map_zero, Matrix.zero_apply]
  | add x y _ _ ihx ihy => rw [map_add, Matrix.add_apply, ihx, ihy, add_zero]
  | smul a x _ ih => rw [map_smul, Matrix.smul_apply, ih, smul_zero]

/-- The representation `nilRep`, for `ν = 2i`, sends `τ_1` to the matrix of the divided
difference. -/
theorem nilRep_congr_crossSum {ν : Multiset I} (h : ν = {i, i})
    (a : Fin (Multiset.card ν - 1)) : nilRep Q i (congr Q h (crossSum Q a)) = nilT := by
  subst h
  obtain ⟨t⟩ := Seq.nonempty ({i, i} : Multiset I)
  rw [congr_rfl, AlgEquiv.coe_refl, id_eq, ← mul_one (crossSum Q a),
    ← idem_eq_one_of_forall_eq Q (forall_eq_pair i) t, crossSum_mul_idem, nilRep_cross]

/-- The representation `nilRep`, for `ν = 2i`, sends `x_1` to the matrix of the multiplication
by the first variable. -/
theorem nilRep_congr_dotSum_lo {ν : Multiset I} (h : ν = {i, i})
    (a : Fin (Multiset.card ν - 1)) : nilRep Q i (congr Q h (dotSum Q (lo a))) = nilX := by
  subst h
  obtain ⟨t⟩ := Seq.nonempty ({i, i} : Multiset I)
  rw [congr_rfl, AlgEquiv.coe_refl, id_eq, ← mul_one (dotSum Q (lo a)),
    ← idem_eq_one_of_forall_eq Q (forall_eq_pair i) t, dotSum_mul_idem, nilRep_dot, if_pos]
  have h1 := a.2
  have h2 := card_pair i
  simp only [lo_val]
  omega

/-- The representation `nilRep`, for `ν = 2i`, sends the idempotent `τ_1 x_1` to the projection
to the first basis vector. -/
theorem nilRep_congr_crossSum_mul_dotSum {ν : Multiset I} (h : ν = {i, i})
    (a : Fin (Multiset.card ν - 1)) :
    nilRep Q i (congr Q h (crossSum Q a * dotSum Q (lo a))) = !![1, 0; 0, 0] := by
  rw [map_mul, map_mul, nilRep_congr_crossSum, nilRep_congr_dotSum_lo]
  ext r s
  fin_cases r <;> fin_cases s <;> simp [nilT, nilX, Matrix.mul_apply, Fin.sum_univ_two]

/-- The representation `nilRep`, for `ν = 2i`, sends the idempotent `x_1 τ_1` to the projection
to the second basis vector. -/
theorem nilRep_congr_dotSum_mul_crossSum {ν : Multiset I} (h : ν = {i, i})
    (a : Fin (Multiset.card ν - 1)) :
    nilRep Q i (congr Q h (dotSum Q (lo a) * crossSum Q a)) = !![0, 0; 0, 1] := by
  rw [map_mul, map_mul, nilRep_congr_crossSum, nilRep_congr_dotSum_lo]
  ext r s
  fin_cases r <;> fin_cases s <;> simp [nilT, nilX, Matrix.mul_apply, Fin.sum_univ_two]

end NilTrace

end KLRAlgebra

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

namespace K0

open KTheory.GradedK0 IdemModule LaurentPolynomial

/-- If all strands of `ν` have the colour `i`, then `R(ν)` is the direct sum of
`R(ν) τ_a x_a` and `R(ν) (1 - τ_a x_a)`, and the second summand is isomorphic to the first with
the grading shifted by `-(i · i)`:
`[R(ν){m}] = [R(ν) τ_a x_a {m}] + [R(ν) τ_a x_a {m - i · i}]`. -/
theorem ofMatrix_one_eq_add {ν : Multiset I} {i : I} (h : ∀ x ∈ ν, x = i)
    (a : Fin (Multiset.card ν - 1)) (m : ℤ) :
    (ofMatrix (fun _ : Unit => m) (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ν))
        (single_mul_single (one_mul 1)) (IsHomog.single (one_mem_grading c Q ν) m) :
        K₀ c Q ν) =
      ofMatrix (fun _ : Unit => m) (Matrix.of fun _ _ : Unit => crossSum Q a * dotSum Q (lo a))
          (single_mul_single (crossSum_mul_dotSum_lo_mul_self Q
            (fun x hx y hy => (h x hx).trans (h y hy).symm) a))
          (IsHomog.single (crossSum_mul_dotSum_lo_mem_grading Q c h a) m) +
        ofMatrix (fun _ : Unit => m - c i i)
          (Matrix.of fun _ _ : Unit => crossSum Q a * dotSum Q (lo a))
          (single_mul_single (crossSum_mul_dotSum_lo_mul_self Q
            (fun x hx y hy => (h x hx).trans (h y hy).symm) a))
          (IsHomog.single (crossSum_mul_dotSum_lo_mem_grading Q c h a) (m - c i i)) := by
  have h' : ∀ x ∈ ν, ∀ y ∈ ν, x = y := fun x hx y hy => (h x hx).trans (h y hy).symm
  have hf := crossSum_mul_dotSum_lo_mul_self Q h' a
  have hfd := crossSum_mul_dotSum_lo_mem_grading Q c h a
  have hg : (1 - crossSum Q a * dotSum Q (lo a)) * (1 - crossSum Q a * dotSum Q (lo a)) =
      1 - crossSum Q a * dotSum Q (lo a) := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hf, sub_self, sub_zero]
  have hgd : 1 - crossSum Q a * dotSum Q (lo a) ∈ grading c Q ν 0 :=
    Submodule.sub_mem _ (one_mem_grading c Q ν) hfd
  have hfg : crossSum Q a * dotSum Q (lo a) * (1 - crossSum Q a * dotSum Q (lo a)) = 0 := by
    rw [mul_sub, mul_one, hf, sub_self]
  have hgf : (1 - crossSum Q a * dotSum Q (lo a)) * (crossSum Q a * dotSum Q (lo a)) = 0 := by
    rw [sub_mul, one_mul, hf, sub_self]
  have hsum : crossSum Q a * dotSum Q (lo a) + (1 - crossSum Q a * dotSum Q (lo a)) = 1 :=
    add_sub_cancel _ _
  have h1 : (crossSum Q a * dotSum Q (lo a) + (1 - crossSum Q a * dotSum Q (lo a))) *
      (crossSum Q a * dotSum Q (lo a) + (1 - crossSum Q a * dotSum Q (lo a))) =
      crossSum Q a * dotSum Q (lo a) + (1 - crossSum Q a * dotSum Q (lo a)) := by
    rw [hsum, one_mul]
  have h2 : crossSum Q a * dotSum Q (lo a) + (1 - crossSum Q a * dotSum Q (lo a)) ∈
      grading c Q ν 0 := by
    rw [hsum]
    exact one_mem_grading c Q ν
  have e1 := ofIdem_single_add hf hg hfg hgf hfd hgd h1 h2 m
  have e2 : ofIdem (Datum.single (1 - crossSum Q a * dotSum Q (lo a)) hg hgd m) =
      ofIdem (Datum.single (crossSum Q a * dotSum Q (lo a)) hf hfd (m - c i i)) := by
    refine ofIdem_eq_of_equivalent
      ⟨Matrix.of fun _ _ => -(dotSum Q (hi a) * crossSum Q a * dotSum Q (lo a)),
        Matrix.of fun _ _ => crossSum Q a, fun _ _ => ?_, fun _ _ => ?_, ?_, ?_⟩
    · have h3 := neg_dotSum_mul_crossSum_mul_dotSum_mem_grading Q c h a
      change _ ∈ grading c Q ν (m - (m - c i i))
      rwa [sub_sub_cancel]
    · have h3 := crossSum_mem_grading_of_forall_eq Q c h a
      change _ ∈ grading c Q ν (m - c i i - m)
      rwa [sub_sub_cancel_left]
    · exact Matrix.ext fun _ _ => by
        simpa [Matrix.mul_apply, Datum.single] using
          neg_dotSum_mul_crossSum_mul_dotSum_mul_crossSum Q h' a
    · exact Matrix.ext fun _ _ => by
        simpa [Matrix.mul_apply, Datum.single] using
          crossSum_mul_neg_dotSum_mul_crossSum_mul_dotSum Q h' a
  rw [e2] at e1
  exact (ofIdem_single_congr hsum.symm (one_mul 1) (one_mem_grading c Q ν) h1 h2 m).trans e1

/-- If all strands of `ν` have the colour `i`, right multiplication by `x_a` and by `τ_a` are
inverse isomorphisms between `R(ν) x_a τ_a {m + i · i}` and `R(ν) τ_a x_a {m}`. -/
theorem ofMatrix_dotSum_mul_crossSum {ν : Multiset I} {i : I} (h : ∀ x ∈ ν, x = i)
    (a : Fin (Multiset.card ν - 1)) (m : ℤ) :
    (ofMatrix (fun _ : Unit => m + c i i)
        (Matrix.of fun _ _ : Unit => dotSum Q (lo a) * crossSum Q a)
        (single_mul_single (dotSum_lo_mul_crossSum_mul_self Q
          (fun x hx y hy => (h x hx).trans (h y hy).symm) a))
        (IsHomog.single (dotSum_lo_mul_crossSum_mem_grading Q c h a) (m + c i i)) :
        K₀ c Q ν) =
      ofMatrix (fun _ : Unit => m) (Matrix.of fun _ _ : Unit => crossSum Q a * dotSum Q (lo a))
        (single_mul_single (crossSum_mul_dotSum_lo_mul_self Q
          (fun x hx y hy => (h x hx).trans (h y hy).symm) a))
        (IsHomog.single (crossSum_mul_dotSum_lo_mem_grading Q c h a) m) := by
  refine ofIdem_eq_of_equivalent
    (P := ⟨fun _ : Unit => m + c i i, Matrix.of fun _ _ : Unit => dotSum Q (lo a) * crossSum Q a,
      single_mul_single (dotSum_lo_mul_crossSum_mul_self Q
        (fun x hx y hy => (h x hx).trans (h y hy).symm) a),
      IsHomog.single (dotSum_lo_mul_crossSum_mem_grading Q c h a) (m + c i i)⟩)
    (P' := ⟨fun _ : Unit => m, Matrix.of fun _ _ : Unit => crossSum Q a * dotSum Q (lo a),
      single_mul_single (crossSum_mul_dotSum_lo_mul_self Q
        (fun x hx y hy => (h x hx).trans (h y hy).symm) a),
      IsHomog.single (crossSum_mul_dotSum_lo_mem_grading Q c h a) m⟩)
    ⟨Matrix.of fun _ _ => dotSum Q (lo a), Matrix.of fun _ _ => crossSum Q a,
      fun _ _ => ?_, fun _ _ => ?_, ?_, ?_⟩
  · have h3 := dotSum_mem_grading_of_forall_eq Q c h (lo a)
    change _ ∈ grading c Q ν (m + c i i - m)
    rwa [add_sub_cancel_left]
  · have h3 := crossSum_mem_grading_of_forall_eq Q c h a
    change _ ∈ grading c Q ν (m - (m + c i i))
    rwa [sub_add_cancel_left]
  · exact Matrix.ext fun _ _ => by simp [Matrix.mul_apply]
  · exact Matrix.ext fun _ _ => by simp [Matrix.mul_apply]

section NilTrace

variable (i : I) {ν : Multiset I} (h : ν = {i, i})

/-- The graded trace on `K₀(R(ν))`, `ν = 2i`, of the representation of `R(2i)` on `k²`, whose
basis vectors have the degrees `0` and `i · i`: the class of the module cut out by a
homogeneous idempotent matrix `p` with shifts `d` goes to
`∑ⱼ (ρ(p j j)₀₀ T ^ (d j) + ρ(p j j)₁₁ T ^ (d j - i · i))`. -/
noncomputable def nilTrace : K₀ c Q ν →+ k[T;T⁻¹] :=
  repTrace (((nilRep Q i).comp (congr Q h : KLRAlgebra Q ν →ₐ[k] KLRAlgebra Q {i, i}) :
      KLRAlgebra Q ν →ₐ[k] Matrix (Fin 2) (Fin 2) k) :
      KLRAlgebra Q ν →+* Matrix (Fin 2) (Fin 2) k)
    (nilWeight c i)
    (fun m _ ha r s hm => nilRep_apply_eq_zero_of_mem_grading Q c i m _
      (congr_mem_grading Q c h ha) r s hm)

/-- The graded trace `nilTrace` turns the shift by `a` into multiplication by `T ^ a`. -/
theorem nilTrace_T_smul (a : ℤ) (x : K₀ c Q ν) :
    nilTrace c Q i h ((T a : ℤ[T;T⁻¹]) • x) = T a * nilTrace c Q i h x :=
  repTrace_T_smul _ _ _ a x

/-- The graded trace `nilTrace` of the class of `R(ν) e {m}`. -/
theorem nilTrace_ofMatrix_single (e : KLRAlgebra Q ν) (m : ℤ)
    (hp : (Matrix.of fun _ _ : Unit => e) * (Matrix.of fun _ _ : Unit => e) =
      Matrix.of fun _ _ : Unit => e)
    (hd : IsHomog (grading c Q ν) (fun _ : Unit => m) (fun _ : Unit => m)
      (Matrix.of fun _ _ : Unit => e)) :
    nilTrace c Q i h (ofMatrix (fun _ : Unit => m) (Matrix.of fun _ _ : Unit => e) hp hd) =
      C (nilRep Q i (congr Q h e) 0 0) * T m +
        C (nilRep Q i (congr Q h e) 1 1) * T (m - c i i) := by
  refine (repTrace_ofMatrix (𝒜 := grading c Q ν) _ (nilWeight c i) _ (fun _ : Unit => m) _
    hp hd).trans ?_
  rw [Fintype.sum_unique, Fin.sum_univ_two]
  simp [nilWeight]

end NilTrace

end K0

end KLRAlgebra
