/-
The corner of the nilHecke ring `R(n i)` at the idempotent `ψ(e_{i,n})` is given by central
elements.
-/
import Canon.Lemmas.KLR.NilHeckeCorner
import Canon.KLR.Grading

/-!
# The corner of `R(n i)` at `ψ(e_{i,n})` is given by central elements

Let all strands of `ν` have one colour, so that `R = R(ν)` is a nilHecke ring, with the product
`τ_{w_0}` of crossings along the longest permutation and the product of dots
`x^δ = x_1^{n-1} ⋯ x_{n-1}`; the flip `ψ` sends the idempotent `e = x^δ τ_{w_0}` to
`ε = τ_{w_0} x^δ`.

* `KLRAlgebra.exists_psi_eq_and_longCross_mul_eq`: for every `y` there is `p` fixed by `ψ` (a
  polynomial in the dots) with `τ_{w_0} y = τ_{w_0} p`.
* `KLRAlgebra.psi_longCross_mul_mul_longCross`: hence `ψ` fixes `τ_{w_0} y τ_{w_0}`, and
* `KLRAlgebra.longCross_mul_stairDots_corner_comm`: the corner ring `ε R ε` is commutative.
* `KLRAlgebra.exists_central_mul_longCross_mul_stairDots_eq`: for `x` homogeneous of degree `N`
  there is a central `z`, homogeneous of degree `N`, with `z ε = ε x ε`.
* `KLRAlgebra.psi_nilIdem_mul_mul_psi_nilIdem`: in `R(n j)` with `j · j > 0`, every element
  `ψ(e_{j,n}) b ψ(e_{j,n})` is `a ψ(e_{j,n}) + z ψ(e_{j,n})` for a scalar `a` and a sum `z` of
  central elements homogeneous of positive degrees.
-/

universe u v

namespace KLRAlgebra

section Corner

variable {A : Type*} [Semiring A] {ι : Type*} [Fintype ι] {ε : A} {u v : ι → A}

/-- If `1 = ∑ t, u t * ε * v t` and the corner `ε A ε` is commutative, then the element
`∑ t, u t * (ε * x * ε) * v t` is central. -/
theorem sum_mul_corner_mul_comm (h1 : ∑ t, u t * ε * v t = 1)
    (hcomm : ∀ x y, ε * x * ε * y * ε = ε * y * ε * x * ε) (x y : A) :
    (∑ t, u t * (ε * x * ε) * v t) * y = y * ∑ t, u t * (ε * x * ε) * v t :=
  calc (∑ t, u t * (ε * x * ε) * v t) * y
      = (∑ t, u t * (ε * x * ε) * v t) * y * ∑ s, u s * ε * v s := by rw [h1, mul_one]
    _ = ∑ t, ∑ s, u t * (ε * x * ε * (v t * y * u s) * ε) * v s := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [mul_assoc]
    _ = ∑ t, ∑ s, u t * (ε * (v t * y * u s) * ε * x * ε) * v s := by
        simp only [hcomm x]
    _ = (∑ t, u t * ε * v t) * (y * ∑ s, u s * (ε * x * ε) * v s) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [mul_assoc]
    _ = y * ∑ s, u s * (ε * x * ε) * v s := by rw [h1, one_mul]

/-- If `1 = ∑ t, u t * ε * v t` and the corner `ε A ε` is commutative, then the element
`z = ∑ t, u t * (ε * x * ε) * v t` has `z * ε = ε * x * ε`. -/
theorem sum_mul_corner_mul_mul (h1 : ∑ t, u t * ε * v t = 1)
    (hcomm : ∀ x y, ε * x * ε * y * ε = ε * y * ε * x * ε) (x : A) :
    (∑ t, u t * (ε * x * ε) * v t) * ε = ε * x * ε :=
  calc (∑ t, u t * (ε * x * ε) * v t) * ε
      = ∑ t, u t * (ε * x * ε * v t * ε) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [mul_assoc]
    _ = ∑ t, u t * (ε * v t * ε * x * ε) := by simp only [hcomm x]
    _ = (∑ t, u t * ε * v t) * (ε * x * ε) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [mul_assoc]
    _ = ε * x * ε := by rw [h1, one_mul]

end Corner

variable {I : Type u} {k : Type v} [CommRing k]

section OneColour

variable (Q : I → I → MvPolynomial (Fin 2) k) {ν : Multiset I}
  (h : ∀ x ∈ ν, ∀ y ∈ ν, x = y)

include h

/-- If all strands have the same colour, `τ_{w_0} y` is `τ_{w_0} p` for an element `p` fixed by
the flip `ψ`: a polynomial in the dots. -/
theorem exists_psi_eq_and_longCross_mul_eq (y : KLRAlgebra Q ν) :
    ∃ p : KLRAlgebra Q ν, psi Q ν p = p ∧ longCross Q ν * y = longCross Q ν * p := by
  have hy : y ∈ Submodule.span k {x | ∃ w ∈ crossWords Q ν (Multiset.card ν),
      ∃ (l : List (Fin (Multiset.card ν))) (i : Seq ν),
        x = w * ((l.map (dotSum Q)).prod * idem Q i)} := by
    rw [span_crossWords_mul_dotWord]
    exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w, hw, l, i, rfl⟩ := hz
    rcases eq_one_or_longCross_mul_eq_zero Q h _ hw with rfl | h0
    · refine ⟨(l.map (dotSum Q)).prod, ?_, ?_⟩
      · refine psi_list_prod_of_commute Q _ (fun x hx => ?_) fun x hx y hy => ?_
        · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
          exact psi_dotSum Q a
        · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
          obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
          exact dotSum_comm Q a b
      · rw [one_mul, idem_eq_one_of_forall_eq Q h, mul_one]
    · exact ⟨0, map_zero _, by rw [← mul_assoc, h0, zero_mul, mul_zero]⟩
  | zero => exact ⟨0, map_zero _, rfl⟩
  | add z z' _ _ hz hz' =>
    obtain ⟨p, hp, e⟩ := hz
    obtain ⟨p', hp', e'⟩ := hz'
    exact ⟨p + p', by rw [map_add, hp, hp'], by rw [mul_add, mul_add, e, e']⟩
  | smul r z _ hz =>
    obtain ⟨p, hp, e⟩ := hz
    exact ⟨r • p, by rw [map_smul, hp], by rw [mul_smul_comm, mul_smul_comm, e]⟩

/-- If all strands have the same colour, the flip `ψ` fixes every element `τ_{w_0} y τ_{w_0}`. -/
theorem psi_longCross_mul_mul_longCross (y : KLRAlgebra Q ν) :
    psi Q ν (longCross Q ν * y * longCross Q ν) = longCross Q ν * y * longCross Q ν := by
  obtain ⟨p, hp, e⟩ := exists_psi_eq_and_longCross_mul_eq Q h y
  rw [e, psi_mul, psi_mul, hp, psi_longCross Q h, mul_assoc]

/-- If all strands have the same colour,
`τ_{w_0} x τ_{w_0} y τ_{w_0} = τ_{w_0} y τ_{w_0} x τ_{w_0}`. -/
theorem longCross_mul_mul_longCross_comm (x y : KLRAlgebra Q ν) :
    longCross Q ν * x * longCross Q ν * y * longCross Q ν =
      longCross Q ν * y * longCross Q ν * x * longCross Q ν := by
  have hL : ∀ r, longCross Q ν * (stairDots Q ν * (longCross Q ν * r)) = longCross Q ν * r :=
    fun r => by rw [← mul_assoc, ← mul_assoc, longCross_mul_stairDots_mul_longCross Q h]
  calc longCross Q ν * x * longCross Q ν * y * longCross Q ν
      = longCross Q ν * (x * longCross Q ν * y) * longCross Q ν := by simp only [mul_assoc]
    _ = psi Q ν (longCross Q ν * (x * longCross Q ν * y) * longCross Q ν) :=
        (psi_longCross_mul_mul_longCross Q h _).symm
    _ = psi Q ν (longCross Q ν * x * longCross Q ν * stairDots Q ν *
          (longCross Q ν * y * longCross Q ν)) := by
        congr 1
        simp only [mul_assoc, hL]
    _ = longCross Q ν * y * longCross Q ν * stairDots Q ν *
          (longCross Q ν * x * longCross Q ν) := by
        rw [psi_mul, psi_mul Q (longCross Q ν * x * longCross Q ν),
          psi_longCross_mul_mul_longCross Q h, psi_longCross_mul_mul_longCross Q h,
          psi_stairDots]
        simp only [mul_assoc]
    _ = longCross Q ν * y * longCross Q ν * x * longCross Q ν := by
        simp only [mul_assoc, hL]

/-- If all strands have the same colour, the corner of `R(ν)` at the idempotent
`ε = τ_{w_0} x_1^{n-1} ⋯ x_{n-1}` is commutative: `ε x ε y ε = ε y ε x ε`. -/
theorem longCross_mul_stairDots_corner_comm (x y : KLRAlgebra Q ν) :
    longCross Q ν * stairDots Q ν * x * (longCross Q ν * stairDots Q ν) * y *
        (longCross Q ν * stairDots Q ν) =
      longCross Q ν * stairDots Q ν * y * (longCross Q ν * stairDots Q ν) * x *
        (longCross Q ν * stairDots Q ν) := by
  have h1 := congrArg (· * stairDots Q ν)
    (longCross_mul_mul_longCross_comm Q h (stairDots Q ν * x) (stairDots Q ν * y))
  simpa only [mul_assoc] using h1

end OneColour

section Graded

variable (Q : I → I → MvPolynomial (Fin 2) k) (c : I → I → ℤ) {ν : Multiset I} {i : I}
  (hi : ∀ x ∈ ν, x = i)

include hi

/-- If all strands have the colour `i`, then for `x` homogeneous of degree `N` there is a
central element `z`, homogeneous of degree `N`, with `z ε = ε x ε`, where
`ε = τ_{w_0} x_1^{n-1} ⋯ x_{n-1}`. -/
theorem exists_central_mul_longCross_mul_stairDots_eq {N : ℤ} {x : KLRAlgebra Q ν}
    (hx : x ∈ grading c Q ν N) :
    ∃ z ∈ grading c Q ν N, (∀ y, z * y = y * z) ∧
      z * (longCross Q ν * stairDots Q ν) =
        longCross Q ν * stairDots Q ν * x * (longCross Q ν * stairDots Q ν) := by
  have h : ∀ x ∈ ν, ∀ y ∈ ν, x = y := fun x hx y hy => (hi x hx).trans (hi y hy).symm
  obtain ⟨ι, hι, -, u, v, e, -, hs, hu, hv, -⟩ :=
    (isNilHecke Q h).exists_dual_bases (fun m => (grading c Q ν m).toAddSubgroup) (c i i)
      (one_mem_grading c Q ν) (fun _ _ _ _ hx hy => mul_mem_grading c Q ν hx hy)
      (fun a ha => by
        rw [dotAt_of_lt Q ha]
        exact dotSum_mem_grading_of_forall_eq Q c hi _) (n := Multiset.card ν) le_rfl
  rw [← longCross_eq] at hs
  have h1 : ∑ t, u t * (longCross Q ν * stairDots Q ν) * (longCross Q ν * v t) = 1 := by
    rw [← hs]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_assoc _ (longCross Q ν) (v t), mul_assoc (u t),
      longCross_mul_stairDots_mul_longCross Q h]
  have hcomm := longCross_mul_stairDots_corner_comm Q h
  refine ⟨_, ?_, sum_mul_corner_mul_comm h1 hcomm x, sum_mul_corner_mul_mul h1 hcomm x⟩
  refine Submodule.sum_mem _ fun t _ => ?_
  have hε := longCross_mul_stairDots_mem_grading Q c hi
  have h2 := mul_mem_grading c Q ν (mul_mem_grading c Q ν (hu t)
    (mul_mem_grading c Q ν (mul_mem_grading c Q ν hε hx) hε))
    (mul_mem_grading c Q ν (longCross_mem_grading Q c hi) (hv t))
  have hS : (∑ j ∈ Finset.range (Multiset.card ν), (j : ℤ)) =
      (((Multiset.card ν).choose 2 : ℕ) : ℤ) := by
    rw [Nat.choose_two_right, ← Finset.sum_range_id, Nat.cast_sum]
  have e2 : (e t : ℤ) * c i i + (0 + N + 0) +
      (-((∑ j ∈ Finset.range (Multiset.card ν), (j : ℤ)) * c i i) +
        ((((Multiset.card ν).choose 2 : ℕ) : ℤ) - (e t : ℤ)) * c i i) = N := by
    rw [hS]
    ring
  rwa [e2] at h2

variable [Fact (IsHomogeneous c Q)]

/-- If all strands have the colour `i` with `i · i > 0`, a central element of degree `N ≤ 0`
acts on `ε = τ_{w_0} x_1^{n-1} ⋯ x_{n-1}` as a scalar. -/
theorem exists_mul_longCross_mul_stairDots_eq_smul (hpos : 0 < c i i) {N : ℤ} (hN : N ≤ 0)
    {z : KLRAlgebra Q ν} (hz : z ∈ grading c Q ν N) (hc : ∀ y, z * y = y * z) :
    ∃ a : k, z * (longCross Q ν * stairDots Q ν) = a • (longCross Q ν * stairDots Q ν) := by
  have h : ∀ x ∈ ν, ∀ y ∈ ν, x = y := fun x hx y hy => (hi x hx).trans (hi y hy).symm
  have hp : ∀ x ∈ ν, 0 < c x x := fun x hx => by rwa [hi x hx]
  have h1 := longCross_mul_of_mem_grading Q h c hp hz
  rw [← mul_assoc, hc]
  rcases hN.lt_or_eq with hN | hN
  · exact ⟨0, by rw [h1.1 hN, zero_mul, zero_smul]⟩
  · obtain ⟨a, ha⟩ := h1.2 hN
    exact ⟨a, by rw [ha, smul_mul_assoc]⟩

/-- If all strands have the colour `i` with `i · i > 0`, every element `ε b ε` of the corner at
`ε = τ_{w_0} x_1^{n-1} ⋯ x_{n-1}` is `a ε + z ε` for a scalar `a` and a sum `z` of central
elements homogeneous of positive degrees. -/
theorem exists_longCross_mul_stairDots_mul_mul_eq (hpos : 0 < c i i) (b : KLRAlgebra Q ν) :
    ∃ (a : k) (m : ℕ) (z : Fin m → KLRAlgebra Q ν) (d : Fin m → ℤ),
      (∀ t, 0 < d t) ∧ (∀ t, z t ∈ grading c Q ν (d t)) ∧ (∀ t y, z t * y = y * z t) ∧
      longCross Q ν * stairDots Q ν * b * (longCross Q ν * stairDots Q ν) =
        a • (longCross Q ν * stairDots Q ν) +
          (∑ t, z t) * (longCross Q ν * stairDots Q ν) := by
  classical
  have key : ∀ N : ℤ, ∃ z ∈ grading c Q ν N, (∀ y, z * y = y * z) ∧
      z * (longCross Q ν * stairDots Q ν) = longCross Q ν * stairDots Q ν *
        (DirectSum.decompose (grading c Q ν) b N : KLRAlgebra Q ν) *
          (longCross Q ν * stairDots Q ν) := fun N =>
    exists_central_mul_longCross_mul_stairDots_eq Q c hi (Submodule.coe_mem _)
  choose Z hZmem hZc hZe using key
  have hle : ∀ N : ℤ, ∃ a : k, N ≤ 0 →
      Z N * (longCross Q ν * stairDots Q ν) = a • (longCross Q ν * stairDots Q ν) := fun N => by
    by_cases hN : N ≤ 0
    · obtain ⟨a, ha⟩ :=
        exists_mul_longCross_mul_stairDots_eq_smul Q c hi hpos hN (hZmem N) (hZc N)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hN⟩
  choose a ha using hle
  set s := (DirectSum.decompose (grading c Q ν) b).support
  have hb : longCross Q ν * stairDots Q ν * b * (longCross Q ν * stairDots Q ν) =
      ∑ N ∈ s, Z N * (longCross Q ν * stairDots Q ν) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose (grading c Q ν) b]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun N _ => (hZe N).symm
  let e := (s.filter fun N => ¬ N ≤ 0).equivFin
  refine ⟨∑ N ∈ s.filter (fun N => N ≤ 0), a N, _, fun t => Z (e.symm t),
    fun t => (e.symm t : ℤ), fun t => ?_, fun t => hZmem _, fun t => hZc _, ?_⟩
  · exact not_le.1 (Finset.mem_filter.1 (e.symm t).2).2
  · rw [hb, ← Finset.sum_filter_add_sum_filter_not s (fun N => N ≤ 0), Finset.sum_smul]
    congr 1
    · exact Finset.sum_congr rfl fun N hN => ha N (Finset.mem_filter.1 hN).2
    · rw [← Finset.sum_mul]
      congr 1
      rw [Equiv.sum_comp e.symm (fun N : ↥(s.filter fun N => ¬ N ≤ 0) => Z N)]
      exact (Finset.sum_coe_sort _ Z).symm

end Graded

variable (c : I → I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- In the nilHecke ring `R(n j)` with `j · j > 0`, every element `ψ(e_{j,n}) b ψ(e_{j,n})` of
the corner at the flipped idempotent is `a ψ(e_{j,n}) + z ψ(e_{j,n})` for a scalar `a` and a
sum `z` of central elements that are homogeneous of positive degrees. -/
theorem psi_nilIdem_mul_mul_psi_nilIdem {j : I} (hj : 0 < c j j) (n : ℕ)
    (b : KLRAlgebra Q (n • ({j} : Multiset I))) :
    ∃ (a : k) (m : ℕ) (z : Fin m → KLRAlgebra Q (n • ({j} : Multiset I))) (d : Fin m → ℤ),
      (∀ t, 0 < d t) ∧ (∀ t, z t ∈ grading c Q _ (d t)) ∧ (∀ t y, z t * y = y * z t) ∧
      psi Q _ (nilIdem Q j n) * b * psi Q _ (nilIdem Q j n) =
        a • psi Q _ (nilIdem Q j n) + (∑ t, z t) * psi Q _ (nilIdem Q j n) := by
  have e : psi Q _ (nilIdem Q j n) =
      longCross Q (n • ({j} : Multiset I)) * stairDots Q (n • ({j} : Multiset I)) :=
    psi_stairDots_mul_longCross Q (forall_eq_nsmul_singleton j n)
  rw [e]
  refine exists_longCross_mul_stairDots_mul_mul_eq Q c (fun x hx => ?_) hj b
  rw [Multiset.nsmul_singleton] at hx
  exact Multiset.eq_of_mem_replicate hx

end KLRAlgebra
