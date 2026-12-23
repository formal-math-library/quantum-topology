import Canon.Lemmas.KLR.GradedDimensionPairing

/-!
# The graded dimension pairing of `K₀(R)`

Existence of the pairing `([P], [Q]) = gdim (P^ψ ⊗ Q)` on `K₀(R)` from the pairings on the
summands `K₀(R(ν))`, its values on the modules `R(ν) 1_i` of sequences and its bilinearity over
`ℤ[q, q⁻¹]`.
-/

namespace KLRAlgebra.K0

universe u v

open scoped TensorProduct DirectSum

open KTheory.GradedK0 IdemModule LaurentPolynomial

section Pairing

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- Value. `([P_i], [P_j]) = gdim (1_i R(ν) 1_j)` for sequences `i`, `j` and `P_i = R(ν) 1_i`:
the coefficient of `q ^ N` is the dimension of the image of the component of `R(ν)` of degree
`N` under `a ↦ 1_i a 1_j`. -/
theorem IsPairing.coeff_apply_idem {ν : Multiset I}
    {B : K₀ c Q ν →+ K₀ c Q ν →+ LaurentSeries ℤ} (hB : K0.IsPairing c Q ν B) (i j : Seq ν)
    (N : ℤ) :
    (B (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q i)
        (single_mul_single (KLRAlgebra.idem_mul_idem Q i))
        (IsHomog.single (idem_mem_grading c Q ν i) 0))
      (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q j)
        (single_mul_single (KLRAlgebra.idem_mul_idem Q j))
        (IsHomog.single (idem_mem_grading c Q ν j) 0))).coeff N =
      Module.finrank k ((grading c Q ν N).map
        ((LinearMap.mulLeft k (idem Q i)).comp (LinearMap.mulRight k (idem Q j)))) :=
  (hB Unit Unit _ _ _ _ _ _ _ _ N).2.trans
    (congrArg Nat.cast (finrank_pairSpace_idem c Q i j N))

variable [DecidableEq I]

/-- Property. There is a pairing `( , )` on `K₀(R)` as soon as every summand `K₀(R(ν))` has a
graded dimension pairing. -/
theorem exists_isGdimPairing (h : ∀ ν : Multiset I, ∃ B, K0.IsPairing c Q ν B) :
    ∃ B, K0.IsGdimPairing c Q B := by
  choose Bs hBs using h
  let B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ :=
    DirectSum.toAddMonoid fun ν => (AddMonoidHom.compHom'
      (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν).toAddMonoidHom).comp (Bs ν)
  have hB : ∀ (ν : Multiset I) (x : K₀ c Q ν) (z : ⨁ ν, K₀ c Q ν),
      B (DirectSum.of (K₀ c Q) ν x) z =
        Bs ν x (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν z) := fun ν x z => by
    have h4 : B (DirectSum.of (K₀ c Q) ν x) = ((AddMonoidHom.compHom'
        (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν).toAddMonoidHom).comp (Bs ν)) x :=
      DirectSum.toAddMonoid_of _ ν x
    rw [h4]
    rfl
  have hl : B.comp (DistribSMul.toAddMonoidHom (⨁ ν, K₀ c Q ν) (T 1 : ℤ[T;T⁻¹])) =
      (AddMonoidHom.compHom (AddMonoidHom.mulLeft (HahnSeries.single 1 (1 : ℤ)))).comp B := by
    refine DirectSum.addHom_ext fun ν x => AddMonoidHom.ext fun z => ?_
    change B ((T 1 : ℤ[T;T⁻¹]) • DirectSum.of (K₀ c Q) ν x) z =
      HahnSeries.single 1 (1 : ℤ) * B (DirectSum.of (K₀ c Q) ν x) z
    rw [← DirectSum.of_smul, hB, hB, K0.IsPairing.map_T_smul_left c Q (hBs ν)]
  have hr : (AddMonoidHom.compHom' (DistribSMul.toAddMonoidHom (⨁ ν, K₀ c Q ν)
      (T 1 : ℤ[T;T⁻¹]))).comp B =
      (AddMonoidHom.compHom (AddMonoidHom.mulLeft (HahnSeries.single 1 (1 : ℤ)))).comp B := by
    refine DirectSum.addHom_ext fun ν x => AddMonoidHom.ext fun z => ?_
    change B (DirectSum.of (K₀ c Q) ν x) ((T 1 : ℤ[T;T⁻¹]) • z) =
      HahnSeries.single 1 (1 : ℤ) * B (DirectSum.of (K₀ c Q) ν x) z
    rw [hB, hB, map_smul, K0.IsPairing.map_T_smul_right c Q (hBs ν)]
  refine ⟨B, fun x y => ⟨DFunLike.congr_fun (DFunLike.congr_fun hl x) y,
    DFunLike.congr_fun (DFunLike.congr_fun hr x) y⟩, fun ν ν' x y hν => ?_,
    fun ν ι ι' _ _ d p hp hd d' p' hp' hd' N => ?_⟩
  · have h2 : DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν
        (DirectSum.of (K₀ c Q) ν' y) = 0 := DirectSum.of_eq_of_ne ν' ν y hν
    rw [hB, h2, map_zero]
  · refine ⟨(hBs ν ι ι' d p hp hd d' p' hp' hd' N).1,
      Eq.trans ?_ (hBs ν ι ι' d p hp hd d' p' hp' hd' N).2⟩
    have h3 : DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν
        (DirectSum.of (K₀ c Q) ν (ofMatrix d' p' hp' hd')) = ofMatrix d' p' hp' hd' :=
      DirectSum.of_eq_same ν _
    exact congrArg (fun s : LaurentSeries ℤ => s.coeff N) ((hB ν _ _).trans (by rw [h3]))

/-- Property. The pairing `( , )` is linear over `ℤ[q, q⁻¹]` in the first variable:
`(q ^ a x, y) = q ^ a (x, y)` for every integer `a`. -/
theorem IsGdimPairing.map_T_smul_left
    {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing c Q B) (a : ℤ) (x y : ⨁ ν, K₀ c Q ν) :
    B ((T a : ℤ[T;T⁻¹]) • x) y = HahnSeries.single a (1 : ℤ) * B x y := by
  have hq : HahnSeries.single (-1 : ℤ) (1 : ℤ) * HahnSeries.single (1 : ℤ) (1 : ℤ) = 1 := by
    rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
    rfl
  induction a using Int.induction_on generalizing x with
  | zero => rw [T_zero, one_smul, HahnSeries.single_zero_one, one_mul]
  | succ n ih =>
    rw [add_comm, T_add, mul_smul, (hB.1 _ y).1, ih, ← mul_assoc, HahnSeries.single_mul_single,
      mul_one]
  | pred n ih =>
    have h1 := (hB.1 ((T (-(n : ℤ) - 1) : ℤ[T;T⁻¹]) • x) y).1
    rw [← mul_smul, ← T_add, add_sub_cancel, ih] at h1
    rw [← one_mul (B ((T (-(n : ℤ) - 1) : ℤ[T;T⁻¹]) • x) y), ← hq, mul_assoc, ← h1, ← mul_assoc,
      HahnSeries.single_mul_single, mul_one, neg_add_eq_sub]

/-- Property. The pairing `( , )` is linear over `ℤ[q, q⁻¹]` in the second variable:
`(x, q ^ a y) = q ^ a (x, y)` for every integer `a`. -/
theorem IsGdimPairing.map_T_smul_right
    {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing c Q B) (a : ℤ) (x y : ⨁ ν, K₀ c Q ν) :
    B x ((T a : ℤ[T;T⁻¹]) • y) = HahnSeries.single a (1 : ℤ) * B x y := by
  have hq : HahnSeries.single (-1 : ℤ) (1 : ℤ) * HahnSeries.single (1 : ℤ) (1 : ℤ) = 1 := by
    rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
    rfl
  induction a using Int.induction_on generalizing y with
  | zero => rw [T_zero, one_smul, HahnSeries.single_zero_one, one_mul]
  | succ n ih =>
    rw [add_comm, T_add, mul_smul, (hB.1 x _).2, ih, ← mul_assoc, HahnSeries.single_mul_single,
      mul_one]
  | pred n ih =>
    have h1 := (hB.1 x ((T (-(n : ℤ) - 1) : ℤ[T;T⁻¹]) • y)).2
    rw [← mul_smul, ← T_add, add_sub_cancel, ih] at h1
    rw [← one_mul (B x ((T (-(n : ℤ) - 1) : ℤ[T;T⁻¹]) • y)), ← hq, mul_assoc, ← h1, ← mul_assoc,
      HahnSeries.single_mul_single, mul_one, neg_add_eq_sub]

/-- Value. `([P_i], [P_j]) = gdim (1_i R(ν) 1_j)` for the pairing `( , )` on `K₀(R)`, sequences
`i`, `j` of content `ν` and `P_i = R(ν) 1_i`: the coefficient of `q ^ N` is the dimension of the
image of the component of `R(ν)` of degree `N` under `a ↦ 1_i a 1_j`. -/
theorem IsGdimPairing.coeff_apply_idem
    {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing c Q B) {ν : Multiset I} (i j : Seq ν) (N : ℤ) :
    (B (DirectSum.of (K₀ c Q) ν (ofMatrix (fun _ : Unit => 0)
          (Matrix.of fun _ _ : Unit => idem Q i)
          (single_mul_single (KLRAlgebra.idem_mul_idem Q i))
          (IsHomog.single (idem_mem_grading c Q ν i) 0)))
        (DirectSum.of (K₀ c Q) ν (ofMatrix (fun _ : Unit => 0)
          (Matrix.of fun _ _ : Unit => idem Q j)
          (single_mul_single (KLRAlgebra.idem_mul_idem Q j))
          (IsHomog.single (idem_mem_grading c Q ν j) 0)))).coeff N =
      Module.finrank k ((grading c Q ν N).map
        ((LinearMap.mulLeft k (idem Q i)).comp (LinearMap.mulRight k (idem Q j)))) :=
  IsPairing.coeff_apply_idem c Q (hB.2.2 ν) i j N

variable [hc : Fact (∀ i j, c i j = c j i)]

/-- Example. For a symmetric form with `i · i > 0` for every vertex `i` there is a pairing
`( , )` on `K₀(R)`: every ring `R(ν)` is spanned by the products of finitely many products of
crossings with the monomials in the dots, so that its homogeneous components are
finite-dimensional and vanish in low degrees. -/
theorem exists_isGdimPairing_of_pos (hpos : ∀ i, 0 < c i i) : ∃ B, K0.IsGdimPairing c Q B :=
  exists_isGdimPairing c Q fun ν => K0.exists_isPairing_of_pos c Q ν hc.out fun i _ => hpos i

omit hc in
/-- For every graph `G` and every field `k` there is a pairing `( , )` on the Grothendieck ring
of the algebras `R(ν)` of the graph, given by the graded dimensions. -/
theorem exists_isGdimPairing_graph (G : SimpleGraph I) (k : Type v) [Field k] :
    ∃ B, K0.IsGdimPairing (graphForm G) (graphDatum (k := k) G) B :=
  exists_isGdimPairing_of_pos (graphForm G) (graphDatum (k := k) G)
    fun i => by rw [(instFactGraphFormDiag G).out i]; exact two_pos

end Pairing

end KLRAlgebra.K0
