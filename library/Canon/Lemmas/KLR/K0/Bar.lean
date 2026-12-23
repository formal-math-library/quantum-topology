import Canon.Lemmas.KLR.BarProduct
import Canon.Lemmas.KLR.K0.DivClass
import Canon.Lemmas.KLR.NilHeckeDual

/-!
# The bar involution of `K₀(R)`

The bar involution of `K₀(R) = ⨁_ν K₀(R(ν))`: its values on the classes of homogeneous
idempotent matrices, its antilinearity over `ℤ[q, q⁻¹]`, its multiplicativity, and the
invariance of the classes `[P_i]` of the divided power sequences.
-/

namespace KLRAlgebra.K0

universe u v

open scoped TensorProduct DirectSum

open KTheory.GradedK0 IdemModule LaurentPolynomial

section Bar

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]
  [hc : Fact (∀ i j, c i j = c j i)]

omit hc in
/-- An additive map with the values that define the bar involution on `K₀(R(ν))` is the map
induced by the duality. -/
theorem IsBar.eq_dualHom {ν : Multiset I} {β : K₀ c Q ν →+ K₀ c Q ν} (h : K0.IsBar c Q ν β)
    (hψ : ∀ a b, (psi Q ν).toAddMonoidHom (a * b) =
      (psi Q ν).toAddMonoidHom b * (psi Q ν).toAddMonoidHom a)
    (hdeg : ∀ (m : ℤ) (a : KLRAlgebra Q ν), a ∈ grading c Q ν m →
      (psi Q ν).toAddMonoidHom a ∈ grading c Q ν m) :
    β = dualHom (psi Q ν).toAddMonoidHom hψ hdeg := by
  refine hom_ext_ofMatrix fun n d p hp hd => ?_
  have h1 := h (Fin n) d p hp hd (IdemModule.dual (psi Q ν).toAddMonoidHom p)
    (Datum.idem (Datum.dual (psi Q ν).toAddMonoidHom hψ hdeg ⟨d, p, hp, hd⟩))
    (Datum.homog (Datum.dual (psi Q ν).toAddMonoidHom hψ hdeg ⟨d, p, hp, hd⟩))
    (fun _ _ => rfl)
  exact h1.trans (dualHom_ofIdem (psi Q ν).toAddMonoidHom hψ hdeg (P := ⟨d, p, hp, hd⟩)).symm

theorem IsBar.map_T_smul {ν : Multiset I} {β : K₀ c Q ν →+ K₀ c Q ν} (h : K0.IsBar c Q ν β)
    (a : ℤ) (y : K₀ c Q ν) : β ((T a : ℤ[T;T⁻¹]) • y) = (T (-a) : ℤ[T;T⁻¹]) • β y := by
  have hψ : ∀ a b, (psi Q ν).toAddMonoidHom (a * b) =
      (psi Q ν).toAddMonoidHom b * (psi Q ν).toAddMonoidHom a := psi_mul Q
  have hdeg : ∀ (m : ℤ) (a : KLRAlgebra Q ν), a ∈ grading c Q ν m →
      (psi Q ν).toAddMonoidHom a ∈ grading c Q ν m := fun _ _ hx => psi_mem_grading Q c hc.out hx
  obtain rfl := IsBar.eq_dualHom c Q h hψ hdeg
  exact dualHom_T_smul _ hψ hdeg a y

variable [DecidableEq I]

/-- The bar involution on the summand `K₀(R(ν))` is the additive map with the values that
define it. -/
theorem bar_of (ν : Multiset I) (x : K₀ c Q ν) :
    K0.bar c Q (DirectSum.of (K₀ c Q) ν x) =
      DirectSum.of (K₀ c Q) ν ((K0.exists_isBar c Q ν).choose x) :=
  DirectSum.map_of _ ν x

omit [Fact (IsHomogeneous c Q)] hc [DecidableEq I] in
/-- The transpose of `ψ(p)` is idempotent when `p` is. -/
theorem psiTranspose_mul_self {ν : Multiset I} {ι : Type} [Fintype ι]
    {p : Matrix ι ι (KLRAlgebra Q ν)} (hp : p * p = p) :
    (Matrix.of fun i j => psi Q ν (p j i)) * (Matrix.of fun i j => psi Q ν (p j i)) =
      Matrix.of fun i j => psi Q ν (p j i) := by
  have h := dual_mul (psi Q ν).toAddMonoidHom (psi_mul Q) p p
  rw [hp] at h
  exact h.symm

omit [Fact (IsHomogeneous c Q)] [DecidableEq I] in
/-- The transpose of `ψ(p)` is homogeneous for the negated shifts, `ψ` preserving degrees. -/
theorem psiTranspose_isHomog {ν : Multiset I} {ι : Type} {d : ι → ℤ}
    {p : Matrix ι ι (KLRAlgebra Q ν)} (hd : IsHomog (grading c Q ν) d d p) :
    IsHomog (grading c Q ν) (fun i : ι => -d i) (fun i : ι => -d i)
      (Matrix.of fun i j => psi Q ν (p j i)) :=
  IsHomog.dual (ψ := (psi Q ν).toAddMonoidHom) (fun _ _ hx => psi_mem_grading Q c hc.out hx) hd

/-- Value. The bar involution sends the class of the module cut out by `p` with shifts `d` to
the class of the module cut out by the transpose of `ψ(p)` with shifts `-d`. -/
theorem bar_of_ofMatrix {ν : Multiset I} {ι : Type} [Fintype ι] (d : ι → ℤ)
    (p : Matrix ι ι (KLRAlgebra Q ν)) (hp : p * p = p) (hd : IsHomog (grading c Q ν) d d p) :
    K0.bar c Q (DirectSum.of (K₀ c Q) ν (ofMatrix d p hp hd)) =
      DirectSum.of (K₀ c Q) ν (ofMatrix (fun i : ι => -d i)
        (Matrix.of fun i j => psi Q ν (p j i)) (psiTranspose_mul_self Q hp)
        (psiTranspose_isHomog c Q hd)) :=
  (bar_of c Q ν _).trans (congrArg (DirectSum.of (K₀ c Q) ν)
    ((K0.exists_isBar c Q ν).choose_spec ι d p hp hd _ _ _ fun _ _ => rfl))

/-- Value. The bar involution fixes the unit `[R(0)]`. -/
theorem bar_one : K0.bar c Q 1 = 1 := by
  rw [one_eq]
  refine (bar_of_ofMatrix c Q (ν := 0) (fun _ : Unit => (0 : ℤ)) (Matrix.of fun _ _ => 1)
    _ _).trans ?_
  exact congrArg (DirectSum.of (K₀ c Q) 0) (ofMatrix_congr (funext fun _ => neg_zero)
    (Matrix.ext fun _ _ => psi_one Q) _ _ _ _)

/-- Property. The bar involution is antilinear: `bar (q ^ a x) = q ^ (-a) bar x`. -/
theorem bar_T_smul (a : ℤ) (x : ⨁ ν, K₀ c Q ν) :
    K0.bar c Q ((T a : ℤ[T;T⁻¹]) • x) = (T (-a) : ℤ[T;T⁻¹]) • K0.bar c Q x := by
  have h : (K0.bar c Q).comp (DistribSMul.toAddMonoidHom _ (T a : ℤ[T;T⁻¹])) =
      (DistribSMul.toAddMonoidHom _ (T (-a) : ℤ[T;T⁻¹])).comp (K0.bar c Q) := by
    refine DirectSum.addHom_ext fun ν y => ?_
    simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply]
    rw [← DirectSum.of_smul, bar_of, bar_of]
    exact (congrArg (DirectSum.of (K₀ c Q) ν)
      (IsBar.map_T_smul c Q (K0.exists_isBar c Q ν).choose_spec a y)).trans
      (DirectSum.of_smul _ _ _ _)
  exact DFunLike.congr_fun h x

/-- Property. The bar involution is multiplicative, `bar (x y) = bar x · bar y`: the dual of an
induced module `Ind (M ⊠ N)` is induced from the duals of `M` and `N`. -/
theorem bar_mul (x y : ⨁ ν, K₀ c Q ν) :
    K0.bar c Q (x * y) = K0.bar c Q x * K0.bar c Q y := by
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', add_mul]
  | of ν a =>
    induction y using DirectSum.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add y y' hy hy' => rw [mul_add, map_add, map_add, hy, hy', mul_add]
    | of ν' b =>
      rw [of_mul_of, bar_of, bar_of, bar_of, of_mul_of]
      refine congrArg _ ?_
      rw [IsBar.eq_dualHom c Q (K0.exists_isBar c Q (ν + ν')).choose_spec (psi_mul Q)
          (fun _ _ hx => psi_mem_grading Q c hc.out hx),
        IsBar.eq_dualHom c Q (K0.exists_isBar c Q ν).choose_spec (psi_mul Q)
          (fun _ _ hx => psi_mem_grading Q c hc.out hx),
        IsBar.eq_dualHom c Q (K0.exists_isBar c Q ν').choose_spec (psi_mul Q)
          (fun _ _ hx => psi_mem_grading Q c hc.out hx)]
      exact K0.dualHom_ind c Q hc.out a b

omit [Fact (IsHomogeneous c Q)] hc [DecidableEq I] in
theorem forall_mem_divContent_singleton (i : I) (n : ℕ) :
    ∀ x ∈ divContent [(i, n)], x = i := fun x hx => by
  have h : divContent [(i, n)] = Multiset.replicate n i := by
    simp [divContent, Multiset.nsmul_singleton]
  rw [h] at hx
  exact Multiset.eq_of_mem_replicate hx

omit [Fact (IsHomogeneous c Q)] hc [DecidableEq I] in
theorem card_divContent_singleton (i : I) (n : ℕ) :
    Multiset.card (divContent [(i, n)]) = n := by
  simp [divContent]

/-- Value. The class `[P_{i^(n)}]` of a divided power is fixed by the bar involution, for every
`n`: the dual of `P_{i^(n)} = R(n i) ψ(e_{i,n}) {-n(n-1)/2}` is `R(n i) e_{i,n} {n(n-1)/2}`, and
right multiplication by `x_1^{n-1} ⋯ x_{n-1}` and by `τ_{w_0}` are inverse isomorphisms
between `R(n i) e_{i,n} {n(n-1)/2}` and `P_{i^(n)}`. -/
theorem bar_divClass_singleton [hd : Fact (∀ i, c i i = 2)] (i : I) (n : ℕ) :
    K0.bar c Q (K0.divClass c Q [(i, n)]) = K0.divClass c Q [(i, n)] := by
  have hi := forall_mem_divContent_singleton i n
  have hi' : ∀ x ∈ divContent [(i, n)], ∀ y ∈ divContent [(i, n)], x = y :=
    fun x hx y hy => (hi x hx).trans (hi y hy).symm
  have he : divIdem Q [(i, n)] =
      stairDots Q (divContent [(i, n)]) * longCross Q (divContent [(i, n)]) := by
    rw [divIdem_singleton]
    change congr Q _ (stairDots Q _ * longCross Q _) = _
    rw [map_mul, congr_stairDots, congr_longCross]
    rfl
  have hψ : psi Q (divContent [(i, n)]) (divIdem Q [(i, n)]) =
      longCross Q (divContent [(i, n)]) * stairDots Q (divContent [(i, n)]) := by
    rw [he, psi_stairDots_mul_longCross Q hi']
  have key := K0.ofMatrix_stairDots_mul_longCross Q c hi (divShift [(i, n)])
  rw [hd.out i] at key
  unfold K0.divClass
  refine (bar_of_ofMatrix c Q _ _ _ _).trans (congrArg (DirectSum.of (K₀ c Q) _) ?_)
  refine Eq.trans (ofMatrix_congr (funext fun _ => ?_) (Matrix.ext fun _ _ => ?_) _ _ _ _)
    (key.trans (ofMatrix_congr (funext fun _ => ?_)
      (congrArg (fun x => Matrix.of fun _ _ : Unit => x) hψ.symm) _ _ _ _))
  · exact neg_neg _
  · rw [Matrix.of_apply, Matrix.of_apply, psi_psi, he, Matrix.of_apply]
  · rw [card_divContent_singleton, ← Nat.cast_sum, Finset.sum_range_id]
    simp only [divShift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring

/-- Value. The class `[P_i]` of every divided power sequence `i = i₁^(n₁) ⋯ i_r^(n_r)` is fixed by
the bar involution, as the product `θ_{i₁}^(n₁) ⋯ θ_{i_r}^(n_r)` of divided powers is fixed by
the bar involution of Lusztig's algebra. -/
theorem bar_divClass [hd : Fact (∀ i, c i i = 2)] (w : List (I × ℕ)) :
    K0.bar c Q (K0.divClass c Q w) = K0.divClass c Q w := by
  induction w with
  | nil => rw [divClass_nil, bar_one]
  | cons p w ih => rw [divClass_cons, bar_mul, ih, bar_divClass_singleton]

/-- Example. For a graph `G`, the case of Khovanov and Lauda, the bar involution of `K₀(R)`
fixes the class `[P_i]` of every divided power sequence `i`. -/
theorem bar_divClass_graph (G : SimpleGraph I) (w : List (I × ℕ)) :
    K0.bar (graphForm G) (graphDatum (k := k) G)
        (K0.divClass (graphForm G) (graphDatum G) w) =
      K0.divClass (graphForm G) (graphDatum G) w :=
  bar_divClass _ _ w

end Bar

end KLRAlgebra.K0
