import Canon.Lemmas.KLR.K0.DivClass
import Canon.Lemmas.KLR.Tail
import Canon.Lemmas.KLR.WeightGrading
import Canon.Lemmas.KTheory.Induction

/-!
# Induction along the tail homomorphism in `K₀(R)`

Induction of graded modules along `a ↦ ι(a ⊗ ψ(e_{j,n}))`, from `R(ν')` to `R(ν' + n j)`, is
on Grothendieck groups the product with the class of the divided power `j^(n)`, up to a shift:
`[Ind Y] = q^{n(n-1)/2} [Y] [P_{j^(n)}]`. Hence the span over `ℤ[q, q⁻¹]` of the classes of the
divided power sequences is stable under these inductions.

* `KLRAlgebra.K0.of_zero_mem_span_divClass`: the summand `K₀(R(0))` lies in the span.
* `KLRAlgebra.K0.mul_divClass_mem_span`: the span is stable under the product with the class
  of a divided power sequence on the right.
* `KLRAlgebra.K0.of_mapHom_tailHom`: the formula for the map of Grothendieck groups.
* `KLRAlgebra.K0.of_induce_tailHom_mem_span`: if the class of `Y` lies in the span, so does
  the class of the module induced from `Y`.
-/

namespace KLRAlgebra.K0

universe u v

open scoped TensorProduct DirectSum

open KTheory KTheory.GradedK0 IdemModule LaurentPolynomial GradedModuleCatB

section Zero

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] [DecidableEq I]
  [hc : Fact (∀ i j, c i j = c j i)] [hd : Fact (∀ i, c i i = 2)]

/-- The summand `K₀(R(0))` lies in the span of the classes of the divided power sequences: it
consists of the multiples of the class of the empty sequence. -/
theorem of_zero_mem_span_divClass (x : K₀ c Q (0 : Multiset I)) :
    DirectSum.of (K₀ c Q) 0 x ∈ Submodule.span ℤ[T;T⁻¹] (Set.range (K0.divClass c Q)) := by
  rw [of_zero_eq_gdim_smul_one, ← divClass_nil]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], rfl⟩)

end Zero

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] [DecidableEq I]
  [hc : Fact (∀ i j, c i j = c j i)] [hd : Fact (∀ i, c i i = 2)]

/-- The span of the classes of the divided power sequences is stable under the product with
the class of a divided power sequence on the right. -/
theorem mul_divClass_mem_span {x : ⨁ ν, K₀ c Q ν}
    (hx : x ∈ Submodule.span ℤ[T;T⁻¹] (Set.range (K0.divClass c Q))) (w : List (I × ℕ)) :
    x * K0.divClass c Q w ∈ Submodule.span ℤ[T;T⁻¹] (Set.range (K0.divClass c Q)) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w', rfl⟩ := hy
    rw [← divClass_append]
    exact Submodule.subset_span ⟨_, rfl⟩
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [add_mul]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy

/-- The class of the divided power `j^(n)`, as the class in `K₀(R(n j))` of the module
`R(n j) ψ(e_{j,n})` with the grading shifted down by `n (n - 1) / 2`. -/
theorem divClass_singleton (j : I) (n : ℕ) :
    K0.divClass c Q [(j, n)] = DirectSum.of (K₀ c Q) (n • ({j} : Multiset I))
      (ofMatrix (fun _ : Unit => -divShift [(j, n)])
        (Matrix.of fun _ _ : Unit => psi Q _ (nilIdem Q j n))
        (single_mul_single (by rw [← psi_mul, nilIdem_mul_self]))
        (IsHomog.single (psi_mem_grading Q c hc.out (nilIdem_mem_grading Q c j n)) _)) := by
  have h0 : n • ({j} : Multiset I) = divContent [(j, n)] := (add_zero _).symm
  refine (DirectSum.of_eq_of_gradedMonoid_eq ?_).symm
  refine (mk_castHom (fun ν : Multiset I => grading c Q ν) h0 _).symm.trans (congrArg _ ?_)
  rw [K0.castHom_ofMatrix_single c Q h0 (by rw [← psi_mul, nilIdem_mul_self])
    (psi_mem_grading Q c hc.out (nilIdem_mem_grading Q c j n))]
  refine ofMatrix_congr rfl ?_ _ _ _ _
  ext
  rw [Matrix.of_apply, Matrix.of_apply]
  exact ((congrArg (psi Q _) (divIdem_singleton Q (j, n))).trans (psi_congr Q _ _)).symm

/-- Induction along `a ↦ ι(a ⊗ ψ(e_{j,n}))` is, on Grothendieck groups, the product with the
class of the divided power `j^(n)` on the right, shifted up by `n (n - 1) / 2`. -/
theorem of_mapHom_tailHom (ν' : Multiset I) (j : I) (n : ℕ) (x : K₀ c Q ν') :
    DirectSum.of (K₀ c Q) (ν' + n • ({j} : Multiset I))
        (mapHom (tailHom Q ν' j n).toAddMonoidHom (map_mul (tailHom Q ν' j n))
          (tailHom_mem_grading Q c hc.out ν' j n) x) =
      (T (divShift [(j, n)]) : ℤ[T;T⁻¹]) •
        (DirectSum.of (K₀ c Q) ν' x * K0.divClass c Q [(j, n)]) := by
  have key : mapHom (tailHom Q ν' j n).toAddMonoidHom (map_mul (tailHom Q ν' j n))
      (tailHom_mem_grading Q c hc.out ν' j n) =
      (DistribSMul.toAddMonoidHom (K₀ c Q (ν' + n • ({j} : Multiset I)))
        (T (divShift [(j, n)]) : ℤ[T;T⁻¹])).comp
      ((K0.ind c Q ν' (n • ({j} : Multiset I))).flip
        (ofMatrix (fun _ : Unit => -divShift [(j, n)])
          (Matrix.of fun _ _ : Unit => psi Q _ (nilIdem Q j n))
          (single_mul_single (by rw [← psi_mul, nilIdem_mul_self]))
          (IsHomog.single (psi_mem_grading Q c hc.out (nilIdem_mem_grading Q c j n)) _))) := by
    refine hom_ext_ofIdem fun m P => ?_
    rw [mapHom_ofIdem, AddMonoidHom.comp_apply, AddMonoidHom.flip_apply, ind_eq_extProd,
      ofMatrix_eq_ofIdem, extProd_ofIdem]
    refine (ofIdem_eq_of_reindex (Equiv.prodPUnit (Fin m)).symm ?_ ?_).trans
      (T_smul_ofIdem _ _).symm
    · funext x
      change P.shift x.1 = P.shift x.1 + -divShift [(j, n)] + divShift [(j, n)]
      rw [neg_add_cancel_right]
    · ext x y
      rfl
  rw [divClass_singleton, of_mul_of]
  exact (congrArg (DirectSum.of (K₀ c Q) (ν' + n • ({j} : Multiset I)))
    (DFunLike.congr_fun key x)).trans
    (map_smul (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (ν' + n • ({j} : Multiset I))) _ _)

/-- The class of the module induced from a finitely generated projective graded
`R(ν')`-module `Y` along `a ↦ ι(a ⊗ ψ(e_{j,n}))` is `q^{n(n-1)/2} [Y] [P_{j^(n)}]`. -/
theorem of_induce_tailHom (ν' : Multiset I) (j : I) (n : ℕ)
    (Y : GradedModuleCatB (grading c Q ν')) (hY : isFGProjective (grading c Q ν') Y) :
    DirectSum.of (K₀ c Q) (ν' + n • ({j} : Multiset I))
        (GradedK0.of
          ((induce (tailHom Q ν' j n) (tailHom_mem_grading Q c hc.out ν' j n)).obj Y)
          (isFGProjective_induce _ _ hY)) =
      (T (divShift [(j, n)]) : ℤ[T;T⁻¹]) •
        (DirectSum.of (K₀ c Q) ν' (GradedK0.of Y hY) * K0.divClass c Q [(j, n)]) := by
  rw [← of_mapHom_tailHom, ← map_induceFGProjective]
  exact congrArg _ (SplitK0.map_of (induceFGProjective (tailHom Q ν' j n)
    (tailHom_mem_grading Q c hc.out ν' j n)) ⟨Y, hY⟩).symm

/-- If the class of a finitely generated projective graded `R(ν')`-module `Y` lies in the span
over `ℤ[q, q⁻¹]` of the classes of the divided power sequences, then so does the class of the
module induced from `Y` along `a ↦ ι(a ⊗ ψ(e_{j,n}))`. -/
theorem of_induce_tailHom_mem_span (ν' : Multiset I) (j : I) (n : ℕ)
    (Y : GradedModuleCatB (grading c Q ν')) (hY : isFGProjective (grading c Q ν') Y)
    (h : DirectSum.of (K₀ c Q) ν' (GradedK0.of Y hY) ∈
      Submodule.span ℤ[T;T⁻¹] (Set.range (K0.divClass c Q))) :
    DirectSum.of (K₀ c Q) (ν' + n • ({j} : Multiset I))
        (GradedK0.of
          ((induce (tailHom Q ν' j n) (tailHom_mem_grading Q c hc.out ν' j n)).obj Y)
          (isFGProjective_induce _ _ hY)) ∈
      Submodule.span ℤ[T;T⁻¹] (Set.range (K0.divClass c Q)) := by
  rw [of_induce_tailHom c Q ν' j n Y hY]
  exact Submodule.smul_mem _ _ (mul_divClass_mem_span c Q h _)

end KLRAlgebra.K0
