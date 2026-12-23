/-
A twist for a completed tensor product whose comultiplication and associator are infinite sums.
-/
import Canon.Lemmas.Hopf.AdicCocycle
import Canon.Lemmas.FurtherNotions.AdicTwist.Equivalence
import Canon.Lemmas.FurtherNotions.AdicTwist.Free
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Localization.FractionRing

/-!
# A twist with a comultiplication and an associator that are infinite sums

Let `k` be a domain that is separated for an ideal `I`, and let `a` be a nonzero element of `I`, for
example `ℏ` in `K⟦ℏ⟧` with `I = (ℏ)`. The monoid algebra `k⟨g, h⟩` of the free monoid on two
letters is a bialgebra in which `g` and `h` are group-like. The element `1 - a (g - 1) ⊗ (g - 1)`
becomes invertible in the completed tensor square, and its inverse is a twist. In the twisted
quasi-bialgebra neither the value of the comultiplication at `h` nor the associator is a finite sum
of tensors (`FurtherNotions.AdicTwist.exists_completed_infinite_sums`).

To see this, suppose that one of them is a finite sum. Then an equation between elements of an
algebraic tensor power of the bialgebra follows (`FurtherNotions.AdicTwist.mul_eq_of_comul_eq` and
`FurtherNotions.AdicTwist.mul_eq_of_associator_eq`), and it fails in a representation over the field of
fractions of `k` in which `1 - a (g - 1) ⊗ (g - 1)` is not invertible.
-/

open scoped TensorProduct

open AdicAlgebra Hopf Hopf.QuasiBialgebra Hopf.AdicQuasiBialgebra

namespace FurtherNotions.AdicTwist

noncomputable section

variable {k : Type*} [CommRing k] {I : Ideal k}

/-- A product of four factors in a group, the last two inverted, solved for the first two. -/
theorem mul_mul_eq_of_eq {G : Type*} [Group G] {p a b c d : G} (h : p = a * b * c⁻¹ * d⁻¹) :
    p * d * c = a * b := by
  rw [h, inv_mul_cancel_right, inv_mul_cancel_right]

section Equations

variable {H : Type*} [Ring H] [Bialgebra k H] {D : H ⊗[k] H} {u : (completion I (H ⊗[k] H))ˣ}
  (hu : u.val = of I (H ⊗[k] H) D) {P : AdicQuasiBialgebra I H}
  (hP : (ofBialgebra I H).IsTwistedBy u⁻¹ P.comul P.associator.val)

include hu hP

/-- Let `P` be the twist of a bialgebra by the inverse of an element `D` of `H ⊗ H`. If the value of
its comultiplication at `x` is a finite sum `p` of tensors, then `p D = D Δ(x)`. -/
theorem mul_eq_of_comul_eq [IsHausdorff I (H ⊗[k] H)] {x : H} {p : H ⊗[k] H}
    (hp : of I (H ⊗[k] H) p = P.comul x) : p * D = D * Bialgebra.comulAlgHom k H x := by
  apply of_injective I (H ⊗[k] H)
  rw [map_mul, map_mul, hp, hP.comul, ← hu, inv_inv, mul_assoc, Units.inv_mul, mul_one]
  rfl

/-- Let `P` be the twist of a bialgebra by the inverse of an element `D` of `H ⊗ H`. If its
associator is a finite sum `p` of tensors, then
`p (D ⊗ 1) (Δ ⊗ id)(D) = (1 ⊗ D) (id ⊗ Δ)(D)`. -/
theorem mul_eq_of_associator_eq [IsHausdorff I ((H ⊗[k] H) ⊗[k] H)] {p : (H ⊗[k] H) ⊗[k] H}
    (hp : of I ((H ⊗[k] H) ⊗[k] H) p = P.associator.val) :
    p * (Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) D *
        Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) D =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H) D * comulLast H (Bialgebra.comulAlgHom k H) D := by
  have h₁ : comulLeft I (ofBialgebra I H).comul =
      map I (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H)) :=
    comulLeft_of_comp I _
  have h₂ : comulRight I H (ofBialgebra I H).comul =
      map I (comulLast H (Bialgebra.comulAlgHom k H)) :=
    comulRight_of_comp I H _
  have h := associator_eq_of_isTwistedBy hP
  rw [ofBialgebra_associator, mul_one, h₁, h₂] at h
  simp only [map_inv, inv_inv] at h
  have h' := congrArg Units.val (mul_mul_eq_of_eq h)
  have h₃ : ∀ F : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H, of I ((H ⊗[k] H) ⊗[k] H) (F D) =
      (Units.map (map I F).toMonoidHom u).val := fun F =>
    (map_of I F D).symm.trans (congrArg (map I F) hu.symm)
  apply of_injective I ((H ⊗[k] H) ⊗[k] H)
  rw [map_mul, map_mul, map_mul, hp]
  exact (congrArg₂ (· * ·) (congrArg (P.associator.val * ·) (h₃ _)) (h₃ _)).trans
    (h'.trans (congrArg₂ (· * ·) (h₃ _) (h₃ _)).symm)

end Equations

section Twist

variable {H : Type*} [Ring H] [Bialgebra k H] {g : H} {a : k}

/-- A representation `ρ` of `H` by matrices and a character `χ` give an algebra map on `H ⊗ H`. -/
theorem exists_algHom_tmul {F : Type*} [Field F] [Algebra k F] {n : Type*} [Fintype n]
    [DecidableEq n] (ρ : H →ₐ[k] Matrix n n F) (χ : H →ₐ[k] F) :
    ∃ Θ : H ⊗[k] H →ₐ[k] Matrix n n F, ∀ r s, Θ (r ⊗ₜ[k] s) = χ s • ρ r := by
  have hc : ∀ r s, Commute (ρ r) ((IsScalarTower.toAlgHom k F (Matrix n n F)).comp χ s) :=
    fun r s => (Algebra.commutes (χ s) (ρ r)).symm
  refine ⟨Algebra.TensorProduct.lift ρ _ hc, fun r s => ?_⟩
  rw [Algebra.TensorProduct.lift_tmul, (hc r s).eq]
  exact (Algebra.smul_def (χ s) (ρ r)).symm

/-- Let `g` be an element of a bialgebra with `ε(g) = 1`, and let `a` lie in `I`. Then the inverse
of `1 - a (g - 1) ⊗ (g - 1)` is a twist for the completed tensor product. -/
theorem exists_isTwistedBy_inv (hε : Coalgebra.counit (R := k) g = 1) (ha : a ∈ I) :
    ∃ (u : (completion I (H ⊗[k] H))ˣ) (P : AdicQuasiBialgebra I H),
      u.val = of I (H ⊗[k] H) (1 - a • (g - 1) ⊗ₜ[k] (g - 1)) ∧
      P.counit = (ofBialgebra I H).counit ∧
      (ofBialgebra I H).IsTwistedBy u⁻¹ P.comul P.associator.val := by
  obtain ⟨u, hu⟩ := isUnit_of_one_sub_smul I (H ⊗[k] H) ha ((g - 1) ⊗ₜ[k] (g - 1))
  have hl : ((Algebra.TensorProduct.lid k H).toAlgHom.comp (Algebra.TensorProduct.map
      (Bialgebra.counitAlgHom k H) (AlgHom.id k H))) (1 - a • (g - 1) ⊗ₜ[k] (g - 1)) = 1 := by
    simp [hε]
  have hr : ((Algebra.TensorProduct.rid k k H).toAlgHom.comp (Algebra.TensorProduct.map
      (AlgHom.id k H) (Bialgebra.counitAlgHom k H))) (1 - a • (g - 1) ⊗ₜ[k] (g - 1)) = 1 := by
    simp [hε]
  obtain ⟨P, hP, h⟩ := exists_isTwistedBy (ofBialgebra I H) u⁻¹
    (map_units_inv_eq_one _ u ((congrArg (map I _) hu).trans ((map_of I _ _).trans
      ((congrArg (of I H) hl).trans (map_one _)))))
    (map_units_inv_eq_one _ u ((congrArg (map I _) hu).trans ((map_of I _ _).trans
      ((congrArg (of I H) hr).trans (map_one _)))))
  exact ⟨u, P, hu, hP, h⟩

variable {u : (completion I (H ⊗[k] H))ˣ}
  (hu : u.val = of I (H ⊗[k] H) (1 - a • (g - 1) ⊗ₜ[k] (g - 1))) {P : AdicQuasiBialgebra I H}
  (hP : (ofBialgebra I H).IsTwistedBy u⁻¹ P.comul P.associator.val) {F : Type*} [Field F]
  [Algebra k F]

include hu hP

/-- Let `P` be the twist of a bialgebra by the inverse of `1 - a (g - 1) ⊗ (g - 1)`, and let `x` be
group-like. Suppose that a character `χ` and a two-dimensional representation `ρ` over a field are
given with `a (χ(g) - 1) = 1`, such that `ρ(g) - 1` is the projection to the first coordinate vector
and `ρ(x)` does not map this vector to a multiple of itself. Then the value at `x` of the
comultiplication of `P` is no finite sum of tensors. -/
theorem comul_notMem_range [IsHausdorff I (H ⊗[k] H)] {x : H}
    (hx : Bialgebra.comulAlgHom k H x = x ⊗ₜ[k] x) (ρ : H →ₐ[k] Matrix (Fin 2) (Fin 2) F)
    (χ : H →ₐ[k] F) (hρ : ρ g - 1 = !![1, 0; 0, 0]) (hχ : a • (χ g - 1) = 1) (h₁ : ρ x 1 0 ≠ 0)
    (h₂ : χ x ≠ 0) : P.comul x ∉ Set.range (of I (H ⊗[k] H)) := by
  rintro ⟨p, hp⟩
  obtain ⟨Θ, hΘ⟩ := exists_algHom_tmul ρ χ
  have e : a • Θ ((g - 1) ⊗ₜ[k] (g - 1)) = !![1, 0; 0, 0] := by
    rw [hΘ, map_sub, map_sub, map_one, map_one, ← smul_assoc, hχ, one_smul, hρ]
  have h := congrArg Θ (mul_eq_of_comul_eq hu hP hp)
  rw [map_mul, map_mul, hx, map_sub, map_one, map_smul, e, hΘ] at h
  have h' := congrFun (congrFun h 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂] at h'

/-- Let `P` be the twist of a bialgebra by the inverse of `1 - a (g - 1) ⊗ (g - 1)` for a group-like
element `g`. Suppose that three characters over a field have values `x`, `y` and `z` at `g` with
`a (x - 1) (y - 1) = 1`, `a (y - 1) (z - 1) ≠ 1` and `a (x - 1) (y z - 1) ≠ 1`. Then the associator
of `P` is no finite sum of tensors. -/
theorem associator_notMem_range [IsHausdorff I ((H ⊗[k] H) ⊗[k] H)]
    (hg : Bialgebra.comulAlgHom k H g = g ⊗ₜ[k] g) (φ₁ φ₂ φ₃ : H →ₐ[k] F)
    (h₁ : a • ((φ₁ g - 1) * (φ₂ g - 1)) = 1) (h₂ : a • ((φ₂ g - 1) * (φ₃ g - 1)) ≠ 1)
    (h₃ : a • ((φ₁ g - 1) * (φ₂ g * φ₃ g - 1)) ≠ 1) :
    P.associator.val ∉ Set.range (of I ((H ⊗[k] H) ⊗[k] H)) := by
  rintro ⟨p, hp⟩
  have h := congrArg (homThree φ₁ φ₂ φ₃) (mul_eq_of_associator_eq hu hP hp)
  rw [map_mul, map_mul, map_mul, homThree_includeLeft, homThree_map_includeRight,
    homThree_comulLast _ hg] at h
  simp only [map_sub φ₁, map_sub φ₂, map_sub φ₃, map_one] at h
  rw [h₁, sub_self, mul_zero, zero_mul, eq_comm, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h
  exact h.elim (fun e => h₂ e.symm) fun e => h₃ e.symm

end Twist

section Example

/-- The elements of an ideal for which a nontrivial ring is separated are not invertible. -/
theorem not_isUnit_of_mem [Nontrivial k] [IsHausdorff I k] {a : k} (ha : a ∈ I) : ¬ IsUnit a := by
  intro h
  have hI : I = ⊤ := Ideal.eq_top_of_isUnit_mem I ha h
  refine one_ne_zero (α := k) (IsHausdorff.haus (I := I) inferInstance 1 fun n => ?_)
  rw [SModEq.zero, hI, Ideal.top_pow, smul_eq_mul, Ideal.mul_top]
  exact Submodule.mem_top

/-- **A comultiplication and an associator that are infinite sums.** Let `k` be a domain that is
separated for an ideal `I ≠ 0`. The monoid algebra `k⟨g, h⟩` of the free monoid on two letters is
twist equivalent, for the `I`-adically completed tensor product, to a quasi-bialgebra whose
comultiplication has a value at `h` that is no finite sum of tensors and whose associator is no
finite sum of tensors. -/
theorem exists_completed_infinite_sums [IsDomain k] [IsHausdorff I k] {a : k} (ha : a ∈ I)
    (ha₀ : a ≠ 0) :
    ∃ P : AdicQuasiBialgebra I (MonoidAlgebra k (FreeMonoid (Fin 2))),
      IsTwistEquivalent.completed (ofBialgebra I (MonoidAlgebra k (FreeMonoid (Fin 2)))) P ∧
      P.comul (MonoidAlgebra.of k (FreeMonoid (Fin 2)) (FreeMonoid.of 1)) ∉
        Set.range (of I (MonoidAlgebra k (FreeMonoid (Fin 2)) ⊗[k]
          MonoidAlgebra k (FreeMonoid (Fin 2)))) ∧
      P.associator.val ∉ Set.range (of I ((MonoidAlgebra k (FreeMonoid (Fin 2)) ⊗[k]
        MonoidAlgebra k (FreeMonoid (Fin 2))) ⊗[k] MonoidAlgebra k (FreeMonoid (Fin 2)))) := by
  have hg : ∀ m : FreeMonoid (Fin 2), Bialgebra.comulAlgHom k (MonoidAlgebra k (FreeMonoid (Fin 2)))
      (MonoidAlgebra.of k (FreeMonoid (Fin 2)) m) = MonoidAlgebra.of k (FreeMonoid (Fin 2)) m ⊗ₜ[k]
        MonoidAlgebra.of k (FreeMonoid (Fin 2)) m := fun m => by
    simp [MonoidAlgebra.of_apply]
  obtain ⟨u, P, hu, hP, h⟩ := exists_isTwistedBy_inv (I := I)
    (g := MonoidAlgebra.of k (FreeMonoid (Fin 2)) (FreeMonoid.of 0)) (a := a)
    (by simp [MonoidAlgebra.of_apply]) ha
  have hα : algebraMap k (FractionRing k) a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective k (FractionRing k))).2 ha₀
  have hn : ∀ b : k, algebraMap k (FractionRing k) (a * b) ≠ 1 := fun b e =>
    not_isUnit_of_mem ha (IsUnit.of_mul_eq_one b (IsFractionRing.injective k (FractionRing k)
      (e.trans (map_one _).symm)))
  have hφ : ∀ x : FractionRing k, MonoidAlgebra.lift k (FractionRing k) (FreeMonoid (Fin 2))
      (FreeMonoid.lift ![x, 1]) (MonoidAlgebra.of k (FreeMonoid (Fin 2)) (FreeMonoid.of 0)) = x :=
    fun x => by simp
  have h₂ := isHausdorff_of_free I (MonoidAlgebra k (FreeMonoid (Fin 2)) ⊗[k]
    MonoidAlgebra k (FreeMonoid (Fin 2)))
  have h₃ := isHausdorff_of_free I ((MonoidAlgebra k (FreeMonoid (Fin 2)) ⊗[k]
    MonoidAlgebra k (FreeMonoid (Fin 2))) ⊗[k] MonoidAlgebra k (FreeMonoid (Fin 2)))
  refine ⟨P, completed_of_isTwistedBy hP h, ?_, ?_⟩
  · refine comul_notMem_range hu h (hg (FreeMonoid.of 1))
      (MonoidAlgebra.lift k (Matrix (Fin 2) (Fin 2) (FractionRing k)) (FreeMonoid (Fin 2))
        (FreeMonoid.lift ![!![2, 0; 0, 1], !![0, 1; 1, 0]]))
      (MonoidAlgebra.lift k (FractionRing k) (FreeMonoid (Fin 2)) (FreeMonoid.lift
        ![1 + (algebraMap k (FractionRing k) a)⁻¹, 1])) ?_ ?_ (by simp) (by simp)
    · rw [MonoidAlgebra.lift_of, FreeMonoid.lift_eval_of, Matrix.cons_val_zero, Matrix.one_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num
    · rw [hφ, add_sub_cancel_left, Algebra.smul_def, mul_inv_cancel₀ hα]
  · refine associator_notMem_range hu h (hg (FreeMonoid.of 0))
      (MonoidAlgebra.lift k (FractionRing k) (FreeMonoid (Fin 2)) (FreeMonoid.lift
        ![1 + (algebraMap k (FractionRing k) a)⁻¹ * (algebraMap k (FractionRing k) a)⁻¹, 1]))
      (MonoidAlgebra.lift k (FractionRing k) (FreeMonoid (Fin 2)) (FreeMonoid.lift
        ![1 + algebraMap k (FractionRing k) a, 1]))
      (MonoidAlgebra.lift k (FractionRing k) (FreeMonoid (Fin 2)) (FreeMonoid.lift ![0, 1]))
      ?_ ?_ ?_
    · rw [hφ, hφ, add_sub_cancel_left, add_sub_cancel_left, Algebra.smul_def]
      field_simp
    · rw [hφ, hφ, add_sub_cancel_left, Algebra.smul_def]
      refine fun e => hn (-a) (Eq.trans ?_ e)
      rw [map_mul, map_neg, zero_sub, mul_neg_one]
    · rw [hφ, hφ, hφ, add_sub_cancel_left, Algebra.smul_def]
      refine fun e => hn (-1) ?_
      field_simp at e
      rw [map_mul, map_neg, map_one, ← e]
      ring

end Example

end

end FurtherNotions.AdicTwist
