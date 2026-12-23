import Canon.Lemmas.Links.Lie.TrigonometricPieces

/-!
# The operators of a trigonometric r-matrix

The official operators of a trigonometric r-matrix, `Published.Lie.trigonometricOperator`, and the
operators of the proofs, `LieAlgebra.BelavinDrinfeld.tripleOperator`, determine each other. In every
degree `n` they agree on the piece of degree `n` of the Lie algebra. On the other pieces the
official operator is zero, and the operator of the proofs is the identity for `n ≥ 0` and zero for
`n < 0`.

## Main results

* `Published.Links.TrigonometricOperator.tripleOperator_eq`: each of the two operators in terms of
  the other one, in every degree.
* `Published.Links.TrigonometricOperator.tripleOperator_ne`: the formula fails for vectors that are
  not root vectors.
-/

noncomputable section

open TensorProduct Module LieAlgebra LieAlgebra.BelavinDrinfeld LieAlgebra.IsKilling
open Published.Lie (iterateTensor trigonometricOperator)

namespace Published.Links.TrigonometricOperator

/-- **The operators of a trigonometric r-matrix agree.** Let `e` be normalised root vectors, `ϑ` the
isomorphism of the triple and `r₀` a compatible Cartan part. In every degree `n` the official
operator is the one of the proofs on the piece of degree `n` and zero on the other pieces, and the
operator of the proofs is the official one, plus the identity on the other pieces if `n ≥ 0`. -/
theorem tripleOperator_eq {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [IsSimple ℂ g] {B : LinearMap.BilinForm ℂ g} {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    {b : (rootSystem H).Base} {θ : H.root} {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
    {T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)} {e : Dual ℂ H → g}
    {ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
      rootSubalgebra (extendedSimpleRoot b θ hθ) T.target} {E F : Option b.support → g}
    (he : IsNormalisedRootVectors B H e) (hϑ : IsTripleIsomorphism T E F ϑ) {r₀ : H ⊗[ℂ] H}
    (hr₀ : IsCompatibleCartanPart T r₀) (n : ℤ) :
    trigonometricOperator T e ϑ r₀ n = tripleOperator T e ϑ r₀ n * pieceProj b θ n ∧
      tripleOperator T e ϑ r₀ n =
        trigonometricOperator T e ϑ r₀ n + if 0 ≤ n then 1 - pieceProj b θ n else 0 :=
  ⟨trigonometricOperator_eq_mul_gradingProj he hϑ hr₀ n, tripleOperator_eq_add he hϑ hr₀ n⟩

section SlTwo

open Published.Lie.SlTwo LieAlgebra.SpecialLinear Sl2Chevalley

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The root of degree one. -/
theorem sourceRootsOfDegree_triple : sourceRootsOfDegree triple (1 : ℕ) = {label.1} := by
  refine Finset.ext fun β => (mem_sourceRootsOfDegree_iff triple).trans
    (Iff.trans ?_ Finset.mem_singleton.symm)
  constructor
  · rintro ⟨c, hc, -⟩
    have h : IsSourceRoot height_le triple.source ((rootSystem (cartan ℂ)).root β) :=
      ⟨⟨β, rfl⟩, c, hc⟩
    exact (rootSystem (cartan ℂ)).root.injective ((isSourceRoot_iff _).1 h)
  · rintro rfl
    exact ⟨fun _ => 1, ((labelSum_eq_root_iff _).2 rfl).symm,
      (sum_source fun _ => ((1 : ℕ) : ℤ)).symm⟩

/-- The step of the triple for equal vectors fixes `f`. -/
theorem tripleStep_triple_pow (k : ℕ) :
    (tripleStep triple (fun _ => Sl2Chevalley.e ℂ) isom (1 : ℕ) ^ k) (f ℂ) = f ℂ := by
  have hS : tripleStep triple (fun _ => Sl2Chevalley.e ℂ) isom (1 : ℕ) (f ℂ) = f ℂ := by
    rw [tripleStep, sourceRootsOfDegree_triple, Finset.sum_singleton, iterateOn_isom,
      LinearMap.smulRight_apply, traceForm_values.1, one_smul]
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Module.End.mul_apply, hS, ih]

/-- The operator of the proofs in degree one for equal vectors, at `f`. -/
theorem tripleOperator_triple_f (r₀ : cartan ℂ ⊗[ℂ] cartan ℂ) :
    tripleOperator triple (fun _ => Sl2Chevalley.e ℂ) isom r₀ 1 (f ℂ) =
      (finrank ℂ (sl (Fin 2) ℂ) + 1) • f ℂ := by
  rw [tripleOperator, if_pos one_pos]
  exact (LinearMap.sum_apply _ _ _).trans ((Finset.sum_eq_card_nsmul fun k _ =>
    tripleStep_triple_pow k).trans (congrArg (· • f ℂ) (Finset.card_range _)))

/-- The official operator of degree one for equal vectors, at `f`. -/
theorem trigonometricOperator_triple_f (r₀ : cartan ℂ ⊗[ℂ] cartan ℂ) :
    trigonometricOperator triple (fun _ => Sl2Chevalley.e ℂ) isom r₀ 1 (f ℂ) =
      Published.Lie.tensorOperator (traceForm ℂ) (coxeterCasimir (traceForm ℂ) base
        (fun _ => Sl2Chevalley.e ℂ) (extendedPeriod base label.1) (-1 : ℤ)) (f ℂ) + f ℂ := by
  have h : Published.Lie.tensorOperator (traceForm ℂ)
      (iterateTensor triple (fun _ => Sl2Chevalley.e ℂ) isom 1) (f ℂ) = f ℂ := by
    rw [show iterateTensor triple (fun _ => Sl2Chevalley.e ℂ) isom 1 =
      Sl2Chevalley.e ℂ ⊗ₜ[ℂ] f ℂ from
      (iterateTensor_triple _ 1).trans ((if_pos rfl).trans (congrArg _ iterateOn_isom))]
    change traceForm ℂ (Sl2Chevalley.e ℂ) (f ℂ) • f ℂ = f ℂ
    rw [traceForm_values.1, one_smul]
  exact (LinearMap.congr_fun (trigonometricOperator_natCast_succ (T := triple)
    (e := fun _ => Sl2Chevalley.e ℂ) (ϑ := isom) r₀ 0) (f ℂ)).trans (congrArg (_ + ·) h)

/-- **Other vectors.** Take the triple `α ↦ -α` on the extended diagram of `sl₂`, and put the vector
of `α` in the place of the vector of `-α` too. Then the formula of
`Published.Links.TrigonometricOperator.tripleOperator_comm_sub`, with the operator of `t_{-1}` in
the place of the projection, fails in degree one: the first iterate of `ϑ` is the only one in the
official operator, but its operator is not nilpotent, and the operator of the proofs is the sum of
its powers. -/
theorem tripleOperator_ne (r₀ : cartan ℂ ⊗[ℂ] cartan ℂ) :
    tripleOperator triple (fun _ => Sl2Chevalley.e ℂ) isom (TensorProduct.comm ℂ _ _
        (cartanCasimir (traceForm ℂ) (cartan ℂ) - r₀)) 1 ≠
      trigonometricOperator triple (fun _ => Sl2Chevalley.e ℂ) isom r₀ 1 +
        (1 - Published.Lie.tensorOperator (traceForm ℂ) (coxeterCasimir (traceForm ℂ) base
          (fun _ => Sl2Chevalley.e ℂ) (extendedPeriod base label.1) (-1 : ℤ))) := by
  intro h
  have h1 := (tripleOperator_triple_f _).symm.trans ((LinearMap.congr_fun h (f ℂ)).trans
    (congrArg (· + (f ℂ - Published.Lie.tensorOperator (traceForm ℂ) (coxeterCasimir (traceForm ℂ)
      base (fun _ => Sl2Chevalley.e ℂ) (extendedPeriod base label.1) (-1 : ℤ)) (f ℂ)))
      (trigonometricOperator_triple_f r₀)))
  obtain ⟨hef, -, hff, -⟩ := traceForm_values
  have hf : f ℂ ≠ 0 := fun h => by simp [h] at hef
  have hn (n : ℕ) (x y : sl (Fin 2) ℂ) (hxy : (n + 1) • x = y + x + (x - y)) : (n : ℂ) • x = x := by
    rw [Nat.cast_smul_eq_nsmul]
    exact add_right_cancel ((succ_nsmul x n).symm.trans (hxy.trans (by abel)))
  have h2 : (finrank ℂ (sl (Fin 2) ℂ) : ℂ) = 1 :=
    smul_left_injective ℂ hf ((hn _ _ _ h1).trans (one_smul ℂ _).symm)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one
    (Nat.cast_injective (h2.trans Nat.cast_one.symm)) hf (Sl2Chevalley.e ℂ)
  rw [← hc, map_smul, LinearMap.smul_apply, hff, smul_zero] at hef
  exact zero_ne_one hef

end SlTwo

end Published.Links.TrigonometricOperator

end
