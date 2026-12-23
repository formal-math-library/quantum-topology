import Canon.LambdaLattice.Basic
import Canon.Lemmas.Algebra.ConjugateAlgebra

/-!
# The conjugate of a tracial λ-lattice

The conjugate of a tracial λ-lattice `L` lives in the conjugate of the ambient algebra: it has the
same algebras, expectations, Jones projections and modulus, and the conjugate trace. An element
that satisfies `star x = ω • y` in `L` satisfies `star x = conj ω • y` there.

* `LambdaLattice.conjugate`: the conjugate lattice.
* `LambdaLattice.toConj_smul`: scalars are conjugated.
-/

open scoped ComplexConjugate
open ConjugateSpace Module

namespace LambdaLattice

universe u

variable {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

omit [StarRing 𝔄] [StarModule ℂ 𝔄] in
/-- Passing to the conjugate algebra conjugates the scalars. -/
theorem toConj_smul (c : ℂ) (x : 𝔄) : toConj (c • x) = conj c • toConj x := by
  show toConj (c • x) = toConj (conj (conj c) • x)
  rw [Complex.conj_conj]

omit [StarRing 𝔄] [StarModule ℂ 𝔄] in
/-- Subspaces with the same elements in an algebra and in its conjugate have the same
dimension. -/
theorem finrank_eq_of_toConj_mem_iff {p : Submodule ℂ 𝔄}
    {q : Submodule ℂ (ConjugateSpace 𝔄)} (h : ∀ x, toConj x ∈ q ↔ x ∈ p) :
    finrank ℂ q = finrank ℂ p := by
  let e : p ≃+ q :=
    { toFun := fun x => ⟨toConj x.1, (h x.1).2 x.2⟩
      invFun := fun y => ⟨toConj.symm y.1, (h (toConj.symm y.1)).1 y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have h1 := lift_rank_eq_of_equiv_equiv (starRingEnd ℂ) e (starRingAut (R := ℂ)).bijective
    (fun c x => Subtype.ext (toConj_smul c x.1))
  have h2 := congrArg Cardinal.toNat h1
  rw [Cardinal.toNat_lift, Cardinal.toNat_lift] at h2
  exact h2.symm

/-- The conjugate of an algebra of a lattice has its dimension. -/
theorem finrank_starSubalgebraOrderIso (S : StarSubalgebra ℂ 𝔄) :
    finrank ℂ (starSubalgebraOrderIso S) = finrank ℂ S :=
  finrank_eq_of_toConj_mem_iff (p := S.toSubalgebra.toSubmodule)
    (q := (starSubalgebraOrderIso S).toSubalgebra.toSubmodule) fun _ => Iff.rfl

/-- The conjugate of a tracial λ-lattice. -/
noncomputable def conjugate (L : LambdaLattice 𝔄) : LambdaLattice (ConjugateSpace 𝔄) where
  alg i j := starSubalgebraOrderIso (L.alg i j)
  tr := conjugateFunctional L.tr
  cond i j :=
    { toFun := fun x => toConj (L.cond i j (toConj.symm x))
      map_add' := fun x y => congrArg toConj (map_add (L.cond i j) _ _)
      map_smul' := fun c x => congrArg toConj (map_smul (L.cond i j) (conj c) _) }
  e j := toConj (L.e j)
  modulus := L.modulus
  alg_eq_bot i j h := by rw [L.alg_eq_bot i j h, OrderIso.map_bot]
  alg_mono i j k l h h' := starSubalgebraOrderIso.monotone (L.alg_mono i j k l h h')
  alg_finite i j := by
    have := L.alg_finite i j
    let g : L.alg i j →ₗ⋆[ℂ] starSubalgebraOrderIso (L.alg i j) :=
      { toFun := fun x => ⟨toConj x.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun c x => Subtype.ext (toConj_smul c x.1) }
    exact Module.Finite.of_surjective g fun y => ⟨⟨toConj.symm y.1, y.2⟩, rfl⟩
  exists_mem_alg x := L.exists_mem_alg (toConj.symm x)
  tr_one := (congrArg conj L.tr_one).trans (map_one _)
  tr_mul_comm x y := congrArg conj (L.tr_mul_comm (toConj.symm x) (toConj.symm y))
  tr_star_mul_self_pos x hx := by
    obtain ⟨r, hr, h⟩ := L.tr_star_mul_self_pos (toConj.symm x) hx
    exact ⟨r, hr, (congrArg conj h).trans (Complex.conj_ofReal r)⟩
  cond_mem i j x := L.cond_mem i j (toConj.symm x)
  tr_cond_mul i j x y hy := congrArg conj (L.tr_cond_mul i j (toConj.symm x) (toConj.symm y) hy)
  cond_cond i j k l h₁ h₂ h₃ x :=
    congrArg toConj (L.cond_cond i j k l h₁ h₂ h₃ (toConj.symm x))
  e_zero := congrArg toConj L.e_zero
  e_mem j h := L.e_mem j h
  e_isStarProjection j h := ⟨congrArg toConj (L.e_isStarProjection j h).isIdempotentElem,
    congrArg toConj (L.e_isStarProjection j h).isSelfAdjoint⟩
  e_mul_comm i j h h' := congrArg toConj (L.e_mul_comm i j h h')
  modulus_pos := L.modulus_pos
  e_mul_e_succ_mul_e j h :=
    (congrArg toConj (L.e_mul_e_succ_mul_e j h)).trans (by simp [toConj_smul])
  e_succ_mul_e_mul_e_succ j h :=
    (congrArg toConj (L.e_succ_mul_e_mul_e_succ j h)).trans (by simp [toConj_smul])
  e_mul_mul_e i j h x hx := congrArg toConj (L.e_mul_mul_e i j h (toConj.symm x) hx)
  e_mul_mul_e' i j h h' x hx := congrArg toConj (L.e_mul_mul_e' i j h h' (toConj.symm x) hx)
  finrank_alg_succ i j h := by
    rw [finrank_starSubalgebraOrderIso, finrank_starSubalgebraOrderIso]
    exact L.finrank_alg_succ i j h
  finrank_alg_mul_e i j h := by
    rw [finrank_starSubalgebraOrderIso]
    refine (finrank_eq_of_toConj_mem_iff
      (p := (L.alg i (j + 1)).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (L.e j)))
      ?_).trans (L.finrank_alg_mul_e i j h)
    intro x
    simp only [Submodule.mem_map, LinearMap.mulRight_apply]
    exact ⟨fun ⟨y, hy, hyx⟩ => ⟨toConj.symm y, hy, hyx⟩,
      fun ⟨y, hy, hyx⟩ => ⟨toConj y, hy, congrArg toConj hyx⟩⟩
  cond_e i j h := (congrArg toConj (L.cond_e i j h)).trans (by
    rw [toConj_smul]
    congr 1
    simp)
  cond_e' j k h h' := (congrArg toConj (L.cond_e' j k h h')).trans (by
    rw [toConj_smul]
    congr 1
    simp)

end LambdaLattice
