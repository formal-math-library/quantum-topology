/-
Conjugate operators have homeomorphic Springer fibres.
-/
import Canon.Khovanov.ArcAlgebra.SpringerFibre
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.NoncommRing

/-!
# Springer fibres of conjugate operators

A linear isomorphism that carries an operator `z` to an operator `z'` carries the flags of the
Springer fibre of `z` to those of `z'`, and it does so continuously: the orthogonal projection onto
the image of a subspace depends continuously on the orthogonal projection onto the subspace.  So the
Springer fibre of an operator with two Jordan blocks of size `n` does not depend on the operator.

## Main results

* `Khovanov.springerFibreHomeomorph`: conjugate operators have homeomorphic Springer fibres.
* `Khovanov.nonempty_homeomorph_springerFibre_twoBlockNilpotent`: every operator with two Jordan
  blocks of size `n` has the Springer fibre of the standard one.
-/

open Module ContinuousLinearMap

namespace Khovanov

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']

/-- If `A` is idempotent then `A + A* - 1` is invertible. -/
theorem isUnit_add_star_sub_one [CompleteSpace E] {A : E →L[ℂ] E} (hA : A * A = A) :
    IsUnit (A + star A - 1) := by
  have hA' : star A * star A = star A := by rw [← star_mul, hA]
  have hS : (A + star A - 1) * (A + star A - 1) = 1 + (A - star A) * (star A - A) := by
    have h1 : (A + star A - 1) * (A + star A - 1) =
        A * A + star A * star A + A * star A + star A * A - A - A - star A - star A + 1 := by
      noncomm_ring
    have h2 : (A - star A) * (star A - A) =
        A * star A + star A * A - A * A - star A * star A := by noncomm_ring
    rw [h1, h2, hA, hA']
    abel
  rw [isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  replace hv : (A + star A - 1) v = 0 := hv
  have h1 : (A + star A - 1) ((A + star A - 1) v) = v + (A - star A) ((star A - A) v) :=
    congrArg (fun f : E →L[ℂ] E => f v) hS
  rw [hv, map_zero] at h1
  have h2 : inner ℂ v ((A - star A) ((star A - A) v)) =
      inner ℂ ((star A - A) v) ((star A - A) v) := by
    rw [← adjoint_inner_left, ← star_eq_adjoint, star_sub, star_star]
  have h3 : inner ℂ v v + inner ℂ ((star A - A) v) ((star A - A) v) = (0 : ℂ) := by
    rw [← h2, ← inner_add_right, ← h1, inner_zero_right]
  have h4 := congrArg RCLike.re h3
  rw [map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq, map_zero] at h4
  have h5 : ‖v‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖(star A - A) v‖]) (sq_nonneg _)
  simpa using h5

/-- The orthogonal projection onto the image of a subspace under a linear isomorphism, in terms of
the orthogonal projection onto the subspace. -/
theorem starProjection_map_eq [CompleteSpace E'] (g : E ≃L[ℂ] E') (V : Submodule ℂ E) :
    (V.map (g : E →ₗ[ℂ] E')).starProjection =
      ((g : E →L[ℂ] E') ∘L V.starProjection ∘L (g.symm : E' →L[ℂ] E)) *
        Ring.inverse (((g : E →L[ℂ] E') ∘L V.starProjection ∘L (g.symm : E' →L[ℂ] E)) +
          star ((g : E →L[ℂ] E') ∘L V.starProjection ∘L (g.symm : E' →L[ℂ] E)) - 1) := by
  set A : E' →L[ℂ] E' := (g : E →L[ℂ] E') ∘L V.starProjection ∘L (g.symm : E' →L[ℂ] E) with hA
  set Q := (V.map (g : E →ₗ[ℂ] E')).starProjection with hQ
  have hAA : A * A = A := by
    ext w
    simpa [hA] using Submodule.starProjection_eq_self_iff.2
      (Submodule.starProjection_apply_mem V (g.symm w))
  have hQA : Q * A = A := by
    ext w
    exact Submodule.starProjection_eq_self_iff.2
      ⟨_, Submodule.starProjection_apply_mem V (g.symm w), rfl⟩
  have hAQ : A * Q = Q := by
    ext w
    obtain ⟨v, hv, h⟩ := Submodule.starProjection_apply_mem (V.map (g : E →ₗ[ℂ] E')) w
    change g (V.starProjection (g.symm (Q w))) = Q w
    rw [hQ, ← h]
    change g (V.starProjection (g.symm (g v))) = g v
    rw [g.symm_apply_apply, Submodule.starProjection_eq_self_iff.2 hv]
  have hsa : star Q = Q := (isStarProjection_starProjection).isSelfAdjoint
  have h1 : Q * (A + star A - 1) = A := by
    rw [mul_sub, mul_add, hQA, mul_one, show Q * star A = Q by
      rw [← hsa, ← star_mul, hAQ]]
    abel
  calc Q = Q * ((A + star A - 1) * Ring.inverse (A + star A - 1)) := by
        rw [Ring.mul_inverse_cancel _ (isUnit_add_star_sub_one hAA), mul_one]
    _ = A * Ring.inverse (A + star A - 1) := by rw [← mul_assoc, h1]

/-- The flag of the images of the members of a flag under a linear isomorphism that carries `z` to
`z'`. -/
def SpringerFlag.map {z : E →ₗ[ℂ] E} {z' : E' →ₗ[ℂ] E'} (g : E ≃ₗ[ℂ] E')
    (h : ∀ v, g (z v) = z' (g v)) (V : SpringerFlag z) : SpringerFlag z' :=
  ⟨fun i => (V.space i).map (g : E →ₗ[ℂ] E'), fun i => by
    rw [g.finrank_map_eq, V.finrank_space, g.finrank_eq], fun i j hij =>
    Submodule.map_mono (V.monotone_space hij), fun i => by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨z v, V.map_space_succ_le i ⟨v, hv, rfl⟩, h v⟩⟩

/-- The passage to the images under a linear isomorphism is continuous on Springer fibres. -/
theorem SpringerFlag.continuous_map {z : E →ₗ[ℂ] E} {z' : E' →ₗ[ℂ] E'} (g : E ≃ₗ[ℂ] E')
    (h : ∀ v, g (z v) = z' (g v)) : Continuous (SpringerFlag.map (z := z) (z' := z') g h) := by
  have := FiniteDimensional.complete ℂ E'
  refine continuous_induced_rng.2 (continuous_pi fun i => ?_)
  have hP : Continuous fun V : SpringerFlag z => (V.space i).starProjection :=
    continuous_pi_iff.1 (continuous_induced_dom
      (f := fun (V : SpringerFlag z) i => (V.space i).starProjection)) i
  let G : E ≃L[ℂ] E' := g.toContinuousLinearEquiv
  let A : SpringerFlag z → (E' →L[ℂ] E') := fun V =>
    (G : E →L[ℂ] E') ∘L (V.space i).starProjection ∘L (G.symm : E' →L[ℂ] E)
  have hA : Continuous A := continuous_const.clm_comp (hP.clm_comp continuous_const)
  have hu : ∀ V, IsUnit (A V + star (A V) - 1) := fun V => isUnit_add_star_sub_one (by
    ext w
    simpa [A] using Submodule.starProjection_eq_self_iff.2
      (Submodule.starProjection_apply_mem (V.space i) (G.symm w)))
  have key : ∀ V : SpringerFlag z, ((SpringerFlag.map g h V).space i).starProjection =
      A V * Ring.inverse (A V + star (A V) - 1) := fun V =>
    starProjection_map_eq G (V.space i)
  refine (continuous_congr key).2 (hA.mul ?_)
  refine continuous_iff_continuousAt.2 fun V => ?_
  obtain ⟨u, hu⟩ := hu V
  have h1 : ContinuousAt (Ring.inverse : (E' →L[ℂ] E') → _) (A V + star (A V) - 1) := by
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  exact h1.comp (f := fun V => A V + star (A V) - 1)
    ((hA.add hA.star).sub continuous_const).continuousAt

/-- **Conjugate operators have homeomorphic Springer fibres.** -/
def springerFibreHomeomorph {z : E →ₗ[ℂ] E} {z' : E' →ₗ[ℂ] E'} (g : E ≃ₗ[ℂ] E')
    (h : ∀ v, g (z v) = z' (g v)) : SpringerFibre z ≃ₜ SpringerFibre z' where
  toFun := SpringerFlag.map g h
  invFun := SpringerFlag.map g.symm fun v => by
    rw [g.symm_apply_eq, h, g.apply_symm_apply]
  left_inv V := SpringerFlag.ext (funext fun i => by
    ext v
    simp [SpringerFlag.map])
  right_inv V := SpringerFlag.ext (funext fun i => by
    ext v
    simp [SpringerFlag.map])
  continuous_toFun := SpringerFlag.continuous_map g h
  continuous_invFun := SpringerFlag.continuous_map g.symm _

/-- **The Springer fibre does not depend on the operator with two Jordan blocks of size `n`.**  If
`z` shifts the two blocks of a basis `b`, then its Springer fibre is homeomorphic to that of the
standard operator `Khovanov.twoBlockNilpotent n`. -/
theorem nonempty_homeomorph_springerFibre_twoBlockNilpotent {n : ℕ} (z : E →ₗ[ℂ] E)
    (b : Basis (Fin 2 × Fin n) ℂ E) (h0 : ∀ (i : Fin 2) (j : Fin n), (j : ℕ) = 0 → z (b (i, j)) = 0)
    (h1 : ∀ (i : Fin 2) (j j' : Fin n), (j' : ℕ) = j + 1 → z (b (i, j')) = b (i, j)) :
    Nonempty (SpringerFibre z ≃ₜ SpringerFibre (twoBlockNilpotent n)) := by
  let g : E ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin n) :=
    b.equivFun.trans (WithLp.linearEquiv 2 ℂ (Fin 2 × Fin n → ℂ)).symm
  have hg : ∀ p q, g (b p) q = if p = q then 1 else 0 := fun p q => by
    simp [g, Finsupp.single_apply]
  refine ⟨springerFibreHomeomorph g fun v => ?_⟩
  refine LinearMap.congr_fun (f := g.toLinearMap ∘ₗ z) (g := twoBlockNilpotent n ∘ₗ g.toLinearMap)
    (b.ext fun p => ?_) v
  obtain ⟨i, j⟩ := p
  ext q
  obtain ⟨i', k⟩ := q
  change g (z (b (i, j))) (i', k) =
    if h : (k : ℕ) + 1 < n then g (b (i, j)) (i', ⟨(k : ℕ) + 1, h⟩) else 0
  by_cases hj : (j : ℕ) = 0
  · rw [h0 i j hj, map_zero]
    split_ifs with h
    · rw [hg, if_neg]
      · rfl
      · intro h2
        have := congrArg (fun p => (p.2 : ℕ)) h2
        simp at this
        omega
    · rfl
  · rw [h1 i ⟨j - 1, by omega⟩ j (by simp; omega), hg]
    split_ifs with h2 h3 h3
    · rw [hg, if_pos]
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      exact Prod.ext rfl (Fin.ext (by simp; omega))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      exact absurd (by simp; omega) h3
    · rw [hg, if_neg]
      intro h4
      obtain ⟨rfl, h5⟩ := Prod.mk.inj h4
      have := congrArg Fin.val h5
      exact h2 (Prod.ext rfl (Fin.ext (by simp at this ⊢; omega)))
    · rfl

end Khovanov
