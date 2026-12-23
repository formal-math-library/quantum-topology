import Canon.Lemmas.Links2.Proofs.Subfactor.Realisation
import Canon.Subfactor.IsSubfactor

/-!
# The subfactors of a II₁ factor in the proofs and officially

A II₁ factor `M` of the proofs is the official factor `onL2 (self M)` of all left multiplications on
`L²(M)`.  Its subfactors in the sense of the proofs correspond to the official subfactors of type
II₁ that it contains: a subfactor of the proofs goes to the left multiplications by its elements,
and an official one comes from the elements whose left multiplications it contains.

## Main definition

* `Published2.Links.Subfactor.subfactorEquiv M`: the correspondence.
-/

open Filter Topology
open scoped ComplexOrder InnerProductSpace

universe u

namespace Published2.Links.Subfactor

open Canon.FiniteVonNeumannAlgebra Canon.Subfactor

variable {M : Type u} [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M]

/-- The left multiplication by a limit in the norm of the trace of elements of a von Neumann algebra
on `L²(M)` lies in this algebra. -/
theorem leftMul_mem_of_tendsto {P : VonNeumannAlgebra (L2 M)} {x : ℕ → M} {a : M}
    (hx : ∀ n, leftMul (x n) ∈ P) (h : Tendsto (fun n => toL2 (x n)) atTop (𝓝 (toL2 a))) :
    leftMul a ∈ P := by
  have hmul : ∀ {y : ℕ → M} {b : M}, Tendsto (fun n => toL2 (y n)) atTop (𝓝 (toL2 b)) → ∀ z,
      Tendsto (fun n => leftMul (y n) (toL2 z)) atTop (𝓝 (leftMul b (toL2 z))) := fun h z => by
    simpa only [Function.comp_def, rightMul_toL2, leftMul_toL2] using
      ((rightMul z).continuous.tendsto _).comp h
  have hstar : Tendsto (fun n => toL2 (star (x n))) atTop (𝓝 (toL2 (star a))) := by
    simpa only [Function.comp_def, conjL2_toL2] using (conjL2.continuous.tendsto (toL2 a)).comp h
  have hadj : ∀ (b : M) (ξ η : L2 M), ⟪ξ, leftMul b η⟫_ℂ = ⟪leftMul (star b) ξ, η⟫_ℂ :=
    fun b ξ η => by
      rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rw [← P.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro S hS
  refine ContinuousLinearMap.ext fun ξ => denseRange_toL2.induction_on ξ
    (isClosed_eq (by fun_prop) (by fun_prop)) fun z =>
      denseRange_toL2.eq_of_inner_right ℂ fun w => ?_
  refine tendsto_nhds_unique (f := fun n => ⟪toL2 w, S (leftMul (x n) (toL2 z))⟫_ℂ)
    (tendsto_const_nhds.inner ((S.continuous.tendsto _).comp (hmul h z))) ?_
  have hn : ∀ n, ⟪toL2 w, S (leftMul (x n) (toL2 z))⟫_ℂ =
      ⟪leftMul (star (x n)) (toL2 w), S (toL2 z)⟫_ℂ := fun n => by
    have hc := DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.1 hS _ (hx n)) (toL2 z)
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at hc
    rw [← hadj, hc]
  simp only [hn]
  refine ((hmul hstar w).inner tendsto_const_nhds).trans_eq ?_
  rw [← hadj]
  rfl

variable [Canon.IIOneFactor M]

/-- A von Neumann algebra of left multiplications on `L²(M)` that is a factor of type II₁, as a
subfactor of the proofs: the elements of `M` whose left multiplications it contains. -/
noncomputable def ofOnL2 (P : VonNeumannAlgebra (L2 M)) (hP : P ≤ onL2 (self M))
    (h : P.IsIIOneFactor) : Canon.Subfactor M where
  toStarSubalgebra := P.toStarSubalgebra.comap leftMul
  isVonNeumannSubalgebra x hx hc := by
    obtain ⟨a, ha, hlim⟩ := complete_unitBall x (fun n => (hx n).2) hc
    refine ⟨a, leftMul_mem_of_tendsto (fun n => (hx n).1) ?_, ha, hlim⟩
    have hn : ∀ n, ‖toL2 (x n) - toL2 a‖ = √(tr (star (x n - a) * (x n - a))).re := fun n => by
      rw [← norm_toL2_sq, Real.sqrt_sq (norm_nonneg _), map_sub]
    rw [tendsto_iff_norm_sub_tendsto_zero, funext hn, ← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp hlim
  center_eq' := by
    refine Set.Subset.antisymm (fun z hz => ?_) ?_
    · obtain ⟨c, hc⟩ := h.1 _ z.2 (VonNeumannAlgebra.mem_commutant_iff.2 fun T hT => by
        obtain ⟨y, -, rfl⟩ := hP hT
        have := congrArg (fun w => leftMul w.1) (Semigroup.mem_center_iff.1 hz ⟨y, hT⟩)
        simpa using this)
      refine ⟨c, Subtype.ext (leftMul_injective ?_)⟩
      refine Eq.trans ?_ hc.symm
      rw [← map_one leftMul, ← map_smul, ← Algebra.algebraMap_eq_smul_one]
      rfl
    · rintro _ ⟨c, rfl⟩
      exact Semigroup.mem_center_iff.2 fun g => (Algebra.commutes c g).symm
  not_finiteDimensional' hf := h.2.1 (by
    let f := (leftMul.comp (P.toStarSubalgebra.comap leftMul).subtype).codRestrict
      P.toStarSubalgebra fun x => x.2
    refine Module.Finite.of_surjective f.toAlgHom.toLinearMap fun T => ?_
    obtain ⟨y, -, hy⟩ := hP T.2
    exact ⟨⟨y, show leftMul y ∈ P from (show leftMul y = T from hy) ▸ T.2⟩, Subtype.ext hy⟩)

variable (M) in
/-- **Subfactors.**  The subfactors of a II₁ factor `M` in the sense of the proofs correspond to the
official subfactors of type II₁ of the von Neumann algebra of all left multiplications on `L²(M)`:
the subfactor `N` to the left multiplications by its elements. -/
noncomputable def subfactorEquiv : Canon.Subfactor M ≃ {P : VonNeumannAlgebra (L2 M) //
    Subfactor.IsSubfactor P (onL2 (self M)) ∧ P.IsIIOneFactor} where
  toFun N := ⟨onL2 N, ⟨onL2_le_self, (isIIOneFactor_onL2 N).1, (isIIOneFactor_onL2 (self M)).1⟩,
    isIIOneFactor_onL2 N⟩
  invFun P := ofOnL2 P.1 P.2.1.1 P.2.2
  left_inv N := SetLike.ext fun x => leftMul_mem_onL2_iff
  right_inv P := Subtype.ext <| SetLike.ext fun T => mem_onL2_iff.trans
    ⟨fun ⟨_, hx, h⟩ => h ▸ hx, fun hT => by
      obtain ⟨x, -, rfl⟩ := P.2.1.1 hT
      exact ⟨x, hT, rfl⟩⟩

end Published2.Links.Subfactor
