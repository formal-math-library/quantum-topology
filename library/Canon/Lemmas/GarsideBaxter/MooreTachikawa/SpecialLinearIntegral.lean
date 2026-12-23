/-
The normalised integral on the functions of a special linear group.
-/
import Canon.AlgebraicGeometry.Hamiltonian.SpecialLinear
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearLie
import Canon.Lemmas.Hopf.ReductivePoints.Matrices
import Canon.Lemmas.InvariantTheory.Comodule.Integral
import Canon.Lemmas.InvariantTheory.Comodule.Points
import Canon.Lemmas.LinearAlgebraicGroup.CompleteReducibility
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.NoncommRing

/-!
# Special linear groups are linearly reductive

A closed group of matrices that contains the elementary transvections is reductive: a unipotent
matrix `u` whose products with its conjugates by `1 + E` are unipotent has no entry off the
diagonal, as the trace of `u (1 + E) u (1 - E)` is that of `u²` less the square of such an entry.
The matrices of the points of `SL_n` form such a group, so its rational representations are
completely reducible and its functions have a normalised integral.

## Main results

* `GarsideBaxter.MooreTachikawa.isReductive_of_transvection_mem`: the criterion.
* `GarsideBaxter.MooreTachikawa.exists_isNormalizedIntegral_specialLinearGroup`: the integral of
  `SL_n`, for every `n`.
-/

noncomputable section

open HopfAlgebra TensorProduct WithConv
open scoped MatrixGroups Topology

namespace GarsideBaxter.MooreTachikawa

/-- A closed group of invertible matrices that contains every elementary transvection is
reductive. -/
theorem isReductive_of_transvection_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Subgroup (GL ι ℂ)}
    (hG : IsClosed[LinearAlgebraicGroup.zariskiTopology ι ℂ] (G : Set (GL ι ℂ)))
    (h : ∀ k l : ι, k ≠ l → ∃ t ∈ G, (t : Matrix ι ι ℂ) = Matrix.transvection k l 1) :
    LinearAlgebraicGroup.IsReductive G := by
  refine ⟨hG, fun N _ hnorm _ _ hN ↦ (Subgroup.eq_bot_iff_forall N).2 fun u hu ↦ ?_⟩
  have htr : ∀ v ∈ N, (v : Matrix ι ι ℂ).trace = (1 : Matrix ι ι ℂ).trace := fun v hv ↦ by
    have := (Matrix.isNilpotent_trace_of_isNilpotent (hN v hv)).eq_zero
    rwa [Matrix.trace_sub, sub_eq_zero] at this
  set U : Matrix ι ι ℂ := (u : Matrix ι ι ℂ) with hU
  have hoff : ∀ l k, l ≠ k → U l k = 0 := fun l k hlk ↦ by
    obtain ⟨t, ht, htm⟩ := h k l hlk.symm
    set E : Matrix ι ι ℂ := Matrix.single k l 1 with hE
    have hEE : E * E = 0 := Matrix.single_mul_single_of_ne 1 k l k hlk 1
    have hti : (↑(t⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) = 1 - E := by
      refine t.inv_eq_of_mul_eq_one_right ?_
      rw [htm, Matrix.transvection, ← hE]
      linear_combination (norm := noncomm_ring) (-1 : ℤ) • hEE
    have h1 := htr _ (N.mul_mem hu (hnorm t ht u hu))
    rw [← htr _ (N.mul_mem hu hu)] at h1
    simp only [Units.val_mul, hti, htm, Matrix.transvection, ← hE, ← hU] at h1
    have hexp : U * ((1 + E) * U * (1 - E)) =
        U * U + U * E * U - U * U * E - U * (E * U * E) := by noncomm_ring
    rw [hexp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_mul_cycle U E U, hE, Matrix.single_mul_mul_single, one_mul, mul_one] at h1
    have h2 : (U * Matrix.single k l (U l k)).trace = U l k * U l k := by
      rw [Matrix.trace_mul_single, op_smul_eq_smul, smul_eq_mul]
    rw [h2, add_sub_cancel_right, sub_eq_self, mul_self_eq_zero] at h1
    exact h1
  have hd : U = Matrix.diagonal fun i ↦ U i i := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, hoff i j hij]
  obtain ⟨m, hm⟩ := hN u hu
  rw [← hU, hd, ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.diagonal_pow,
    ← Matrix.diagonal_zero, Matrix.diagonal_eq_diagonal_iff] at hm
  refine Units.ext ?_
  rw [← hU, hd, Units.val_one, ← Matrix.diagonal_one, Matrix.diagonal_eq_diagonal_iff]
  exact fun i ↦ sub_eq_zero.1 (eq_zero_of_pow_eq_zero (hm i))

/-- A smooth affine group has stable complements in its functions when the group of the matrices
of its points in some point matrix is reductive. -/
theorem hasStableComplements_of_isReductive_pointGroup {H : Type} [CommRing H] [HopfAlgebra ℂ H]
    [Algebra.Smooth ℂ H] {ι : Type*} [Fintype ι] [DecidableEq ι] {c : Matrix ι ι H}
    (hc : HopfPoint.IsPointMatrix c) (hG : LinearAlgebraicGroup.IsReductive hc.pointGroup) :
    RightComodule.HasStableComplements ℂ H := by
  intro W N hfin hW hN hNW
  -- right translations by points preserve a stable submodule
  have hinv : ∀ {U : Submodule ℂ H}, (RightComodule.self ℂ H).IsStable U →
      ∀ g : WithConv (H →ₐ[ℂ] ℂ), ∀ x ∈ U,
        (RightComodule.self ℂ H).reynolds g.ofConv.toLinearMap x ∈ U := by
    intro U hU g x hx
    obtain ⟨z, hz⟩ := hU x hx
    rw [RightComodule.reynolds_apply, ← hz, RightComodule.rid_lTensor_rTensor]
    exact Submodule.coe_mem _
  let e : WithConv (H →ₐ[ℂ] ℂ) ≃* hc.pointGroup := MonoidHom.ofInjective hc.pointHom_injective
  let R : Representation ℂ hc.pointGroup W :=
    { toFun := fun γ ↦ LinearMap.restrict _ (hinv hW (e.symm γ))
      map_one' := LinearMap.ext fun w ↦ Subtype.ext <| sub_eq_zero.1 <|
        HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := ℂ) fun f ↦ by
          rw [← ofConv_toConv f, map_sub, LinearMap.coe_restrict_apply, map_one,
            HopfPoint.apply_reynolds_self, mul_one]
          exact sub_self _
      map_mul' := fun γ δ ↦ LinearMap.ext fun w ↦ Subtype.ext <| sub_eq_zero.1 <|
        HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := ℂ) fun f ↦ by
          rw [← ofConv_toConv f, map_sub, Module.End.mul_apply, LinearMap.coe_restrict_apply,
            LinearMap.coe_restrict_apply, LinearMap.coe_restrict_apply, map_mul]
          rw [HopfPoint.apply_reynolds_self, HopfPoint.apply_reynolds_self,
            HopfPoint.apply_reynolds_self, mul_assoc, sub_self] }
  have hR : LinearAlgebraicGroup.IsRational hc.pointGroup R := fun v φ ↦ by
    obtain ⟨z, hz⟩ := hW _ v.2
    obtain ⟨f, hf, hfa⟩ := hc.exists_regular (TensorProduct.lid ℂ H (φ.rTensor H z))
    refine ⟨f, hf, fun γ ↦ ?_⟩
    have hg : hc.pointHom (e.symm γ) = γ := congrArg Subtype.val (e.apply_symm_apply γ)
    have hv : R γ v = TensorProduct.rid ℂ W ((e.symm γ).ofConv.toLinearMap.lTensor W z) :=
      Subtype.ext <| by
        change (RightComodule.self ℂ H).reynolds (e.symm γ).ofConv.toLinearMap (v : H) = _
        rw [RightComodule.reynolds_apply, ← hz, RightComodule.rid_lTensor_rTensor]
        rfl
    rw [hv, ← hg, ← hfa]
    clear hz hv hfa
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul w y => simp [mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨S, hS, hcompl⟩ := hG.exists_isCompl hR (S := N.comap W.subtype)
    fun γ v hv ↦ hinv hN (e.symm γ) _ hv
  refine ⟨S.map W.subtype, RightComodule.isStable_of_forall_point ?_, ?_, ?_⟩
  · rintro g _ ⟨v, hv, rfl⟩
    refine ⟨R (e (toConv g)) v, hS _ v hv, ?_⟩
    change ((RightComodule.self ℂ H).reynolds (e.symm (e (toConv g))).ofConv.toLinearMap
      (v : H)) = _
    rw [e.symm_apply_apply]
    rfl
  · rw [eq_bot_iff]
    rintro _ ⟨hx, v, hv, rfl⟩
    have : v = 0 := (Submodule.mem_bot ℂ).1 (hcompl.inf_eq_bot ▸ ⟨hx, hv⟩)
    simp [this]
  · rw [← inf_eq_right.2 hNW, ← Submodule.map_comap_subtype, ← Submodule.map_sup,
      hcompl.sup_eq_top, Submodule.map_subtype_top]

/-- The matrix of the entries of `SL_n` is a point matrix. -/
theorem isPointMatrix_generic (n : ℕ) :
    HopfPoint.IsPointMatrix (SpecialLinearFunctions.generic ℂ n) where
  map_point_one := by
    ext i j
    rw [Matrix.map_apply, AlgHom.convOne_apply]
    simp [SpecialLinearFunctions.generic, Matrix.one_apply,
      show ∀ a, Coalgebra.counit (R := ℂ) a = SpecialLinearFunctions.counitAlg ℂ n a
        from fun _ ↦ rfl, SpecialLinearFunctions.counitAlg_entry]
  map_point_mul f g := by
    ext i j
    have hc : Coalgebra.comul (R := ℂ) (SpecialLinearFunctions.entry ℂ n i j) =
        ∑ l, SpecialLinearFunctions.entry ℂ n i l ⊗ₜ[ℂ] SpecialLinearFunctions.entry ℂ n l j :=
      SpecialLinearFunctions.comulAlg_entry ℂ n i j
    simp [Matrix.map_apply, Matrix.mul_apply, SpecialLinearFunctions.generic,
      AlgHom.convMul_apply, hc]
  adjoin_eq_top := by
    rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
    have : (MvPolynomial.aeval fun p : Fin n × Fin n ↦
        SpecialLinearFunctions.generic ℂ n p.1 p.2) = SpecialLinearFunctions.mk ℂ n :=
      MvPolynomial.algHom_ext fun p ↦ by
        simp [SpecialLinearFunctions.generic, SpecialLinearFunctions.entry]
    rw [this]
    exact Ideal.Quotient.mkₐ_surjective ℂ _

/-- **The functions on `SL_n` have a normalised integral.** -/
theorem exists_isNormalizedIntegral_specialLinearGroup (n : ℕ) :
    ∃ μ : (ComplexAlgebraicGroup.specialLinear n).functions →ₗ[ℂ] ℂ,
      RightComodule.IsNormalizedIntegral μ := by
  change ∃ μ : SpecialLinearFunctions ℂ n →ₗ[ℂ] ℂ, RightComodule.IsNormalizedIntegral μ
  have : Algebra.Smooth ℂ (SpecialLinearFunctions ℂ n) := SpecialLinearFunctions.smooth
  have : Nontrivial (SpecialLinearFunctions ℂ n) :=
    (Bialgebra.counitAlgHom ℂ (SpecialLinearFunctions ℂ n)).toRingHom.domain_nontrivial
  have hc := isPointMatrix_generic n
  refine RightComodule.exists_isNormalizedIntegral
    (hasStableComplements_of_isReductive_pointGroup hc
      (isReductive_of_transvection_mem hc.isClosed_pointGroup fun k l hkl ↦ ?_))
  refine ⟨hc.pointHom (toConv (SpecialLinearFunctions.lift (Matrix.transvection k l 1)
    (Matrix.det_transvection_of_ne k l hkl 1))), hc.pointHom_mem _, ?_⟩
  ext i j
  simp [SpecialLinearFunctions.generic, SpecialLinearFunctions.lift_entry]

end GarsideBaxter.MooreTachikawa

end
