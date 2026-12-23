import Canon.Bridge.Proofs.Subfactor.Algebra
import Canon.Lemmas.VonNeumann.NormalHom.Kaplansky
import Canon.Lemmas.VonNeumann.NormalMap
import Canon.Other.Proofs.Subfactor.L2
import Canon.Subfactor.Factor

/-!
# The standard representation of a finite von Neumann algebra

A finite von Neumann algebra `M` that is given without a Hilbert space
(`Canon.FiniteVonNeumannAlgebra`) acts on the Hilbert space `L²(M)` of its trace by left
multiplication. The left multiplications form a von Neumann algebra on `L²(M)` in Mathlib's sense,
isomorphic to `M`, and the vector state of the unit of `M` is its trace.

## Main definitions and results

* `Published.Links.StandardRepresentation.algebra`: the von Neumann algebra on `L²(M)`.
* `Published.Links.StandardRepresentation.equiv`: the isomorphism of `M` onto it.
* `Published.Links.StandardRepresentation.isTrace`: the trace of `M` is a trace there.
* `Published.Links.StandardRepresentation.exists_starAlgEquiv_of_isTrace`: conversely, every von
  Neumann algebra with a trace is isomorphic to a finite von Neumann algebra of this kind.
-/

open Filter Topology
open scoped ComplexOrder InnerProductSpace

universe u

noncomputable section

namespace Published.Links.StandardRepresentation

open Canon Canon.FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

/-- An operator that commutes with all right multiplications is determined by its value at the
unit of `M`. -/
theorem eq_of_apply_one {S T : L2 M →L[ℂ] L2 M} (hS : ∀ a : M, S * rightMul a = rightMul a * S)
    (hT : ∀ a : M, T * rightMul a = rightMul a * T) (h : S (toL2 1) = T (toL2 1)) : S = T := by
  refine ContinuousLinearMap.ext fun ξ => congrFun (denseRange_toL2.equalizer S.continuous
    T.continuous (funext fun a => ?_)) ξ
  have hS' := congrArg (fun R : L2 M →L[ℂ] L2 M => R (toL2 1)) (hS a)
  have hT' := congrArg (fun R : L2 M →L[ℂ] L2 M => R (toL2 1)) (hT a)
  change S (rightMul a (toL2 1)) = rightMul a (S (toL2 1)) at hS'
  change T (rightMul a (toL2 1)) = rightMul a (T (toL2 1)) at hT'
  rw [rightMul_toL2, one_mul] at hS' hT'
  exact hS'.trans ((congrArg _ h).trans hT'.symm)

/-- A self-adjoint contraction in the double commutant of the left multiplications is a left
multiplication: by Kaplansky's density theorem it is a strong limit of contractions of `M`, and the
unit ball of `M` is complete for the norm of the trace. -/
theorem exists_leftMul_eq_of_isSelfAdjoint {T : L2 M →L[ℂ] L2 M}
    (hT : T ∈ Set.centralizer (Set.centralizer ((leftMul (M := M)).range : Set (L2 M →L[ℂ] L2 M))))
    (hsa : IsSelfAdjoint T) (h1 : ‖T‖ ≤ 1) : ∃ a : M, leftMul a = T := by
  choose b hb hb1 hlt using fun n : ℕ =>
    StarAlgHom.exists_isSelfAdjoint_norm_le_one_forall_norm_apply_sub_lt leftMul hT hsa h1
      (fun _ : Unit => toL2 (1 : M)) (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have hlim : Tendsto (fun n => toL2 (b n)) atTop (𝓝 (T (toL2 1))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (hlt n ()).le
  obtain ⟨a, -, ha⟩ := complete_unitBall b hb1 fun ε hε => by
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (Real.sqrt ε) (Real.sqrt_pos.2 hε)
    refine ⟨K, fun m hm n hn => ?_⟩
    have h := hK m hm n hn
    rw [dist_eq_norm, ← map_sub] at h
    rw [← norm_toL2_sq]
    exact (Real.lt_sqrt (norm_nonneg _)).1 h
  refine ⟨a, eq_of_apply_one (leftMul_comp_rightMul a) (fun c => (hT _ ?_).symm) ?_⟩
  · rintro _ ⟨b, rfl⟩
    exact leftMul_comp_rightMul b c
  · rw [leftMul_toL2, mul_one]
    refine tendsto_nhds_unique ?_ hlim
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [← norm_toL2_sq] at ha
    simpa [Real.sqrt_sq (norm_nonneg _)] using ha.sqrt

/-- The left multiplications form their own double commutant. -/
theorem centralizer_centralizer_range :
    Set.centralizer (Set.centralizer ((leftMul (M := M)).range : Set (L2 M →L[ℂ] L2 M))) =
      (leftMul (M := M)).range := by
  refine Set.Subset.antisymm (fun x hx => ?_) Set.subset_centralizer_centralizer
  set R := (leftMul (M := M)).range
  let A : StarSubalgebra ℂ (L2 M →L[ℂ] L2 M) :=
    StarSubalgebra.centralizer ℂ (Set.centralizer (R : Set (L2 M →L[ℂ] L2 M)))
  have hA : ∀ {z}, z ∈ A ↔ z ∈ Set.centralizer (Set.centralizer (R : Set (L2 M →L[ℂ] L2 M))) :=
    fun {z} => by
      rw [StarSubalgebra.mem_centralizer_iff, Set.mem_centralizer_iff]
      refine ⟨fun h g hg => (h g hg).1, fun h g hg => ⟨h g hg, h _ fun a ha => ?_⟩⟩
      simpa using congrArg star (hg (star a) (star_mem ha)).symm
  have key : ∀ z ∈ A, IsSelfAdjoint z → z ∈ R := fun z hz hza => by
    have hc : 0 < (‖z‖ + 1)⁻¹ := by positivity
    obtain ⟨y, hy⟩ := exists_leftMul_eq_of_isSelfAdjoint
      (hA.1 (A.smul_mem hz (((‖z‖ + 1)⁻¹ : ℝ) : ℂ)))
      ((show IsSelfAdjoint (((‖z‖ + 1)⁻¹ : ℝ) : ℂ) from Complex.conj_ofReal _).smul hza) (by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
          inv_mul_le_iff₀ (by positivity)]
        linarith)
    rw [← inv_smul_smul₀ (Complex.ofReal_ne_zero.2 hc.ne') z, ← hy]
    exact R.smul_mem ⟨y, rfl⟩ _
  have hx' : x ∈ A := hA.2 hx
  show x ∈ R
  rw [← realPart_add_I_smul_imaginaryPart x]
  refine add_mem (key _ ?_ (realPart x).2) (R.smul_mem (key _ ?_ (imaginaryPart x).2) _)
  · rw [realPart_apply_coe, ← Complex.coe_smul]
    exact A.smul_mem (add_mem hx' (star_mem hx')) _
  · rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
    exact A.smul_mem (A.smul_mem (sub_mem hx' (star_mem hx')) _) _

variable (M) in
/-- The von Neumann algebra of left multiplications on `L²(M)`. -/
def algebra : VonNeumannAlgebra (L2 M) where
  toStarSubalgebra := (leftMul (M := M)).range
  centralizer_centralizer' := centralizer_centralizer_range

variable (M) in
/-- The isomorphism of `M` onto its algebra of left multiplications. -/
def equiv : M ≃⋆ₐ[ℂ] (algebra M).toStarSubalgebra :=
  StarAlgEquiv.ofInjective leftMul fun a b h => toL2_injective <| by
    simpa using congrArg (fun S : L2 M →L[ℂ] L2 M => S (toL2 1)) h

@[simp]
theorem coe_equiv (a : M) : (equiv M a : L2 M →L[ℂ] L2 M) = leftMul a := rfl

/-- The trace of `M` is the vector state of the unit of `M`. -/
theorem inner_equiv (a : M) : ⟪toL2 1, (equiv M a : L2 M →L[ℂ] L2 M) (toL2 1)⟫_ℂ = tr a := by
  rw [coe_equiv, leftMul_toL2, inner_toL2, mul_one, star_one, one_mul]

variable (M) in
/-- The vector state of the unit of `M` is a trace on the algebra of left multiplications. -/
theorem isTrace : (algebra M).IsTrace fun T => ⟪toL2 1, T (toL2 1)⟫_ℂ := by
  have hin : ∀ a : M, ⟪toL2 1, leftMul a (toL2 1)⟫_ℂ = tr a := inner_equiv
  refine ⟨⟨fun n => if n = 0 then toL2 1 else 0, summable_of_ne_finset_zero (s := {0}) ?_,
    fun x _ => ?_⟩, ?_, ?_, ?_⟩
  · intro n hn
    simp [show n ≠ 0 by simpa using hn]
  · rw [tsum_eq_single 0 fun n hn => by simp [hn]]
    simp
  · show ⟪toL2 1, (1 : L2 M →L[ℂ] L2 M) (toL2 1)⟫_ℂ = 1
    rw [← map_one (leftMul (M := M)), hin, tr_one]
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    show ⟪toL2 1, (leftMul a * leftMul b) (toL2 1)⟫_ℂ =
      ⟪toL2 1, (leftMul b * leftMul a) (toL2 1)⟫_ℂ
    rw [← map_mul, ← map_mul, hin, hin, tr_mul_comm]
  · rintro _ ⟨a, rfl⟩ h
    change ⟪toL2 1, (star (leftMul a) * leftMul a) (toL2 1)⟫_ℂ = 0 at h
    rw [← map_star, ← map_mul, hin] at h
    show leftMul a = 0
    rw [eq_zero_of_trace_star_mul_self_re_le_zero (a := a) (by rw [h, Complex.zero_re]), map_zero]

/-- Every von Neumann algebra with a trace arises in this way: forgetting the Hilbert space leaves
a finite von Neumann algebra with the same trace. -/
theorem exists_starAlgEquiv_of_isTrace {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ} (hτ : R.IsTrace τ) :
    ∃ (M : Type u) (_ : CStarAlgebra M) (_ : FiniteVonNeumannAlgebra M)
      (θ : M ≃⋆ₐ[ℂ] R.toStarSubalgebra), ∀ x, tr x = τ (θ x) := by
  obtain ⟨Ξ, hΞ, hΞf⟩ := hτ.exists_vecSum
  have hsq : ∀ x ∈ R, τ (star x * x) = ((‖VonNeumannAlgebra.ampApply Ξ x‖ ^ 2 : ℝ) : ℂ) :=
    fun x hx => by rw [hΞ _ (mul_mem (star_mem hx) hx), VonNeumannAlgebra.vecSum_star_mul_self]
  have : IsClosed (R.toStarSubalgebra : Set (H →L[ℂ] H)) := R.isClosed_toStarSubalgebra
  let _ : CStarAlgebra R.toStarSubalgebra := StarSubalgebra.cstarAlgebra R.toStarSubalgebra
  refine ⟨R.toStarSubalgebra, inferInstance,
    { tr :=
        { toFun := fun a => τ a
          map_add' := fun a b => hτ.map_add a.2 b.2
          map_smul' := fun c a => hτ.map_smul c a.2 }
      tr_mul_comm := fun a b => hτ.mul_comm a.2 b.2
      tr_one := hτ.map_one
      tr_star_mul_self_pos := fun a ha => by
        show (0 : ℂ) < τ (star (a : H →L[ℂ] H) * (a : H →L[ℂ] H))
        rw [hsq _ a.2]
        exact_mod_cast pow_pos (norm_pos_iff.2 fun h => ha (Subtype.ext (hΞf _ a.2 h))) 2
      complete_unitBall := fun x hx hc => ?_ }, StarAlgEquiv.refl ℂ _, fun x => rfl⟩
  have hre : ∀ a b : R.toStarSubalgebra, (τ (star ((a : H →L[ℂ] H) - b) * (a - b))).re =
      ‖VonNeumannAlgebra.ampApply Ξ ((a : H →L[ℂ] H) - b)‖ ^ 2 := fun a b => by
    rw [hsq _ (sub_mem a.2 b.2), Complex.ofReal_re]
  obtain ⟨a, ha, ha1, hlim⟩ := VonNeumannAlgebra.exists_limit_ampApply R Ξ hΞf
    (fun n => (x n).2) hx <| Metric.cauchySeq_iff.2 fun ε hε => by
      obtain ⟨K, hK⟩ := hc (ε ^ 2) (by positivity)
      refine ⟨K, fun m hm n hn => ?_⟩
      rw [dist_eq_norm, ← VonNeumannAlgebra.ampApply_sub]
      exact lt_of_pow_lt_pow_left₀ 2 hε.le ((hre _ _).symm.trans_lt (hK m hm n hn))
  exact ⟨⟨a, ha⟩, ha1, hlim.congr fun n => (hre (x n) ⟨a, ha⟩).symm⟩

end Published.Links.StandardRepresentation
