/-
Fredholm operators that become onto after a change in a space of operators.
-/
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Changes that make an operator onto

A Fredholm operator whose index is not negative becomes onto after a small change in a given space
of operators, if for each element of its kernel the values of these operators are not contained in
a proper closed subspace that contains the range.

## Main results

* `ScaledHalfPlane.exists_surjective_add`: the change.
-/

open Filter Topology Module
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace ScaledHalfPlane

/-- Operators near one that is onto are onto. -/
theorem eventually_surjective {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {u : E →L[ℝ] F}
    (hu : Function.Surjective u) : ∀ᶠ v : E →L[ℝ] F in 𝓝 u, Function.Surjective v := by
  obtain ⟨s, hs⟩ := u.exists_nonlinearRightInverse_of_surjective (LinearMap.range_eq_top.2 hu)
  have hs' : (0 : ℝ) < s.nnnorm := hs
  filter_upwards [Metric.ball_mem_nhds u (inv_pos.2 hs')] with v hv y
  rw [mem_ball_iff_norm] at hv
  have happ : ApproximatesLinearOn v u Set.univ ‖v - u‖₊ := fun x _ y _ => by
    rw [← map_sub, ← sub_apply]
    exact (v - u).le_opNorm _
  have hc : 0 < (s.nnnorm : ℝ)⁻¹ - ‖v - u‖ := sub_pos.2 hv
  obtain ⟨x, -, hx⟩ := happ.surjOn_closedBall_of_nonlinearRightInverse s (b := 0)
    (div_nonneg (norm_nonneg y) hc.le) (Set.subset_univ _) (a := y) (by
      rw [map_zero, mem_closedBall_zero_iff]
      exact (mul_div_cancel₀ _ hc.ne').ge)
  exact ⟨x, hx⟩

/-- In a space of linear maps between finite dimensional spaces that carry each nonzero vector
outside of each hyperplane there is one of full rank. -/
theorem exists_surjective_of_transitive {N C : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [FiniteDimensional ℝ N] [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    (hNC : finrank ℝ C ≤ finrank ℝ N) (L : Submodule ℝ (N →L[ℝ] C))
    (h : ∀ k ≠ 0, ∀ ℓ : C →ₗ[ℝ] ℝ, ℓ ≠ 0 → ∃ T ∈ L, ℓ (T k) ≠ 0) :
    ∃ T ∈ L, Function.Surjective T := by
  obtain ⟨T, hT, hmax⟩ : ∃ T ∈ L, ∀ T' ∈ L, finrank ℝ T'.range ≤ finrank ℝ T.range := by
    obtain ⟨_, ⟨T, hT, rfl⟩, hmax⟩ := Set.exists_max_image
      ((fun T : N →L[ℝ] C => finrank ℝ T.range) '' L) id
      ((Set.finite_Iic (finrank ℝ C)).subset (Set.image_subset_iff.2 fun T _ => T.range.finrank_le))
      ⟨_, 0, L.zero_mem, rfl⟩
    exact ⟨T, hT, fun T' hT' => hmax _ ⟨T', hT', rfl⟩⟩
  refine ⟨T, hT, ?_⟩
  by_contra hsurj
  have hlt : T.range < ⊤ := lt_top_iff_ne_top.2 fun h => hsurj (LinearMap.range_eq_top.1 h)
  obtain ⟨ℓ, hℓ, hker⟩ := T.range.exists_le_ker_of_lt_top hlt
  have hrank := T.toLinearMap.finrank_range_add_finrank_ker
  obtain ⟨k, hk, hk0⟩ : ∃ k ∈ T.ker, k ≠ 0 := by
    refine T.ker.exists_mem_ne_zero_of_ne_bot fun h => ?_
    have h1 := Submodule.finrank_lt hlt.ne
    have h2 : finrank ℝ T.ker = 0 := by rw [h, finrank_bot]
    omega
  obtain ⟨S, hS, hSk⟩ := h k hk0 ℓ hℓ
  obtain ⟨N', hN'⟩ := T.ker.exists_isCompl
  let Φ : ℝ → N' × ℝ →L[ℝ] C := fun t =>
    ((T + t • S).comp N'.subtypeL).coprod (ContinuousLinearMap.toSpanSingleton ℝ (S k))
  have happ (t : ℝ) (y : N' × ℝ) : Φ t y = T y.1 + t • S y.1 + y.2 • S k := rfl
  have hΦ : Continuous Φ := continuous_clm_apply.2 fun y => by
    simp only [happ]
    fun_prop
  have h0 : Function.Injective (Φ 0) := (injective_iff_map_eq_zero _).2 fun y hy => by
    rw [happ, zero_smul, add_zero] at hy
    have h1 : ℓ (T y.1) = 0 := hker ⟨y.1, rfl⟩
    have h2 : y.2 = 0 := by
      have h3 := congrArg ℓ hy
      rw [map_add, h1, zero_add, map_smul, map_zero, smul_eq_mul] at h3
      exact (mul_eq_zero.1 h3).resolve_right hSk
    rw [h2, zero_smul, add_zero] at hy
    have h3 := hN'.disjoint.le_bot (show (y.1 : N) ∈ T.ker ⊓ N' from ⟨hy, y.1.2⟩)
    exact Prod.ext (Subtype.ext h3) h2
  obtain ⟨t, ht, ht0⟩ := ((hΦ.tendsto 0).eventually
    (ContinuousLinearMap.isOpen_injective.mem_nhds h0) |>.filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ)) |>.and self_mem_nhdsWithin).exists
  have h1 : (Φ t).range ≤ (T + t • S).range := by
    rintro _ ⟨y, rfl⟩
    refine ⟨y.1 + (y.2 / t) • k, ?_⟩
    have hk' : T k = 0 := hk
    have ht' : t ≠ 0 := ht0
    simp [happ, hk', smul_smul, mul_div_cancel₀ _ ht', add_assoc]
  have h2 := (Submodule.finrank_mono h1).trans (hmax _ (L.add_mem hT (L.smul_mem t hS)))
  have h3 : finrank ℝ (Φ t).range = finrank ℝ N' + 1 := by
    rw [LinearMap.finrank_range_of_inj ht, finrank_prod, finrank_self]
  have h4 := Submodule.finrank_add_eq_of_isCompl hN'
  omega

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A Fredholm operator whose index is not negative becomes onto after a change in a space of
operators that carry no element of the kernel into a closed hyperplane that contains the range. -/
theorem exists_surjective_add {D : E →L[ℝ] F} (hD : IsFredholm D) (hi : 0 ≤ D.toLinearMap.index)
    (L : Submodule ℝ (E →L[ℝ] F))
    (h : ∀ k, D k = 0 → k ≠ 0 → ∀ ℓ : F →L[ℝ] ℝ, ℓ ≠ 0 → (∀ x, ℓ (D x) = 0) →
      ∃ P ∈ L, ℓ (P k) ≠ 0) :
    ∃ P ∈ L, Function.Surjective (D + P) := by
  have : IsClosed (D.range : Set F) := hD.isClosed_range
  have := hD.finite_ker
  have hfin : FiniteDimensional ℝ (F ⧸ D.range) := hD.finite_coker
  let Φ : (E →L[ℝ] F) →ₗ[ℝ] (D.ker →L[ℝ] F ⧸ D.range) :=
    { toFun := fun P => D.range.mkQL.comp (P.comp D.ker.subtypeL)
      map_add' := fun P Q => by ext; simp
      map_smul' := fun c P => by ext; simp }
  have hdim : finrank ℝ (F ⧸ D.range) ≤ finrank ℝ D.ker := by
    rw [LinearMap.index_eq_finrank_sub] at hi
    exact_mod_cast sub_nonneg.1 hi
  obtain ⟨_, ⟨P, hP, rfl⟩, hsurj⟩ := exists_surjective_of_transitive hdim (L.map Φ)
      fun k hk ℓ hℓ => by
    have h1 : ℓ.toContinuousLinearMap.comp D.range.mkQL ≠ 0 := fun h0 => hℓ <| by
      refine LinearMap.ext fun x => ?_
      obtain ⟨f, rfl⟩ := D.range.mkQ_surjective x
      exact congrArg (fun ℓ => ℓ f) h0
    have h2 (x : E) : ℓ.toContinuousLinearMap.comp D.range.mkQL (D x) = 0 := by
      have h3 : D.range.mkQ (D x) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
      exact (congrArg ℓ h3).trans (map_zero ℓ)
    obtain ⟨P, hP, hPk⟩ := h k k.2 (by simpa using hk) _ h1 h2
    exact ⟨Φ P, ⟨P, hP, rfl⟩, hPk⟩
  let G : ℝ → E × D.ker →L[ℝ] F := fun t => (D + t • P).coprod (P.comp D.ker.subtypeL)
  have hG : Continuous G := by
    have h1 : G = fun t => D.coprod (P.comp D.ker.subtypeL) + t • P.coprod 0 := by
      ext t x <;> simp [G]
    rw [h1]
    fun_prop
  have h0 : Function.Surjective (G 0) := fun f => by
    obtain ⟨k, hk⟩ := hsurj (D.range.mkQ f)
    obtain ⟨e, he⟩ := (Submodule.Quotient.eq _).1 hk.symm
    refine ⟨(e, k), ?_⟩
    have hG0 : G 0 (e, k) = D e + P k := by simp [G]
    rw [hG0]
    have he' : D e = f - P k := he
    rw [he', sub_add_cancel]
  obtain ⟨t, ht, ht0⟩ := ((hG.tendsto 0).eventually (eventually_surjective h0) |>.filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ)) |>.and self_mem_nhdsWithin).exists
  refine ⟨t • P, L.smul_mem t hP, fun f => ?_⟩
  obtain ⟨⟨e, k⟩, rfl⟩ := ht f
  refine ⟨e + t⁻¹ • k, ?_⟩
  have hk : D k = 0 := k.2
  have ht' : t ≠ 0 := ht0
  simp [G, hk, smul_smul, mul_inv_cancel₀ ht', add_assoc]

end ScaledHalfPlane

end
