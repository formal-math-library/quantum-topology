/-
Charts of complex vector bundles over orbifolds from actions that are linear on the fibres.
-/
import Canon.FurtherNotions.ChernClass

/-!
# Charts from continuous cocycles

In a chart of a complex vector bundle over an orbifold a finite group acts linearly on the vectors,
by matrices that do not depend on the point.  If they depend on the point continuously, then there
is a chart near every point: one averages the change of coordinates over the stabiliser.

## Main results

* `IsOrbibundleChart.exists_of_cocycle`.
-/

universe u

open Set Filter Topology

noncomputable section

namespace IsOrbibundleChart

/-- A point of a Hausdorff space with an action of a finite group has a neighbourhood, inside a given
one and invariant under the stabiliser, that the other elements of the group move off itself. -/
theorem exists_invariant_nhds {U Γ : Type*} [TopologicalSpace U] [T2Space U] [Group Γ] [Finite Γ]
    [MulAction Γ U] [ContinuousConstSMul Γ U] {u₀ : U} {N : Set U} (hN : N ∈ 𝓝 u₀) :
    ∃ N' ⊆ N, IsOpen N' ∧ u₀ ∈ N' ∧ (∀ γ ∈ MulAction.stabilizer Γ u₀, ∀ u ∈ N', γ • u ∈ N') ∧
      ∀ γ : Γ, ∀ u ∈ N', γ • u ∈ N' → γ ∈ MulAction.stabilizer Γ u₀ := by
  have h (γ : Γ) : ∃ P : Set U, IsOpen P ∧ u₀ ∈ P ∧
      ∀ u ∈ P, γ • u ∈ P → γ ∈ MulAction.stabilizer Γ u₀ := by
    by_cases hγ : γ • u₀ = u₀
    · exact ⟨univ, isOpen_univ, trivial, fun _ _ _ => hγ⟩
    · obtain ⟨P, Q, hP, hQ, h₁, h₂, h⟩ := t2_separation hγ
      exact ⟨Q ∩ (γ • ·) ⁻¹' P, hQ.inter (hP.preimage (continuous_const_smul γ)), ⟨h₂, h₁⟩,
        fun u hu hu' => (disjoint_left.1 h hu.2 hu'.1).elim⟩
  choose P hP hP₀ hPγ using h
  obtain ⟨O, hON, hO, hO₀⟩ := mem_nhds_iff.1 hN
  refine ⟨⋂ δ : MulAction.stabilizer Γ u₀, ((δ : Γ) • ·) ⁻¹' (O ∩ ⋂ γ, P γ), fun u hu => hON ?_,
    isOpen_iInter_of_finite fun δ => (hO.inter (isOpen_iInter_of_finite hP)).preimage
      (continuous_const_smul _), mem_iInter.2 fun δ => ?_,
    fun γ hγ u hu => mem_iInter.2 fun δ => ?_, fun γ u hu hu' => ?_⟩
  · simpa using (mem_iInter.1 hu 1).1
  · rw [mem_preimage, show (δ : Γ) • u₀ = u₀ from δ.2]
    exact ⟨hO₀, mem_iInter.2 hP₀⟩
  · have h := mem_iInter.1 hu (δ * ⟨γ, hγ⟩)
    rwa [mem_preimage, Subgroup.coe_mul, mul_smul] at h
  · have h := mem_iInter.1 (mem_iInter.1 hu 1).2 γ
    have h' := mem_iInter.1 (mem_iInter.1 hu' 1).2 γ
    simp only [OneMemClass.coe_one, one_smul] at h h'
    exact hPγ γ u h h'

section Mean

variable {R U Γ : Type*} [Ring R] [Algebra ℂ R] [Group Γ] [MulAction Γ U] {c : Γ → U → R}

/-- The change of coordinates, averaged over the stabiliser of a point. -/
def mean (c : Γ → U → R) (u₀ u : U) : R :=
  (Nat.card (MulAction.stabilizer Γ u₀) : ℂ)⁻¹ •
    ∑ᶠ γ : MulAction.stabilizer Γ u₀, c γ⁻¹ u₀ * c γ u

variable [Finite Γ]

theorem continuous_mean [TopologicalSpace R] [IsTopologicalRing R] [ContinuousConstSMul ℂ R]
    [TopologicalSpace U] (hc : ∀ γ, Continuous (c γ)) (u₀ : U) : Continuous (mean c u₀) := by
  have := Fintype.ofFinite (MulAction.stabilizer Γ u₀)
  unfold mean
  simp only [finsum_eq_sum_of_fintype]
  exact (continuous_const_smul _).comp
    (continuous_finsetSum _ fun γ _ => continuous_const.mul (hc γ))

variable (hmul : ∀ γ δ u, c (γ * δ) u = c γ (δ • u) * c δ u)

include hmul

/-- At the centre the coordinates stay. -/
theorem mean_self (h1 : ∀ u, c 1 u = 1) (u₀ : U) : mean c u₀ u₀ = 1 := by
  have h (γ : MulAction.stabilizer Γ u₀) : c γ⁻¹ u₀ * c γ u₀ = 1 := by
    have h := hmul (γ⁻¹ : Γ) γ u₀
    rwa [show (γ : Γ) • u₀ = u₀ from γ.2, inv_mul_cancel, h1, eq_comm] at h
  have hc : (Nat.card (MulAction.stabilizer Γ u₀) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have := Fintype.ofFinite (MulAction.stabilizer Γ u₀)
  rw [mean, finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun γ _ => h γ, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

/-- **In the averaged coordinates the stabiliser acts as at the centre.** -/
theorem mean_smul_mul (u₀ u : U) (δ : MulAction.stabilizer Γ u₀) :
    mean c u₀ ((δ : Γ) • u) * c δ u = c δ u₀ * mean c u₀ u := by
  have := Fintype.ofFinite (MulAction.stabilizer Γ u₀)
  simp only [mean, finsum_eq_sum_of_fintype, smul_mul_assoc, mul_smul_comm, Finset.sum_mul,
    Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight δ) _ _ fun γ => ?_
  have h₁ := hmul (δ : Γ) ((γ * δ : MulAction.stabilizer Γ u₀) : Γ)⁻¹ u₀
  rw [show ((γ * δ : MulAction.stabilizer Γ u₀) : Γ)⁻¹ • u₀ = u₀ from (γ * δ)⁻¹.2,
    Subgroup.coe_mul, mul_inv_rev, mul_inv_cancel_left] at h₁
  rw [mul_assoc, ← hmul, Equiv.coe_mulRight, Subgroup.coe_mul, mul_inv_rev, h₁, mul_assoc]

end Mean

variable {V B : Type u} [TopologicalSpace V] [TopologicalSpace B] [MulAction ℂ V] {r : ℕ}
  {U Γ : Type} [TopologicalSpace U] [T2Space U] [Group Γ] [Finite Γ] [MulAction Γ U]
  [ContinuousConstSMul Γ U] {p : C(V, B)} {φ : C(U, B)} {ψ : C(U × (Fin r → ℂ), V)}
  {c : Γ → U → ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))}

/-- **A chart from a continuous cocycle**: the quotient of a trivial bundle by a finite group that
acts on the fibres by matrices depending continuously on the point has a chart near every point. -/
theorem exists_of_cocycle (hφ : IsOpenMap φ) (hψ : IsOpenMap ψ)
    (hr : range ψ = p ⁻¹' range φ) (hp : ∀ u y, p (ψ (u, y)) = φ u)
    (hs : ∀ (a : ℂ) u y, ψ (u, a • y) = a • ψ (u, y)) (hc : ∀ γ, Continuous (c γ))
    (h1 : ∀ u, c 1 u = 1) (hmul : ∀ γ δ u, c (γ * δ) u = c γ (δ • u) * c δ u)
    (hU : ∀ u v, φ u = φ v ↔ ∃ γ : Γ, γ • u = v)
    (hV : ∀ u v y z, ψ (u, y) = ψ (v, z) ↔ ∃ γ : Γ, γ • u = v ∧ c γ u y = z) (u₀ : U) :
    ∃ (N : Set U) (ψ' : C(N × (Fin r → ℂ), V)), u₀ ∈ N ∧ IsOrbibundleChart p (φ.restrict N) ψ' ∧
      ∀ u, ∃ A : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ), ∀ y, ψ' (u, y) = ψ (u, A y) := by
  have hT : Continuous (mean c u₀) := continuous_mean hc u₀
  have hN : {u | IsUnit (mean c u₀ u)} ∈ 𝓝 u₀ :=
    (Units.isOpen.preimage hT).mem_nhds (by simp [mean_self hmul h1])
  obtain ⟨N, hNN, hN, hN₀, hinv, hmove⟩ := exists_invariant_nhds (Γ := Γ) hN
  choose! T hT' using fun u hu => hNN (a := u) hu
  have hTi : Continuous fun u : N => ((T u)⁻¹).val := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    have h := (NormedRing.inverse_continuousAt (T u)).comp_of_eq
      (f := fun u : N => mean c u₀ u) (hT.comp continuous_subtype_val).continuousAt (hT' u u.2).symm
    refine (h.congr (.of_forall fun v => ?_))
    simp [← hT' v v.2]
  have hl (u : N) (y : Fin r → ℂ) : (T u)⁻¹.val (mean c u₀ u y) = y := by
    rw [← hT' u u.2]
    exact DFunLike.congr_fun (T u).inv_mul y
  have hl' (u : N) (y : Fin r → ℂ) : mean c u₀ u ((T u)⁻¹.val y) = y := by
    rw [← hT' u u.2]
    exact DFunLike.congr_fun (T u).mul_inv y
  let e : N × (Fin r → ℂ) ≃ₜ N × (Fin r → ℂ) :=
    { toFun q := (q.1, (T q.1)⁻¹.val q.2)
      invFun q := (q.1, mean c u₀ q.1 q.2)
      left_inv q := Prod.ext rfl (hl' q.1 q.2)
      right_inv q := Prod.ext rfl (hl q.1 q.2)
      continuous_toFun := continuous_fst.prodMk
        ((hTi.comp continuous_fst).clm_apply continuous_snd)
      continuous_invFun := by fun_prop }
  let _ : MulAction (MulAction.stabilizer Γ u₀) N :=
    { smul γ u := ⟨(γ : Γ) • (u : U), hinv γ γ.2 u u.2⟩
      one_smul u := Subtype.ext (one_smul Γ (u : U))
      mul_smul γ δ u := Subtype.ext (mul_smul (γ : Γ) δ (u : U)) }
  let ρ : MulAction.stabilizer Γ u₀ →* Module.End ℂ (Fin r → ℂ) :=
    { toFun γ := c γ u₀
      map_one' := by
        rw [OneMemClass.coe_one, h1]
        rfl
      map_mul' γ δ := by
        rw [Subgroup.coe_mul, hmul, show (δ : Γ) • u₀ = u₀ from δ.2]
        rfl }
  have hact (γ : MulAction.stabilizer Γ u₀) (u : N) (y : Fin r → ℂ) :
      mean c u₀ ((γ : Γ) • (u : U)) (c γ u y) = ρ γ (mean c u₀ u y) :=
    DFunLike.congr_fun (mean_smul_mul hmul u₀ u γ) y
  have hφN (u v : N) : φ u = φ v ↔ ∃ γ : MulAction.stabilizer Γ u₀, γ • u = v := by
    refine (hU u v).trans ⟨fun ⟨γ, hγ⟩ => ⟨⟨γ, hmove γ u u.2 (hγ ▸ v.2)⟩, Subtype.ext hγ⟩,
      fun ⟨γ, hγ⟩ => ⟨γ, congrArg Subtype.val hγ⟩⟩
  refine ⟨N, ⟨fun q => ψ (q.1, (T q.1)⁻¹.val q.2), ψ.continuous.comp
    ((continuous_subtype_val.prodMap continuous_id).comp e.continuous)⟩, hN₀,
    ⟨hφ.comp hN.isOpenMap_subtype_val, hψ.comp ((hN.isOpenMap_subtype_val.prodMap .id).comp
      e.isOpenMap), ?_, fun u y => hp _ _, fun a u y => ?_, MulAction.stabilizer Γ u₀,
      inferInstance, inferInstance, inferInstance,
      ⟨fun γ => ((continuous_const_smul (γ : Γ)).comp continuous_subtype_val).subtype_mk _⟩, ρ, hφN,
      fun u v y z => ?_⟩, fun u => ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 fun q => ⟨q.1, (hp _ _).symm⟩) ?_
    rintro x ⟨u, hu⟩
    obtain ⟨⟨v, z⟩, rfl⟩ := hr.symm.subset ⟨u, hu⟩
    obtain ⟨γ, hγ⟩ := (hU v u).1 ((hp v z).symm.trans hu.symm)
    exact ⟨(u, mean c u₀ u (c γ v z)), ((hV _ _ _ _).2 ⟨γ, hγ, (hl _ _).symm⟩).symm⟩
  · exact (congrArg (fun y => ψ (u, y)) (map_smul (T u)⁻¹.val a y)).trans (hs a _ _)
  · refine (hV _ _ _ _).trans ⟨fun ⟨γ, hγ, h⟩ => ?_, fun ⟨γ, hγ, h⟩ => ?_⟩
    · obtain ⟨γ, rfl⟩ : ∃ γ' : MulAction.stabilizer Γ u₀, γ' = γ :=
        ⟨⟨γ, hmove γ u u.2 (hγ ▸ v.2)⟩, rfl⟩
      obtain rfl : γ • u = v := Subtype.ext hγ
      have h₁ := hact γ u ((T u)⁻¹.val y)
      rw [hl'] at h₁
      exact ⟨γ, rfl, h₁.symm.trans ((congrArg _ h).trans (hl' (γ • u) z))⟩
    · obtain rfl := hγ
      refine ⟨γ, rfl, ?_⟩
      have h₁ := hact γ u ((T u)⁻¹.val y)
      rw [hl', h] at h₁
      exact (hl (γ • u) _).symm.trans (congrArg _ h₁)
  · exact ⟨{ toFun := (T u)⁻¹.val
             map_add' := map_add _
             map_smul' := map_smul _
             invFun y := mean c u₀ u y
             left_inv := hl' u
             right_inv := hl u }, fun y => rfl⟩

end IsOrbibundleChart
