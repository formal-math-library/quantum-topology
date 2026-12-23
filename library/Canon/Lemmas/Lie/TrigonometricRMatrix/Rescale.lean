import Canon.Lemmas.Lie.TrigonometricRMatrix.AffineCoordinates
import Canon.Lemmas.Lie.TrigonometricRMatrix.GradedMap
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopPairs
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Rescaling the root vectors of the labels

The forms `α (T γ) - α γ` of a triple on the labels of the extended diagram are linearly
independent. Hence the exponential of an element of the Cartan subalgebra multiplies the root
vectors of `T γ` and of `γ` by factors with any prescribed nonzero ratio. An automorphism that
fixes the Cartan subalgebra keeps the degrees and levels of a framed family.

## Main results

* `LieAlgebra.BelavinDrinfeld.linearIndependent_map_sub`: independence of the forms.
* `LieAlgebra.BelavinDrinfeld.exists_rescale`: the automorphism.
* `LieAlgebra.BelavinDrinfeld.IsLevelFrame.map`: the frame of the image.
* `LieAlgebra.BelavinDrinfeld.IsLoopPair.map`: the pairs of the image.
-/

noncomputable section

open Module Module.End LieModule
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

section Labels

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {θ : H.root}
  {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
  {Φ : LinearMap.BilinForm ℂ (Dual ℂ H)}

variable (hθ)
include hθ

/-- A relation of the labels whose coefficients have sum zero is trivial. -/
theorem eq_zero_of_sum_extendedSimpleRoot_of_sum_eq_zero (c : Option b.support → ℂ)
    (hsum : ∑ o, c o • extendedSimpleRoot b θ hθ o = 0) (h0 : ∑ o, c o = 0) : c = 0 := by
  set m : Option b.support → ℤ := fun o ↦ o.elim 1 (rootCoef b θ)
  have hm : ∑ o, (m o : ℂ) • extendedSimpleRoot b θ hθ o = 0 := by
    rw [Fintype.sum_option]
    simp [m, extendedSimpleRoot, root_eq_sum_rootCoef b θ, simpleRoot]
  have hc : c = c none • fun o ↦ (m o : ℂ) := by
    refine sub_eq_zero.mp (eq_zero_of_sum_extendedSimpleRoot hθ _ ?_ (o₀ := none) (by simp [m]))
    simp [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hsum, hm]
  have hht : ∑ o, m o = b.height θ + 1 := by
    rw [Fintype.sum_option, height_eq_sum_rootCoef b θ, add_comm]
    rfl
  rw [hc] at h0
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← Int.cast_sum, hht] at h0
  have h1 := one_le_height_highest hθ
  rw [hc, (mul_eq_zero.mp h0).resolve_right (Int.cast_ne_zero.mpr (by omega)), zero_smul]

variable (T : BelavinDrinfeldTriple Φ (extendedSimpleRoot b θ hθ))

/-- The differences of the values of a triple and its arguments are linearly independent. -/
theorem linearIndependent_map_sub :
    LinearIndependent ℂ fun γ : T.source ↦
      extendedSimpleRoot b θ hθ (T.map γ) - extendedSimpleRoot b θ hθ γ := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  let cs : Option b.support → ℂ := fun o ↦ if h : o ∈ T.source then c ⟨o, h⟩ else 0
  let ct : Option b.support → ℂ := fun o ↦ if h : o ∈ T.target then c (T.map.symm ⟨o, h⟩) else 0
  let v : Option b.support → Dual ℂ H × ℂ := fun o ↦ (extendedSimpleRoot b θ hθ o, 1)
  have hv : ∑ o, (ct o - cs o) • v o = ∑ γ : T.source, c γ • (v (T.map γ) - v γ) := by
    simp only [sub_smul, smul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [← Finset.sum_subset (Finset.subset_univ T.target) (fun o _ ho ↦ by simp [ct, ho]),
        ← Finset.sum_coe_sort, ← Equiv.sum_comp T.map]
      exact Finset.sum_congr rfl fun γ _ ↦ by simp [ct]
    · rw [← Finset.sum_subset (Finset.subset_univ T.source) (fun o _ ho ↦ by simp [cs, ho]),
        ← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun γ _ ↦ by simp [cs]
  have h0 : ∑ o, (ct o - cs o) = 0 := by
    simpa only [v, Prod.snd_sum, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, mul_one, sub_self,
      mul_zero, Finset.sum_const_zero] using congrArg Prod.snd hv
  have he := eq_zero_of_sum_extendedSimpleRoot_of_sum_eq_zero hθ _
    (by simpa only [v, Prod.fst_sum, Prod.smul_fst, Prod.fst_sub, hc] using congrArg Prod.fst hv) h0
  have hstep : ∀ γ, cs (T.map γ) = c γ := fun γ ↦ by
    have := congrFun he (T.map γ)
    simp only [ct, Pi.zero_apply, Finset.coe_mem, dite_true, Subtype.coe_eta,
      Equiv.symm_apply_apply] at this
    exact (sub_eq_zero.mp this).symm
  intro γ
  obtain ⟨k, ch, hch0, hnext, hout⟩ := T.nilpotent γ
  suffices ∀ j, c (ch j) = 0 by rw [← hch0]; exact this 0
  intro j
  induction j using Fin.reverseInduction with
  | last => rw [← hstep]; exact dif_neg hout
  | cast j ih =>
    rw [← hstep, hnext j]
    simpa [cs] using ih

/-- Root vectors of `T γ` and of `γ` can be rescaled with a prescribed ratio by an automorphism
that fixes the Cartan subalgebra. -/
theorem exists_rescale (s : T.source → ℂ) (hs : ∀ γ, s γ ≠ 0) :
    ∃ (φ : g ≃ₗ⁅ℂ⁆ g) (f : Option b.support → ℂ), (∀ k : H, φ k = k) ∧
      (∀ o, f o ≠ 0 ∧ ∀ x ∈ rootSpace H (extendedSimpleRoot b θ hθ o : H → ℂ), φ x = f o • x) ∧
      ∀ γ, f (T.map γ) * s γ = f γ := by
  classical
  obtain ⟨Ψ, hΨ⟩ := LinearMap.dualMap_surjective_of_injective
    (linearIndependent_map_sub hθ T).fintypeLinearCombination_injective
    (∑ γ, (-Complex.log (s γ)) • LinearMap.proj γ)
  set t : H := (Module.evalEquiv ℂ H).symm Ψ
  have ht : ∀ ξ : Dual ℂ H, ξ t = Ψ ξ := fun ξ ↦ Module.apply_evalEquiv_symm_apply ℂ H ξ Ψ
  have hd : ∀ γ : T.source,
      extendedSimpleRoot b θ hθ (T.map γ) t - extendedSimpleRoot b θ hθ γ t =
          -Complex.log (s γ) := by
    intro γ
    rw [← LinearMap.sub_apply, ht]
    simpa [Fintype.linearCombination_apply, Pi.single_apply] using
      LinearMap.congr_fun hΨ (Pi.single γ 1)
  have hi : iSupIndep fun χ : Weight ℂ H g ↦ (rootSpace H χ).toSubmodule :=
    LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace' ℂ H g)
  have htop : ⨆ χ : Weight ℂ H g, (rootSpace H χ).toSubmodule = ⊤ := by
    rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top']
    rfl
  obtain ⟨φ, hφ⟩ := exists_lieEquiv_eq_smul _ hi htop (fun χ ↦ Complex.exp (χ t))
    (fun _ ↦ Complex.exp_ne_zero _) fun χ χ' u hu v hv h0 ↦ by
      have hmem := lie_mem_genWeightSpace_of_mem_genWeightSpace hu hv
      exact ⟨⟨_, fun hb ↦ h0 ((LieSubmodule.mem_bot _).mp (hb ▸ hmem))⟩, hmem,
        Complex.exp_add _ _⟩
  have hx : ∀ (ξ : H → ℂ), ∀ x ∈ rootSpace H ξ, φ x = Complex.exp (ξ t) • x := by
    intro ξ x hx
    by_cases hb : genWeightSpace g ξ = ⊥
    · rw [rootSpace, hb, LieSubmodule.mem_bot] at hx
      simp [hx]
    · exact hφ ⟨ξ, hb⟩ x hx
  refine ⟨φ, fun o ↦ Complex.exp (extendedSimpleRoot b θ hθ o t), fun k ↦ ?_,
    fun o ↦ ⟨Complex.exp_ne_zero _, hx _⟩, fun γ ↦ ?_⟩
  · rw [hx 0 k (by rw [rootSpace_zero_eq]; exact k.2)]
    simp
  · calc _ = Complex.exp (extendedSimpleRoot b θ hθ (T.map γ) t) *
          Complex.exp (Complex.log (s γ)) := by rw [Complex.exp_log (hs γ)]
      _ = _ := by
        rw [← Complex.exp_add]
        congr 1
        linear_combination hd γ

end Labels

section Frame

variable {K g : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing g] [LieAlgebra K g]
  [FiniteDimensional K g] [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
  {N : ℕ} {V : ℤ → Submodule K g} {F : ℤ → Module.End K g} {φ : g ≃ₗ⁅K⁆ g}

omit [CharZero K] [IsAlgClosed K] [FiniteDimensional K g] [IsKilling K g]
  [H.IsCartanSubalgebra] in
/-- The inverse of an automorphism that fixes a subalgebra fixes it. -/
theorem symm_apply_of_fixed (hφ : ∀ k : H, φ k = k) (k : H) : φ.symm k = k := by
  conv_lhs => rw [← hφ k, LieEquiv.symm_apply_apply]

omit [CharZero K] [IsAlgClosed K] [FiniteDimensional K g] [IsKilling K g] in
/-- An automorphism that fixes the Cartan subalgebra keeps the root spaces. -/
theorem map_mem_rootSpace_of_fixed (hφ : ∀ k : H, φ k = k) {ξ : H → K} {x : g}
    (hx : x ∈ rootSpace H ξ) : φ x ∈ rootSpace H ξ := by
  let f : g →ₗ⁅K,H⁆ g :=
    { φ.toLinearEquiv.toLinearMap with
      map_lie' := fun {k y} ↦ by
        change φ ⁅(k : g), y⁆ = ⁅(k : g), φ y⁆
        rw [LieEquiv.map_lie, hφ] }
  exact map_genWeightSpace_le f ⟨x, hx, rfl⟩

/-- The degrees and levels of the image of a framed family. -/
theorem IsLevelFrame.map {deg q : H.root → ℤ} (hL : IsLevelFrame H N V F deg q)
    (hφ : ∀ k : H, φ k = k) : IsLevelFrame H N (mapGrading φ V) (conjFamily φ F) deg q := by
  have hsymm := symm_apply_of_fixed hφ
  have hdual : (fun n ↦ 1 - conjFamily φ F (-n)) = conjFamily φ (fun n ↦ 1 - F (-n)) :=
    funext fun n ↦ LinearMap.ext fun z ↦ by simp [conjFamily_apply]
  have hlie : ∀ k ∈ H, ∀ y, φ.symm ⁅k, y⁆ = ⁅k, φ.symm y⁆ := fun k hk y ↦ by
    rw [LieEquiv.map_lie, hsymm ⟨k, hk⟩]
  refine ⟨⟨fun k hk ↦ ?_, fun k hk n y hy ↦ ?_, fun k hk n y hy ↦ ?_, fun k hk n y hy ↦ ?_,
    fun k hk n y hy ↦ ?_⟩, hL.exists_eq, fun β x hx ↦ ?_, fun β j ↦ ?_, hL.level⟩
  · rw [mem_mapGrading, hsymm ⟨k, hk⟩]
    exact hL.framed.le_zero hk
  · rw [mem_loopUpper_map] at hy ⊢
    rw [hlie k hk]
    exact hL.framed.lie_upper k hk n _ hy
  · rw [mem_loopOne_map] at hy ⊢
    rw [hlie k hk]
    exact hL.framed.lie_one k hk n _ hy
  · rw [hdual] at hy ⊢
    change y ∈ loopUpper (mapGrading φ fun n ↦ V (-n)) _ n at hy
    change ⁅k, y⁆ ∈ loopUpper (mapGrading φ fun n ↦ V (-n)) _ n
    rw [mem_loopUpper_map] at hy ⊢
    rw [hlie k hk]
    exact hL.framed.lie_upper_dual k hk n _ hy
  · rw [hdual] at hy ⊢
    change y ∈ loopOne (mapGrading φ fun n ↦ V (-n)) _ n at hy
    change ⁅k, y⁆ ∈ loopOne (mapGrading φ fun n ↦ V (-n)) _ n
    rw [mem_loopOne_map] at hy ⊢
    rw [hlie k hk]
    exact hL.framed.lie_one_dual k hk n _ hy
  · exact mem_mapGrading.mpr (hL.mem β (map_mem_rootSpace_of_fixed hsymm hx))
  · rw [← hL.one_iff β j]
    refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
    · simpa using mem_loopOne_map.mp (h (map_mem_rootSpace_of_fixed hφ hx))
    · exact mem_loopOne_map.mpr (h (map_mem_rootSpace_of_fixed hsymm hx))

omit [CharZero K] [IsAlgClosed K] [FiniteDimensional K g] [IsKilling K g] in
/-- The pairs of the image of a family. -/
theorem IsLoopPair.map {n : ℤ} {u v : g} (h : IsLoopPair V F n u v) :
    IsLoopPair (mapGrading φ V) (conjFamily φ F) n (φ u) (φ v) := by
  rw [IsLoopPair, ← map_sub, mem_mapGrading, conjFamily_apply, LieEquiv.symm_apply_apply, h.2]
  exact ⟨h.1, rfl⟩

end Frame

end LieAlgebra.BelavinDrinfeld

end
