import Canon.Algebra.Lie.BelavinDrinfeld.Trigonometric.Twisted
import Canon.Lemmas.Lie.StandardParabolic
import Canon.Lemmas.Lie.TrigonometricRMatrix.InnerMonodromy
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopLabels

/-!
# The Coxeter automorphism of the identity of the Dynkin diagram

Let `h` be one more than the height of the highest root. The automorphism that multiplies the root
space of `β` by `exp (2 π i ht β / h)` and fixes the Cartan subalgebra is a Coxeter automorphism
with Coxeter number `h`, and its simple weights are the simple roots and minus the highest root.

## Main results

* `FurtherNotions.isCoxeterAutomorphism_of_heightPart`: the Coxeter automorphism.
* `FurtherNotions.simpleWeights_eq_range`: its simple weights.
-/

noncomputable section

open Module LieModule LieAlgebra LieAlgebra.IsKilling LieAlgebra.BelavinDrinfeld
open FurtherTheorems.TwistedTrigonometric

namespace FurtherNotions

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {θ : H.root}
  (hθ : ∀ β : H.root, b.height β ≤ b.height θ)

/-- The automorphism that scales the parts of the grading by heights. -/
theorem exists_lieEquiv_heightPart (b : (rootSystem H).Base) (θ : H.root) :
    ∃ C : g ≃ₗ⁅ℂ⁆ g, ∀ (n : ℤ) (x : g), x ∈ heightPart b (extendedPeriod b θ) n →
      C x = Complex.exp (2 * Real.pi * Complex.I * n / extendedPeriod b θ) • x := by
  obtain ⟨a, ha⟩ := exists_expAdjoint_heightPart b θ
  obtain ⟨φ, hφ, -⟩ := exists_expAdjoint_path a
  refine ⟨φ (2 * Real.pi * Complex.I), fun n x hx ↦ ?_⟩
  have h := ha _ Complex.exp_two_pi_mul_I n x hx
  rw [← hφ, loopExp] at h
  rw [show (φ (2 * Real.pi * Complex.I)) x = _ from h]
  ring_nf

include hθ

/-- The root space of a label has degree one. -/
theorem rootSpace_labelIndex_le (o : Option b.support) {x : g}
    (hx : x ∈ rootSpace H (labelIndex b θ o).1) : x ∈ heightPart b (extendedPeriod b θ) 1 := by
  classical
  refine rootSpace_labelSum_le_heightPart hθ (c := Pi.single o 1) (by simp) ?_
  have h : labelSum b θ (Pi.single o 1) = (rootSystem H).root (labelIndex b θ o) := by
    rw [root_labelIndex (hθ := hθ), labelSum_def (hθ := hθ)]
    simp [Pi.single_apply]
  rw [h]
  exact hx

omit hθ in
/-- A subalgebra that contains every root space is everything. -/
theorem eq_top_of_rootSpace_le (K : LieSubalgebra ℂ g)
    (hK : ∀ β : H.root, ∀ x ∈ rootSpace H β.1, x ∈ K) : K = ⊤ := by
  have hroot : ∀ α : Weight ℂ H g, α.IsNonZero → ∀ x ∈ rootSpace H α, x ∈ K := fun α hα ↦
    hK ⟨α, by simpa [LieSubalgebra.root] using hα⟩
  have hH : H.toSubmodule ≤ K.toSubmodule := by
    intro x hx
    have h : (⟨x, hx⟩ : H) ∈ ⨆ α : Weight ℂ H g, ⨆ _ : α.IsNonZero, corootSpace α := by
      rw [biSup_corootSpace_eq_top]; trivial
    have hle : (⨆ α : Weight ℂ H g, ⨆ _ : α.IsNonZero, corootSpace α).toSubmodule ≤
        K.toSubmodule.comap H.toSubmodule.subtype := by
      simp only [LieSubmodule.iSup_toSubmodule]
      refine iSup₂_le fun α hα y hy ↦ ?_
      have hy' := (mem_corootSpace (α := (α : H → ℂ))).1 hy
      refine (Submodule.span_le.2 ?_ : _ ≤ K.toSubmodule) hy'
      rintro _ ⟨u, hu, v, hv, rfl⟩
      exact K.lie_mem (hroot α hα u hu) (hroot (-α) hα.neg v (by simpa using hv))
    exact hle h
  refine eq_top_iff.2 fun x _ ↦ ?_
  have hx : x ∈ (⨆ α : Weight ℂ H g, genWeightSpace g α).toSubmodule := by
    rw [iSup_genWeightSpace_eq_top']; trivial
  rw [LieSubmodule.iSup_toSubmodule] at hx
  refine (iSup_le fun α ↦ ?_ : _ ≤ K.toSubmodule) hx
  by_cases hα : α.IsNonZero
  · exact fun y hy ↦ hroot α hα y hy
  · intro y hy
    have h0 : (α : H → ℂ) = 0 := not_not.1 hα
    have hy0 : y ∈ rootSpace H (0 : H → ℂ) := h0 ▸ hy
    rw [rootSpace_zero_eq] at hy0
    exact hH hy0

/-- The part of degree one generates the Lie algebra. -/
theorem lieSpan_heightPart_one :
    LieSubalgebra.lieSpan ℂ g (heightPart b (extendedPeriod b θ) 1 : Set g) = ⊤ := by
  classical
  set K := LieSubalgebra.lieSpan ℂ g (heightPart b (extendedPeriod b θ) 1 : Set g) with hK
  have hlabel : ∀ o : Option b.support, ∀ x ∈ rootSpace H (labelIndex b θ o).1, x ∈ K :=
    fun o x hx ↦ LieSubalgebra.subset_lieSpan (rootSpace_labelIndex_le hθ o hx)
  refine eq_top_of_rootSpace_le (H := H) K fun β ↦ ?_
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b.height β + startLevel b β * (b.height θ + 1) ≤ m :=
    ⟨_, Int.self_le_toNat _⟩
  induction m generalizing β with
  | zero =>
    obtain ⟨c, hnone, hc, hsum⟩ := exists_labelCoeff (b := b) (θ := θ) β (startLevel b β)
    have := (startLevel_le_iff hθ hc).1.mp hnone.ge
    rw [hsum] at this
    exact absurd hm (by push_cast; omega)
  | succ m ih =>
    intro x hx
    by_cases hlab : ∃ o, β = labelIndex b θ o
    · obtain ⟨o, rfl⟩ := hlab
      exact hlabel o x hx
    push Not at hlab
    obtain ⟨γ, l, hsum, hlev⟩ := exists_level_decomposition hθ hlab
    obtain ⟨y, hy, z, hz, hyz⟩ := exists_lie_ne_zero_of_add (H.isNonZero_coe_root γ)
      (β := (labelIndex b θ l).1) (γ := β.1) (funext fun k ↦ LinearMap.congr_fun hsum k)
    have hlabel1 : b.height (labelIndex b θ l) +
        startLevel b (labelIndex b θ l) * (b.height θ + 1) = 1 := by
      have h : labelSum b θ (Pi.single l 1) = (rootSystem H).root (labelIndex b θ l) := by
        rw [root_labelIndex (hθ := hθ), labelSum_def (hθ := hθ)]
        simp [Pi.single_apply]
      have h1 := (coord_root (N := 0) (deg := 0) hθ h).1
      rw [← (startLevel_labelIndex (N := 0) (deg := 0) hθ l).1] at h1
      simpa using h1.symm
    have hheight : b.height β = b.height γ + b.height (labelIndex b θ l) := b.height_add hsum
    have hyK : y ∈ K := ih γ (by
      rw [hheight, hlev] at hm
      push_cast at hm
      linarith [hm, hlabel1]) y hy
    obtain ⟨t, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root β)
      (x := ⁅y, z⁆) (by
        rw [show (β.1 : H → ℂ) = γ.1 + (labelIndex b θ l).1 from
          funext fun k ↦ LinearMap.congr_fun hsum k]
        exact lie_mem_genWeightSpace_of_mem_genWeightSpace hy hz) hyz hx
    exact K.smul_mem _ (K.lie_mem hyK (hlabel l z hz))

/-- The eigenvectors of an automorphism that scales the parts of the grading by heights. -/
theorem mem_heightPart_iff {C : g ≃ₗ⁅ℂ⁆ g}
    (hC : ∀ (n : ℤ) (x : g), x ∈ heightPart b (extendedPeriod b θ) n →
      C x = Complex.exp (2 * Real.pi * Complex.I * n / extendedPeriod b θ) • x) (n : ℤ) (x : g) :
    x ∈ heightPart b (extendedPeriod b θ) n ↔
      C x = Complex.exp (2 * Real.pi * Complex.I * n / extendedPeriod b θ) • x := by
  refine ⟨hC n x, fun h ↦ ?_⟩
  have hB := IsKilling.killingForm_nondegenerate ℂ g
  have hV := isPeriodicGrading_heightPart (B := killingForm ℂ g) hθ
    (LieModule.traceForm_lieInvariant ℂ g g)
  set N := extendedPeriod b θ
  set V := heightPart b N
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hV.ne_zero
  have key : ∀ k : ℤ, gradingProj N V k (C x) =
      Complex.exp (2 * Real.pi * Complex.I * k / N) • gradingProj N V k x := by
    intro k
    have := hV.hom_ext (f := gradingProj N V k ∘ₗ (C : g →ₗ[ℂ] g))
      (f' := Complex.exp (2 * Real.pi * Complex.I * k / N) • gradingProj N V k) fun m y hy ↦ by
        change gradingProj N V k (C y) = Complex.exp _ • gradingProj N V k y
        rw [hC m y hy, map_smul, hV.gradingProj_apply hB hy]
        split_ifs with hd
        · obtain ⟨q, hq⟩ := hd
          congr 1
          rw [Complex.exp_eq_exp_iff_exists_int]
          refine ⟨q, ?_⟩
          rw [show m = k + N * q by linarith]
          push_cast
          field_simp
        · simp
    exact LinearMap.congr_fun this x
  have hzero : ∀ k : ℤ, ¬(N : ℤ) ∣ k - n → gradingProj N V k x = 0 := by
    intro k hk
    have h1 := key k
    rw [h, map_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at h1
    refine h1.resolve_left fun he ↦ hk ?_
    rw [Complex.exp_eq_exp_iff_exists_int] at he
    obtain ⟨q, hq⟩ := he
    have hpi := Complex.two_pi_I_ne_zero
    refine ⟨-q, ?_⟩
    have h2 : (n : ℂ) = k + N * q := by
      field_simp at hq
      linear_combination hq
    have h3 : n = k + N * q := by exact_mod_cast h2
    rw [h3]
    ring
  have hx : gradingProj N V n x = x := by
    have hsum := LinearMap.congr_fun (hV.sum_gradingProj hB) x
    rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem (n % N).toNat] at hsum
    · rwa [hV.gradingProj_eq_of_dvd hB (m := ((n % N).toNat : ℤ)) (n := n) ?_] at hsum
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hV.ne_zero))]
      exact ⟨-(n / N), by rw [Int.emod_def]; ring⟩
    · have h0 : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero hV.ne_zero
      have := Int.emod_lt_of_pos n h0
      rw [Finset.mem_range]
      omega
    · intro j hj hne
      refine hzero j fun hd ↦ hne ?_
      have h1 : (j : ℤ) % N = n % N :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd hd)
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg j) (by exact_mod_cast Finset.mem_range.1 hj)] at h1
      omega
  exact hx ▸ gradingProj_mem N V n x

variable {C : g ≃ₗ⁅ℂ⁆ g} (hC : ∀ (n : ℤ) (x : g), x ∈ heightPart b (extendedPeriod b θ) n →
  C x = Complex.exp (2 * Real.pi * Complex.I * n / extendedPeriod b θ) • x)
include hC

/-- Such an automorphism is a Coxeter automorphism. -/
theorem isCoxeterAutomorphism_of_heightPart :
    IsCoxeterAutomorphism C (extendedPeriod b θ) H where
  ne_zero := Nat.succ_ne_zero _
  mem_iff x := by
    rw [← LieSubalgebra.mem_toSubmodule, ← heightPart_zero hθ, mem_heightPart_iff hθ hC]
    simp
  lie_eq_zero x hx y hy := congrArg Subtype.val (trivial_lie_zero H H ⟨x, hx⟩ ⟨y, hy⟩)
  lieSpan_eq_top := by
    rw [← lieSpan_heightPart_one hθ (b := b)]
    congr 1
    ext x
    rw [SetLike.mem_coe, mem_heightPart_iff hθ hC]
    simp

/-- The vectors of degree and weight are the vectors of a part of the grading and a weight. -/
theorem mem_coxeterWeightSpace_iff (j : ℤ) (γ : Dual ℂ H) (x : g) :
    x ∈ coxeterWeightSpace C (extendedPeriod b θ) H j γ ↔
      x ∈ heightPart b (extendedPeriod b θ) j ∧ x ∈ rootSpace H γ := by
  rw [coxeterWeightSpace, Submodule.mem_inf, mem_heightPart_iff hθ hC, End.mem_eigenspace_iff,
    Submodule.mem_iInf]
  refine and_congr Iff.rfl ⟨fun h ↦ weightSpace_le_genWeightSpace g γ <|
    (mem_weightSpace ..).2 fun a ↦ End.mem_eigenspace_iff.1 (h a), fun h a ↦ ?_⟩
  exact End.mem_eigenspace_iff.2 (lie_eq_smul_of_mem_rootSpace h a)

/-- Its simple weights are the simple roots and minus the highest root. -/
theorem simpleWeights_eq_range :
    simpleWeights (isCoxeterAutomorphism_of_heightPart hθ hC) =
      Set.range (extendedSimpleRoot b θ hθ) := by
  classical
  have hB := IsKilling.killingForm_nondegenerate ℂ g
  have hV := isPeriodicGrading_heightPart (B := killingForm ℂ g) hθ
    (LieModule.traceForm_lieInvariant ℂ g g)
  ext γ
  constructor
  · intro hγ
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hγ
    obtain ⟨h1, h2⟩ := (mem_coxeterWeightSpace_iff hθ hC 1 γ x).1 hx
    have hdvd : ∀ m : ℤ, x ∈ heightPart b (extendedPeriod b θ) m →
        (extendedPeriod b θ : ℤ) ∣ m - 1 := fun m hm ↦ by
      by_contra hd
      have h3 := hV.gradingProj_apply hB (n := 1) hm
      rw [if_neg hd, hV.gradingProj_apply_self hB h1] at h3
      exact hx0 h3
    have hN : (extendedPeriod b θ : ℤ) = b.height θ + 1 := extendedPeriod_cast hθ
    have hpos := one_le_height_highest hθ
    have hγ0 : γ ≠ 0 := by
      rintro rfl
      have h3 : x ∈ rootSpace H (0 : H → ℂ) := h2
      rw [rootSpace_zero_eq] at h3
      have h4 := hdvd 0 (mem_heightPart_zero _ h3)
      have h5 := Int.le_of_dvd one_pos ((dvd_neg (α := ℤ)).1 (by simpa using h4))
      omega
    let α : Weight ℂ H g := ⟨γ, fun h ↦ hx0 (by simpa [h] using h2)⟩
    have hα : α.IsNonZero := fun h ↦ hγ0 (LinearMap.ext fun k ↦ congrFun h k)
    let β : H.root := ⟨α, by simpa [LieSubalgebra.root] using hα⟩
    have hβ : (rootSystem H).root β = γ := LinearMap.ext fun k ↦ rfl
    obtain ⟨k, hk⟩ := hdvd (b.height β)
      (mem_heightPart_of_mem_rootSpace _ β (by simp) h2)
    obtain ⟨c, -, hc, hsum⟩ := exists_labelCoeff (b := b) (θ := θ) β (-k)
    have hsum1 : ∑ o, c o = 1 := by rw [hsum, ← hN]; linarith
    have hcx : x ∈ rootSpace H (labelSum b θ c : H → ℂ) := by rw [hc, hβ]; exact h2
    have hnn := labelCoeff_nonneg hθ hcx hx0 (by omega)
    obtain ⟨o, -, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum1 ▸ one_ne_zero)
    have hsplit := Finset.add_sum_erase Finset.univ c (Finset.mem_univ o)
    have hrest : ∑ i ∈ Finset.univ.erase o, c i = 0 := by
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ.erase o) ↦ hnn i
      have := hnn o
      omega
    have hc1 : c = Pi.single o 1 := by
      funext i
      by_cases hi : i = o
      · subst hi
        rw [Pi.single_eq_same]
        omega
      · rw [Pi.single_eq_of_ne hi]
        exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).1 hrest i (by simp [hi])
    refine ⟨o, ?_⟩
    rw [← hβ, ← hc, hc1, labelSum_def (hθ := hθ)]
    simp [Pi.single_apply]
  · rintro ⟨o, rfl⟩
    obtain ⟨x, hx, hx0⟩ := (labelIndex b θ o).1.exists_ne_zero
    refine fun hbot ↦ hx0 ((Submodule.mem_bot ℂ).1 (hbot ▸ ?_))
    refine (mem_coxeterWeightSpace_iff hθ hC 1 _ x).2 ⟨rootSpace_labelIndex_le hθ o hx, ?_⟩
    rw [← root_labelIndex (hθ := hθ)]
    exact hx

end FurtherNotions
