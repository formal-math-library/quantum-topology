import Canon.Lemmas.Lie.TwistedRMatrix.CoxeterTriple
import Canon.LinearAlgebra.RootSystem.GeneralizedCartan

/-!
# The affine diagram of a Coxeter automorphism

The simple weights of a Coxeter automorphism of a simple Lie algebra, twisted or not, are the simple
roots of an affine root system: their weight spaces are lines, their Cartan matrix is an
indecomposable generalised Cartan matrix, there is one linear relation among them up to scalars,
with positive coefficients, and every weight of positive degree is a sum of simple ones.

## Main results

* `FurtherNotions.IsCoxeterAutomorphism.exists_cartanMatrix`: the Cartan matrix of the simple weights.
* `FurtherNotions.IsCoxeterAutomorphism.exists_marks`: their linear relations.
* `FurtherNotions.IsCoxeterAutomorphism.existsUnique_sum_eq`: the weights of positive degree.
* `FurtherNotions.IsCoxeterAutomorphism.card_simpleWeights`: the number of simple weights.
-/

noncomputable section

open Module LieAlgebra

namespace FurtherNotions.IsCoxeterAutomorphism

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {C : g ≃ₗ⁅ℂ⁆ g} {h : ℕ} {H : LieSubalgebra ℂ g} (hC : IsCoxeterAutomorphism C h H)

/-- The vectors of degree one of a simple weight are a line. -/
theorem finrank_coxeterWeightSpace (γ : simpleWeights hC) :
    finrank ℂ (coxeterWeightSpace C h H 1 (γ : Dual ℂ H)) = 1 := by
  obtain ⟨t, ht, hlab⟩ := hC.exists_labelling
  have hV := hC.isPrincipalGrading
  have hw := hlab.isLoopWeight γ
  obtain ⟨v, hv, hv0⟩ := hw.exists_mem
  rw [coxeterWeightSpace_eq (ht γ)]
  refine (finrank_eq_one_iff_of_nonzero' (⟨v, hv⟩ : loopWeight (coxeterDegree C h) H (t γ) 1)
    fun e ↦ hv0 (congrArg Subtype.val e)).2 fun u ↦ ?_
  obtain ⟨c, hc⟩ := hV.exists_eq_smul hw.1 (hV.ne_zero_of_isLoopWeight_one hw) hv hv0 u.2
  exact ⟨c, Subtype.ext hc.symm⟩

/-- The simple weights span the dual of the fixed subalgebra. -/
theorem span_simpleWeights : Submodule.span ℂ (simpleWeights hC) = ⊤ := by
  obtain ⟨t, ht, hlab⟩ := hC.exists_labelling
  have hV := hC.isPrincipalGrading
  have h0 : (Submodule.span ℂ (simpleWeights hC)).dualCoannihilator = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx ↦ Subtype.ext ?_
    rw [Submodule.mem_dualCoannihilator] at hx
    refine eq_zero_of_lieSpan_eq_top hV.lieSpan_one fun e he ↦
      hV.induction_one hlab (p := fun e ↦ ⁅e, (x : g)⁆ = 0) (by simp)
        (fun u v hu hv ↦ by rw [add_lie, hu, hv, add_zero]) (fun δ v hv ↦ ?_) he
    rw [← lie_skew, (mem_loopWeight.1 hv).2 x x.2, ht δ x, hx _ (Submodule.subset_span δ.2),
      zero_smul, neg_zero]
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (simpleWeights hC)),
    h0, Submodule.dualAnnihilator_bot]

/-- **The linear relations of the simple weights** are the multiples of one, whose coefficients are
positive integers with the sum `h`. -/
theorem exists_marks [Fintype (simpleWeights hC)] : ∃ a : simpleWeights hC → ℕ,
    (∀ γ, 0 < a γ) ∧ ∑ γ, a γ = h ∧ ∀ c : simpleWeights hC → ℂ,
      ∑ γ, c γ • (γ : Dual ℂ H) = 0 ↔ ∃ z : ℂ, ∀ γ, c γ = z * a γ := by
  obtain ⟨t, ht, hlab⟩ := hC.exists_labelling
  have hV := hC.isPrincipalGrading
  have htH := fun γ ↦ (hlab.isLoopWeight γ).1
  have key : ∀ c : simpleWeights hC → ℂ,
      ∑ γ, c γ • (γ : Dual ℂ H) = 0 ↔ ∑ γ, c γ • t γ = 0 := fun c ↦ by
    have h1 : ∀ k : H, killingForm ℂ g (∑ γ, c γ • t γ) k = (∑ γ, c γ • (γ : Dual ℂ H)) k := by
      intro k
      simp [map_sum, ht]
    refine ⟨fun h0 ↦ hV.eq_zero_of_forall_killingForm
      (sum_mem fun γ _ ↦ H.smul_mem _ (htH γ)) fun y hy ↦ ?_, fun h0 ↦ LinearMap.ext fun k ↦ ?_⟩
    · rw [h1 ⟨y, hy⟩, h0, LinearMap.zero_apply]
    · rw [← h1, h0, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  obtain ⟨a, ha, ha0, hah⟩ := hV.exists_relation hlab
  have hh : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hC.ne_zero
  have hind := Fintype.linearIndependent_iff.1 ((hV.isObtuseFamily hlab).linearIndependent_pair
    (n := fun _ ↦ 1) (f := (Int.castAddHom ℚ).comp (AddMonoidHom.snd g ℤ)) fun i ↦ by simp)
  refine ⟨a, ha, hah, fun c ↦ (key c).trans ⟨fun h0 ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩⟩
  · refine ⟨(∑ γ, c γ) / h, fun γ ↦ sub_eq_zero.1
      (hind (fun γ ↦ c γ - (∑ γ, c γ) / h * a γ) ?_ γ)⟩
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp [Prod.fst_sum, sub_smul, Finset.sum_sub_distrib, h0, mul_smul, ← Finset.smul_sum,
        Nat.cast_smul_eq_nsmul, ha0]
    · simp [Prod.snd_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hah, hh]
  · simp only [hz, mul_smul, ← Finset.smul_sum, Nat.cast_smul_eq_nsmul, ha0, smul_zero]

/-- **A weight of positive degree is a sum of simple weights** in one way; the degree is their
number. -/
theorem existsUnique_sum_eq [Fintype (simpleWeights hC)] {n : ℕ} (hn : 0 < n) {δ : Dual ℂ H}
    (hδ : coxeterWeightSpace C h H n δ ≠ ⊥) : ∃! c : simpleWeights hC → ℕ,
      ∑ γ, c γ = n ∧ ∑ γ, c γ • (γ : Dual ℂ H) = δ := by
  obtain ⟨t, ht, hlab⟩ := hC.exists_labelling
  have hV := hC.isPrincipalGrading
  obtain ⟨s, hs, hsδ⟩ := hV.exists_killingForm_eq δ
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hδ
  rw [coxeterWeightSpace_eq hsδ] at hv
  obtain ⟨c, hcn, hcs, -⟩ := hV.exists_coeff hlab hs hv hv0 (by exact_mod_cast hn)
  have hcn : ∑ γ, c γ = n := by exact_mod_cast hcn
  have key : ∀ c : simpleWeights hC → ℕ,
      ∑ γ, c γ • (γ : Dual ℂ H) = δ ↔ ∑ γ, c γ • t γ = s := fun c ↦ by
    have h1 : ∀ k : H, killingForm ℂ g (∑ γ, c γ • t γ) k = (∑ γ, c γ • (γ : Dual ℂ H)) k := by
      intro k
      simp [map_sum, ht]
    refine ⟨fun h0 ↦ hV.eq_of_forall_killingForm
      (sum_mem fun γ _ ↦ nsmul_mem (hlab.isLoopWeight γ).1 _) hs fun y hy ↦ ?_,
      fun h0 ↦ LinearMap.ext fun k ↦ ?_⟩
    · rw [h1 ⟨y, hy⟩, h0, hsδ ⟨y, hy⟩]
    · rw [← h1, h0, hsδ]
  exact ⟨c, ⟨hcn, (key c).2 hcs⟩, fun c' hc' ↦ hV.coeff_unique hlab
    (((key c').1 hc'.2).trans hcs.symm) (hc'.1.trans hcn.symm)⟩

/-- There is one simple weight more than the dimension of the fixed subalgebra. -/
theorem card_simpleWeights : Nat.card (simpleWeights hC) = finrank ℂ H + 1 := by
  have := hC.finite_simpleWeights
  have := Fintype.ofFinite (simpleWeights hC)
  obtain ⟨a, ha, -, hrel⟩ := hC.exists_marks
  obtain ⟨γ₀⟩ := hC.nonempty_simpleWeights
  let φ := Fintype.linearCombination ℂ ((↑) : simpleWeights hC → Dual ℂ H)
  have hφ : LinearMap.range φ = ⊤ := by
    rw [Fintype.range_linearCombination, Subtype.range_coe, hC.span_simpleWeights]
  have hker : finrank ℂ (LinearMap.ker φ) = 1 := by
    have hmem : (fun γ ↦ (a γ : ℂ)) ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply, hrel]
      exact ⟨1, fun γ ↦ (one_mul _).symm⟩
    refine (finrank_eq_one_iff_of_nonzero' (⟨_, hmem⟩ : LinearMap.ker φ) fun e ↦ ?_).2 fun c ↦ ?_
    · exact (ha γ₀).ne' (Nat.cast_eq_zero.1 (congrFun (congrArg Subtype.val e) γ₀))
    · obtain ⟨z, hz⟩ := (hrel _).1 ((Fintype.linearCombination_apply ..).symm.trans c.2)
      exact ⟨z, Subtype.ext (funext fun γ ↦ (hz γ).symm)⟩
  have h1 := φ.finrank_range_add_finrank_ker
  rw [hφ, finrank_top, hker, Subspace.dual_finrank_eq, finrank_fintype_fun_eq_card] at h1
  rw [Nat.card_eq_fintype_card, h1]

/-- **The Cartan matrix of the simple weights** is an indecomposable generalised Cartan matrix that
kills a vector with positive coefficients, so it is of affine type. -/
theorem exists_cartanMatrix [Fintype (simpleWeights hC)] {B : LinearMap.BilinForm ℂ g}
    (hB : B.Nondegenerate) (hB_inv : B.lieInvariant g) :
    ∃ A : Matrix (simpleWeights hC) (simpleWeights hC) ℤ, A.IsGeneralizedCartan ∧
      (∀ γ : simpleWeights hC, H.dualForm B (γ : Dual ℂ H) γ ≠ 0) ∧
      (∀ γ δ : simpleWeights hC, 2 * H.dualForm B (δ : Dual ℂ H) γ =
        A γ δ * H.dualForm B (γ : Dual ℂ H) γ) ∧
      (∀ S : Set (simpleWeights hC), S.Nonempty → (∀ γ ∈ S, ∀ δ ∉ S, A γ δ = 0) → S = Set.univ) ∧
      ∃ a : simpleWeights hC → ℤ, (∀ γ, 0 < a γ) ∧ A.mulVec a = 0 := by
  obtain ⟨t, ht, hlab⟩ := hC.exists_labelling
  have hV := hC.isPrincipalGrading
  have hw := hlab.isLoopWeight
  have ht0 := fun γ ↦ hV.ne_zero_of_isLoopWeight_one (hw γ)
  have hn := fun γ ↦ hV.killingForm_self_ne_zero (hw γ) (ht0 γ)
  obtain ⟨c, hc, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hB_inv
  have key := hC.dualForm_eq hB hB_inv (fun γ ↦ (hw γ).1) ht hc hBκ
  choose A hA using fun γ δ ↦ hV.exists_int_killingForm (hw γ) (ht0 γ) (hw δ)
  have hA0 : ∀ γ δ, A γ δ = 0 ↔ killingForm ℂ g (t γ) (t δ) = 0 := fun γ δ ↦ by
    have h1 := hA γ δ
    rw [LieModule.traceForm_comm] at h1
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · rw [h0, Int.cast_zero, zero_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left two_ne_zero
    · rw [h0, mul_zero, eq_comm] at h1
      exact_mod_cast (mul_eq_zero.1 h1).resolve_right (hn γ)
  obtain ⟨a, ha, ha0, -⟩ := hV.exists_relation hlab
  refine ⟨A, ⟨fun γ ↦ ?_, fun γ δ hne ↦ ?_, fun γ δ ↦ ?_⟩, fun γ ↦ ?_, fun γ δ ↦ ?_,
    fun S hS h0 ↦ (hV.isObtuseFamily hlab).eq_univ S hS fun γ hγ δ hδ ↦ (hA0 γ δ).1 (h0 γ hγ δ hδ),
    fun γ ↦ a γ, fun γ ↦ Int.natCast_pos.2 (ha γ), funext fun γ ↦ ?_⟩
  · exact_mod_cast (mul_right_cancel₀ (hn γ) (hA γ γ)).symm
  · obtain ⟨q, hq0, hq⟩ := hV.exists_killingForm_self (hw γ) (ht0 γ)
    obtain ⟨r, hr0, hr⟩ := hV.exists_rat_nonpos (hw δ) (hw γ) fun e ↦ hne (hlab.injective e.symm)
    have h1 : 2 * r = A γ δ * q := by
      have h2 := hA γ δ
      rw [hq, hr] at h2
      exact_mod_cast h2
    by_contra h2
    have h3 : (0 : ℚ) < A γ δ := by exact_mod_cast not_le.1 h2
    nlinarith [mul_pos h3 hq0]
  · rw [hA0, hA0, LieModule.traceForm_comm]
  · rw [key]
    exact mul_ne_zero (inv_ne_zero hc) (hn γ)
  · rw [key, key, mul_left_comm, hA, mul_left_comm]
  · have h1 : ((∑ δ, A γ δ * a δ : ℤ) : ℂ) * killingForm ℂ g (t γ) (t γ) = 0 := by
      rw [Int.cast_sum, Finset.sum_mul]
      have h2 : ∀ δ, ((A γ δ * (a δ : ℤ) : ℤ) : ℂ) * killingForm ℂ g (t γ) (t γ) =
          2 * killingForm ℂ g (a δ • t δ) (t γ) := fun δ ↦ by
        rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, mul_left_comm, hA]
        push_cast
        ring
      simp only [h2]
      rw [← Finset.mul_sum, ← LinearMap.sum_apply, ← map_sum, ha0, map_zero, LinearMap.zero_apply,
        mul_zero]
    exact_mod_cast (mul_eq_zero.1 h1).resolve_right (hn γ)

end FurtherNotions.IsCoxeterAutomorphism
