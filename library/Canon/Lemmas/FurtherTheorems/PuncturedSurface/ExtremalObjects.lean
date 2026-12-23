/-
Objects with a vector of given extremal degree.
-/
import Canon.Lemmas.FloerLinks.Webster.IntegralWeylModule
import Canon.Lemmas.FloerLinks.Webster.WeightBasis
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.ExtremalBraiding

/-!
# Objects with a vector of given extremal degree

The Weyl module of a dominant weight `x` has a vector of degree `x` and no higher degrees; its dual
has one of degree `-x` and no lower degrees.

* `FurtherTheorems.PuncturedSurface.exists_isTop`, `FurtherTheorems.PuncturedSurface.exists_isBottom`.
-/

open QuantumGroup ChainFactorization FloerLinks.Webster

noncomputable section

namespace FurtherTheorems.PuncturedSurface

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- A vector of degree `x` that is not zero has a linear form of degree `x` with value `1`. -/
theorem exists_form_eq_one {V : FreeLusztigRep G ℂ q} {x : Λ} {v : V.obj.V}
    (hv : v ∈ V.obj.weight x) (h0 : v ≠ 0) :
    ∃ φ : Module.Dual ℂ V.obj.V, (∀ w ≠ x, ∀ u ∈ V.obj.weight w, φ u = 0) ∧ φ v = 1 := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual ℂ V.obj.V, ψ v ≠ 0 := by
    by_contra! h
    exact h0 ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 h)
  refine ⟨(ψ v)⁻¹ • (ψ ∘ₗ V.obj.proj x), fun w hw u hu => ?_, ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.comp_apply, V.obj.proj_of_mem_of_ne hu hw, map_zero,
      smul_zero]
  · rw [LinearMap.smul_apply, LinearMap.comp_apply, V.obj.proj_of_mem hv, smul_eq_mul,
      inv_mul_cancel₀ hψ]

variable (G q) in
/-- A dominant weight is the highest degree of an object. -/
theorem exists_isTop {x : Λ} (hx : ∀ i, 0 ≤ G.coroot i x) :
    ∃ (V : FreeLusztigRep G ℂ q) (v : V.obj.V), IsTop V x ∧ v ∈ V.obj.weight x ∧ v ≠ 0 := by
  classical
  obtain ⟨w, hw⟩ := G.isFiniteType.exists_isLongestWord
  let n : I → ℕ := fun i => (G.coroot i x).toNat
  have hn : ∀ i, G.coroot i x = n i := fun i => (Int.toNat_of_nonneg (hx i)).symm
  obtain ⟨N, e, deg, top, low, he, hspan, htop, -⟩ :=
    exists_weightBasis G.cartan n G.isFiniteType hw
  have hvec :
      specVec G n e ℂ q (IntegrableModule.RootForm.vector G.cartan n) = Pi.single top 1 := by
    rw [← htop]
    exact specVec_basis G n e _ q top
  refine ⟨⟨weylModule G n x hn e deg he hspan ℂ q,
      inferInstanceAs (Module.Finite ℂ (Fin N → ℂ)), inferInstanceAs (Module.Free ℂ (Fin N → ℂ))⟩,
    specVec G n e ℂ q (IntegrableModule.RootForm.vector G.cartan n), fun ν h0 hν => ?_, ?_,
    fun h => ?_⟩
  · refine (Submodule.eq_bot_iff _).2 fun v hv => funext fun s => hv s fun h => hν ?_
    let μ : I →₀ ℤ := (deg s).mapRange Nat.cast Nat.cast_zero
    have hμ : Finsupp.linearCombination ℤ G.root μ = (deg s).sum fun i m => m • G.root i := by
      rw [Finsupp.linearCombination_apply]
      refine (Finsupp.sum_mapRange_index fun i => zero_smul ℤ (G.root i)).trans ?_
      exact Finset.sum_congr rfl fun i _ => natCast_zsmul _ _
    have h1 : Finsupp.linearCombination ℤ G.root (ν + μ) = 0 := by
      rw [basisWeight, ← hμ, sub_eq_iff_eq_add, add_assoc, left_eq_add] at h
      rw [map_add, h]
    have h2 : ν + μ = 0 := G.linearCombination_root_injective (h1.trans (map_zero _).symm)
    have h3 : 0 ≤ μ := fun i => Int.natCast_nonneg _
    exact le_antisymm (by rw [← h2]; exact le_add_of_nonneg_right h3) h0
  · have h := specVec_mem_coordDegree G n x e deg he ℂ q
      (IntegrableModule.vector_mem_weightSpace G.cartan n)
    rwa [Finsupp.sum_zero_index, sub_zero] at h
  · exact one_ne_zero ((Pi.single_eq_same (M := fun _ : Fin N => ℂ) top 1).symm.trans
      (congrFun (hvec.symm.trans h) top))

variable (G q) in
/-- An antidominant weight is the lowest degree of an object. -/
theorem exists_isBottom {x : Λ} (hx : ∀ i, G.coroot i x ≤ 0) :
    ∃ (V : FreeLusztigRep G ℂ q) (v : V.obj.V), IsBottom V x ∧ v ∈ V.obj.weight x ∧ v ≠ 0 := by
  obtain ⟨V, v, hV, hv, h0⟩ := exists_isTop G q (x := -x) fun i => by
    rw [map_neg]
    exact neg_nonneg.2 (hx i)
  obtain ⟨φ, hφ, h1⟩ := exists_form_eq_one hv h0
  have : Module.Finite ℂ V.obj.V := V.property.1
  refine ⟨⟨V.obj.dual, Module.dual_finite, Module.dual_free⟩, φ, fun ν hν0 hν => ?_, hφ,
    fun h => ?_⟩
  · refine (Submodule.eq_bot_iff (V.obj.dualWeight _)).2 fun f hf =>
      V.obj.linearMap_ext fun y u hu => ?_
    by_cases hy : y = -(x - Finsupp.linearCombination ℤ G.root ν)
    · rw [hy, neg_sub, sub_eq_neg_add, hV ν hν0 hν, Submodule.mem_bot] at hu
      rw [hu, map_zero, map_zero]
    · exact hf y hy u hu
  · rw [h] at h1
    exact zero_ne_one h1

end FurtherTheorems.PuncturedSurface

end
