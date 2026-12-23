/-
The coefficients of lowest weight as functions on a reductive group.
-/
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.LowestCoefficient
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.Minors
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.WeightVectors

/-!
# Coefficients of lowest weight as functions

A function on `G` is a coefficient of lowest weight `x` exactly when it is `1` at the identity, of
weight `x` for the translations on both sides, and killed by the translations `f_i` on the right.

## Main results

* `FurtherTheorems.PuncturedSurface.isLowestCoefficient_iff`: this description.
* `FurtherTheorems.PuncturedSurface.IsLowestCoefficient.mul`: products.
* `FurtherTheorems.PuncturedSurface.IsLowestCoefficient.unique`: uniqueness.
-/

noncomputable section

-- the module structures of `O(G)` agree only after unfolding its ring structure
set_option backward.isDefEq.respectTransparency false

open TensorProduct QuantumGroup QuantumGroup.ReductiveDatum
  QuantumGroup.ReductiveDatum.envelopingAlgebra ChainFactorization ShortProofs.GoodLocus

namespace FurtherTheorems.PuncturedSurface

section Sub

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The action on a stable subspace. -/
def restrictRep (ρ : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ V) {N : Submodule ℂ V}
    (hN : ∀ a, ∀ u ∈ N, ρ a u ∈ N) : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ N where
  toFun a := (ρ a).restrict (hN a)
  map_one' := LinearMap.ext fun u => Subtype.ext (by simp)
  map_mul' a b := LinearMap.ext fun u => Subtype.ext (by simp)
  map_zero' := LinearMap.ext fun u => Subtype.ext (by simp)
  map_add' a b := LinearMap.ext fun u => Subtype.ext (by simp)
  commutes' c := LinearMap.ext fun u => Subtype.ext (by simp)

/-- The restricted action is that of the whole representation. -/
theorem coe_restrictRep {ρ : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ V} {N : Submodule ℂ V}
    (hN : ∀ a, ∀ u ∈ N, ρ a u ∈ N) (a : G.envelopingAlgebra ℂ) (u : N) :
    (restrictRep ρ hN a u : V) = ρ a u :=
  rfl

/-- The weights of a subrepresentation are those of the whole. -/
theorem mem_weightSpace_restrictRep {ρ : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ V}
    {N : Submodule ℂ V} (hN : ∀ a, ∀ u ∈ N, ρ a u ∈ N) {x : Λ} {u : N} :
    u ∈ weightSpace G ℂ (restrictRep ρ hN) x ↔ (u : V) ∈ weightSpace G ℂ ρ x := by
  simp only [mem_weightSpace, ← coe_restrictRep hN, Subtype.ext_iff, Submodule.coe_smul]

/-- A subrepresentation of a sum of weight spaces is one. -/
theorem iSup_weightSpace_restrictRep {ρ : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ V}
    (htop : ⨆ x : Λ, weightSpace G ℂ ρ x = ⊤) {N : Submodule ℂ V} (hN : ∀ a, ∀ u ∈ N, ρ a u ∈ N) :
    ⨆ x : Λ, weightSpace G ℂ (restrictRep ρ hN) x = ⊤ := by
  refine Submodule.map_injective_of_injective N.injective_subtype ?_
  rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
  refine le_antisymm (iSup_le fun x => Submodule.map_subtype_le N _) ?_
  refine (le_iSup_inf_weightSpace ρ htop N fun μ u hu => hN _ u hu).trans
    (iSup_mono fun x u hu => ?_)
  exact ⟨⟨u, hu.1⟩, (mem_weightSpace_restrictRep hN).2 hu.2, rfl⟩

end Sub

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

/-- A function of different weights for the translations on the two sides vanishes at `1`. -/
theorem functional_one_eq_zero {x y : Λ} (hne : y ≠ x) {u : ClassicalFunctions G}
    (hl : ∀ μ : Λ →+ ℤ, regularCoeff (evalAt G (ι G ℂ (lieAlgebra.h G ℂ μ))) u = (μ x : ℂ) • u)
    (hu : u ∈ weightSpace G ℂ (translate G) y) : functional G u 1 = 0 := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Λ →+ ℤ, μ (y - x) ≠ 0 := by
    obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_ne_zero ℤ (sub_ne_zero.2 hne)
    exact ⟨μ.toAddMonoidHom, hμ⟩
  have h1 := congrArg (functional G · 1) (hl μ)
  have h2 := congrArg (functional G · 1) (mem_weightSpace.1 hu μ)
  simp only [functional_regularCoeff, evalAt_apply, functional_translate, one_mul, mul_one,
    map_smul, LinearMap.smul_apply] at h1 h2
  rw [h1, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at h2
  refine h2.resolve_left fun h => hμ ?_
  rw [map_sub, ← neg_sub, Int.cast_injective (sub_eq_zero.1 h), sub_self, neg_zero]

/-- **The coefficients of lowest weight as functions.** -/
theorem isLowestCoefficient_iff {x : Λ} {c : ClassicalFunctions G} :
    IsLowestCoefficient x c ↔ functional G c 1 = 1 ∧ c ∈ weightSpace G ℂ (translate G) x ∧
      (∀ i, translate G (ι G ℂ (lieAlgebra.f G ℂ i)) c = 0) ∧
      ∀ μ : Λ →+ ℤ, regularCoeff (evalAt G (ι G ℂ (lieAlgebra.h G ℂ μ))) c = (μ x : ℂ) • c := by
  constructor
  · rintro ⟨V, hV, v, φ, hv, h1, hφ, hbot, rfl⟩
    have hc : ∀ a, functional G (ClassicalFunctions.coeff V v φ) a = φ (V.ρ a v) := fun a => rfl
    refine ⟨?_, mem_weightSpace.2 fun μ => functional_injective G (LinearMap.ext fun b => ?_),
      fun i => functional_injective G (LinearMap.ext fun b => ?_),
      fun μ => functional_injective G (LinearMap.ext fun b => ?_)⟩
    · rw [hc, map_one, Module.End.one_apply, h1]
    · rw [functional_translate, map_smul, LinearMap.smul_apply, hc, hc, map_mul,
        Module.End.mul_apply, mem_weightSpace.1 hv μ, map_smul, map_smul]
    · have h := ι_f_mem_weightSpace V.ρ i hv
      have hν := hbot (Finsupp.single i 1) (Finsupp.single_nonneg.2 zero_le_one)
        (Finsupp.single_ne_zero.2 one_ne_zero)
      rw [Finsupp.linearCombination_single, one_smul] at hν
      rw [hν, Submodule.mem_bot] at h
      rw [functional_translate, hc, map_mul, Module.End.mul_apply, h, map_zero, map_zero, map_zero,
        LinearMap.zero_apply]
    · rw [functional_regularCoeff, evalAt_apply, functional_translate, map_smul,
        LinearMap.smul_apply, hc, hc, map_mul, Module.End.mul_apply]
      exact LinearMap.congr_fun (comp_h_eq_smul V.iSup_weightSpace hφ μ) _
  · rintro ⟨h1, hx, hf, hl⟩
    obtain ⟨h, hh⟩ := exists_height G
    obtain ⟨W, hcW, hW, hWs⟩ := (RightComodule.self ℂ (ClassicalFunctions G)).exists_finite_stable c
    let N : Submodule ℂ (ClassicalFunctions G) :=
      LinearMap.range (LinearMap.applyₗ (R := ℂ) c ∘ₗ (translate G).toLinearMap)
    have hN : ∀ a, ∀ u ∈ N, translate G a u ∈ N := by
      rintro a _ ⟨b, rfl⟩
      exact ⟨a * b, by simp⟩
    have hNW : N ≤ W := by
      rintro _ ⟨b, rfl⟩
      exact (isStable_iff_forall_translate G W).1 hWs b c hcW
    have hfin : Module.Finite ℂ N := Submodule.finiteDimensional_of_le hNW
    have hcN : c ∈ N := ⟨1, by simp⟩
    let V : ClassicalRep G ℂ :=
      { V := N
        ρ := restrictRep (translate G) hN
        locallyFinite := fun _ =>
          ⟨⊤, Submodule.mem_top, inferInstance, fun _ _ _ => Submodule.mem_top⟩
        iSup_weightSpace := iSup_weightSpace_restrictRep (iSup_weightSpace_translate G) hN }
    refine ⟨V, hfin, (⟨c, hcN⟩ : N), evalAt G 1 ∘ₗ N.subtype, ?_, h1, ?_, ?_, ?_⟩
    · exact (mem_weightSpace_restrictRep hN).2 hx
    · rintro y hy ⟨_, b, rfl⟩ hu
      refine functional_one_eq_zero hy (fun μ => ?_) ((mem_weightSpace_restrictRep hN).1 hu)
      exact (translate_regularCoeff _ c b).symm.trans (by rw [hl μ, map_smul]; rfl)
    · intro ν hν hν0
      refine (Submodule.eq_bot_iff _).2 ?_
      rintro ⟨_, b, rfl⟩ hu
      have hpos := height_pos hh hν hν0
      exact Subtype.ext (eq_zero_of_mem_sup_above hx ((mem_weightSpace_restrictRep hN).1 hu)
        (fun h' => by rw [sub_eq_self.1 h', map_zero] at hpos; exact hpos.false)
        (by rw [map_sub]; omega) (apply_mem_of_lowest hh hx hf b))
    · refine functional_injective G (LinearMap.ext fun a => ?_)
      change functional G c a = functional G (translate G a c) 1
      rw [functional_translate, one_mul]

/-- The products of coefficients of lowest weight. -/
theorem IsLowestCoefficient.mul {x y : Λ} {c d : ClassicalFunctions G}
    (hc : IsLowestCoefficient x c) (hd : IsLowestCoefficient y d) :
    IsLowestCoefficient (x + y) (c * d) := by
  obtain ⟨hc1, hcx, hcf, hcl⟩ := isLowestCoefficient_iff.1 hc
  obtain ⟨hd1, hdx, hdf, hdl⟩ := isLowestCoefficient_iff.1 hd
  refine isLowestCoefficient_iff.2 ⟨?_, mul_mem_weightSpace hcx hdx, fun i => ?_, fun μ => ?_⟩
  · rw [functional_mul, Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
      LinearMap.mul'_apply, hc1, hd1, one_mul]
  · refine ((rightDerivation (lieAlgebra.f G ℂ i)).leibniz c d).trans ?_
    change c • translate G (ι G ℂ (lieAlgebra.f G ℂ i)) d +
      d • translate G (ι G ℂ (lieAlgebra.f G ℂ i)) c = 0
    rw [hcf, hdf, smul_zero, smul_zero, add_zero]
  · refine ((leftDerivation (lieAlgebra.h G ℂ μ)).leibniz c d).trans ?_
    change c • regularCoeff (evalAt G (ι G ℂ (lieAlgebra.h G ℂ μ))) d +
      d • regularCoeff (evalAt G (ι G ℂ (lieAlgebra.h G ℂ μ))) c = _
    rw [hcl, hdl, smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_smul_comm, mul_comm d, ← add_smul,
      map_add, Int.cast_add, add_comm]

/-- A coefficient of lowest weight is determined by its weight. -/
theorem IsLowestCoefficient.unique {x : Λ} {c d : ClassicalFunctions G}
    (hc : IsLowestCoefficient x c) (hd : IsLowestCoefficient x d) : c = d := by
  obtain ⟨hc1, hcx, hcf, hcl⟩ := isLowestCoefficient_iff.1 hc
  obtain ⟨hd1, hdx, hdf, hdl⟩ := isLowestCoefficient_iff.1 hd
  obtain ⟨h, hh⟩ := exists_height G
  have hb : c - d ∈ weightSpace G ℂ (translate G) x := sub_mem hcx hdx
  have hb1 : functional G (c - d) 1 = 0 := by
    rw [map_sub, LinearMap.sub_apply, hc1, hd1, sub_self]
  let N : Submodule ℂ (ClassicalFunctions G) :=
    LinearMap.range (LinearMap.applyₗ (R := ℂ) (c - d) ∘ₗ (translate G).toLinearMap)
  have hN : ∀ μ, ∀ u ∈ N, translate G (ι G ℂ (lieAlgebra.h G ℂ μ)) u ∈ N := by
    rintro μ _ ⟨b, rfl⟩
    exact ⟨ι G ℂ (lieAlgebra.h G ℂ μ) * b, by simp⟩
  have hle : N ≤ LinearMap.ker (evalAt G 1) := by
    refine (le_iSup_inf_weightSpace _ (iSup_weightSpace_translate G) N hN).trans
      (iSup_le fun y u hu => ?_)
    obtain ⟨⟨b, rfl⟩, hu⟩ := hu
    by_cases hy : y = x
    · subst hy
      have hbf : ∀ i, translate G (ι G ℂ (lieAlgebra.f G ℂ i)) (c - d) = 0 := fun i => by
        rw [map_sub, hcf, hdf, sub_zero]
      exact (Submodule.span_singleton_le_iff_mem _ _).2 hb1
        (mem_span_of_mem_sup_above hb hu (apply_mem_of_lowest hh hb hbf b))
    · refine functional_one_eq_zero hy (fun μ => ?_) hu
      refine (translate_regularCoeff _ (c - d) b).symm.trans ?_
      rw [map_sub, hcl μ, hdl μ, ← smul_sub, map_smul]
      rfl
  refine sub_eq_zero.1 (functional_injective G (LinearMap.ext fun a => ?_))
  have := hle ⟨a, rfl⟩
  change functional G (translate G a (c - d)) 1 = 0 at this
  rwa [functional_translate, one_mul] at this

end FurtherTheorems.PuncturedSurface

end
