/-
Slices over orbifolds with the complex of a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.NumbersValues
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Seen
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Complex

/-!
# Plain slices

A closed three-manifold is an orbifold.  If a slice has the generators and the differential of a
closed three-manifold, then its complex cycles have classes in the homology of the manifold, and a
bordism with the numbers of a closed bordism sees what has a value there.

## Main results

* `FurtherProofs.Orbifold.FloerSlice.IsPlain.exists_chain`: cycles have classes.
* `FurtherProofs.Orbifold.Bordism.isSeen_chain_iff`: **values of closed bordisms**.
-/

open Function Matrix Finset

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (evaluation Numbers)

namespace FloerSlice.IsPlain

variable {N : FloerSlice} {A : InstantonKnot.FloerSlice} {e : N.Generator ≃ A.Generator}
  (h : N.IsPlain A e) (ρ : A.Retraction)
include h

theorem complexDifferential_eq :
    N.complexDifferential = A.differential.submatrix e e :=
  Matrix.ext h.differential_eq

theorem vecMul_eq (a : A.Generator → ℂ) :
    (a ∘ e) ᵥ* N.complexDifferential = (a ᵥ* A.differential) ∘ e := by
  funext t
  rw [h.complexDifferential_eq]
  exact e.sum_comp fun s => a s * A.differential s (e t)

theorem isCycle_chain {p : ZMod 2} {x : A.homology} (hx : x ∈ A.part p) :
    N.IsCycle p (ρ.chain x ∘ e) where
  isInDegree s hs := (h.degree_eq s).trans (ρ.isInDegree_chain hx _ hs)
  vecMul_eq_zero := by rw [h.vecMul_eq, ρ.chain_vecMul]; rfl

theorem isCocycle_cochain {q : ZMod 2} {ξ : Module.Dual ℂ A.homology}
    (hξ : ∀ v ∈ A.part (q + 1), ξ v = 0) : N.IsCocycle q (ρ.cochain ξ ∘ e) where
  isInDegree s hs := (h.degree_eq s).trans (ρ.isInDegree_cochain hξ _ hs)
  vecMul_eq_zero := by
    funext t
    rw [h.complexDifferential_eq, transpose_submatrix]
    exact (e.sum_comp fun s => ρ.cochain ξ s * A.differentialᵀ s (e t)).trans
      (congrFun (ρ.cochain_vecMul ξ) (e t))

/-- Each cycle has a class. -/
theorem exists_chain {p : ZMod 2} {u : N.Generator → ℂ} (hu : N.IsCycle p u) :
    ∃ y ∈ A.part p, ∃ b : N.Generator → ℂ, u = ρ.chain y ∘ e + b ᵥ* N.complexDifferential := by
  let a : A.Generator →₀ ℂ := Finsupp.equivFunOnFinite.symm (u ∘ e.symm)
  have h1 : (⇑a ∘ e) = u := funext fun s => congrArg u (e.symm_apply_apply s)
  have h2 : A.orientation.differential ℂ a = 0 := by
    refine DFunLike.coe_injective ((A.vecMul_matrix _ a).symm.trans ?_)
    have h3 := h.vecMul_eq a
    rw [h1, hu.vecMul_eq_zero] at h3
    refine funext fun t => Eq.trans ?_ (congrFun h3 (e.symm t)).symm
    exact congrArg (⇑a ᵥ* A.differential) (e.apply_symm_apply t).symm
  refine ⟨ρ.proj a, ?_, ⇑(ρ.homotopy a) ∘ e, ?_⟩
  · rw [← Finsupp.univ_sum_single a, map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [← mul_one (a s), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
    by_cases hs : a s = 0
    · rw [hs, zero_smul]
      exact zero_mem _
    · refine Submodule.smul_mem _ _ ?_
      rw [← hu.isInDegree _ hs, h.degree_eq, e.apply_symm_apply]
      exact ρ.proj_mem s
  have h3 := ρ.sub_lift_proj a
  rw [h2, map_zero, add_zero, sub_eq_iff_eq_add'] at h3
  rw [h.vecMul_eq, ← h1]
  refine (congrArg (fun a : A.Generator →₀ ℂ => ⇑a ∘ e) h3).trans ?_
  exact congrArg (fun b => (⇑(ρ.lift (ρ.proj a)) + b) ∘ e) (A.vecMul_matrix _ _).symm

end FloerSlice.IsPlain

section Values

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {N : ι → FloerSlice}
  {N' : κ → FloerSlice} {A : ι → InstantonKnot.FloerSlice} {A' : κ → InstantonKnot.FloerSlice}
  {e : ∀ i, (N i).Generator ≃ (A i).Generator} {e' : ∀ k, (N' k).Generator ≃ (A' k).Generator}

/-- A bordism over orbifolds with the numbers of a closed one sees what has a value there. -/
theorem Bordism.isSeen_chain_iff (he : ∀ i, (N i).IsPlain (A i) (e i))
    (he' : ∀ k, (N' k).IsPlain (A' k) (e' k)) {D : Numbers}
    (ρ : ∀ A : InstantonKnot.FloerSlice, A.Retraction) {R : Bordism N N'}
    {R₀ : InstantonKnot.Bordism A A'} {r r' c} (hc : IsCount R r r' c)
    (h : D.IsMatrix R₀ r r' fun x y => c (fun i => (e i).symm (x i)) fun k => (e' k).symm (y k))
    {x ξ p q} (hx : InstantonKnot.FloerSlice.HasDegree x p)
    (hξ : InstantonKnot.FloerSlice.HasDualDegree ξ q) :
    R.IsSeen (fun i => (ρ (A i)).chain (x i) ∘ e i) (fun k => (ρ (A' k)).cochain (ξ k) ∘ e' k) ↔
      D.value ρ R₀ x ξ ≠ 0 := by
  obtain ⟨c', σ, hc', hσ, h1⟩ := D.exists_order_value ρ R₀ hc.1 hc.2.1
  obtain ⟨a, ha, h2⟩ := D.exists_value_eq_mul ρ R₀.isIsomorphism_refl hc' h
  have h3 := h2 x ξ
  rw [h1 hx hξ] at h3
  rw [hc.isSeen_iff (fun i => (he i).isCycle_chain (ρ _) (hx i))
    fun k => (he' k).isCocycle_cochain (ρ _) (hξ k)]
  have h4 : evaluation c.complex (fun i => (ρ (A i)).chain (x i) ∘ e i)
      (fun k => (ρ (A' k)).cochain (ξ k) ∘ e' k) = a * (σ p q * D.value ρ R₀ x ξ) := by
    refine Eq.trans ?_ h3
    rw [InstantonKnot.Entries.value_apply, InstantonKnot.evaluation_apply,
      InstantonKnot.evaluation_apply, ← (Equiv.piCongrRight e).sum_comp]
    refine sum_congr rfl fun x _ => ?_
    rw [← (Equiv.piCongrRight e').sum_comp]
    simp [Entries.complex]
  rw [h4, mul_ne_zero_iff_left ha, mul_ne_zero_iff_left (hσ p q)]

end Values

end FurtherProofs.Orbifold
