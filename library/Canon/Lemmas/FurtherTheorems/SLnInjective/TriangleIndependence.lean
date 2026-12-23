/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.TopPart

/-!
# Independence of the values of spanning webs of the triangle

Let the webs of the triangle with the highest states at all ends be spanned, up to webs with fewer
ends, by finitely many webs for each number of ends.  If there are as many elements of the same kind
with linearly independent values, the spanning webs have linearly independent values.

## Main results

* `FurtherTheorems.SLnInjective.linearIndependent_values`: the criterion.
-/

open scoped Manifold ContDiff
open Set Skein Surface SLnTriangle

universe u

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {n : ℕ} {R : Type*} [CommRing R] {w : Rˣ} {D : Type u} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o' : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}
  {φ₀ : StatedSLnSkein n o' R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n}

/-- The number of end points of a web. -/
def endNumber (U : FramedWeb (𝓡∂ 2) D n) : ℕ :=
  {p ∈ U.carrier | p.1 ∈ (𝓡∂ 2).boundary D}.ncard

/-- Independent families in different degrees of a quantum torus are independent together. -/
theorem linearIndependent_sigma {Λ κ κ' : Type*} [AddCommGroup Λ] {q : Rˣ} {b : Λ →+ Λ →+ ℤ}
    {d : Λ → κ'} {g : κ → κ'} (hg : Function.Injective g) {I : κ → Type*}
    {y : ∀ k, I k → QuantumTorus R q b} (hy : ∀ k i, y k i ∈ exponentsIn q b {a | d a = g k})
    (h : ∀ k, LinearIndependent R (y k)) :
    LinearIndependent R fun p : Σ k, I k => y p.1 p.2 := by
  refine linearIndependent_iff'.2 fun S c hc p hp => ?_
  obtain ⟨k, i⟩ := p
  refine linearIndependent_iff'.1 (h k) (S.preimage (Sigma.mk k) sigma_mk_injective.injOn)
    (fun i => c ⟨k, i⟩) ?_ i (Finset.mem_preimage.2 hp)
  refine (QuantumTorus.basis q b).repr.injective (Finsupp.ext fun a => ?_)
  rw [map_zero, Finsupp.zero_apply, map_sum, Finsupp.finsetSum_apply]
  by_cases ha : d a = g k
  · have h0 := congrArg (fun x => (QuantumTorus.basis q b).repr x a) hc
    simp only [map_sum, Finsupp.finsetSum_apply, map_zero, Finsupp.zero_apply] at h0
    rw [← h0]
    refine Finset.sum_preimage (Sigma.mk k) S _
      (fun p => (QuantumTorus.basis q b).repr (c p • y p.1 p.2) a) fun p _ hp => ?_
    rw [map_smul, Finsupp.smul_apply, repr_eq_zero (hy p.1 p.2) fun h => hp ?_, smul_zero]
    obtain rfl : p.1 = k := hg (h.symm.trans ha)
    exact ⟨p.2, rfl⟩
  · exact Finset.sum_eq_zero fun i _ => by
      rw [map_smul, Finsupp.smul_apply, repr_eq_zero (hy k i) ha, smul_zero]

/-- **Independence of the values of spanning webs of the triangle.** -/
theorem linearIndependent_values (hn : 2 ≤ n) (hφ : IsTriangleHomogeneous φ₀) {I : ℕ → Type*}
    [∀ k, Finite (I k)] {z : ∀ k, I k → FramedWeb (𝓡∂ 2) D n}
    {s : ∀ k, I k → StatedSLnSkein n o' R (w ^ n)}
    (hz : ∀ k i, HasHighestStates (z k i) ∧ endNumber (z k i) = k)
    (hs : ∀ k i, s k i ∈ Submodule.span R (StatedSLnSkein.mk o' R (w ^ n) ''
      {U | HasHighestStates U ∧ endNumber U = k}))
    (hind : ∀ k, LinearIndependent R fun i => φ₀ (s k i))
    (hspan : ∀ U : FramedWeb (𝓡∂ 2) D n, HasHighestStates U →
      StatedSLnSkein.mk o' R (w ^ n) U ∈
        Submodule.span R (range fun i => StatedSLnSkein.mk o' R (w ^ n) (z (endNumber U) i)) ⊔
          Submodule.span R (StatedSLnSkein.mk o' R (w ^ n) ''
            {U' | HasHighestStates U' ∧ endNumber U' < endNumber U})) :
    LinearIndependent R fun p : Σ k, I k => φ₀ (StatedSLnSkein.mk o' R (w ^ n) (z p.1 p.2)) := by
  have hdeg : ∀ U : FramedWeb (𝓡∂ 2) D n, HasHighestStates U →
      φ₀ (StatedSLnSkein.mk o' R (w ^ n) U) ∈ exponentsIn w (τ.nForm n)
        {a | sideDegree (fun b => a (τ.smallVertex () b)) =
          endNumber U * stateDegree n (n - 1)} := fun U hU => by
    obtain ⟨K, hK, -, hiff⟩ := exists_degree hφ U
    rwa [hiff.2 hU] at hK
  have htop := stateDegree_pos hn
  have hz' : ∀ (k : ℕ) i, φ₀ (StatedSLnSkein.mk o' R (w ^ n) (z k i)) ∈ exponentsIn w (τ.nForm n)
      {a | sideDegree (fun b => a (τ.smallVertex () b)) = k * stateDegree n (n - 1)} := fun k i => by
    have h := hdeg _ (hz k i).1
    rwa [(hz k i).2] at h
  refine linearIndependent_sigma (g := fun k : ℕ => (k : ℤ) * stateDegree n (n - 1))
    (fun k l h => by exact_mod_cast mul_right_cancel₀ htop.ne' h) hz' fun k => ?_
  refine linearIndependent_of_mem_span (hind k) fun i => ?_
  have hle : (Submodule.span R (StatedSLnSkein.mk o' R (w ^ n) ''
      {U | HasHighestStates U ∧ endNumber U = k})).map φ₀.toLinearMap ≤
        Submodule.span R (range fun i => φ₀ (StatedSLnSkein.mk o' R (w ^ n) (z k i))) := by
    rw [Submodule.map_span_le]
    rintro _ ⟨U, ⟨hU, rfl⟩, rfl⟩
    obtain ⟨y, hy, l, hl, hyl⟩ := Submodule.mem_sup.1 (hspan U hU)
    have hy' : φ₀ y ∈ Submodule.span R
        (range fun i => φ₀ (StatedSLnSkein.mk o' R (w ^ n) (z (endNumber U) i))) := by
      have h := Submodule.apply_mem_span_image_of_mem_span φ₀.toLinearMap hy
      rwa [← range_comp] at h
    have hl0 : φ₀ l = 0 := by
      have h1 : φ₀ l ∈ exponentsIn w (τ.nForm n) {a | sideDegree (fun b =>
          a (τ.smallVertex () b)) = endNumber U * stateDegree n (n - 1)} := by
        rw [← add_sub_cancel_left (φ₀ y) (φ₀ l), ← map_add, hyl]
        refine sub_mem (hdeg U hU) (Submodule.span_le.2 ?_ hy')
        rintro _ ⟨i, rfl⟩
        exact hz' _ i
      have h2 : φ₀ l ∈ exponentsIn w (τ.nForm n) {a | sideDegree (fun b =>
          a (τ.smallVertex () b)) ≠ endNumber U * stateDegree n (n - 1)} := by
        refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span φ₀.toLinearMap hl)
        rintro _ ⟨_, ⟨U', ⟨hU', hlt⟩, rfl⟩, rfl⟩
        refine exponentsIn_mono (fun a ha => ?_) (hdeg U' hU')
        rw [mem_ofPred_eq] at ha
        rw [mem_ofPred_eq, ha]
        exact (mul_lt_mul_of_pos_right (by exact_mod_cast hlt) htop).ne
      refine (QuantumTorus.basis w (τ.nForm n)).repr.injective (Finsupp.ext fun a => ?_)
      rw [map_zero, Finsupp.zero_apply]
      by_cases ha : sideDegree (fun b => a (τ.smallVertex () b)) =
          endNumber U * stateDegree n (n - 1)
      · exact repr_eq_zero h2 fun h => h ha
      · exact repr_eq_zero h1 ha
    show φ₀ _ ∈ _
    rw [← hyl, map_add, hl0, add_zero]
    exact hy'
  exact hle (Submodule.mem_map_of_mem (hs k i))

end FurtherTheorems.SLnInjective
