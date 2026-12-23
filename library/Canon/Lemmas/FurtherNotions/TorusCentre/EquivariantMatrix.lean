/-
Integral fractions on commuting pairs as traces of equivariant matrices.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.Joint
import Canon.Lemmas.StatementNotions.GenusOne.AveragedMatrix
import Canon.Lemmas.StatementNotions.GenusOne.NormaliserAverage
import Canon.Lemmas.StatementNotions.GenusOne.TorusPairs

/-!
# Integral fractions and equivariant matrices

Let `f` and `g` be functions of two points of a group, invariant under conjugation, such that `g / f`
is integral over the functions on commuting pairs.  On the pairs of a point of a torus and a point
of its normaliser, `g / f` is the trace of a matrix of functions of the first point, equivariant for
the normaliser, times the matrix of the second point.

## Main results

* `FurtherNotions.TorusCentre.exists_equivariant_matrix`
-/

noncomputable section

open AffineGroup StatementNotions.CommutingPairs StatementNotions.GenusOne Polynomial TensorProduct
open Algebra.TensorProduct (productMap)
open HopfAlgebra hiding Points

namespace FurtherNotions.TorusCentre

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H]

/-- A function of two points is a trace. -/
theorem exists_productMap_eq_trace (e : H ⊗[ℂ] H) : ∃ (N : ℕ) (c : Fin N → Fin N → H),
    FDComod.IsComatrix (k := ℂ) c ∧ ∃ E : Matrix (Fin N) (Fin N) H, ∀ x y : Points ℂ H ℂ,
      productMap x.hom y.hom e = (E.map x.hom * pointMatrix c y).trace := by
  classical
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset e
  obtain ⟨N, c, hc, hs⟩ := exists_comatrix_subset (s.image Prod.snd)
  have h (p : s) : ∃ a : Fin N × Fin N → ℂ, ∑ i, a i • c i.1 i.2 = p.1.2 := by
    have := hs (Finset.mem_coe.2 (Finset.mem_image_of_mem _ p.2))
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).1 this
  choose a ha using h
  refine ⟨N, c, hc, Matrix.of fun i j => ∑ p : s, a p (j, i) • p.1.1, fun x y => ?_⟩
  have h (p : H × H) : productMap x.hom y.hom (p.1 ⊗ₜ p.2) = x.hom p.1 * y.hom p.2 :=
    Algebra.TensorProduct.productMap_apply_tmul ..
  rw [← Finset.sum_coe_sort s, map_sum]
  simp_rw [h, ← ha, map_sum, map_smul, Fintype.sum_prod_type, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_smul, pointMatrix,
    Finset.sum_mul, Finset.mul_sum]
  refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm)).trans
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun p _ => ?_))
  rw [smul_mul_assoc, mul_smul_comm]
  rfl

/-- Equal values at a commuting pair, for an integral fraction. -/
theorem eq_zero_of_eval_scaleRoots {f g : H ⊗[ℂ] H} {p : (H ⊗[ℂ] H)[X]} (hp : p.Monic)
    {ψ : H ⊗[ℂ] H →ₐ[ℂ] ℂ} (h : ψ ((p.scaleRoots f).eval g) = 0) (hf : ψ f = 0) : ψ g = 0 := by
  have h1 : ψ ((p.scaleRoots f).eval g) = ((p.scaleRoots f).map (ψ : H ⊗[ℂ] H →+* ℂ)).eval (ψ g) := by
    rw [eval_map]
    exact (eval₂_at_apply (ψ : H ⊗[ℂ] H →+* ℂ) g).symm
  rw [h1, map_scaleRoots _ _ _ (by simp [hp.leadingCoeff])] at h
  have h2 : (ψ : H ⊗[ℂ] H →+* ℂ) f = 0 := hf
  rw [h2, scaleRoots_zero, (hp.map _).leadingCoeff, one_smul, eval_pow, eval_X] at h
  exact eq_zero_of_pow_eq_zero h

variable {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}

/-- **Integral fractions on the commuting pairs of the torus and its normaliser** are traces of
equivariant matrices. -/
theorem exists_equivariant_matrix [Algebra.FiniteType ℂ H] (hφ : Function.Surjective φ₀)
    {s : Finset (Points ℂ H ℂ)} (hs : (s : Set (Points ℂ H ℂ)) ⊆ torusNormaliser φ₀)
    (hs' : ∀ n ∈ torusNormaliser φ₀, ∃! m, m ∈ s ∧ ∃ τ, n = m * torusPoints φ₀ τ)
    {f g : H ⊗[ℂ] H} {p : (H ⊗[ℂ] H)[X]} (hp : p.Monic)
    (h : ∀ x y : Points ℂ H ℂ, Commute x y →
      productMap x.hom y.hom ((p.scaleRoots f).eval g) = 0)
    (hf : ∀ m x y : Points ℂ H ℂ, Commute x y →
      productMap (m * x * m⁻¹).hom (m * y * m⁻¹).hom f = productMap x.hom y.hom f)
    (hg : ∀ m x y : Points ℂ H ℂ, Commute x y →
      productMap (m * x * m⁻¹).hom (m * y * m⁻¹).hom g = productMap x.hom y.hom g) :
    ∃ (N : ℕ) (c : Fin N → Fin N → H), FDComod.IsComatrix (k := ℂ) c ∧
      ∃ B : Matrix (Fin N) (Fin N) H,
        (∀ m ∈ torusNormaliser φ₀, ∀ x : Points ℂ H ℂ, B.map (m * x * m⁻¹).hom =
          pointMatrix c m * B.map x.hom * pointMatrix c m⁻¹) ∧
        ∀ τ, ∀ n ∈ torusNormaliser φ₀, Commute (torusPoints φ₀ τ) n →
          productMap (torusPoints φ₀ τ).hom n.hom f *
              (B.map (torusPoints φ₀ τ).hom * pointMatrix c n).trace =
            productMap (torusPoints φ₀ τ).hom n.hom g := by
  obtain ⟨e, he⟩ := exists_mul_productMap_eq hφ hs hs' hp h
  obtain ⟨N, c, hc, E, hE⟩ := exists_productMap_eq_trace e
  obtain ⟨ω, h1, h0, hω⟩ := exists_average hs hs'
  obtain ⟨B, hB, hB'⟩ := exists_averaged_matrix hc h1 h0 hω E
  refine ⟨N, c, hc, B, hB, fun τ n hn hτn => ?_⟩
  by_cases hf0 : productMap (torusPoints φ₀ τ).hom n.hom f = 0
  · rw [hf0, zero_mul, eq_zero_of_eval_scaleRoots hp (h _ _ hτn) hf0]
  have key := hB' (torusPoints φ₀ τ)
    (Matrix.traceLinearMap (Fin N) ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (pointMatrix c n))
    ((productMap (torusPoints φ₀ τ).hom n.hom f)⁻¹ * productMap (torusPoints φ₀ τ).hom n.hom g)
    fun m hm => ?_
  · change (B.map (torusPoints φ₀ τ).hom * pointMatrix c n).trace = _ at key
    rw [key, mul_inv_cancel_left₀ hf0]
  · obtain ⟨τ', hτ'⟩ : ∃ τ', torusPoints φ₀ τ' = m⁻¹ * torusPoints φ₀ τ * m :=
      (Subgroup.mem_normalizer_iff''.1 hm _).1 ⟨τ, rfl⟩
    have hc1 : Commute (m⁻¹ * torusPoints φ₀ τ * m) (m⁻¹ * n * m) := by
      simpa using hτn.map (MulAut.conj m⁻¹)
    have h2 := he τ' (m⁻¹ * n * m) (mul_mem (mul_mem (inv_mem hm) hn) hm) (hτ' ▸ hc1)
    have hf1 := hf m⁻¹ _ _ hτn
    have hg1 := hg m⁻¹ _ _ hτn
    rw [inv_inv] at hf1 hg1
    rw [hτ', map_sub, map_mul, hf1, hg1, sub_eq_zero, hE, pointMatrix_mul hc, pointMatrix_mul hc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc] at h2
    rw [← h2, inv_mul_cancel_left₀ hf0]
    rfl

end FurtherNotions.TorusCentre

end
