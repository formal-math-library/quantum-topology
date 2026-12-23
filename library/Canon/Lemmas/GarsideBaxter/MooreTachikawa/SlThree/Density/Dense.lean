/-
Pairs of translates of the plane are dense among glued points of two trinions of SL₃.
-/
import Canon.Lemmas.CharacterVariety.CoordinateRings
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Density.GluedLocus
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Density.RegularPoint
import Mathlib.RingTheory.FiniteStability

/-!
# Pairs of translates of the plane are dense among glued points

A glued point with three distinct eigenvalues is a pair of translates of the plane, the second
with the same eigenvalues.  By density and the Nullstellensatz a function on the product that
vanishes at these pairs lies in the radical of the equations of gluing.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.mem_radical_of_forall_gluedPoint`: the density.
-/

noncomputable section

open Matrix Function TensorProduct Algebra.TensorProduct

set_option maxSynthPendingDepth 3

namespace GarsideBaxter.MooreTachikawa.SlThree

open Density

/-- **Density**: a function vanishing at the glued pairs of translates of the plane with distinct
eigenvalues lies in the radical of the equations of gluing. -/
theorem mem_radical_of_forall_gluedPoint (f : PantsFunctions ⊗[ℂ] PantsFunctions)
    (hf : ∀ g g' s s' hs hs', Injective s → IsGluedPoint (orbitPoint g s) (orbitPoint g' s') →
      productMap (orbitEval g s hs) (orbitEval g' s' hs') f = 0) :
    f ∈ (Ideal.span (Set.range fun p : Fin 3 × Fin 3 ↦
      coord (.moment 2 p.1 p.2) ⊗ₜ[ℂ] (1 : PantsFunctions) -
        (1 : PantsFunctions) ⊗ₜ[ℂ] coord (.moment 0 p.2 p.1))).radical := by
  set J := Ideal.span (Set.range fun p : Fin 3 × Fin 3 ↦
    coord (.moment 2 p.1 p.2) ⊗ₜ[ℂ] (1 : PantsFunctions) -
      (1 : PantsFunctions) ⊗ₜ[ℂ] coord (.moment 0 p.2 p.1))
  have hpair : ∀ φ ψ : PantsFunctions →ₐ[ℂ] ℂ, IsGluedPoint (φ ∘ coord) (ψ ∘ coord) →
      φ gluingDiscriminant ≠ 0 → productMap φ ψ f = 0 := by
    intro φ ψ hglue hd
    rw [apply_gluingDiscriminant, sub_ne_zero] at hd
    have hT : momentMatrix (ψ ∘ coord) 0 = (momentMatrix (φ ∘ coord) 2)ᵀ :=
      Matrix.ext fun i j ↦ (hglue j i).symm
    obtain ⟨g, s, hs, hinj, hφ⟩ := exists_orbitPoint_of_discriminant φ 2 hd
    obtain ⟨g', s', hs', -, hψ⟩ := exists_orbitPoint_of_discriminant ψ 0 (by
      rwa [hT, ← transpose_mul, trace_transpose, det_transpose])
    have hext : ∀ (χ : PantsFunctions →ₐ[ℂ] ℂ) g s hs,
        (χ ∘ coord : Var → ℂ) = orbitPoint g s → χ = orbitEval g s hs := fun χ g s hs h ↦ by
      refine AlgHom.ext_of_adjoin_eq_top adjoin_range_coord ?_
      rintro _ ⟨v, rfl⟩
      exact (congrFun h v).trans (orbitEval_coord g s hs v).symm
    rw [hext φ g s hs hφ, hext ψ g' s' hs' hψ]
    exact hf g g' s s' hs hs' hinj (hφ ▸ hψ ▸ hglue)
  have := finiteType_pantsFunctions
  have : Algebra.FiniteType ℂ (PantsFunctions ⊗[ℂ] PantsFunctions) :=
    Algebra.FiniteType.trans (S := PantsFunctions) inferInstance inferInstance
  have : Algebra.FiniteType ℂ ((PantsFunctions ⊗[ℂ] PantsFunctions) ⧸ J) :=
    .of_surjective (Ideal.Quotient.mkₐ ℂ J) (Ideal.Quotient.mkₐ_surjective ℂ J)
  obtain ⟨n, hn⟩ := Algebra.FiniteType.isNilpotent_of_forall_algHom_eq_zero (k := ℂ)
    (x := Ideal.Quotient.mk J f) fun χ ↦ by
      let Φ := χ.comp (Ideal.Quotient.mkₐ ℂ J)
      let φ := Φ.comp (includeLeft : PantsFunctions →ₐ[ℂ] PantsFunctions ⊗[ℂ] PantsFunctions)
      let ψ := Φ.comp (includeRight : PantsFunctions →ₐ[ℂ] PantsFunctions ⊗[ℂ] PantsFunctions)
      have hΦ : productMap φ ψ = Φ := by
        ext a <;> simp [φ, ψ, ← Algebra.TensorProduct.one_def]
      refine (DFunLike.congr_fun hΦ f).symm.trans
        (productMap_eq_zero_of_discriminant hpair fun i j ↦ ?_)
      have h0 : Φ (coord (.moment 2 i j) ⊗ₜ[ℂ] (1 : PantsFunctions) -
          (1 : PantsFunctions) ⊗ₜ[ℂ] coord (.moment 0 j i)) = 0 := by
        refine (congrArg χ (Ideal.Quotient.eq_zero_iff_mem.2 ?_)).trans (map_zero χ)
        exact Ideal.subset_span ⟨(i, j), rfl⟩
      rw [map_sub, sub_eq_zero] at h0
      exact h0
  exact ⟨n, Ideal.Quotient.eq_zero_iff_mem.1 ((map_pow (Ideal.Quotient.mk J) f n).trans hn)⟩

end GarsideBaxter.MooreTachikawa.SlThree
