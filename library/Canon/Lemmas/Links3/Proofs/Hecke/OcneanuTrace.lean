import Canon.Hecke.OcneanuTrace
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.HeckeAlgebra.MarkovTrace

/-!
# Hecke algebras of type A and their Ocneanu traces

The proofs on Hecke algebras use a presentation `Canon.HeckeAlgebra a b n` of their own and build
the Ocneanu trace from conditional expectations.  The official algebra `HeckeAlgebraB R a b n` is
the same, generator by generator, and so is its Ocneanu trace.

## Main results

* `Published3.Links.existsUnique_heckeAlgebra_equiv`: the two algebras are isomorphic by exactly one
  isomorphism that matches the generators.
* `Published3.Links.traceAux_apply_eq_ocneanuTrace`: that isomorphism carries the official Ocneanu
  trace to the trace of the proofs.
-/

namespace Published3.Links

open HeckeAlgebraB Canon.HeckeAlgebra

variable {R : Type*} [CommRing R] (a b : R) (n : ℕ)

/-- **Hecke algebras.**  There is exactly one isomorphism from the official Hecke algebra on `n`
strands to that of the proofs, with the same parameters, that sends each generator to the generator
with the same index. -/
theorem existsUnique_heckeAlgebra_equiv :
    ∃! e : HeckeAlgebraB R a b n ≃ₐ[R] Canon.HeckeAlgebra a b n,
      ∀ i, e (HeckeAlgebraB.T a b i) = Canon.HeckeAlgebra.T a b n i := by
  have hq := fun i => (Canon.HeckeAlgebra.T_mul_self (a := a) (b := b) (n := n) i).trans
    (congrArg _ (Algebra.algebraMap_eq_smul_one b).symm)
  let f : HeckeAlgebraB R a b n →ₐ[R] Canon.HeckeAlgebra a b n :=
    HeckeAlgebraB.lift a b (Canon.HeckeAlgebra.T a b n) hq
      (fun _ _ h => Canon.HeckeAlgebra.T_braid h.symm) fun _ _ h => Canon.HeckeAlgebra.T_comm h
  let g : Canon.HeckeAlgebra a b n →ₐ[R] HeckeAlgebraB R a b n :=
    Canon.HeckeAlgebra.lift (HeckeAlgebraB.T a b)
      (fun i => (HeckeAlgebraB.T_mul_self a b i).trans
        (congrArg _ (Algebra.algebraMap_eq_smul_one b)))
      (fun _ _ h => HeckeAlgebraB.T_comm a b _ _ h)
      fun _ _ h => HeckeAlgebraB.T_braid a b _ _ h.symm
  have hf : ∀ i, f (HeckeAlgebraB.T a b i) = Canon.HeckeAlgebra.T a b n i :=
    HeckeAlgebraB.lift_T a b _ _ _ _
  have hg : ∀ i, g (Canon.HeckeAlgebra.T a b n i) = HeckeAlgebraB.T a b i :=
    Canon.HeckeAlgebra.lift_T _ _ _ _
  refine ⟨AlgEquiv.ofAlgHom f g (Canon.HeckeAlgebra.algHom_ext fun i => ?_)
    (HeckeAlgebraB.algHom_ext a b fun i => ?_), hf, fun e he => ?_⟩
  · simp [hf, hg]
  · simp [hf, hg]
  · exact AlgEquiv.coe_toAlgHom_injective
      (HeckeAlgebraB.algHom_ext a b fun i => (he i).trans (hf i).symm)

/-- **Ocneanu traces.**  Let `e n` be the isomorphisms between the Hecke algebras on `n` strands
that match the generators.  They carry the official Ocneanu trace with parameter `τ` to the trace
that the proofs build from conditional expectations. -/
theorem traceAux_apply_eq_ocneanuTrace {τ : R}
    (e : HeckeAlgebraB R a b n ≃ₐ[R] Canon.HeckeAlgebra a b n)
    (he : ∀ i, e (HeckeAlgebraB.T a b i) = Canon.HeckeAlgebra.T a b n i)
    (x : HeckeAlgebraB R a b n) :
    traceAux a b τ n (e x) = HeckeAlgebraB.ocneanuTrace a b τ n x := by
  choose φ hφ _ using existsUnique_heckeAlgebra_equiv a b
  obtain rfl : e = φ n := (existsUnique_heckeAlgebra_equiv a b n).unique he (hφ n)
  have hi {m : ℕ} (y : HeckeAlgebraB R a b m) :
      φ (m + 1) (incl a b m.le_succ y) = ofLE m.le_succ (φ m y) := by
    refine DFunLike.congr_fun (f := (φ (m + 1)).toAlgHom.comp (incl a b m.le_succ))
      (g := (ofLE m.le_succ).comp (φ m).toAlgHom) (HeckeAlgebraB.algHom_ext a b fun i => ?_) y
    simp [incl, HeckeAlgebraB.lift_T, hφ]
  have h : HeckeAlgebraB.IsOcneanuTrace a b τ fun m =>
      (traceAux a b τ m).comp (φ m).toLinearMap := by
    refine .of_markov_right (fun m => ?_) (fun m y => ?_) (fun m y z => ?_) fun m y => ?_
    · simp [traceAux_one]
    · simp [hi, traceAux_ofLE]
    · simp [traceAux_mul_comm m (φ m y)]
    · have := condExp_mul_gen_mul (τ := τ) (φ (m + 1) y) 1
      simp only [map_one, mul_one] at this
      simp [hi, hφ, T_last_eq_gen, traceAux_succ (n := m + 1), this]
  exact DFunLike.congr_fun (congrFun
    (h.eq (Classical.choose_spec (exists_isOcneanuTrace a b τ))) n) x

end Published3.Links
