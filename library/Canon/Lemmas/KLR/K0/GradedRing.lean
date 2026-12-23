/-
The graded ring of the Grothendieck groups of the Khovanov–Lauda–Rouquier algebras.
-/
import Canon.KLR.GrothendieckRing
import Canon.Lemmas.Algebra.GradedRingExt
import Canon.Lemmas.KLR.InductionClass

/-!
# The ring `K₀(R)` is the ring of the induction functors

The family of the groups `K₀(R(ν))` has exactly one structure of graded ring and graded algebra over
`ℤ[q, q⁻¹]` in which the product of the classes of two modules is the class of the induced module,
and this is `KLRAlgebra.K0.gring`.
-/

universe u v

open GradedModuleCatB

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- **The ring `K₀(R)`.** `KLRAlgebra.K0.gring` is the only structure of graded ring and graded
algebra over `ℤ[q, q⁻¹]` on the family of the Grothendieck groups `K₀(R(ν))` in which
`[M] [N] = [Ind (M ⊠ N)]` for all finitely generated graded projective modules `M` over `R(ν)` and
`N` over `R(ν')`: the product of their classes is the class of the module induced from the outer
tensor product along the inclusion of `R(ν) ⊗ R(ν')` in `R(ν + ν')`. -/
theorem K0.eq_gring_iff (g : (g : DirectSum.GRing (K₀ c Q)) ×'
      @DirectSum.GAlgebra _ (LaurentPolynomial ℤ) (K₀ c Q) _ _ _ _ g.toGSemiring) :
    g = K0.gring c Q ↔ ∀ (ν ν' : Multiset I) (M : GradedModuleCatB (grading c Q ν))
      (hM : isFGProjective (grading c Q ν) M) (N : GradedModuleCatB (grading c Q ν'))
      (hN : isFGProjective (grading c Q ν') N),
      g.1.mul (KTheory.GradedK0.of M hM) (KTheory.GradedK0.of N hN) =
        KTheory.GradedK0.of ((parabolicInd c Q ν ν').obj (outer M N))
          (isFGProjective_parabolicInd_outer c Q hM hN) := by
  constructor
  · rintro rfl ν ν' M hM N hN
    exact K0.ind_of_of c Q M hM N hN
  · intro h
    obtain ⟨g, a⟩ := g
    have hg : g = (gring c Q).1 := DirectSum.GRing.ext_mul fun ν ν' x y => by
      have hB : DirectSum.gMulHom (K₀ c Q) (i := ν) (j := ν') = K0.ind c Q ν ν' :=
        KTheory.GradedK0.hom_ext fun M => KTheory.GradedK0.hom_ext fun N =>
          (h ν ν' M.obj M.property N.obj N.property).trans
            (K0.ind_of_of c Q M.obj M.property N.obj N.property).symm
      exact DFunLike.congr_fun (DFunLike.congr_fun hB x) y
    subst hg
    exact congrArg (PSigma.mk _) (DirectSum.GAlgebra.subsingleton.elim _ _)

end KLRAlgebra
