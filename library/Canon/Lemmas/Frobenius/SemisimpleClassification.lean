/-
Semisimple commutative Frobenius algebras are given by the traces of their projectors.
-/
import Canon.Frobenius.Semisimple
import Canon.Lemmas.Frobenius.Basic
import Canon.Lemmas.Frobenius.OfTrace
import Canon.Lemmas.OpenClosedTFT.SemisimpleBulk

/-!
# The classification of semisimple commutative Frobenius algebras

Over an algebraically closed field a commutative Frobenius algebra is semisimple if and only if it
is the algebra `CommFrobAlgCat.ofTraces θ` of its projectors, for their traces `θ`, which are
nonzero.

* `CommFrobAlgCat.isSemisimpleRing_iff_exists_iso_ofTraces`: the classification.
-/

universe u

namespace CommFrobAlgCat

open CategoryTheory Coalgebra

variable {k : Type u} [Field k]

/-- **Semisimple commutative Frobenius algebras.**  Over an algebraically closed field a commutative
Frobenius algebra is semisimple if and only if it is isomorphic to the algebra of finitely many
projectors with nonzero traces. -/
theorem isSemisimpleRing_iff_exists_iso_ofTraces [IsAlgClosed k] (A : CommFrobAlgCat.{u, u} k) :
    IsSemisimpleRing A ↔
      ∃ (n : ℕ) (θ : Fin n → k), (∀ i, θ i ≠ 0) ∧ Nonempty (A ≅ ofTraces.{u, 0} θ) := by
  constructor
  · intro h
    have := FrobeniusAlgebra.moduleFinite k A
    obtain ⟨n, ⟨φ⟩⟩ := OpenClosedTFT.exists_algEquiv_pi (k := k) (C := A)
    let θ : Fin n → k := fun i => counit (φ.symm (Pi.single i 1))
    have hθ (i : Fin n) : θ i ≠ 0 := fun hi => by
      have h0 : φ.symm (Pi.single i 1) = 0 :=
        (FrobeniusAlgebra.bijective_mul_compr₂_counit (R := k) (A := A)).1 (by
          ext b
          simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', map_zero, LinearMap.zero_apply]
          rw [mul_comm, OpenClosedTFT.mul_symm_single, map_smul, show counit _ = (0 : k) from hi,
            smul_zero])
      have h1 := congrFun ((map_eq_zero_iff _ φ.symm.injective).1 h0) i
      simp at h1
    let E : A ≃ₐ[k] ofTraces.{u, 0} θ := φ
    have hE (a : A) : counit (R := k) (E a) = counit a := by
      rw [OpenClosedTFT.apply_eq_sum_mul φ counit a]
      refine (Frobenius.Diagonal.counit_apply _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [dif_neg (hθ i)]
      exact mul_comm _ _
    obtain ⟨f, -⟩ := FrobeniusAlgebra.exists_bialgHom_of_algEquiv E hE
    obtain ⟨g, hfg, hgf⟩ := FrobeniusAlgebra.exists_bialgHom_inverse f
    exact ⟨n, θ, hθ, ⟨⟨f, g, hfg, hgf⟩⟩⟩
  · rintro ⟨n, θ, -, ⟨e⟩⟩
    let f : ofTraces.{u, 0} θ →ₐc[k] A := e.inv
    exact RingHom.isSemisimpleRing_of_surjective (R := Fin n → k) (f : ofTraces.{u, 0} θ →+* A)
      (FrobeniusAlgebra.bialgHom_bijective f).2

end CommFrobAlgCat
