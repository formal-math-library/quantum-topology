/-
The algebra of deformed circles is a tensor power of a rank two Frobenius algebra.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.DeformedCircles
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Ring

/-!
# The algebra of deformed circles

In link homology the circles of a resolved diagram carry the tensor power, with one factor for each
circle, of a commutative Frobenius algebra `A = R[X]/(X² - hX - t)`. This algebra is Mathlib's
`QuadraticAlgebra R t h` with `X = ω`. In the proofs the tensor power for `R = K[T]`, `h = -T` and
`t = 0` is the quotient of the polynomial ring over `K` in `T` and a variable `X_c` for each circle
by the ideal `FarFloer.KhovanovRank.deformedIdeal` of the relations `X_c² + T X_c`.

## Main results

* `Published2.Links.CircleAlgebra.exists_algEquiv_tensorPower`: the tensor powers of `A` by
  generators and relations.
* `Published2.Links.CircleAlgebra.exists_ringEquiv_tensorPower`: the quotient by the ideal of the
  proofs is the tensor power.
-/

open scoped TensorProduct QuadraticAlgebra
open MvPolynomial (X)

namespace Published2.Links.CircleAlgebra

/-- The tensor power over a finite set `C` of the algebra `A = R[X]/(X² - hX - t)` is the quotient
of a polynomial ring by the relations `X_c² = h X_c + t`, where `X_c` is `X` in the factor of
`c`. -/
theorem exists_algEquiv_tensorPower {R : Type*} [CommRing R] (h t : R)
    (C : Type*) [Finite C] [DecidableEq C] :
    ∃ e : (MvPolynomial C R ⧸ Ideal.span (Set.range fun c : C =>
        X c ^ 2 - MvPolynomial.C h * X c - MvPolynomial.C t)) ≃ₐ[R]
          ⨂[R] _ : C, QuadraticAlgebra R t h,
      ∀ c, e (Ideal.Quotient.mk _ (X c)) =
        PiTensorProduct.singleAlgHom (A := fun _ => QuadraticAlgebra R t h) c ω := by
  have := Fintype.ofFinite C
  let I : Ideal (MvPolynomial C R) := Ideal.span (Set.range fun c : C =>
    X c ^ 2 - MvPolynomial.C h * X c - MvPolynomial.C t)
  let s : ∀ c : C, QuadraticAlgebra R t h →ₐ[R] ⨂[R] _ : C, QuadraticAlgebra R t h := fun c =>
    PiTensorProduct.singleAlgHom (A := fun _ => QuadraticAlgebra R t h) c
  let f₀ : MvPolynomial C R →ₐ[R] ⨂[R] _ : C, QuadraticAlgebra R t h :=
    MvPolynomial.aeval fun c => s c ω
  have hf₀ : I ≤ RingHom.ker f₀ := Ideal.span_le.2 (by
    rintro _ ⟨c, rfl⟩
    have h1 : (ω : QuadraticAlgebra R t h) ^ 2 - algebraMap R _ h * ω - algebraMap R _ t = 0 := by
      ext <;> simp [sq]
    have h2 := congrArg (s c) h1
    rw [map_sub, map_sub, map_mul, map_pow, AlgHom.commutes, AlgHom.commutes, map_zero] at h2
    change f₀ _ = 0
    rw [map_sub, map_sub, map_mul, map_pow, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      AlgHom.commutes, MvPolynomial.aeval_X, h2])
  let f : (MvPolynomial C R ⧸ I) →ₐ[R] ⨂[R] _ : C, QuadraticAlgebra R t h :=
    Ideal.Quotient.liftₐ _ f₀ fun a ha => hf₀ ha
  let φ : C → QuadraticAlgebra R t h →ₐ[R] (MvPolynomial C R ⧸ I) := fun c =>
    QuadraticAlgebra.lift ⟨Ideal.Quotient.mk _ (X c), by
      have h1 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self c) :
        X c ^ 2 - MvPolynomial.C h * X c - MvPolynomial.C t ∈ I)
      rw [map_sub, map_sub, sub_sub, sub_eq_zero, map_mul, map_pow, sq] at h1
      rw [h1, add_comm, Algebra.smul_def, Algebra.smul_def, mul_one]
      rfl⟩
  let g : (⨂[R] _ : C, QuadraticAlgebra R t h) →ₐ[R] (MvPolynomial C R ⧸ I) :=
    PiTensorProduct.liftAlgHom ((MultilinearMap.mkPiAlgebra R C _).compLinearMap fun c =>
      (φ c).toLinearMap) (by simp) fun x y => by simp [Finset.prod_mul_distrib]
  have hf : ∀ c, f (Ideal.Quotient.mk _ (X c)) = s c ω := fun c => MvPolynomial.aeval_X _ c
  have hg : ∀ c, g (s c ω) = Ideal.Quotient.mk _ (X c) := fun c => by
    have h1 : g (s c ω) = ∏ i, φ i (Pi.mulSingle (M := fun _ => QuadraticAlgebra R t h) c ω i) :=
      PiTensorProduct.lift.tprod _
    rw [h1, Finset.prod_eq_single c (fun i _ hi => by rw [Pi.mulSingle_eq_of_ne hi, map_one])
      fun hc => absurd (Finset.mem_univ c) hc, Pi.mulSingle_eq_same]
    simp [φ]
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hf⟩
  · refine PiTensorProduct.algHom_ext fun c => QuadraticAlgebra.algHom_ext ?_
    exact (congrArg f (hg c)).trans (hf c)
  · refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun c => ?_)
    exact (congrArg g (hf c)).trans (hg c)

/-- **The algebra of deformed circles.** For every field `K` and every finite set `C` of circles,
the quotient by the ideal of the proofs is the tensor power over `C` of the algebra
`K[T][X]/(X² + T X)`. The variable of a circle is `X` in the factor of that circle. -/
theorem exists_ringEquiv_tensorPower (K : Type*) [Field K] (C : Type*) [Finite C] [DecidableEq C] :
    ∃ e : (MvPolynomial (Option C) K ⧸ FarFloer.KhovanovRank.deformedIdeal K C) ≃+*
        ⨂[Polynomial K] _ : C, QuadraticAlgebra (Polynomial K) 0 (-Polynomial.X),
      (∀ a, e (Ideal.Quotient.mk _ (MvPolynomial.C a)) =
        algebraMap (Polynomial K) _ (Polynomial.C a)) ∧
      e (Ideal.Quotient.mk _ (X none)) = algebraMap (Polynomial K) _ Polynomial.X ∧
      ∀ c, e (Ideal.Quotient.mk _ (X (some c))) = PiTensorProduct.singleAlgHom
        (A := fun _ => QuadraticAlgebra (Polynomial K) 0 (-Polynomial.X)) c ω := by
  obtain ⟨e, he⟩ := exists_algEquiv_tensorPower (-Polynomial.X : Polynomial K) 0 C
  have h : (FarFloer.KhovanovRank.deformedIdeal K C).map (MvPolynomial.optionEquivRight K C) =
      Ideal.span (Set.range fun c : C => X c ^ 2 -
        MvPolynomial.C (-Polynomial.X : Polynomial K) * X c - MvPolynomial.C 0) := by
    rw [FarFloer.KhovanovRank.deformedIdeal, Ideal.map_span, ← Set.range_comp]
    congr 2
    funext c
    simp
    ring
  have hq (a) : (Ideal.quotientEquiv _ _ (MvPolynomial.optionEquivRight K C).toRingEquiv h.symm)
      (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (MvPolynomial.optionEquivRight K C a) := rfl
  refine ⟨(Ideal.quotientEquiv _ _ (MvPolynomial.optionEquivRight K C).toRingEquiv h.symm).trans
    e.toRingEquiv, fun a => ?_, ?_, fun c => ?_⟩
  · exact (congrArg e ((hq _).trans (congrArg _ (MvPolynomial.optionEquivRight_C K C a)))).trans
      (e.commutes _)
  · exact (congrArg e ((hq _).trans (congrArg _ (MvPolynomial.optionEquivRight_X_none K C)))).trans
      (e.commutes _)
  · exact (congrArg e ((hq _).trans (congrArg _
      (MvPolynomial.optionEquivRight_X_some K C c)))).trans (he c)

end Published2.Links.CircleAlgebra
