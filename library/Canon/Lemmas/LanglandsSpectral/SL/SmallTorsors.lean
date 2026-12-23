import Canon.Lemmas.AffineGroup.Torsor.Hom
import Mathlib.RingTheory.FiniteType

/-!
# Torsors over an algebra form a small set up to isomorphism

A torsor under a smooth affine group is an algebra of finite type over its base, so up to an
isomorphism it is a quotient of a polynomial algebra with a coaction given by its values on the
variables.

## Main results

* `LanglandsSpectral.exists_algHom_comp_eq`: maps killing the kernel of a surjection factor.
* `LanglandsSpectral.exists_torsorCode`: torsors with one code are isomorphic.
-/

universe u

open TensorProduct MvPolynomial HopfAlgebra

noncomputable section

namespace LanglandsSpectral

/-- A map of algebras killing the kernel of a surjective one factors through it. -/
theorem exists_algHom_comp_eq {R A B C : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [CommRing C] [Algebra R C] {f : A →ₐ[R] B}
    (hf : Function.Surjective f) (g : A →ₐ[R] C) (h : ∀ a, f a = 0 → g a = 0) :
    ∃ g' : B →ₐ[R] C, g'.comp f = g := by
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker f) g fun a ha => h a ha).comp
    (Ideal.quotientKerAlgEquivOfSurjective hf).symm.toAlgHom, AlgHom.ext fun a => ?_⟩
  have ha : (Ideal.quotientKerAlgEquivOfSurjective hf).symm (f a) = Ideal.Quotient.mk _ a :=
    (AlgEquiv.symm_apply_eq _).2 rfl
  exact (congrArg (Ideal.Quotient.liftₐ (RingHom.ker f) g fun a ha => h a ha) ha).trans rfl

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]

/-- Torsors generated over the base with one ideal of relations and one lift of the coaction on
the generators are isomorphic. -/
theorem nonempty_hom_of_lifts {m : ℕ} (T T' : AffineTorsor k H B)
    (f : MvPolynomial (Fin m) B →ₐ[B] T.A) (hf : Function.Surjective f)
    (f' : MvPolynomial (Fin m) B →ₐ[B] T'.A)
    (hker : ∀ p, f p = 0 → f' p = 0) (c : Fin m → MvPolynomial (Fin m) B ⊗[k] H)
    (hc : ∀ i, (f.restrictScalars k).toLinearMap.rTensor H (c i) = T.coaction.coact (f (X i)))
    (hc' : ∀ i,
      (f'.restrictScalars k).toLinearMap.rTensor H (c i) = T'.coaction.coact (f' (X i))) :
    Nonempty (AffineTorsor.Hom (AlgHom.id k B) T T') := by
  obtain ⟨e, he⟩ := exists_algHom_comp_eq hf f' hker
  have he' : ∀ p, e (f p) = f' p := AlgHom.congr_fun he
  let ek : T.A →ₐ[k] T'.A := e.restrictScalars k
  have hmap : ∀ z, Algebra.TensorProduct.map ek (AlgHom.id k H) z =
      ek.toLinearMap.rTensor H z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  let L : T.A →ₐ[k] T'.A ⊗[k] H :=
    (Algebra.TensorProduct.map ek (AlgHom.id k H)).comp T.isAlgebraCoaction.algHom
  let R : T.A →ₐ[k] T'.A ⊗[k] H := T'.isAlgebraCoaction.algHom.comp ek
  have hLR : (L : T.A →+* T'.A ⊗[k] H).comp (f : MvPolynomial (Fin m) B →+* T.A) =
      (R : T.A →+* T'.A ⊗[k] H).comp (f : MvPolynomial (Fin m) B →+* T.A) := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) fun i => ?_
    · show Algebra.TensorProduct.map ek (AlgHom.id k H) (T.coaction.coact (f (C b))) =
        T'.coaction.coact (e (f (C b)))
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
        RightComodule.mem_invariants.1 (T.isTorsor.isInvariantOver b),
        RightComodule.mem_invariants.1 (T'.isTorsor.isInvariantOver b),
        Algebra.TensorProduct.map_tmul, map_one]
      exact congrArg (· ⊗ₜ[k] (1 : H)) (e.commutes b)
    · show Algebra.TensorProduct.map ek (AlgHom.id k H) (T.coaction.coact (f (X i))) =
        T'.coaction.coact (e (f (X i)))
      rw [hmap, ← hc i, ← LinearMap.rTensor_comp_apply, he', ← hc' i]
      rw [show ek.toLinearMap ∘ₗ (f.restrictScalars k).toLinearMap =
        (f'.restrictScalars k).toLinearMap from LinearMap.ext fun p => he' p]
  refine ⟨⟨ek, LinearMap.ext fun a => ?_, fun b => e.commutes b⟩⟩
  obtain ⟨p, rfl⟩ := hf a
  exact (hmap _).symm.trans (RingHom.congr_fun hLR p)

/-- **Torsors over an algebra form a small set up to isomorphism** under a smooth group. -/
theorem exists_torsorCode [Algebra.Smooth k H] :
    ∃ (D : Type u) (d : AffineTorsor k H B → D),
      ∀ T T', d T = d T' → Nonempty (AffineTorsor.Hom (AlgHom.id k B) T T') := by
  let D := Σ m : ℕ, Set (MvPolynomial (Fin m) B) × (Fin m → MvPolynomial (Fin m) B ⊗[k] H)
  have hex : ∀ T : AffineTorsor k H B, ∃ (x : D) (f : MvPolynomial (Fin x.1) B →ₐ[B] T.A),
      Function.Surjective f ∧ x.2.1 = {p | f p = 0} ∧ ∀ i,
        (f.restrictScalars k).toLinearMap.rTensor H (x.2.2 i) = T.coaction.coact (f (X i)) := by
    intro T
    have : Algebra.Smooth B T.A := T.isTorsor.smooth
    obtain ⟨m, f, hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial''
      (R := B) (S := T.A)).1 inferInstance
    choose c hc using fun i => LinearMap.rTensor_surjective H
      (g := (f.restrictScalars k).toLinearMap) hf (T.coaction.coact (f (X i)))
    exact ⟨⟨m, {p | f p = 0}, c⟩, f, hf, rfl, hc⟩
  choose d f hf hker hc using hex
  refine ⟨D, d, fun T T' h => ?_⟩
  have h' : ∀ x, x = d T → Nonempty (AffineTorsor.Hom (AlgHom.id k B) T T') := by
    intro x hx
    have h₁ : ∃ g : MvPolynomial (Fin x.1) B →ₐ[B] T.A, Function.Surjective g ∧
        x.2.1 = {p | g p = 0} ∧ ∀ i, (g.restrictScalars k).toLinearMap.rTensor H (x.2.2 i) =
          T.coaction.coact (g (X i)) := by
      rw [hx]
      exact ⟨f T, hf T, hker T, hc T⟩
    have h₂ : ∃ g : MvPolynomial (Fin x.1) B →ₐ[B] T'.A, Function.Surjective g ∧
        x.2.1 = {p | g p = 0} ∧ ∀ i, (g.restrictScalars k).toLinearMap.rTensor H (x.2.2 i) =
          T'.coaction.coact (g (X i)) := by
      rw [hx.trans h]
      exact ⟨f T', hf T', hker T', hc T'⟩
    obtain ⟨g, hg, hx₁, hi⟩ := h₁
    obtain ⟨g', -, hx₂, hi'⟩ := h₂
    exact nonempty_hom_of_lifts T T' g hg g'
      (fun p hp => (Set.ext_iff.1 (hx₁.symm.trans hx₂) p).1 hp) x.2.2 hi hi'
  exact h' _ rfl

end LanglandsSpectral

end
