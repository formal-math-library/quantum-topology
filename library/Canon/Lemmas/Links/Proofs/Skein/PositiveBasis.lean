import Canon.Algebra.PositiveBasis
import Canon.Other.Proofs.Skein.Marked.QPositiveBasis

/-!
# Positive bases over the Laurent polynomials

A basis of an algebra over `ℤ[q^(±1)]` is positive when its structure constants have non-negative
coefficients.  Two definitions of it use two models of `ℤ[q^(±1)]`: for
`Algebra.IsLaurentPositiveBasis` it is the ring of Laurent polynomials in the variable `q`, for
`Canon.MarkedSurface.IsQPositiveBasis` the ring of Laurent polynomials in `q = v²` inside
`ℤ[v^(±1)]`.  The definitions agree across the isomorphism of the two rings.

## Main definitions

* `Published.Links.PositiveBasis.squareEquiv`: the isomorphism of the two models.

## Main results

* `Published.Links.PositiveBasis.isLaurentPositiveBasis_iff`: the two definitions agree.
* `Published.Links.PositiveBasis.isQPositiveBasis_iff`: the case of one algebra.
-/

open LaurentPolynomial
open Canon.MarkedSurface

noncomputable section

namespace Published.Links.PositiveBasis

/-- The substitution of `v²` for `q`. -/
def squareHom : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ))

theorem mul_two_injective : Function.Injective (AddMonoidHom.mulLeft (2 : ℤ)) := fun _ _ h =>
  mul_left_cancel₀ two_ne_zero h

theorem squareHom_T (n : ℤ) : squareHom (T n) = T (2 * n) :=
  AddMonoidAlgebra.mapDomain_single

theorem range_squareHom : squareHom.range = qCoefficientRing := by
  refine le_antisymm ?_ (Subring.closure_le.2 ?_)
  · rintro _ ⟨f, rfl⟩
    have h2 : T 2 ∈ qCoefficientRing := Subring.subset_closure (.inl rfl)
    have h2' : T (-2) ∈ qCoefficientRing := Subring.subset_closure (.inr rfl)
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => exact map_add squareHom p q ▸ add_mem hp hq
    | C_mul_T n a =>
      rw [map_mul, squareHom_T, eq_intCast C a, map_intCast]
      refine mul_mem (intCast_mem _ a) ?_
      obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
      · exact mul_comm (k : ℤ) 2 ▸ T_pow (R := ℤ) 2 k ▸ pow_mem h2 k
      · exact (by ring : (k : ℤ) * -2 = 2 * -k) ▸ T_pow (R := ℤ) (-2) k ▸ pow_mem h2' k
  · rintro _ (rfl | rfl)
    exacts [⟨T 1, squareHom_T 1⟩, ⟨T (-1), squareHom_T (-1)⟩]

/-- The Laurent polynomials in `q` are the Laurent polynomials in `v²`. -/
def squareEquiv : ℤ[T;T⁻¹] ≃+* qCoefficientRing :=
  (RingEquiv.ofBijective squareHom.rangeRestrict ⟨fun _ _ h => AddMonoidAlgebra.mapDomain_injective
    mul_two_injective (congrArg Subtype.val h), squareHom.rangeRestrict_surjective⟩).trans
      (RingEquiv.subringCongr range_squareHom)

theorem squareEquiv_mem_nonnegLaurent_iff {c : ℤ[T;T⁻¹]} :
    squareEquiv c ∈ nonnegLaurent ↔ c ∈ LaurentPolynomial.nonneg ℤ := by
  refine ⟨fun h n => (h (2 * n)).trans_eq (Finsupp.mapDomain_apply mul_two_injective c.coeff n),
    fun h n => ?_⟩
  by_cases hn : n ∈ Set.range (AddMonoidHom.mulLeft (2 : ℤ))
  · obtain ⟨n, rfl⟩ := hn
    exact (h n).trans_eq (Finsupp.mapDomain_apply mul_two_injective c.coeff n).symm
  · exact (Finsupp.mapDomain_of_notMem_range c.coeff n hn).ge

section MapBasis

variable {κ R S A B : Type*} [Semiring R] [Semiring S] [AddCommMonoid A] [AddCommMonoid B]
  [Module R A] [Module S B] (φ : R ≃+* S) (e : A ≃+ B)
  (he : ∀ (c : R) (a : A), e (c • a) = φ c • e a) (b : Module.Basis κ R A)

/-- A basis of a module, carried to a module over an isomorphic ring. -/
def mapBasis : Module.Basis κ S B where
  repr :=
    { toFun y := (b.repr (e.symm y)).mapRange φ (map_zero φ)
      invFun f := e (b.repr.symm (f.mapRange φ.symm (map_zero _)))
      map_add' y z := by ext; simp
      map_smul' c y := by
        have : e.symm (c • y) = φ.symm c • e.symm y := by simp [AddEquiv.symm_apply_eq, he]
        ext; simp [this]
      left_inv y := by
        have : ((b.repr (e.symm y)).mapRange φ (map_zero φ)).mapRange φ.symm (map_zero _) =
            b.repr (e.symm y) := by ext; simp
        simp [this]
      right_inv f := by ext; simp }

theorem mapBasis_repr (a : A) (k : κ) : (mapBasis φ e he b).repr (e a) k = φ (b.repr a k) := by
  simp [mapBasis]

theorem coe_mapBasis : ⇑(mapBasis φ e he b) = e ∘ b :=
  funext fun i => Module.Basis.apply_eq_iff.2 (by simp [mapBasis])

end MapBasis

variable {κ A B : Type*} [Semiring A] [Semiring B] [Algebra ℤ[T;T⁻¹] A] [Algebra qCoefficientRing B]

/-- **The two definitions of positive bases agree.**  Let `e` be an isomorphism of an algebra `A`
over `ℤ[q^(±1)]` and an algebra `B` over the other model of this ring.  A family of elements of `A`
is a positive basis in the sense of `Algebra.IsLaurentPositiveBasis` exactly when `e` carries it to
a basis of `B` that is positive in the sense of `Canon.MarkedSurface.IsQPositiveBasis`. -/
theorem isLaurentPositiveBasis_iff (e : A ≃+* B)
    (he : ∀ (c : ℤ[T;T⁻¹]) (a : A), e (c • a) = squareEquiv c • e a) (x : κ → A) :
    Algebra.IsLaurentPositiveBasis ℤ x ↔
      ∃ b : Module.Basis κ qCoefficientRing B, ⇑b = e ∘ x ∧ IsQPositiveBasis b := by
  constructor
  · rintro ⟨hli, hsp, hmul⟩
    let b := Module.Basis.mk hli hsp.ge
    have hb : ⇑b = x := Module.Basis.coe_mk _ _
    refine ⟨mapBasis squareEquiv e.toAddEquiv he b, by rw [coe_mapBasis, hb]; rfl, fun i j k => ?_⟩
    obtain ⟨m, hm, hij⟩ := hmul i j
    have : b.repr (x i * x j) = m := by
      rw [hij, ← hb, ← Finsupp.linearCombination_apply, b.repr_linearCombination]
    have h : (mapBasis squareEquiv e.toAddEquiv he b).repr (e (x i) * e (x j)) k =
        squareEquiv (m k) := by
      rw [← map_mul, ← this]
      exact mapBasis_repr ..
    rw [coe_mapBasis, hb]
    exact h.symm ▸ squareEquiv_mem_nonnegLaurent_iff.2 (hm k)
  · rintro ⟨b, hb, h⟩
    let b' := mapBasis squareEquiv.symm e.symm.toAddEquiv
      (fun c a => e.symm_apply_eq.2 (by simp [he])) b
    have hb' : ⇑b' = x := (coe_mapBasis ..).trans (hb ▸ funext fun i => e.symm_apply_apply (x i))
    refine ⟨hb' ▸ b'.linearIndependent, hb' ▸ b'.span_eq, fun i j => ⟨b'.repr (x i * x j),
      fun k => squareEquiv_mem_nonnegLaurent_iff.1 ?_, hb' ▸ (b'.linearCombination_repr _).symm⟩⟩
    have hk : b'.repr (x i * x j) k = squareEquiv.symm (b.repr (b i * b j) k) := by
      rw [hb, ← e.symm_apply_apply (x i * x j), map_mul]
      exact mapBasis_repr ..
    rw [hk, squareEquiv.apply_symm_apply]
    exact h i j k

/-- A basis is positive in the sense of `Canon.MarkedSurface.IsQPositiveBasis` exactly when its
vectors are a positive basis in the sense of `Algebra.IsLaurentPositiveBasis`, for the action of
`ℤ[q^(±1)]` through `squareEquiv`. -/
theorem isQPositiveBasis_iff (b : Module.Basis κ qCoefficientRing B) : IsQPositiveBasis b ↔
    letI := Algebra.compHom B squareEquiv.toRingHom
    Algebra.IsLaurentPositiveBasis ℤ b := by
  let := Algebra.compHom B squareEquiv.toRingHom
  refine .trans ⟨fun h => ⟨b, rfl, h⟩, ?_⟩
    (isLaurentPositiveBasis_iff (.refl B) (fun _ _ => rfl) b).symm
  rintro ⟨b', hb', h⟩
  exact DFunLike.coe_injective hb' ▸ h

end Published.Links.PositiveBasis

end
