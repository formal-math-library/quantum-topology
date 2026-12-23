/-
First homology modulo torsion of a space whose first homology is free of finite rank.
-/
import Canon.Lemmas.Alexander.MultivariableInvariance
import Canon.Manifold3.AlexanderNorm

/-!
# Coordinates on the first homology

Let `ψ` be a surjection of the fundamental group of a space onto `ℤⁿ` whose kernel is the commutator
subgroup.  It gives coordinates on the first homology modulo torsion, and turns the Alexander
polynomials of the space into orders of the Alexander module of `ψ`.

## Main results

* `FurtherTheorems.TorresFormula.exists_freeFirstHomology_addEquiv`: the coordinates.
* `FurtherTheorems.TorresFormula.isOrder_multiModule_iff_isAlexanderPolynomial`: the orders.
-/

open Manifold3

namespace FurtherTheorems.TorresFormula

variable {X : Type*} [TopologicalSpace X] {x : X} {n : ℕ}
  (ψ : FundamentalGroup X x →* Multiplicative (Fin n → ℤ)) (hψ : Function.Surjective ψ)

include hψ in
/-- A surjection of the fundamental group onto `ℤⁿ` whose kernel is the commutator subgroup
identifies the first homology modulo torsion with `ℤⁿ`. -/
theorem exists_freeFirstHomology_addEquiv (hker : ψ.ker = commutator (FundamentalGroup X x)) :
    ∃ e : FreeFirstHomology X x ≃+ (Fin n → ℤ),
      ∀ g, e (freeClass (Additive.ofMul (Abelianization.of g))) = (ψ g).toAdd := by
  let χ : Additive (Abelianization (FundamentalGroup X x)) →+ (Fin n → ℤ) :=
    MonoidHom.toAdditiveLeft (Abelianization.lift ψ)
  have hinj : ∀ a, χ a = 0 → a = 0 := fun a ha => by
    obtain ⟨g, rfl⟩ : ∃ g, Additive.ofMul (Abelianization.of g) = a :=
      QuotientGroup.mk_surjective a.toMul
    have hg : g ∈ ψ.ker := MonoidHom.mem_ker.2 (Multiplicative.toAdd.injective ha)
    rw [hker] at hg
    exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff g).2 hg)
  have htors : AddCommGroup.torsion (Additive (Abelianization (FundamentalGroup X x))) ≤ χ.ker :=
    fun a ha => by
      obtain ⟨k, hk, hka⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 ha
      have h1 := congrArg χ hka
      rw [map_nsmul, map_zero] at h1
      exact (smul_eq_zero.1 h1).resolve_left hk.ne'
  refine ⟨AddEquiv.ofBijective (QuotientAddGroup.lift _ χ htors)
    ⟨(injective_iff_map_eq_zero _).2 fun a => QuotientAddGroup.induction_on a fun b hb =>
      congrArg freeClass (hinj b hb), fun v => ?_⟩, fun g => rfl⟩
  obtain ⟨g, hg⟩ := hψ (Multiplicative.ofAdd v)
  exact ⟨freeClass (Additive.ofMul (Abelianization.of g)), congrArg Multiplicative.toAdd hg⟩

/-- Alexander polynomials as orders: conjugation, the action on the Alexander module of `ψ`, is the
inverse of the deck translation, so the variables are inverted.  The two base points are joined by
an isomorphism `E` of the fundamental groups. -/
theorem isOrder_multiModule_iff_isAlexanderPolynomial {x' : X}
    (E : FundamentalGroup X x' ≃* FundamentalGroup X x) (e : FreeFirstHomology X x' ≃+ (Fin n → ℤ))
    (he : ∀ g, (ψ (E g)).toAdd = e (freeClass (Additive.ofMul (Abelianization.of g))))
    (Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x')) :
    Module.IsOrderB (AddMonoidAlgebra ℤ (Fin n → ℤ)) (Alexander.MultiModule ψ hψ)
        (AddMonoidAlgebra.mapDomain (fun s => -s) (AddMonoidAlgebra.mapDomain e Δ)) ↔
      IsAlexanderPolynomial x' Δ := by
  refine Iff.trans ?_ (Alexander.isOrder_multiModule_congr (deckClass X x') deckClass_surjective ψ
    hψ E (e.trans (AddEquiv.neg _)) (fun g => ?_) Δ)
  · have h1 : AddMonoidAlgebra.mapDomain (fun s => -s) (AddMonoidAlgebra.mapDomain e Δ) =
        AddMonoidAlgebra.mapDomainRingEquiv ℤ (e.trans (AddEquiv.neg (Fin n → ℤ))) Δ :=
      AddMonoidAlgebra.mapDomain_mapDomain' _ _ _
    rw [h1]
  · rw [he]
    simp [deckClass]

/-- Exponents may be moved back and forth along an isomorphism. -/
theorem mapDomain_mapDomain_symm {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B)
    (Δ : AddMonoidAlgebra ℤ B) :
    AddMonoidAlgebra.mapDomain e (AddMonoidAlgebra.mapDomain e.symm Δ) = Δ := by
  rw [AddMonoidAlgebra.mapDomain_mapDomain']
  convert AddMonoidAlgebra.mapDomain_id' Δ using 2
  exact funext e.apply_symm_apply

/-- The polynomials `t^{-v} - 1` and `t^v - 1` differ by a unit. -/
theorem associated_mapDomain_neg_single_sub_one (v : Fin n → ℤ) :
    Associated (AddMonoidAlgebra.mapDomain (fun s => -s) (AddMonoidAlgebra.single v (1 : ℤ) - 1))
      (AddMonoidAlgebra.single v 1 - 1) := by
  have h1 : AddMonoidAlgebra.mapDomain (fun s => -s) (AddMonoidAlgebra.single v (1 : ℤ) - 1) =
      AddMonoidAlgebra.single (-v) 1 - 1 := by
    change AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.neg (Fin n → ℤ)) _ = _
    rw [map_sub, map_one, AddMonoidAlgebra.mapDomainRingEquiv_single]
    rfl
  have h2 : AddMonoidAlgebra.single v (1 : ℤ) - 1 =
      AddMonoidAlgebra.single v (-1) * (AddMonoidAlgebra.single (-v) 1 - 1) := by
    rw [mul_sub, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, mul_one,
      AddMonoidAlgebra.single_neg, AddMonoidAlgebra.single_neg, AddMonoidAlgebra.one_def]
    abel
  rw [h1, h2]
  exact associated_unit_mul_right _ _ (AddMonoidAlgebra.int_isUnit_iff.2 ⟨v, Or.inr rfl⟩)

/-- Inverting all variables twice changes nothing, and it respects equality up to a unit. -/
theorem associated_mapDomain_neg_iff (p q : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    Associated (AddMonoidAlgebra.mapDomain (fun s => -s) p) q ↔
      Associated p (AddMonoidAlgebra.mapDomain (fun s => -s) q) := by
  let N := AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.neg (Fin n → ℤ))
  have hN : ∀ r : AddMonoidAlgebra ℤ (Fin n → ℤ), N (N r) = r := fun r => by
    change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.mapDomain _ r) = r
    rw [AddMonoidAlgebra.mapDomain_mapDomain']
    convert AddMonoidAlgebra.mapDomain_id' r using 2
    exact funext neg_neg
  change Associated (N p) q ↔ Associated p (N q)
  exact ⟨fun h => hN p ▸ h.map N, fun h => hN q ▸ h.map N⟩

end FurtherTheorems.TorresFormula
