/-
Rings which are free on a family whose products follow a sum relation.
-/
import Canon.HomologySphere.ConnectedSumRing
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Lemmas on `HomologySphere.IsSumRing`

Let `R` be a ring which is free as an abelian group on a family `ι : X → R` whose products follow
a relation `S` on `X` (`HomologySphere.IsSumRing S R ι`).

* The family is injective, its members are not zero and they span `R`; the relation `S` is
  single-valued, and the family is closed under products.
* `IsSumRing.bilin_ext`: two biadditive maps on `R` which agree on the family are equal.
* `IsSumRing.eq_one`: a member `ι e` with `S e x x` for all `x` is the unit of `R`.
* `IsSumRing.mul_comm`: if `S` is symmetric, `R` is commutative.
* `IsSumRing.existsUnique_ringHom`: a family `J` in a ring `A` whose products follow `S`, with
  the unit at an index where `ι` has the unit, is the image of `ι` under exactly one ring
  homomorphism.
* `IsSumRing.existsUnique_ringEquiv`: two rings of the same relation are isomorphic by exactly
  one isomorphism which matches the two families.
-/

namespace HomologySphere

namespace IsSumRing

variable {X : Type*} {S : X → X → X → Prop} {R : Type*} [Ring R] {ι : X → R}

/-- The family of a ring of a sum relation is a basis of its abelian group. -/
theorem exists_basis (h : IsSumRing S R ι) : ∃ b : Module.Basis X ℤ R, ⇑b = ι :=
  h.1

/-- In a sum relation which has a ring, every two elements have a sum. -/
theorem exists_sum (h : IsSumRing S R ι) (x y : X) : ∃ z, S x y z :=
  h.2.1 x y

/-- In a ring of a sum relation the product of two members of the family is the member given by
a sum. -/
theorem mul_eq (h : IsSumRing S R ι) (x y z : X) (hz : S x y z) : ι x * ι y = ι z :=
  h.2.2 x y z hz

/-- The family of a ring of a sum relation is injective. -/
theorem injective (h : IsSumRing S R ι) : Function.Injective ι := by
  obtain ⟨b, rfl⟩ := h.exists_basis
  exact b.injective

/-- The members of the family of a ring of a sum relation are not zero. -/
theorem ne_zero (h : IsSumRing S R ι) (x : X) : ι x ≠ 0 := by
  obtain ⟨b, rfl⟩ := h.exists_basis
  exact b.ne_zero x

/-- The family of a ring of a sum relation spans the abelian group of the ring. -/
theorem span_range (h : IsSumRing S R ι) : Submodule.span ℤ (Set.range ι) = ⊤ := by
  obtain ⟨b, rfl⟩ := h.exists_basis
  exact b.span_eq

/-- A sum relation which has a ring is single-valued: two sums of the same two elements are
equal. -/
theorem sum_unique (h : IsSumRing S R ι) {x y z z' : X} (hz : S x y z) (hz' : S x y z') :
    z = z' :=
  h.injective ((h.mul_eq x y z hz).symm.trans (h.mul_eq x y z' hz'))

/-- The family of a ring of a sum relation is closed under products: the product of two members
is the member given by a sum. -/
theorem exists_mul_eq (h : IsSumRing S R ι) (x y : X) : ∃ z, S x y z ∧ ι x * ι y = ι z := by
  obtain ⟨z, hz⟩ := h.exists_sum x y
  exact ⟨z, hz, h.mul_eq x y z hz⟩

/-- Two biadditive maps on a ring of a sum relation which agree on the family are equal. -/
theorem bilin_ext (h : IsSumRing S R ι) {A : Type*} [AddCommGroup A]
    {F G : R →ₗ[ℤ] R →ₗ[ℤ] A} (hFG : ∀ x y, F (ι x) (ι y) = G (ι x) (ι y)) : F = G := by
  obtain ⟨b, rfl⟩ := h.exists_basis
  exact b.ext fun x => b.ext fun y => hFG x y

/-- An additive map out of a ring of a sum relation which sends the product of two members of
the family to the product of their images is multiplicative. -/
theorem map_mul_of_family (h : IsSumRing S R ι) {A : Type*} [Ring A] (f : R →ₗ[ℤ] A)
    (hf : ∀ x y, f (ι x * ι y) = f (ι x) * f (ι y)) (a b : R) : f (a * b) = f a * f b := by
  have key : (LinearMap.mul ℤ R).compr₂ f = (LinearMap.mul ℤ A).compl₁₂ f f :=
    h.bilin_ext fun x y => by simpa using hf x y
  simpa using LinearMap.congr_fun (LinearMap.congr_fun key a) b

/-- If `e` is a left unit of the sum relation, `S e x x` for all `x`, then `ι e` is the unit of
the ring. -/
theorem eq_one (h : IsSumRing S R ι) {e : X} (he : ∀ x, S e x x) : ι e = 1 := by
  have key : (LinearMap.mul ℤ R) (ι e) = LinearMap.id := by
    obtain ⟨b, hb⟩ := h.exists_basis
    refine b.ext fun x => ?_
    rw [hb]
    simpa using h.mul_eq e x x (he x)
  simpa using LinearMap.congr_fun key 1

/-- If the sum relation is symmetric, the ring is commutative. -/
theorem mul_comm (h : IsSumRing S R ι) (hS : ∀ x y z, S x y z → S y x z) (a b : R) :
    a * b = b * a := by
  have key : LinearMap.mul ℤ R = (LinearMap.mul ℤ R).flip :=
    h.bilin_ext fun x y => by
      obtain ⟨z, hz⟩ := h.exists_sum x y
      simpa using (h.mul_eq x y z hz).trans (h.mul_eq y x z (hS x y z hz)).symm
  simpa using LinearMap.congr_fun (LinearMap.congr_fun key a) b

/-- The universal property of the ring of a sum relation with a unit in the family: a family `J`
in a ring `A` whose products follow the relation, with `J e = 1` at an index `e` with `ι e = 1`,
is the image of the family `ι` under exactly one ring homomorphism. -/
theorem existsUnique_ringHom (h : IsSumRing S R ι) {A : Type*} [Ring A] (J : X → A)
    (hJ : ∀ x y z, S x y z → J x * J y = J z) {e : X} (he : ι e = 1) (hJe : J e = 1) :
    ∃! φ : R →+* A, ∀ x, φ (ι x) = J x := by
  obtain ⟨b, hb⟩ := h.exists_basis
  have hc : ∀ x, b.constr ℤ J (ι x) = J x := fun x => by rw [← hb]; exact b.constr_basis ℤ J x
  have hmul : ∀ a c : R, b.constr ℤ J (a * c) = b.constr ℤ J a * b.constr ℤ J c :=
    h.map_mul_of_family _ fun x y => by
      obtain ⟨z, hz⟩ := h.exists_sum x y
      rw [h.mul_eq x y z hz, hc, hc, hc, hJ x y z hz]
  refine ⟨{ toFun := b.constr ℤ J
            map_one' := by rw [← he, hc, hJe]
            map_mul' := hmul
            map_zero' := map_zero _
            map_add' := map_add _ }, hc, fun ψ hψ => ?_⟩
  have e₂ : ψ.toAddMonoidHom.toIntLinearMap = b.constr ℤ J :=
    b.ext fun x => by
      rw [hb]
      exact (hψ x).trans (hc x).symm
  exact RingHom.ext fun r => LinearMap.congr_fun e₂ r

/-- Two rings of the same sum relation are isomorphic, by exactly one ring isomorphism which
carries the family of the first to the family of the second. -/
theorem existsUnique_ringEquiv (h : IsSumRing S R ι) {R' : Type*} [Ring R'] {ι' : X → R'}
    (h' : IsSumRing S R' ι') : ∃! φ : R ≃+* R', ∀ x, φ (ι x) = ι' x := by
  obtain ⟨b, hb⟩ := h.exists_basis
  obtain ⟨b', hb'⟩ := h'.exists_basis
  have hc : ∀ x, b.equiv b' (Equiv.refl X) (ι x) = ι' x := fun x => by
    rw [← hb, ← hb']
    exact b.equiv_apply x b' (Equiv.refl X)
  have hmul : ∀ a c : R, b.equiv b' (Equiv.refl X) (a * c) =
      b.equiv b' (Equiv.refl X) a * b.equiv b' (Equiv.refl X) c :=
    h.map_mul_of_family (b.equiv b' (Equiv.refl X)).toLinearMap fun x y => by
      obtain ⟨z, hz⟩ := h.exists_sum x y
      simp only [LinearEquiv.coe_coe]
      rw [h.mul_eq x y z hz, hc, hc, hc, h'.mul_eq x y z hz]
  refine ⟨{ (b.equiv b' (Equiv.refl X)).toEquiv with
            map_mul' := hmul
            map_add' := (b.equiv b' (Equiv.refl X)).map_add }, hc, fun ψ hψ => ?_⟩
  have e₂ : (ψ : R →+* R').toAddMonoidHom.toIntLinearMap =
      (b.equiv b' (Equiv.refl X)).toLinearMap :=
    b.ext fun x => by
      rw [hb]
      exact (hψ x).trans (hc x).symm
  exact RingEquiv.ext fun r => LinearMap.congr_fun e₂ r

end IsSumRing

end HomologySphere
