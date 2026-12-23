import Canon.Homfly.SkeinAlgebra
import Canon.Lemmas.Homfly.BraidQuot
import Canon.Lemmas.Hecke.LimitLift
import Canon.Lemmas.Hecke.TowerInjective

/-!
# Lemmas on the HOMFLY skein algebra of braids

The skein relation and the quadratic relation for the classes of the Artin generators, the
universal property of `Homfly.SkeinAlgebra`, and its isomorphism with the Hecke algebra, which
gives its dimension.  The proofs are in `Canon.Lemmas.Homfly.BraidQuot`, for any relation on the
group algebra of the braid group that imposes exactly the skein relation.
-/

namespace Homfly

namespace SkeinAlgebra

variable {K : Type*} [Field K] (t x : K) {k : ℕ}

/-- The skein relation relates the two sides of the skein relation of each Artin generator. -/
theorem skeinRel_σ (i : Fin (k - 1)) :
    skeinRel K t x k
      (t • MonoidAlgebra.of K (Braid.BraidGroup k) (Braid.BraidGroup.σ i) -
        t⁻¹ • MonoidAlgebra.of K (Braid.BraidGroup k) (Braid.BraidGroup.σ i)⁻¹)
      (x • MonoidAlgebra.of K (Braid.BraidGroup k) 1) :=
  ⟨i, by rw [Ring.inverse_eq_inv], rfl⟩

/-- Over a field the skein relation relates nothing but the two sides of the skein relation of an
Artin generator, written with the inverse of the field. -/
theorem skeinRel_only (u v : MonoidAlgebra K (Braid.BraidGroup k)) (h : skeinRel K t x k u v) :
    ∃ i : Fin (k - 1),
      u = t • MonoidAlgebra.of K (Braid.BraidGroup k) (Braid.BraidGroup.σ i) -
        t⁻¹ • MonoidAlgebra.of K (Braid.BraidGroup k) (Braid.BraidGroup.σ i)⁻¹ ∧
      v = x • MonoidAlgebra.of K (Braid.BraidGroup k) 1 := by
  obtain ⟨i, hu, hv⟩ := h
  exact ⟨i, by rw [hu, Ring.inverse_eq_inv], hv⟩

/-- The skein relation for an Artin generator. -/
theorem ofBraid_skein (i : Fin (k - 1)) :
    t • ofBraid t x (Braid.BraidGroup.σ i) - t⁻¹ • ofBraid t x (Braid.BraidGroup.σ i)⁻¹ =
      x • (1 : SkeinAlgebra K t x k) :=
  braidClass_skein t x (skeinRel K t x k) (skeinRel_σ t x) i

/-- The quadratic relation for the class of an Artin generator. -/
theorem ofBraid_σ_mul_self (ht : t ≠ 0) (i : Fin (k - 1)) :
    ofBraid t x (Braid.BraidGroup.σ i) * ofBraid t x (Braid.BraidGroup.σ i) =
      (x * t⁻¹) • ofBraid t x (Braid.BraidGroup.σ i) +
        (t⁻¹ * t⁻¹) • (1 : SkeinAlgebra K t x k) :=
  braidClass_σ_mul_self t x (skeinRel K t x k) (skeinRel_σ t x) ht i

/-- The universal property of the skein algebra: a homomorphism from the braid group to the
multiplicative monoid of an algebra that satisfies the skein relation on the Artin generators
extends to an algebra map out of the skein algebra. -/
noncomputable def lift {A : Type*} [Ring A] [Algebra K A] (f : Braid.BraidGroup k →* A)
    (hf : ∀ i : Fin (k - 1), t • f (Braid.BraidGroup.σ i) - t⁻¹ • f (Braid.BraidGroup.σ i)⁻¹ =
      x • (1 : A)) : SkeinAlgebra K t x k →ₐ[K] A :=
  skeinLift t x (skeinRel K t x k) (skeinRel_only t x) f hf

/-- The map given by the universal property sends the class of a braid to its image. -/
theorem lift_ofBraid {A : Type*} [Ring A] [Algebra K A] (f : Braid.BraidGroup k →* A) (hf)
    (β : Braid.BraidGroup k) : lift t x f hf (ofBraid t x β) = f β :=
  skeinLift_braidClass t x (skeinRel K t x k) _ f hf β

/-- Two algebra maps out of the skein algebra agree as soon as they agree on the classes of the
Artin generators. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra K A] {f g : SkeinAlgebra K t x k →ₐ[K] A}
    (h : ∀ i : Fin (k - 1), f (ofBraid t x (Braid.BraidGroup.σ i)) =
      g (ofBraid t x (Braid.BraidGroup.σ i))) : f = g :=
  quot_algHom_ext (skeinRel K t x k) h

/-- The standard isomorphism from the Hecke algebra with quadratic relation
`T * T = a • T + b` onto the skein algebra, sending the generator `T i` to `c • σ_i`, where
`a * t = c * x` and `b * t ^ 2 = c ^ 2`. -/
noncomputable def heckeEquiv (ht : t ≠ 0) (c : K) (hc : c ≠ 0) (a b : K) (ha : a * t = c * x)
    (hb : b * (t * t) = c * c) (k : ℕ) : HeckeAlgebraB K a b k ≃ₐ[K] SkeinAlgebra K t x k :=
  heckeEquivSkein t x (skeinRel K t x k) (skeinRel_σ t x) (skeinRel_only t x) ht c hc a b ha hb

/-- The standard isomorphism sends the generator `T i` to `c • σ_i`. -/
theorem heckeEquiv_T (ht : t ≠ 0) (c : K) (hc : c ≠ 0) (a b : K) (ha : a * t = c * x)
    (hb : b * (t * t) = c * c) (i : Fin (k - 1)) :
    heckeEquiv t x ht c hc a b ha hb k (HeckeAlgebraB.T a b i) =
      c • ofBraid t x (Braid.BraidGroup.σ i) :=
  heckeEquivSkein_T t x (skeinRel K t x k) _ _ ht c hc a b ha hb i

/-- The inverse of the standard isomorphism sends the class of `σ i` to `c⁻¹ • T i`. -/
theorem heckeEquiv_symm_ofBraid_σ (ht : t ≠ 0) (c : K) (hc : c ≠ 0) (a b : K)
    (ha : a * t = c * x) (hb : b * (t * t) = c * c) (i : Fin (k - 1)) :
    (heckeEquiv t x ht c hc a b ha hb k).symm (ofBraid t x (Braid.BraidGroup.σ i)) =
      c⁻¹ • HeckeAlgebraB.T a b i :=
  heckeEquivSkein_symm_braidClass_σ t x (skeinRel K t x k) _ _ ht c hc a b ha hb i

/-- An algebra map from the skein algebra to a Hecke algebra that sends the class of `σ i` to
`c • T i` constrains `c`: for every root `r` of the quadratic relation of the Hecke algebra, the
scalar `c * r` satisfies the quadratic relation of the skein algebra. -/
theorem quadratic_of_algHom (ht : t ≠ 0) {a b : K}
    (φ : SkeinAlgebra K t x k →ₐ[K] HeckeAlgebraB K a b k) (i : Fin (k - 1)) (c : K)
    (hφ : φ (ofBraid t x (Braid.BraidGroup.σ i)) = c • HeckeAlgebraB.T a b i) (r : K)
    (hr : r * r = a * r + b) :
    c * r * (c * r) = x * t⁻¹ * (c * r) + t⁻¹ * t⁻¹ := by
  have h := congrArg (fun y => HeckeAlgebraB.character a b r hr k (φ y))
    (ofBraid_σ_mul_self t x ht i)
  simp only [map_mul, map_add, map_smul, map_one, hφ, HeckeAlgebraB.character_T, smul_eq_mul,
    mul_one] at h
  exact h

/-- For `t ≠ 0` the two Artin generators on three strands have different classes in the skein
algebra. -/
theorem ofBraid_σ_zero_ne_σ_one (ht : t ≠ 0) :
    ofBraid t x (Braid.BraidGroup.σ (0 : Fin (3 - 1))) ≠
      (ofBraid t x (Braid.BraidGroup.σ (1 : Fin (3 - 1))) : SkeinAlgebra K t x 3) := by
  intro h
  have ha : x * t⁻¹ * t = 1 * x := by rw [mul_assoc, inv_mul_cancel₀ ht, mul_one, one_mul]
  have hb : t⁻¹ * t⁻¹ * (t * t) = 1 * 1 := by
    rw [mul_mul_mul_comm, inv_mul_cancel₀ ht, one_mul]
  have h0 := heckeEquiv_T t x ht 1 one_ne_zero (x * t⁻¹) (t⁻¹ * t⁻¹) ha hb (0 : Fin (3 - 1))
  have h1 := heckeEquiv_T t x ht 1 one_ne_zero (x * t⁻¹) (t⁻¹ * t⁻¹) ha hb (1 : Fin (3 - 1))
  rw [one_smul] at h0 h1
  have hT : HeckeAlgebraB.T (x * t⁻¹) (t⁻¹ * t⁻¹) (0 : Fin (3 - 1)) =
      HeckeAlgebraB.T (x * t⁻¹) (t⁻¹ * t⁻¹) (1 : Fin (3 - 1)) :=
    (heckeEquiv t x ht 1 one_ne_zero (x * t⁻¹) (t⁻¹ * t⁻¹) ha hb 3).injective
      (h0.trans (h.trans h1.symm))
  apply HeckeAlgebraB.T_last_notMem_range_incl (x * t⁻¹) (t⁻¹ * t⁻¹) 1
  refine ⟨HeckeAlgebraB.T (x * t⁻¹) (t⁻¹ * t⁻¹) (0 : Fin (2 - 1)), ?_⟩
  rw [HeckeAlgebraB.incl_T]
  exact hT

/-- For `t ≠ 0` the skein algebra on `k` strands has dimension `k !`. -/
theorem finrank_eq_factorial (ht : t ≠ 0) (k : ℕ) :
    Module.finrank K (SkeinAlgebra K t x k) = k.factorial :=
  finrank_ringQuot_skein t x (skeinRel K t x k) (skeinRel_σ t x) (skeinRel_only t x) ht

end SkeinAlgebra

end Homfly
