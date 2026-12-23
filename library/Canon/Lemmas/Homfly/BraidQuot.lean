import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Hecke.Basic
import Canon.Lemmas.Hecke.Rank
import Canon.Hecke.Tower
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Quotients of the group algebra of a braid group and Hecke algebras

Generic facts about a quotient `RingQuot r` of the group algebra of the braid group on `k` strands
over a field: algebra maps out of it are determined by the classes of the Artin generators, and
it is isomorphic to the Hecke algebra `HeckeAlgebraB K a b k` as soon as the rescaled classes
`c • σ_i` satisfy the quadratic relation of the Hecke algebra and the relation `r` holds for the
rescaled generators `c⁻¹ • T_i` of the Hecke algebra.  The last section applies this to a relation
that imposes the skein relation `t • σ_i - t⁻¹ • σ_i⁻¹ = x • 1` on the Artin generators, and to
nothing else.
-/

namespace Braid

namespace BraidGroup

variable {n : ℕ}

/-- Two homomorphisms from a braid group to a monoid that agree on the Artin generators are
equal. -/
theorem monoidHom_ext {M : Type*} [Monoid M] {φ ψ : BraidGroup n →* M}
    (h : ∀ i : Fin (n - 1), φ (σ i) = ψ (σ i)) : φ = ψ := by
  have h' : φ.toHomUnits = ψ.toHomUnits := hom_ext fun i => Units.ext (by simpa using h i)
  ext β
  have := congrArg (fun f : BraidGroup n →* Mˣ => (f β : M)) h'
  simpa using this

end BraidGroup

end Braid

namespace Homfly

variable {K : Type*} [Field K] {k : ℕ}

section Quot

variable (r : MonoidAlgebra K (Braid.BraidGroup k) → MonoidAlgebra K (Braid.BraidGroup k) → Prop)

/-- The class of a braid in a quotient of the group algebra of the braid group. -/
noncomputable def braidClass : Braid.BraidGroup k →* RingQuot r :=
  (RingQuot.mkAlgHom K r).toMonoidHom.comp (MonoidAlgebra.of K (Braid.BraidGroup k))

/-- Two algebra maps out of a quotient of the group algebra of the braid group agree as soon as
they agree on the classes of the Artin generators. -/
theorem quot_algHom_ext {A : Type*} [Semiring A] [Algebra K A] {f g : RingQuot r →ₐ[K] A}
    (h : ∀ i : Fin (k - 1), f (braidClass r (Braid.BraidGroup.σ i)) =
      g (braidClass r (Braid.BraidGroup.σ i))) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply (MonoidAlgebra.lift K A (Braid.BraidGroup k)).symm.injective
  apply Braid.BraidGroup.monoidHom_ext
  intro i
  exact h i

/-- The classes of braids span a quotient of the group algebra of the braid group. -/
theorem span_range_braidClass :
    Submodule.span K (Set.range (braidClass r)) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective K r y
  induction u using MonoidAlgebra.induction_on with
  | of β => exact Submodule.subset_span ⟨β, rfl⟩
  | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c u hu => rw [map_smul]; exact Submodule.smul_mem _ c hu

/-- The algebra map out of a quotient of the group algebra of the braid group given by a
homomorphism from the braid group to the multiplicative monoid of an algebra whose linear
extension respects the relation. -/
noncomputable def quotLift {A : Type*} [Semiring A] [Algebra K A] (f : Braid.BraidGroup k →* A)
    (hf : ∀ u v, r u v → MonoidAlgebra.lift K A (Braid.BraidGroup k) f u =
      MonoidAlgebra.lift K A (Braid.BraidGroup k) f v) : RingQuot r →ₐ[K] A :=
  RingQuot.liftAlgHom K ⟨MonoidAlgebra.lift K A (Braid.BraidGroup k) f, hf⟩

/-- The induced map sends the class of a braid to its image. -/
theorem quotLift_braidClass {A : Type*} [Semiring A] [Algebra K A] (f : Braid.BraidGroup k →* A)
    (hf) (β : Braid.BraidGroup k) : quotLift r f hf (braidClass r β) = f β := by
  change RingQuot.liftAlgHom K _ (RingQuot.mkAlgHom K _ (MonoidAlgebra.of K _ β)) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, MonoidAlgebra.lift_of]

end Quot

section Scalar

/-- The homomorphism from the braid group to the multiplicative monoid of the ground field that
sends every Artin generator to the nonzero scalar `c`. -/
noncomputable def scalarHom (k : ℕ) (c : K) (hc : c ≠ 0) : Braid.BraidGroup k →* K :=
  (Units.coeHom K).comp
    (Braid.BraidGroup.lift (fun _ => Units.mk0 c hc) (fun _ _ _ => mul_comm _ _)
      (fun _ _ _ => rfl))

/-- The scalar homomorphism sends every generator to the scalar. -/
theorem scalarHom_σ (c : K) (hc : c ≠ 0) (i : Fin (k - 1)) :
    scalarHom k c hc (Braid.BraidGroup.σ i) = c := by
  simp [scalarHom]

/-- The scalar homomorphism sends the inverse of every generator to the inverse scalar. -/
theorem scalarHom_σ_inv (c : K) (hc : c ≠ 0) (i : Fin (k - 1)) :
    scalarHom k c hc (Braid.BraidGroup.σ i)⁻¹ = c⁻¹ := by
  simp [scalarHom]

end Scalar

section Hecke

variable (a b : K) (hb : b ≠ 0) (c : K) (hc : c ≠ 0)

include hb hc in
/-- The rescaled generator `c⁻¹ • T i` of the Hecke algebra is invertible when `b` and `c` are
not zero. -/
theorem heckeUnit_mul_inv (i : Fin (k - 1)) :
    (c⁻¹ • HeckeAlgebraB.T a b i) * ((c * b⁻¹) • (HeckeAlgebraB.T a b i -
      a • (1 : HeckeAlgebraB K a b k))) = 1 := by
  rw [smul_mul_smul_comm, mul_sub, mul_smul_comm, mul_one, HeckeAlgebraB.T_mul_self,
    add_sub_cancel_left, Algebra.algebraMap_eq_smul_one, smul_smul]
  have : c⁻¹ * (c * b⁻¹) * b = 1 := by
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul, inv_mul_cancel₀ hb]
  rw [this, one_smul]

include hb hc in
/-- The inverse of the rescaled generator is also a left inverse. -/
theorem heckeUnit_inv_mul (i : Fin (k - 1)) :
    ((c * b⁻¹) • (HeckeAlgebraB.T a b i - a • (1 : HeckeAlgebraB K a b k))) *
      (c⁻¹ • HeckeAlgebraB.T a b i) = 1 := by
  rw [smul_mul_smul_comm, sub_mul, smul_mul_assoc, one_mul, HeckeAlgebraB.T_mul_self,
    add_sub_cancel_left, Algebra.algebraMap_eq_smul_one, smul_smul]
  have : c * b⁻¹ * c⁻¹ * b = 1 := by
    rw [mul_comm c, mul_assoc b⁻¹, mul_inv_cancel₀ hc, mul_one, inv_mul_cancel₀ hb]
  rw [this, one_smul]

/-- The rescaled generator `c⁻¹ • T i` of the Hecke algebra, as a unit. -/
noncomputable def heckeUnit (i : Fin (k - 1)) : (HeckeAlgebraB K a b k)ˣ where
  val := c⁻¹ • HeckeAlgebraB.T a b i
  inv := (c * b⁻¹) • (HeckeAlgebraB.T a b i - a • (1 : HeckeAlgebraB K a b k))
  val_inv := heckeUnit_mul_inv a b hb c hc i
  inv_val := heckeUnit_inv_mul a b hb c hc i

/-- The homomorphism from the braid group to the units of the Hecke algebra that sends the
Artin generator `σ i` to the rescaled generator `c⁻¹ • T i`. -/
noncomputable def heckeBraidHom : Braid.BraidGroup k →* (HeckeAlgebraB K a b k)ˣ :=
  Braid.BraidGroup.lift (heckeUnit a b hb c hc)
    (fun i j h => Units.ext (by
      change (c⁻¹ • HeckeAlgebraB.T a b i) * (c⁻¹ • HeckeAlgebraB.T a b j) =
        (c⁻¹ • HeckeAlgebraB.T a b j) * (c⁻¹ • HeckeAlgebraB.T a b i)
      rw [smul_mul_smul_comm, smul_mul_smul_comm, HeckeAlgebraB.T_comm a b i j h]))
    (fun i j h => Units.ext (by
      change (c⁻¹ • HeckeAlgebraB.T a b i) * (c⁻¹ • HeckeAlgebraB.T a b j) *
          (c⁻¹ • HeckeAlgebraB.T a b i) =
        (c⁻¹ • HeckeAlgebraB.T a b j) * (c⁻¹ • HeckeAlgebraB.T a b i) *
          (c⁻¹ • HeckeAlgebraB.T a b j)
      rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
        HeckeAlgebraB.T_braid a b i j h.symm]))

/-- The braid homomorphism sends `σ i` to `c⁻¹ • T i`. -/
theorem heckeBraidHom_σ (i : Fin (k - 1)) :
    ((heckeBraidHom a b hb c hc (Braid.BraidGroup.σ i) : (HeckeAlgebraB K a b k)ˣ) :
      HeckeAlgebraB K a b k) = c⁻¹ • HeckeAlgebraB.T a b i := by
  rw [heckeBraidHom, Braid.BraidGroup.lift_σ]
  rfl

/-- The inverse of `σ i` goes to `(c * b⁻¹) • (T i - a)`. -/
theorem heckeBraidHom_σ_inv (i : Fin (k - 1)) :
    ((heckeBraidHom a b hb c hc (Braid.BraidGroup.σ i)⁻¹ : (HeckeAlgebraB K a b k)ˣ) :
      HeckeAlgebraB K a b k) =
      (c * b⁻¹) • (HeckeAlgebraB.T a b i - a • (1 : HeckeAlgebraB K a b k)) := by
  rw [map_inv, heckeBraidHom, Braid.BraidGroup.lift_σ]
  rfl

/-- The algebra map from the group algebra of the braid group to the Hecke algebra that sends
the Artin generator `σ i` to `c⁻¹ • T i`. -/
noncomputable def heckeBraidAlgHom :
    MonoidAlgebra K (Braid.BraidGroup k) →ₐ[K] HeckeAlgebraB K a b k :=
  MonoidAlgebra.lift K (HeckeAlgebraB K a b k) (Braid.BraidGroup k)
    ((Units.coeHom (HeckeAlgebraB K a b k)).comp (heckeBraidHom a b hb c hc))

/-- The algebra map on the group algebra sends a braid to its image in the Hecke algebra. -/
theorem heckeBraidAlgHom_of (β : Braid.BraidGroup k) :
    heckeBraidAlgHom a b hb c hc (MonoidAlgebra.of K (Braid.BraidGroup k) β) =
      ((heckeBraidHom a b hb c hc β : (HeckeAlgebraB K a b k)ˣ) : HeckeAlgebraB K a b k) := by
  rw [heckeBraidAlgHom, MonoidAlgebra.lift_of]
  rfl

variable (r : MonoidAlgebra K (Braid.BraidGroup k) → MonoidAlgebra K (Braid.BraidGroup k) → Prop)

/-- A quotient of the group algebra of the braid group is isomorphic to the Hecke algebra
`HeckeAlgebraB K a b k`, the generator `T i` going to `c • σ_i`, when the relation holds in the
Hecke algebra for the rescaled generators `c⁻¹ • T i` and the classes `c • σ_i` satisfy the
quadratic relation of the Hecke algebra. -/
noncomputable def heckeEquivQuot
    (h1 : ∀ u v, r u v → heckeBraidAlgHom a b hb c hc u = heckeBraidAlgHom a b hb c hc v)
    (h2 : ∀ i : Fin (k - 1), (c • braidClass r (Braid.BraidGroup.σ i)) *
      (c • braidClass r (Braid.BraidGroup.σ i)) =
        a • (c • braidClass r (Braid.BraidGroup.σ i)) + algebraMap K (RingQuot r) b) :
    HeckeAlgebraB K a b k ≃ₐ[K] RingQuot r :=
  AlgEquiv.ofAlgHom
    (HeckeAlgebraB.lift a b (fun i => c • braidClass r (Braid.BraidGroup.σ i)) h2
      (fun i j h => by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
          ← map_mul, ← map_mul, ← map_mul, ← map_mul, Braid.BraidGroup.σ_braid h.symm])
      (fun i j h => by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, ← map_mul, ← map_mul,
          Braid.BraidGroup.σ_comm h]))
    (RingQuot.liftAlgHom K ⟨heckeBraidAlgHom a b hb c hc, h1⟩)
    (by
      apply quot_algHom_ext
      intro i
      have h3 : RingQuot.liftAlgHom K ⟨heckeBraidAlgHom a b hb c hc, h1⟩
          (braidClass r (Braid.BraidGroup.σ i)) = c⁻¹ • HeckeAlgebraB.T a b i := by
        change RingQuot.liftAlgHom K ⟨heckeBraidAlgHom a b hb c hc, h1⟩
          (RingQuot.mkAlgHom K r (MonoidAlgebra.of K _ (Braid.BraidGroup.σ i))) = _
        rw [RingQuot.liftAlgHom_mkAlgHom_apply, heckeBraidAlgHom_of, heckeBraidHom_σ]
      rw [AlgHom.comp_apply, h3, map_smul, HeckeAlgebraB.lift_T, smul_smul, inv_mul_cancel₀ hc,
        one_smul]
      rfl)
    (by
      apply HeckeAlgebraB.algHom_ext
      intro i
      rw [AlgHom.comp_apply, HeckeAlgebraB.lift_T, map_smul]
      change c • RingQuot.liftAlgHom K ⟨heckeBraidAlgHom a b hb c hc, h1⟩
          (RingQuot.mkAlgHom K r (MonoidAlgebra.of K _ (Braid.BraidGroup.σ i))) = _
      rw [RingQuot.liftAlgHom_mkAlgHom_apply, heckeBraidAlgHom_of, heckeBraidHom_σ, smul_smul,
        mul_inv_cancel₀ hc, one_smul]
      rfl)

/-- The isomorphism sends the generator `T i` to `c • σ_i`. -/
theorem heckeEquivQuot_T (h1) (h2) (i : Fin (k - 1)) :
    heckeEquivQuot a b hb c hc r h1 h2 (HeckeAlgebraB.T a b i) =
      c • braidClass r (Braid.BraidGroup.σ i) :=
  HeckeAlgebraB.lift_T a b _ _ _ _ i

end Hecke

section Skein

variable (t x : K)
  (r : MonoidAlgebra K (Braid.BraidGroup k) → MonoidAlgebra K (Braid.BraidGroup k) → Prop)

/-- If the relation imposes the skein relation on the Artin generators, it holds for their
classes. -/
theorem braidClass_skein
    (hr : ∀ i : Fin (k - 1),
      r (t • MonoidAlgebra.of K (Braid.BraidGroup k) (Braid.BraidGroup.σ i) -
        t⁻¹ • MonoidAlgebra.of K (Braid.BraidGroup k) (Braid.BraidGroup.σ i)⁻¹)
        (x • MonoidAlgebra.of K (Braid.BraidGroup k) 1)) (i : Fin (k - 1)) :
    t • braidClass r (Braid.BraidGroup.σ i) - t⁻¹ • braidClass r (Braid.BraidGroup.σ i)⁻¹ =
      x • (1 : RingQuot r) := by
  have h' := RingQuot.mkAlgHom_rel K (hr i)
  rw [map_sub, map_smul, map_smul, map_smul, map_one, map_one] at h'
  exact h'

/-- The skein relation at a crossing in the middle of a braid. -/
theorem braidClass_skein_mul
    (hr : ∀ i : Fin (k - 1),
      r (t • MonoidAlgebra.of K (Braid.BraidGroup k) (Braid.BraidGroup.σ i) -
        t⁻¹ • MonoidAlgebra.of K (Braid.BraidGroup k) (Braid.BraidGroup.σ i)⁻¹)
        (x • MonoidAlgebra.of K (Braid.BraidGroup k) 1))
    (β γ : Braid.BraidGroup k) (i : Fin (k - 1)) :
    t • braidClass r (β * Braid.BraidGroup.σ i * γ) -
        t⁻¹ • braidClass r (β * (Braid.BraidGroup.σ i)⁻¹ * γ) =
      x • braidClass r (β * γ) := by
  have h := congrArg (fun y => braidClass r β * y * braidClass r γ) (braidClass_skein t x r hr i)
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one] at h
  rw [map_mul, map_mul, map_mul, map_mul, map_mul]
  exact h

/-- The quadratic relation for the class of an Artin generator that follows from the skein
relation when `t ≠ 0`. -/
theorem braidClass_σ_mul_self
    (hr : ∀ i : Fin (k - 1),
      r (t • MonoidAlgebra.of K (Braid.BraidGroup k) (Braid.BraidGroup.σ i) -
        t⁻¹ • MonoidAlgebra.of K (Braid.BraidGroup k) (Braid.BraidGroup.σ i)⁻¹)
        (x • MonoidAlgebra.of K (Braid.BraidGroup k) 1)) (ht : t ≠ 0) (i : Fin (k - 1)) :
    braidClass r (Braid.BraidGroup.σ i) * braidClass r (Braid.BraidGroup.σ i) =
      (x * t⁻¹) • braidClass r (Braid.BraidGroup.σ i) + (t⁻¹ * t⁻¹) • (1 : RingQuot r) := by
  have h := congrArg (fun y => t⁻¹ • (y * braidClass r (Braid.BraidGroup.σ i)))
    (braidClass_skein t x r hr i)
  simp only [sub_mul, smul_mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul, smul_sub,
    smul_smul, inv_mul_cancel₀ ht, one_smul] at h
  rw [map_mul] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h, mul_comm t⁻¹ x]

/-- If the relation imposes nothing but the skein relation on the Artin generators, a
homomorphism from the braid group to the multiplicative monoid of an algebra that satisfies the
skein relation on the Artin generators extends to an algebra map out of the quotient. -/
noncomputable def skeinLift
    (hr : ∀ u v, r u v → ∃ i : Fin (k - 1),
      u = t • MonoidAlgebra.of K (Braid.BraidGroup k) (Braid.BraidGroup.σ i) -
        t⁻¹ • MonoidAlgebra.of K (Braid.BraidGroup k) (Braid.BraidGroup.σ i)⁻¹ ∧
      v = x • MonoidAlgebra.of K (Braid.BraidGroup k) 1)
    {A : Type*} [Ring A] [Algebra K A] (f : Braid.BraidGroup k →* A)
    (hf : ∀ i : Fin (k - 1), t • f (Braid.BraidGroup.σ i) - t⁻¹ • f (Braid.BraidGroup.σ i)⁻¹ =
      x • (1 : A)) : RingQuot r →ₐ[K] A :=
  RingQuot.liftAlgHom K ⟨MonoidAlgebra.lift K A (Braid.BraidGroup k) f, by
    intro u v huv
    obtain ⟨i, rfl, rfl⟩ := hr u v huv
    rw [map_sub, map_smul, map_smul, map_smul, MonoidAlgebra.lift_of, MonoidAlgebra.lift_of,
      MonoidAlgebra.lift_of, map_one]
    exact hf i⟩

/-- The extension sends the class of a braid to its image. -/
theorem skeinLift_braidClass (hr) {A : Type*} [Ring A] [Algebra K A]
    (f : Braid.BraidGroup k →* A) (hf) (β : Braid.BraidGroup k) :
    skeinLift t x r hr f hf (braidClass r β) = f β := by
  change RingQuot.liftAlgHom K _ (RingQuot.mkAlgHom K _ (MonoidAlgebra.of K _ β)) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, MonoidAlgebra.lift_of]

/-- The second parameter of the matching Hecke algebra is not zero. -/
theorem hecke_b_ne_zero {t : K} {c : K} (hc : c ≠ 0) {b : K}
    (hb : b * (t * t) = c * c) : b ≠ 0 := by
  rintro rfl
  rw [zero_mul] at hb
  exact mul_ne_zero hc hc hb.symm

/-- If the relation imposes exactly the skein relation on the Artin generators and `t ≠ 0`, the
quotient is isomorphic to the Hecke algebra with quadratic relation `T * T = a • T + b`, the
generator `T i` going to `c • σ_i`, where `a * t = c * x` and `b * t ^ 2 = c ^ 2`. -/
noncomputable def heckeEquivSkein
    (hr₁ : ∀ i : Fin (k - 1),
      r (t • MonoidAlgebra.of K (Braid.BraidGroup k) (Braid.BraidGroup.σ i) -
        t⁻¹ • MonoidAlgebra.of K (Braid.BraidGroup k) (Braid.BraidGroup.σ i)⁻¹)
        (x • MonoidAlgebra.of K (Braid.BraidGroup k) 1))
    (hr₂ : ∀ u v, r u v → ∃ i : Fin (k - 1),
      u = t • MonoidAlgebra.of K (Braid.BraidGroup k) (Braid.BraidGroup.σ i) -
        t⁻¹ • MonoidAlgebra.of K (Braid.BraidGroup k) (Braid.BraidGroup.σ i)⁻¹ ∧
      v = x • MonoidAlgebra.of K (Braid.BraidGroup k) 1)
    (ht : t ≠ 0) (c : K) (hc : c ≠ 0) (a b : K) (ha : a * t = c * x)
    (hb : b * (t * t) = c * c) : HeckeAlgebraB K a b k ≃ₐ[K] RingQuot r :=
  heckeEquivQuot a b (hecke_b_ne_zero hc hb) c hc r
    (by
      intro u v huv
      obtain ⟨i, rfl, rfl⟩ := hr₂ u v huv
      rw [map_sub, map_smul, map_smul, map_smul, heckeBraidAlgHom_of, heckeBraidAlgHom_of,
        heckeBraidAlgHom_of, heckeBraidHom_σ, heckeBraidHom_σ_inv, map_one, Units.val_one,
        smul_smul, smul_smul, smul_sub, smul_smul]
      have hb0 : b ≠ 0 := hecke_b_ne_zero hc hb
      have e1 : t⁻¹ * (c * b⁻¹) = t * c⁻¹ := by
        field_simp
        linear_combination (-1 : K) * hb
      have e2 : t * c⁻¹ * a = x := by
        field_simp
        linear_combination ha
      rw [e1, e2, sub_sub_cancel])
    (by
      intro i
      have hb0 : b ≠ 0 := hecke_b_ne_zero hc hb
      rw [smul_mul_smul_comm, braidClass_σ_mul_self t x r hr₁ ht i, smul_add, smul_smul,
        smul_smul, smul_smul, Algebra.algebraMap_eq_smul_one]
      have e1 : c * c * (x * t⁻¹) = a * c := by
        field_simp
        linear_combination (-1 : K) * ha
      have e2 : c * c * (t⁻¹ * t⁻¹) = b := by
        field_simp
        linear_combination (-1 : K) * hb
      rw [e1, e2])

/-- The isomorphism sends the generator `T i` to `c • σ_i`. -/
theorem heckeEquivSkein_T (hr₁) (hr₂) (ht : t ≠ 0) (c : K) (hc : c ≠ 0) (a b : K)
    (ha : a * t = c * x) (hb : b * (t * t) = c * c) (i : Fin (k - 1)) :
    heckeEquivSkein t x r hr₁ hr₂ ht c hc a b ha hb (HeckeAlgebraB.T a b i) =
      c • braidClass r (Braid.BraidGroup.σ i) :=
  heckeEquivQuot_T a b _ c hc r _ _ i

/-- The inverse isomorphism sends the class of `σ i` to `c⁻¹ • T i`. -/
theorem heckeEquivSkein_symm_braidClass_σ (hr₁) (hr₂) (ht : t ≠ 0) (c : K) (hc : c ≠ 0)
    (a b : K) (ha : a * t = c * x) (hb : b * (t * t) = c * c) (i : Fin (k - 1)) :
    (heckeEquivSkein t x r hr₁ hr₂ ht c hc a b ha hb).symm
        (braidClass r (Braid.BraidGroup.σ i)) = c⁻¹ • HeckeAlgebraB.T a b i := by
  rw [AlgEquiv.symm_apply_eq, map_smul, heckeEquivSkein_T, smul_smul, inv_mul_cancel₀ hc,
    one_smul]

/-- If the relation imposes exactly the skein relation on the Artin generators and `t ≠ 0`, the
quotient has dimension `k !`. -/
theorem finrank_ringQuot_skein
    (hr₁ : ∀ i : Fin (k - 1),
      r (t • MonoidAlgebra.of K (Braid.BraidGroup k) (Braid.BraidGroup.σ i) -
        t⁻¹ • MonoidAlgebra.of K (Braid.BraidGroup k) (Braid.BraidGroup.σ i)⁻¹)
        (x • MonoidAlgebra.of K (Braid.BraidGroup k) 1))
    (hr₂ : ∀ u v, r u v → ∃ i : Fin (k - 1),
      u = t • MonoidAlgebra.of K (Braid.BraidGroup k) (Braid.BraidGroup.σ i) -
        t⁻¹ • MonoidAlgebra.of K (Braid.BraidGroup k) (Braid.BraidGroup.σ i)⁻¹ ∧
      v = x • MonoidAlgebra.of K (Braid.BraidGroup k) 1)
    (ht : t ≠ 0) : Module.finrank K (RingQuot r) = k.factorial := by
  have e := heckeEquivSkein t x r hr₁ hr₂ ht t ht x 1 (mul_comm x t) (one_mul _)
  rw [← e.toLinearEquiv.finrank_eq, HeckeAlgebraB.finrank_eq_factorial]

end Skein

end Homfly
