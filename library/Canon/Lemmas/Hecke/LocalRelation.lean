import Canon.Hecke.BraidQuotient
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# The Hecke algebra by the local skein relation

The skein algebra of braids is defined as the quotient of the group algebra of the braid group by
the two-sided ideal of the skein relation at the Artin generators.  As a module it is the quotient
of the formal linear combinations of braids by the relation at the crossings of all braids.

## Main results

* `Homfly.SkeinAlgebra.mkAlgHom_eq_zero_iff_mem_span`: the linear combinations of braids that
  vanish in the skein algebra.
* `Hecke.BraidQuotient.exists_linearEquiv_crossings`: the Hecke algebra is the space of formal
  linear combinations of braids modulo the skein relation at every crossing.
-/

open Braid.BraidGroup (σ)

namespace Homfly.SkeinAlgebra

variable {R : Type*} [CommRing R] (t x : R) (k : ℕ)

/-- The differences of the two sides of the skein relation at the crossings of braids. -/
def crossingRelators : Set (MonoidAlgebra R (Braid.BraidGroup k)) :=
  {u | ∃ (β γ : Braid.BraidGroup k) (i : Fin (k - 1)),
    u = t • MonoidAlgebra.of R _ (β * σ i * γ) -
      Ring.inverse t • MonoidAlgebra.of R _ (β * (σ i)⁻¹ * γ) - x • MonoidAlgebra.of R _ (β * γ)}

/-- The span of the relations at the crossings of braids is an ideal. -/
theorem mul_mem_span_crossingRelators (a : MonoidAlgebra R (Braid.BraidGroup k))
    {u : MonoidAlgebra R (Braid.BraidGroup k)}
    (hu : u ∈ Submodule.span R (crossingRelators t x k)) :
    a * u ∈ Submodule.span R (crossingRelators t x k) ∧
      u * a ∈ Submodule.span R (crossingRelators t x k) := by
  induction a using MonoidAlgebra.induction_on with
  | of α =>
    constructor
    · refine Submodule.span_induction (p := fun v _ => MonoidAlgebra.of R _ α * v ∈ _)
        ?_ (by simp) (fun _ _ _ _ h h' => ?_) (fun c _ _ h => ?_) hu
      · rintro _ ⟨β, γ, i, rfl⟩
        refine Submodule.subset_span ⟨α * β, γ, i, ?_⟩
        simp only [mul_sub, mul_smul_comm, ← map_mul, mul_assoc]
      · rw [mul_add]
        exact add_mem h h'
      · rw [mul_smul_comm]
        exact Submodule.smul_mem _ c h
    · refine Submodule.span_induction (p := fun v _ => v * MonoidAlgebra.of R _ α ∈ _)
        ?_ (by simp) (fun _ _ _ _ h h' => ?_) (fun c _ _ h => ?_) hu
      · rintro _ ⟨β, γ, i, rfl⟩
        refine Submodule.subset_span ⟨β, γ * α, i, ?_⟩
        simp only [sub_mul, smul_mul_assoc, ← map_mul, mul_assoc]
      · rw [add_mul]
        exact add_mem h h'
      · rw [smul_mul_assoc]
        exact Submodule.smul_mem _ c h
  | add f g hf hg =>
    rw [add_mul, mul_add]
    exact ⟨add_mem hf.1 hg.1, add_mem hf.2 hg.2⟩
  | smul r f hf =>
    rw [smul_mul_assoc, mul_smul_comm]
    exact ⟨Submodule.smul_mem _ r hf.1, Submodule.smul_mem _ r hf.2⟩

/-- **The skein algebra by local relations**: a linear combination of braids vanishes in the skein
algebra exactly when it is a linear combination of differences of the two sides of the skein
relation at a crossing of a braid. -/
theorem mkAlgHom_eq_zero_iff_mem_span {u : MonoidAlgebra R (Braid.BraidGroup k)} :
    (RingQuot.mkAlgHom R (skeinRel R t x k) u : SkeinAlgebra R t x k) = 0 ↔
      u ∈ Submodule.span R (crossingRelators t x k) := by
  constructor
  · intro hu
    let I : TwoSidedIdeal (MonoidAlgebra R (Braid.BraidGroup k)) :=
      .mk' (Submodule.span R (crossingRelators t x k)) (zero_mem _) add_mem neg_mem
        (fun h => (mul_mem_span_crossingRelators t x k _ h).1)
        fun h => (mul_mem_span_crossingRelators t x k _ h).2
    have hI {v} : v ∈ I ↔ v ∈ Submodule.span R (crossingRelators t x k) :=
      TwoSidedIdeal.mem_mk' _ _ _ _ _ _ v
    have hr ⦃a b : MonoidAlgebra R (Braid.BraidGroup k)⦄ (h : skeinRel R t x k a b) :
        I.ringCon.mk' a = I.ringCon.mk' b := by
      obtain ⟨i, rfl, rfl⟩ := h
      rw [← sub_eq_zero, ← map_sub, ← TwoSidedIdeal.mem_ker, TwoSidedIdeal.ker_ringCon_mk', hI]
      exact Submodule.subset_span ⟨1, 1, i, by simp⟩
    have hu : RingQuot.mkRingHom (skeinRel R t x k) u = 0 := by
      rw [← RingQuot.mkAlgHom_coe R]
      exact hu
    have h := congrArg (RingQuot.lift ⟨I.ringCon.mk', hr⟩) hu
    rw [RingQuot.lift_mkRingHom_apply, map_zero] at h
    rwa [← hI, ← TwoSidedIdeal.ker_ringCon_mk' I, TwoSidedIdeal.mem_ker]
  · intro hu
    refine Submodule.span_le (p := LinearMap.ker
      (RingQuot.mkAlgHom R (skeinRel R t x k)).toLinearMap).2 ?_ hu
    rintro _ ⟨β, γ, i, rfl⟩
    have h := RingQuot.mkAlgHom_rel R (s := skeinRel R t x k) ⟨i, rfl, rfl⟩
    have h := congrArg (fun a => RingQuot.mkAlgHom R (skeinRel R t x k) (MonoidAlgebra.of R _ β) *
      a * RingQuot.mkAlgHom R (skeinRel R t x k) (MonoidAlgebra.of R _ γ)) h
    simp only [← map_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one] at h
    rw [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_sub, h, sub_self]

end Homfly.SkeinAlgebra

namespace Hecke.BraidQuotient

/-- **The Hecke algebra by the local skein relation.**  As a vector space it consists of the formal
linear combinations of braids modulo `A β σ_i γ - A⁻¹ β σ_i⁻¹ γ = (A² - A⁻²) β γ`, the skein
relation at a crossing of a braid. -/
theorem exists_linearEquiv_crossings (A : ℂ) (n : ℕ) :
    ∃ e : (MonoidAlgebra ℂ (Braid.BraidGroup n) ⧸ Submodule.span ℂ
        {u | ∃ (β γ : Braid.BraidGroup n) (i : Fin (n - 1)), u =
          .single (β * σ i * γ) A - .single (β * (σ i)⁻¹ * γ) A⁻¹ -
            .single (β * γ) (A ^ 2 - A⁻¹ ^ 2)}) ≃ₗ[ℂ] BraidQuotient A n,
      ∀ β, e (Submodule.Quotient.mk (.single β 1)) = ofBraid A β := by
  have hs : {u : MonoidAlgebra ℂ (Braid.BraidGroup n) |
      ∃ (β γ : Braid.BraidGroup n) (i : Fin (n - 1)), u =
        .single (β * σ i * γ) A - .single (β * (σ i)⁻¹ * γ) A⁻¹ -
          .single (β * γ) (A ^ 2 - A⁻¹ ^ 2)} =
      Homfly.SkeinAlgebra.crossingRelators A (A ^ 2 - A⁻¹ ^ 2) n := by
    simp [Homfly.SkeinAlgebra.crossingRelators, Ring.inverse_eq_inv']
  have hk : Submodule.span ℂ (Homfly.SkeinAlgebra.crossingRelators A (A ^ 2 - A⁻¹ ^ 2) n) =
      LinearMap.ker (RingQuot.mkAlgHom ℂ (Homfly.skeinRel ℂ A (A ^ 2 - A⁻¹ ^ 2) n)).toLinearMap :=
    Submodule.ext fun u => (Homfly.SkeinAlgebra.mkAlgHom_eq_zero_iff_mem_span _ _ _).symm
  rw [hs]
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (LinearMap.quotKerEquivOfSurjective _
    (RingQuot.mkAlgHom_surjective ℂ _)), fun β => rfl⟩

end Hecke.BraidQuotient
