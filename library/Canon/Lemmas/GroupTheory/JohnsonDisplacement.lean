/-
Automorphisms of a nilpotent group that are trivial modulo the last term of its series.
-/
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Nilpotent

/-!
# The displacement of an automorphism trivial modulo the last lower central term

Let `Q` be a group whose term `k + 1` of the lower central series is trivial, `k ≥ 1`, and `θ` an
automorphism of `Q` that moves every element only by an element of the term `k`, which is
central.  Then `x ↦ θ x * x⁻¹` is a homomorphism that factors through the abelianisation, it is
additive in `θ`, and it is trivial only for the identity.  This is the algebra of the Johnson
homomorphisms.

## Main results

* `MulAut.exists_displacement`: the homomorphism on the abelianisation.
* `MulAut.mul_apply_mul_inv`: the displacement of a composite.
* `MulAut.apply_mul_inv_eq_one_iff`: trivial displacement characterises the identity.
* `Subgroup.lowerCentralSeries_quotient_eq_bot`: the quotients to which this applies.
-/

open scoped commutatorElement

variable {Q : Type*} [Group Q] {k : ℕ}

/-- The last non-trivial term of the lower central series is central. -/
theorem Subgroup.lowerCentralSeries_le_center_of_succ_eq_bot
    (hQ : (⊤ : Subgroup Q).lowerCentralSeries (k + 1) = ⊥) :
    (⊤ : Subgroup Q).lowerCentralSeries k ≤ Subgroup.center Q := by
  intro z hz
  rw [Subgroup.mem_center_iff]
  intro g
  have h : ⁅z, g⁆ ∈ (⊤ : Subgroup Q).lowerCentralSeries (k + 1) :=
    Subgroup.commutator_mem_commutator hz (Subgroup.mem_top g)
  rw [hQ, Subgroup.mem_bot] at h
  exact (commutatorElement_eq_one_iff_mul_comm.1 h).symm

namespace MulAut

/-- An automorphism that is trivial modulo the central last term moves elements by a homomorphism
with values in that term. -/
theorem displacement_mul (hQ : (⊤ : Subgroup Q).lowerCentralSeries (k + 1) = ⊥) (θ : MulAut Q)
    (hθ : ∀ x, θ x * x⁻¹ ∈ (⊤ : Subgroup Q).lowerCentralSeries k) (x y : Q) :
    θ (x * y) * (x * y)⁻¹ = θ x * x⁻¹ * (θ y * y⁻¹) := by
  have hc := Subgroup.mem_center_iff.1
    (Subgroup.lowerCentralSeries_le_center_of_succ_eq_bot hQ (hθ y)) x⁻¹
  rw [map_mul, mul_inv_rev]
  calc θ x * θ y * (y⁻¹ * x⁻¹) = θ x * ((θ y * y⁻¹) * x⁻¹) := by group
    _ = θ x * x⁻¹ * (θ y * y⁻¹) := by rw [← hc]; group

/-- The displacement as a homomorphism on the abelianisation. -/
theorem exists_displacement (hQ : (⊤ : Subgroup Q).lowerCentralSeries (k + 1) = ⊥)
    (θ : MulAut Q) (hθ : ∀ x, θ x * x⁻¹ ∈ (⊤ : Subgroup Q).lowerCentralSeries k) :
    ∃ τ : Abelianization Q →* (⊤ : Subgroup Q).lowerCentralSeries k,
      ∀ x, (τ (Abelianization.of x) : Q) = θ x * x⁻¹ := by
  let Z := (⊤ : Subgroup Q).lowerCentralSeries k
  let _ : CommGroup Z :=
    { (inferInstance : Group Z) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.1
        (Subgroup.lowerCentralSeries_le_center_of_succ_eq_bot hQ b.2) a) }
  exact ⟨Abelianization.lift (MonoidHom.mk' (fun x => (⟨_, hθ x⟩ : Z))
      fun x y => Subtype.ext (displacement_mul hQ θ hθ x y)), fun _ => rfl⟩

/-- An automorphism trivial modulo the last term fixes the commutator subgroup pointwise. -/
theorem apply_eq_self_of_mem_commutator (hQ : (⊤ : Subgroup Q).lowerCentralSeries (k + 1) = ⊥)
    (θ : MulAut Q) (hθ : ∀ x, θ x * x⁻¹ ∈ (⊤ : Subgroup Q).lowerCentralSeries k) {x : Q}
    (hx : x ∈ _root_.commutator Q) : θ x = x := by
  obtain ⟨τ, hτ⟩ := exists_displacement hQ θ hθ
  have h := hτ x
  rw [show Abelianization.of x = 1 from (QuotientGroup.eq_one_iff x).2 hx, map_one,
    Subgroup.coe_one] at h
  exact mul_inv_eq_one.1 h.symm

/-- The displacement of a composite is the product of the displacements, for `k ≥ 1`. -/
theorem mul_apply_mul_inv (hQ : (⊤ : Subgroup Q).lowerCentralSeries (k + 1) = ⊥) (hk : 1 ≤ k)
    (θ φ : MulAut Q) (hθ : ∀ x, θ x * x⁻¹ ∈ (⊤ : Subgroup Q).lowerCentralSeries k)
    (hφ : ∀ x, φ x * x⁻¹ ∈ (⊤ : Subgroup Q).lowerCentralSeries k) (x : Q) :
    (θ * φ) x * x⁻¹ = θ x * x⁻¹ * (φ x * x⁻¹) := by
  have hfix : θ (φ x * x⁻¹) = φ x * x⁻¹ := by
    refine apply_eq_self_of_mem_commutator hQ θ hθ ?_
    rw [← Subgroup.top_lowerCentralSeries_one]
    exact Subgroup.lowerCentralSeries_antitone _ hk (hφ x)
  have hc := Subgroup.mem_center_iff.1
    (Subgroup.lowerCentralSeries_le_center_of_succ_eq_bot hQ (hφ x)) (θ x * x⁻¹)
  rw [MulAut.mul_apply, hc]
  conv_lhs => rw [show φ x = φ x * x⁻¹ * x by group, map_mul, hfix]
  group

/-- The displacement is trivial exactly for the identity. -/
theorem apply_mul_inv_eq_one_iff (θ : MulAut Q) : (∀ x, θ x * x⁻¹ = 1) ↔ θ = 1 := by
  refine ⟨fun h => MulEquiv.ext fun x => mul_inv_eq_one.1 (h x), ?_⟩
  rintro rfl x
  exact mul_inv_cancel x

end MulAut

/-- In the quotient of a group by a term of the lower central series that term vanishes. -/
theorem Subgroup.lowerCentralSeries_quotient_eq_bot (G : Type*) [Group G] (m : ℕ) :
    (⊤ : Subgroup (G ⧸ (⊤ : Subgroup G).lowerCentralSeries m)).lowerCentralSeries m = ⊥ := by
  have h : ((⊤ : Subgroup G).lowerCentralSeries m).map
      (QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries m)) = ⊥ :=
    QuotientGroup.map_mk'_self _
  rwa [Subgroup.map_lowerCentralSeries,
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h
