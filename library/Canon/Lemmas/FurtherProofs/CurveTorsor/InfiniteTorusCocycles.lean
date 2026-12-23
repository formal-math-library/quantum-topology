/-
Cocycles of an infinite Galois group with values in a torus.
-/
import Canon.Lemmas.FurtherProofs.CurveTorsor.TorusCocycles
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Cocycles of infinite Galois groups with values in a torus

A cocycle of the Galois group of `Ω` over `K` with values in a torus that is trivial on an open
subgroup comes from a finite Galois extension, where norms decide.

## Main results

* `CurveTorsor.exists_forall_eq_div_of_isGalois`
-/

namespace CurveTorsor

variable {K Ω X : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **Cocycles with values in a torus over an infinite extension** are trivial if they are trivial
on the automorphisms over a finite normal extension `E` and norms of `E` are surjective. -/
theorem exists_forall_eq_div_of_isGalois (E : IntermediateField K Ω) [FiniteDimensional K E]
    [Normal K E] (hN : ∀ F : IntermediateField K E, Function.Surjective (Algebra.norm F : E → F))
    (ρ : (Ω ≃ₐ[K] Ω) →* (X ≃ₗ[ℤ] X)) (t : (Ω ≃ₐ[K] Ω) → Multiplicative X →* Ωˣ)
    (ht : ∀ σ τ x, t (σ * τ) (.ofAdd x) =
      t σ (.ofAdd x) * Units.map (σ : Ω →* Ω) (t τ (.ofAdd (ρ σ⁻¹ x))))
    (hρ : ∀ σ ∈ E.fixingSubgroup, ρ σ = 1) (ht1 : ∀ σ ∈ E.fixingSubgroup, t σ = 1) :
    ∃ s : Multiplicative X →* Ωˣ, ∀ σ x, t σ (.ofAdd x) =
      s (.ofAdd x) / Units.map (σ : Ω →* Ω) (s (.ofAdd (ρ σ⁻¹ x))) := by
  have : IsGalois K E := ⟨⟩
  let r : (Ω ≃ₐ[K] Ω) →* (E ≃ₐ[K] E) := AlgEquiv.restrictNormalHom E
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective Ω
  have hker : r.ker = E.fixingSubgroup := IntermediateField.restrictNormalHom_ker E
  have hσ : ∀ σ (c : E), ((r σ c : E) : Ω) = σ c := AlgEquiv.restrictNormalHom_apply E
  have h1 : ∀ σ, ∀ τ ∈ E.fixingSubgroup, t (σ * τ) = t σ := fun σ τ h => MonoidHom.ext fun x => by
    rw [← ofAdd_toAdd x, ht, ht1 τ h, MonoidHom.one_apply, map_one, mul_one]
  have hE : ∀ σ x, (t σ x : Ω) ∈ E := fun σ x => by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E]
    intro τ
    have hn : σ⁻¹ * τ * σ ∈ E.fixingSubgroup :=
      hker.le (by simpa using r.normal_ker.conj_mem τ (hker.ge τ.2) σ⁻¹)
    have h := h1 σ _ hn
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul] at h
    have h2 := ht τ σ x.toAdd
    rw [h, ht1 τ τ.2, hρ _ (inv_mem τ.2), MonoidHom.one_apply, one_mul] at h2
    exact (congrArg Units.val h2).symm
  choose L hL using hr
  have hLr : ∀ σ, L (r σ) * ((L (r σ))⁻¹ * σ) = σ := fun σ => mul_inv_cancel_left _ _
  have hLm : ∀ σ, (L (r σ))⁻¹ * σ ∈ E.fixingSubgroup := fun σ => by
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hL, inv_mul_cancel]
  have hρL : ∀ σ, ρ (L (r σ)) = ρ σ := fun σ => by
    conv_rhs => rw [← hLr σ, map_mul, hρ _ (hLm σ), mul_one]
  have htL : ∀ σ, t (L (r σ)) = t σ := fun σ => by
    conv_rhs => rw [← hLr σ, h1 _ _ (hLm σ)]
  let t' : (E ≃ₐ[K] E) → Multiplicative X →* Eˣ := fun σ => MonoidHom.toHomUnits
    { toFun x := ⟨t (L σ) x, hE _ x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' x y := Subtype.ext (by simp) }
  have ht' : ∀ σ x, Units.map (algebraMap E Ω : E →* Ω) (t' (r σ) x) = t σ x := fun σ x =>
    Units.ext (congrArg (fun u => ((u x : Ωˣ) : Ω)) (htL σ))
  have hinj : Function.Injective (Units.map (algebraMap E Ω : E →* Ω)) :=
    Units.map_injective (algebraMap E Ω).injective
  have hcomm : ∀ σ (u : Eˣ), Units.map (algebraMap E Ω : E →* Ω) (Units.map (r σ : E →* E) u) =
      Units.map (σ : Ω →* Ω) (Units.map (algebraMap E Ω : E →* Ω) u) := fun σ u =>
    Units.ext (hσ σ u)
  let ρ' : (E ≃ₐ[K] E) →* (X ≃ₗ[ℤ] X) := MonoidHom.mk' (fun σ => ρ (L σ)) fun σ τ => by
    obtain ⟨σ, rfl⟩ : ∃ σ', r σ' = σ := ⟨_, hL σ⟩
    obtain ⟨τ, rfl⟩ : ∃ τ', r τ' = τ := ⟨_, hL τ⟩
    rw [← map_mul, hρL, hρL, hρL, map_mul]
  obtain ⟨s, hs⟩ := exists_forall_eq_div hN ρ' t' fun σ τ x => hinj <| by
    obtain ⟨σ, rfl⟩ : ∃ σ', r σ' = σ := ⟨_, hL σ⟩
    obtain ⟨τ, rfl⟩ : ∃ τ', r τ' = τ := ⟨_, hL τ⟩
    rw [← map_inv r, map_mul (Units.map _), hcomm, ← map_mul r, ht', ht', ht', ht]
    exact congrArg (fun u => t σ (.ofAdd x) * Units.map (σ : Ω →* Ω) (t τ (.ofAdd (u x))))
      (hρL σ⁻¹).symm
  refine ⟨(Units.map (algebraMap E Ω : E →* Ω)).comp s, fun σ x => ?_⟩
  rw [← ht', hs, map_div, hcomm, ← map_inv]
  exact congrArg (fun u => Units.map (algebraMap E Ω : E →* Ω) (s (.ofAdd x)) / Units.map
    (σ : Ω →* Ω) (Units.map (algebraMap E Ω : E →* Ω) (s (.ofAdd (u x))))) (hρL σ⁻¹)

end CurveTorsor
