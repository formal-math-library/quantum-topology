/-
Cocycles of the class of the origin, for all dimensions.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.SupportedCup
import Canon.Lemmas.OpenCochains.Thom.Fibres

/-!
# The class of the origin

In the degree twice the dimension, the classes of a complex vector space relative to the vectors
other than zero are the multiples of the class of the origin.

## Main definitions

* `GromovWitten.originCochain`: a cocycle of the class of the origin, for all dimensions.

## Main results

* `GromovWitten.exists_sub_smul_originCochain_mem`: all classes are multiples of it.
-/

open AlgebraicTopology OpenCochains Set

noncomputable section

namespace GromovWitten

/-- A cocycle of the **class of the origin**.  For the dimension zero it is the constant one. -/
def originCochain : ∀ v : ℕ, singularCochain (Fin v → ℂ) ℂ (2 * v)
  | 0 => fun _ => 1
  | m + 1 => (originClass ℂ m).out.1

/-- It is a relative cocycle. -/
theorem originCochain_mem : ∀ v : ℕ,
    originCochain v ∈ relativeCocycles ℂ (Fin v → ℂ) ℂ ({0}ᶜ : Set (Fin v → ℂ)) (2 * v)
  | 0 => functionCochain_one_mem_relativeCocycles ℂ (compl_empty_iff.2 (eq_univ_of_forall fun _ =>
      Subsingleton.elim _ _))
  | m + 1 => (originClass ℂ m).out.2

/-- **All classes are multiples of the class of the origin.** -/
theorem exists_sub_smul_originCochain_mem : ∀ {v : ℕ} {φ : singularCochain (Fin v → ℂ) ℂ (2 * v)},
    φ ∈ relativeCocycles ℂ (Fin v → ℂ) ℂ ({0}ᶜ : Set (Fin v → ℂ)) (2 * v) →
      ∃ c : ℂ, φ - c • originCochain v ∈
        relativeCoboundaries ℂ (Fin v → ℂ) ℂ ({0}ᶜ : Set (Fin v → ℂ)) (2 * v)
  | 0, φ, _ => by
    refine ⟨φ (SingularSimplex.vertexAt 0), mem_of_eq_of_mem (funext fun σ => ?_)
      (Submodule.zero_mem _)⟩
    obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt σ
    rw [Subsingleton.elim x 0]
    change φ _ - φ _ * 1 = 0
    ring
  | m + 1, φ, hφ => by
    obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _
      (relativeCohomology.map ℂ ℂ (2 * (m + 1)) (vectorPart Unit m) (mapsTo_vectorPart m)
        (originClass ℂ m))
    have hp := (relativeCocycleMap ℂ ℂ (2 * (m + 1)) (vectorPart Unit m) (mapsTo_vectorPart m)
      ⟨φ, hφ⟩).2
    obtain ⟨a, e, -, he⟩ := (hasThomIso_trivial m η hη).exists_of_eq (zero_add (2 * m + 1))
      ⟨_, hp.1⟩ hp.2
    let j : C(Fin (m + 1) → ℂ, Unit × (Fin (m + 1) → ℂ)) := .prodMk (.const _ ()) (.id _)
    have hj : MapsTo j ({0}ᶜ : Set (Fin (m + 1) → ℂ)) (offZeroSection Unit m) := fun _ h => h
    have h1 : singularCochainMap ℂ ℂ (2 * (m + 1)) j η.1 - originCochain (m + 1) ∈
        relativeCoboundaries ℂ (Fin (m + 1) → ℂ) ℂ ({0}ᶜ : Set (Fin (m + 1) → ℂ))
          (2 * (m + 1)) := by
      refine (relativeCohomology.mk_eq_mk_iff (relativeCocycleMap ℂ ℂ (2 * (m + 1)) j hj η)
        (originClass ℂ m).out).1 ?_
      have hid : MapsTo ((vectorPart Unit m).comp j) ({0}ᶜ : Set (Fin (m + 1) → ℂ))
        ({0}ᶜ : Set (Fin (m + 1) → ℂ)) := fun _ h => h
      rw [← relativeCohomology.map_mk, hη, relativeCohomology.map_map ℂ ℂ _ _ _ _ _ _ hid]
      exact (LinearMap.congr_fun (relativeCohomology.map_id ..) _).trans (Quotient.out_eq _).symm
    refine ⟨a.1 (SingularSimplex.vertexAt ()), mem_of_eq_of_mem ?_ (Submodule.add_mem _
      (Submodule.smul_mem _ (a.1 (SingularSimplex.vertexAt ())) h1)
      (mem_relativeCoboundaries_succ_iff.2 ⟨singularCochainMap ℂ ℂ (2 * m + 1) j e.1,
        singularCochainMap_mem_relativeCochains_of_mapsTo ℂ ℂ _ j hj e.2, rfl⟩))⟩
    have h2 := congrArg (singularCochainMap ℂ ℂ (2 * m + 1 + 1) j) he
    rw [map_add, singularCochainMap_cupApp_zero j (b := ()) (fun _ => rfl),
      singularCochainMap_singularCoboundary] at h2
    have h3 := LinearMap.congr_fun (singularCochainMap_comp ℂ ℂ (2 * (m + 1)) (vectorPart Unit m) j)
      φ
    refine (congrArg (· - _) (h3.trans h2)).trans ?_
    rw [smul_sub]
    exact add_sub_right_comm _ _ _

end GromovWitten
