/-
Modules that become free up to a power of a scalar over a principal ideal domain.
-/
import Canon.Lemmas.Grid.Torsion.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Rank one up to torsion

If copies of a module `M` over a principal ideal domain and as many copies of the ring have maps
both ways whose composites are a power of `v ≠ 0`, then `M` has rank one, its torsion is killed by
that power, and its range distance from the ring is its torsion order.

## Main results

* `Module.exists_functional_eq_zero_iff_mem_torsion`: a functional that vanishes exactly on the
  torsion.
* `Module.powRangeDistance_self_eq_powTorsionOrder`: the distance from the ring.
-/

namespace Module

variable {R : Type*} [CommRing R] [IsDomain R] {v : R} {M : Type*} [AddCommGroup M] [Module R M]
  {ι : Type*} [Finite ι] [Nonempty ι]

/-- **A functional whose kernel is the torsion.** -/
theorem exists_functional_eq_zero_iff_mem_torsion (hv : v ≠ 0) {N : ℕ}
    (F : (ι → M) →ₗ[R] (ι → R)) (E : (ι → R) →ₗ[R] (ι → M))
    (hEF : ∀ x, E (F x) = v ^ N • x) (hFE : ∀ y, F (E y) = v ^ N • y) :
    ∃ φ : M →ₗ[R] R, φ ≠ 0 ∧ ∀ x, φ x = 0 ↔ x ∈ Submodule.torsion R M := by
  classical
  have := Fintype.ofFinite ι
  have hzero : ∀ (ψ : M →ₗ[R] R) x, x ∈ Submodule.torsion R M → ψ x = 0 := fun ψ x hx => by
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).1 (map_mem_torsion ψ hx)
    rw [Submonoid.smul_def, smul_eq_mul] at ha
    exact (mul_eq_zero.1 ha).resolve_left (nonZeroDivisors.ne_zero a.2)
  have hker : ∀ x, F x = 0 → ∀ i, x i ∈ Submodule.torsion R M := fun x hx i =>
    (Submodule.mem_torsion_iff _).2 ⟨⟨v ^ N, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero N hv)⟩, by
      rw [Submonoid.smul_def]
      have h := congrFun (hEF x) i
      rwa [hx, map_zero, Pi.zero_apply, Pi.smul_apply, eq_comm] at h⟩
  have hne : F ≠ 0 := fun h => by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hi := congrFun (hFE (Pi.single i 1)) i
    rw [h, LinearMap.zero_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hi
    exact pow_ne_zero N hv hi.symm
  obtain ⟨i₀, y₀, j₀, hy⟩ : ∃ i₀ y₀ j₀, F (Pi.single i₀ y₀) j₀ ≠ 0 := by
    by_contra! h
    exact hne (LinearMap.pi_ext fun i x => funext fun j => by simpa using h i x j)
  let φ : M →ₗ[R] R := (LinearMap.proj j₀ : (ι → R) →ₗ[R] R).comp
    (F.comp (LinearMap.single R (fun _ : ι => M) i₀))
  have hφ : φ y₀ ≠ 0 := hy
  refine ⟨φ, fun h => hφ (by rw [h, LinearMap.zero_apply]), fun x => ⟨fun hx => ?_, hzero φ x⟩⟩
  by_contra hx'
  let L : (ι → R) × (ι → R) →ₗ[R] (ι → M) := LinearMap.pi fun i =>
    ((LinearMap.toSpanSingleton R M x).comp (LinearMap.proj i)).coprod
      ((LinearMap.toSpanSingleton R M y₀).comp (LinearMap.proj i))
  have hinj : Function.Injective (F ∘ₗ L) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    have ht : ∀ i, p.1 i • x + p.2 i • y₀ ∈ Submodule.torsion R M := fun i => hker (L p) hp i
    have h2 : ∀ i, p.2 i = 0 := fun i => by
      have h := hzero φ _ (ht i)
      rw [map_add, map_smul, map_smul, hx, smul_zero, zero_add, smul_eq_mul] at h
      exact (mul_eq_zero.1 h).resolve_right hφ
    refine Prod.ext (funext fun i => ?_) (funext h2)
    have h := ht i
    rw [h2, zero_smul, add_zero] at h
    by_contra hp1
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).1 h
    rw [Submonoid.smul_def, smul_smul] at ha
    exact hx' ((Submodule.mem_torsion_iff _).2
      ⟨⟨_, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (nonZeroDivisors.ne_zero a.2) hp1)⟩, ha⟩)
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, Module.finrank_pi] at h
  exact absurd h (by have := Fintype.card_pos (α := ι); omega)

/-- **The range distance from the ring is the torsion order.** -/
theorem powRangeDistance_self_eq_powTorsionOrder [IsPrincipalIdealRing R] (hv : v ≠ 0) {N : ℕ}
    (F : (ι → M) →ₗ[R] (ι → R)) (E : (ι → R) →ₗ[R] (ι → M))
    (hEF : ∀ x, E (F x) = v ^ N • x) (hFE : ∀ y, F (E y) = v ^ N • y) :
    powRangeDistance v M R = powTorsionOrder v M := by
  have hR : powTorsionOrder v R = 0 := powTorsionOrder_eq_zero_of_isTorsionFree
  refine le_antisymm ?_ ?_
  · generalize hd : powTorsionOrder v M = d
    induction d using ENat.recTopCoe with
    | top => exact le_top
    | coe d =>
      obtain ⟨φ, hφ0, hφ⟩ := exists_functional_eq_zero_iff_mem_torsion hv F E hEF hFE
      have htor := (powTorsionOrder_le_natCast_iff d).1 hd.le
      let f := φ.comp (LinearMap.range (LinearMap.lsmul R M (v ^ d))).subtype
      have hf : Function.Injective f := by
        refine (injective_iff_map_eq_zero f).2 ?_
        rintro ⟨_, x, rfl⟩ hx
        have hx' : v ^ d * φ x = 0 := by simpa [f] using hx
        exact Subtype.ext
          (htor x ((hφ x).1 ((mul_eq_zero.1 hx').resolve_left (pow_ne_zero d hv))))
      obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (LinearMap.range f)).principal
      have hg0 : g ≠ 0 := fun h => hφ0 <| LinearMap.ext fun x => by
        have hmem : f ⟨v ^ d • x, x, rfl⟩ ∈ LinearMap.range f := LinearMap.mem_range_self f _
        rw [hg, h, Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at hmem
        have hx' : v ^ d * φ x = 0 := by simpa [f] using hmem
        exact (mul_eq_zero.1 hx').resolve_left (pow_ne_zero d hv)
      exact (powRangeDistance_le_natCast_iff d).2 ⟨(LinearEquiv.ofInjective f hf).trans
        ((LinearEquiv.ofEq _ _ hg).trans ((LinearEquiv.toSpanNonzeroSingleton R R g hg0).symm.trans
          (LinearEquiv.ofInjective (LinearMap.lsmul R R (v ^ d))
            (mul_right_injective₀ (pow_ne_zero d hv)))))⟩
  · by_cases h0 : powTorsionOrder v M = 0
    · exact h0 ▸ zero_le
    · exact (le_max_left _ _).trans (max_powTorsionOrder_le_powRangeDistance
        (mem_nonZeroDivisors_of_ne_zero hv) (hR ▸ h0))

end Module
