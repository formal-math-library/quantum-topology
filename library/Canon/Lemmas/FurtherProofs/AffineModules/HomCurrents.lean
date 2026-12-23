/-
The maps from a module of currents at infinity to a representation at a point.
-/
import Canon.Lemmas.ConformalBlock.Integrable.LocallyNilpotent
import Canon.Lemmas.ConformalBlock.Sugawara.Modes

/-!
# Currents on spaces of maps

The polynomial loops act on the maps from a module at infinity to a representation at the point `α`
of the projective line, with the level of the module.  The smooth vectors form a module of currents.

## Main results

* `LieAlgebra.exists_currents`: smooth vectors.
* `LieAlgebra.Currents.exists_hom`: currents on spaces of maps.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

variable {k g N : Type*} [Field k] [LieRing g] [LieAlgebra k g] [AddCommGroup N] [Module k N]
  {κ : LinearMap.BilinForm k g} {ℓ : k}

/-- The smooth vectors of a module of the polynomial loops form a module of currents. -/
theorem exists_currents (J : ℤ → g →ₗ[k] Module.End k N)
    (hJ : ∀ m n x y, J m x * J n y - J n y * J m x =
      J (m + n) ⁅x, y⁆ + (if m + n = 0 then (m : k) * (ℓ * κ x y) else 0) • 1) :
    ∃ (S : Submodule k N) (C : Currents κ ℓ S), (∀ m x z, (C.mode m x z : N) = J m x z) ∧
      ∀ z, (∃ n, ∀ m, n ≤ m → ∀ x, J m x z = 0) → z ∈ S := by
  let S : Submodule k N :=
    { carrier := {z | ∃ n, ∀ m, n ≤ m → ∀ x, J m x z = 0}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {y z} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨max a b, fun m hm x => by
        rw [map_add, ha m (by omega), hb m (by omega), add_zero]⟩
      smul_mem' := fun c z ⟨a, ha⟩ => ⟨a, fun m hm x => by rw [map_smul, ha m hm, smul_zero]⟩ }
  have hS : ∀ n y, ∀ z ∈ S, J n y z ∈ S := fun n y z ⟨a, ha⟩ =>
    ⟨max a (max (a - n) (1 - n)), fun m hm x => by
      have h := LinearMap.congr_fun (hJ m n x y) z
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply] at h
      rw [ha m (by omega), map_zero, sub_zero, ha (m + n) (by omega), if_neg (by omega)] at h
      simpa using h⟩
  exact ⟨S,
    { mode := fun m =>
        { toFun := fun x => (J m x).restrict (hS m x)
          map_add' := fun x y => LinearMap.ext fun z => Subtype.ext (by simp)
          map_smul' := fun c x => LinearMap.ext fun z => Subtype.ext (by simp) }
      commutator := fun m n x y => LinearMap.ext fun z => Subtype.ext <|
        LinearMap.congr_fun (hJ m n x y) z
      smooth := fun z => z.2.imp fun a ha m hm x => Subtype.ext (ha m hm x) },
    fun _ _ _ => rfl, fun z hz => hz⟩

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- The maps from a module of currents at infinity to a representation at `α` contain a module of
currents at zero. -/
theorem Currents.exists_hom (J : Currents κ ℓ N) (hκ : κ.IsSymm) (R : g →ₗ⁅k⁆ Module.End k W)
    {α : k} (hα : α ≠ 0) : ∃ (S : Submodule k (N →ₗ[k] W)) (C : Currents κ ℓ S),
      (∀ m x (φ : S) u, (C.mode m x φ).1 u = α ^ m • R x (φ.1 u) - φ.1 (J.mode (-m) x u)) ∧
      ∀ φ : N →ₗ[k] W, (∃ n, ∀ m, n ≤ m → ∀ x u, φ (J.mode (-m) x u) = α ^ m • R x (φ u)) →
        φ ∈ S := by
  let A : ℤ → g →ₗ[k] Module.End k (N →ₗ[k] W) := fun m =>
    { toFun := fun x =>
        { toFun := fun φ => α ^ m • R x ∘ₗ φ - φ ∘ₗ J.mode (-m) x
          map_add' := fun φ ψ => LinearMap.ext fun u => by simp; abel
          map_smul' := fun c φ => LinearMap.ext fun u => by simp [smul_sub, smul_comm c] }
      map_add' := fun x y => LinearMap.ext fun φ => LinearMap.ext fun u => by simp; abel
      map_smul' := fun c x => LinearMap.ext fun φ => LinearMap.ext fun u => by
        simp [smul_sub, smul_comm c] }
  have hA : ∀ m x φ u, A m x φ u = α ^ m • R x (φ u) - φ (J.mode (-m) x u) :=
    fun m x φ u => rfl
  obtain ⟨S, C, hC, hS⟩ := exists_currents (κ := κ) (ℓ := ℓ) A fun m n x y =>
    LinearMap.ext fun φ => LinearMap.ext fun u => by
      have h1 := rep_lie_apply R x y (φ u)
      have h2 := congrArg φ (LinearMap.congr_fun (J.commutator (-n) (-m) y x) u)
      have hc : (if -n + -m = 0 then ((-n : ℤ) : k) * (ℓ * κ y x) else 0) =
          if m + n = 0 then (m : k) * (ℓ * κ x y) else 0 := by
        rw [hκ.eq]
        split_ifs <;> first | rfl | omega | (congr 2; omega)
      rw [hc, ← lie_skew, ← neg_add_rev] at h2
      change A m x (A n y φ) u - A n y (A m x φ) u = A (m + n) ⁅x, y⁆ φ u +
        (if m + n = 0 then (m : k) * (ℓ * κ x y) else 0) • φ u
      simp only [hA, h1, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
        LinearMap.neg_apply, LinearMap.smul_apply, Module.End.one_apply, map_neg, map_add,
        map_sub, map_smul, zpow_add₀ hα] at h2 ⊢
      linear_combination (norm := module) h2
  exact ⟨S, C, fun m x φ u => (LinearMap.congr_fun (hC m x φ) u).trans (hA m x φ u),
    fun φ ⟨n, hn⟩ => hS φ ⟨n, fun m hm x => LinearMap.ext fun u => by
      rw [hA, hn m hm, sub_self]
      rfl⟩⟩

end LieAlgebra
