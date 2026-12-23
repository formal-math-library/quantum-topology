/-
The fibre of a torsor over a point of its base at which it has a point.
-/
import Canon.Lemmas.AffineGroup.Torsor.Hom

/-!
# Fibres of torsors with a point

Let a torsor over `Spec B` have a point `φ` over a retract `v : B → Q` of the base. The orbit map
`x ↦ (φ ⊗ 1) (ρ x)` of the point identifies the fibre of the torsor over `v` with the group.

* `HopfAlgebra.AffineTorsor.surjective_orbitMap`
* `HopfAlgebra.AffineTorsor.mem_ker_smul_top_of_coact`
-/

noncomputable section

open TensorProduct RightComodule

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B Q : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing B] [Algebra k B] [CommRing Q] [Algebra k Q] {T : AffineTorsor k H B} {v : B →ₐ[k] Q}
  {φ : T.A →ₐ[k] Q}

/-- The orbit map of a point of a torsor is onto the functions on the group. -/
theorem surjective_orbitMap {σ : Q →ₐ[k] B} (hσ : ∀ q, v (σ q) = q)
    (hφ : ∀ b, φ (algebraMap B T.A b) = v b) (z : Q ⊗[k] H) :
    ∃ x, φ.toLinearMap.rTensor H (T.coaction.coact x) = z := by
  obtain ⟨z, rfl⟩ := LinearMap.rTensor_surjective H (g := φ.toLinearMap)
    (fun q ↦ ⟨algebraMap B T.A (σ q), (hφ _).trans (hσ q)⟩) z
  obtain ⟨z, rfl⟩ := T.isTorsor.bijective_relShear.2 z
  induction z with
  | zero => exact ⟨0, by simp⟩
  | add y z hy hz =>
    obtain ⟨y', hy⟩ := hy
    obtain ⟨z', hz⟩ := hz
    exact ⟨y' + z', by rw [map_add, map_add, hy, hz, map_add, map_add]⟩
  | tmul x y =>
    refine ⟨algebraMap B T.A (σ (φ x)) * y, ?_⟩
    rw [T.isAlgebraCoaction.coact_mul, IsAlgebraCoaction.relShear_tmul,
      mem_invariants.1 (T.isTorsor.isInvariantOver _)]
    have (a : T.A) (z : T.A ⊗[k] H) : φ.toLinearMap.rTensor H ((a ⊗ₜ 1) * z) =
        (φ a ⊗ₜ 1) * φ.toLinearMap.rTensor H z := by
      induction z with
      | zero => simp
      | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, mul_add]
      | tmul b c => simp
    rw [this, this, hφ, hσ]

/-- Values on the orbit of a point of the image of a function under a map of torsors. -/
theorem Hom.rTensor_coact {B' : Type u} {N : Type*} [CommRing B'] [Algebra k B'] [AddCommGroup N]
    [Module k N] {ψ : B →ₐ[k] B'} {T' : AffineTorsor k H B'} (d : Hom ψ T T') (φ : T'.A →ₗ[k] N)
    (x : T.A) : φ.rTensor H (T'.coaction.coact (d.toAlgHom x)) =
      (φ ∘ₗ d.toAlgHom.toLinearMap).rTensor H (T.coaction.coact x) := by
  rw [LinearMap.rTensor_comp_apply, d.isEquivariant.apply]
  rfl

/-- Functions on a torsor that vanish on the orbit of a point vanish on the fibre. -/
theorem mem_ker_smul_top_of_coact {σ : Q →ₐ[k] B} (hσ : ∀ q, v (σ q) = q)
    (hφ : ∀ b, φ (algebraMap B T.A b) = v b) {x : T.A}
    (hx : φ.toLinearMap.rTensor H (T.coaction.coact x) = 0) :
    x ∈ RingHom.ker v • (⊤ : Submodule B T.A) := by
  set N := RingHom.ker v • (⊤ : Submodule B T.A)
  have hN (b : B) (y : T.A) : N.mkQ (σ (v b) • y) = N.mkQ (b • y) := by
    refine (Submodule.Quotient.eq N).2 ?_
    rw [← sub_smul]
    exact Submodule.smul_mem_smul (by rw [RingHom.mem_ker, map_sub, hσ, sub_self])
      Submodule.mem_top
  let χ : T.A ⊗[B] T.A →ₗ[B] T.A ⧸ N := TensorProduct.lift (LinearMap.mk₂ B
    (fun x y ↦ N.mkQ (σ (φ x) • y)) (fun x x' y ↦ by simp [add_smul])
    (fun b x y ↦ by
      rw [show φ (b • x) = v b * φ x by rw [Algebra.smul_def, map_mul, hφ], map_mul, mul_smul, hN,
        map_smul])
    (fun x y y' ↦ by simp) fun b x y ↦ by rw [smul_comm, map_smul])
  have hχ (c : T.A) (hc : φ c = 0) (u : T.A ⊗[B] T.A) : χ ((c ⊗ₜ 1) * u) = 0 := by
    induction u with
    | zero => simp
    | add y z hy hz => rw [mul_add, map_add, hy, hz, add_zero]
    | tmul x y => simp [χ, hc]
  have key {z : T.A ⊗[k] H} (hz : φ.toLinearMap.rTensor H z = 0) :
      χ (T.isTorsor.shearInv z) = 0 := by
    obtain ⟨y, rfl⟩ := (Module.Flat.rTensor_exact H
      (LinearMap.exact_subtype_ker_map φ.toLinearMap) z).1 hz
    clear hz
    induction y with
    | zero => simp
    | add y z hy hz => rw [map_add, map_add, map_add, hy, hz, add_zero]
    | tmul c h =>
      have e : (LinearMap.ker φ.toLinearMap).subtype.rTensor H (c ⊗ₜ h) =
          T.isAlgebraCoaction.relShear T.isTorsor.isInvariantOver ((c : T.A) ⊗ₜ 1) *
            (1 ⊗ₜ h) := by
        simp [T.isAlgebraCoaction.coact_one]
      rw [e, map_mul, T.isTorsor.shearInv_relShear, hχ _ c.2]
  have := key hx
  have e : T.coaction.coact x =
      T.isAlgebraCoaction.relShear T.isTorsor.isInvariantOver (1 ⊗ₜ x) := by
    rw [IsAlgebraCoaction.relShear_tmul, ← Algebra.TensorProduct.one_def, one_mul]
  rw [e, T.isTorsor.shearInv_relShear] at this
  exact (Submodule.Quotient.mk_eq_zero N).1 (by simpa [χ] using this)

end HopfAlgebra.AffineTorsor
