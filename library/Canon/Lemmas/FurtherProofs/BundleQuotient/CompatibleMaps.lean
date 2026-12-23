/-
Compatible maps of sections in terms of Gram matrices, and their semicontinuity.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameMaps
import Canon.Lemmas.FurtherProofs.BundleQuotient.Specialization

/-!
# Semicontinuity of the maps of a bundle

The Gram matrix `G` of generating sections has a generalised inverse `K`, so a map `N` of the space
of sections comes from a map to the bundle with Gram matrix `G'` exactly if `G' N (1 - K G) = 0`.
These equations for `N` are linear in `G'`, so their solutions are semicontinuous.

## Main results

* `BundleQuotient.mem_compatibleMaps_iff`: the equations.
* `BundleQuotient.finrank_compatibleMaps_le_of_map`: semicontinuity.
-/

open Module TensorProduct

universe u

namespace BundleQuotient

/-- Combinations of the columns of a matrix as products with vectors. -/
theorem columnMap_eq_mulVec {k B : Type u} [Field k] [CommRing B] [Algebra k B] {a : ℕ} {F : Type*}
    [Field F] [Algebra k F] (φ : B →ₐ[k] F) (G : Matrix (Fin a) (Fin a) B) (u : Fin a → k) :
    columnMap φ G u = (G.map φ).mulVec (algebraMap k F ∘ u) := by
  ext i
  simp [columnMap, Fintype.linearCombination_apply, Matrix.mulVec, dotProduct, Algebra.smul_def,
    mul_comm]

/-- Maps that are compatible with the columns of a matrix with a generalised inverse. -/
theorem mem_compatibleMaps_iff {k R : Type u} {F : Type*} [Field k] [CommRing R] [Algebra k R]
    [Field F] [Algebra k F] {φ : R →ₐ[k] F} (hφ : Function.Injective φ) {a : ℕ}
    {G K : Matrix (Fin a) (Fin a) R} (hK : G * K * G = G) (G' : Matrix (Fin a) (Fin a) R)
    {p N : Module.End k (Fin a → k)} :
    N ∈ compatibleMaps F (columnMap φ G) (columnMap φ G') p ↔ N * p = N ∧
      G' * (LinearMap.toMatrix' N).map (algebraMap k R) * (1 - K * G) = 0 := by
  have h0 : ∀ M : Matrix (Fin a) (Fin a) k, (M.map (algebraMap k R)).map φ =
      M.map (algebraMap k F) := fun M ↦ by
    ext i j
    simp
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨Φ, hΦ⟩
    have h1 : LinearMap.toMatrix' Φ * G.map φ =
        G'.map φ * (LinearMap.toMatrix' N).map (algebraMap k F) := by
      ext i j
      have h2 := congrFun (hΦ (Pi.single j 1)) i
      rw [columnMap_eq_mulVec φ G', ← LinearMap.toMatrix'_mulVec Φ] at h2
      simpa [columnMap, Matrix.mulVec, Matrix.mul_apply, dotProduct, LinearMap.toMatrix'_apply]
        using h2
    refine Matrix.map_injective hφ ?_
    dsimp only
    rw [Matrix.map_mul, Matrix.map_mul, h0, ← h1, Matrix.mul_assoc, ← Matrix.map_mul, mul_sub,
      mul_one, ← mul_assoc, hK, sub_self]
    simp [Matrix.map_zero]
  · refine ⟨Matrix.toLin' (G'.map φ * (LinearMap.toMatrix' N).map (algebraMap k F) * K.map φ),
      fun u ↦ ?_⟩
    simp only [mul_sub, mul_one, sub_eq_zero] at h
    have h2 : algebraMap k F ∘ N u =
        ((LinearMap.toMatrix' N).map (algebraMap k F)).mulVec (algebraMap k F ∘ u) :=
      funext fun i ↦ by
        rw [← RingHom.map_mulVec, LinearMap.toMatrix'_mulVec, Function.comp_apply]
    rw [Matrix.toLin'_apply, columnMap_eq_mulVec, columnMap_eq_mulVec, h2, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← h0, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul,
      Matrix.mul_assoc, ← h]


/-- **Maps of a fixed bundle into the members of a family are semicontinuous.** -/
theorem finrank_compatibleMaps_le_of_map {k R E A F : Type u} [Field k] [CommRing R] [Algebra k R]
    [Field E] [Algebra k E] [CommRing A] [Algebra k A] [Field F] [Algebra k F] {z : R →ₐ[k] k}
    {ψ : R →ₐ[k] E} (h : ∀ r, ψ r = 0 → z r = 0) {a : ℕ} {G : Matrix (Fin a) (Fin a) (R ⊗[k] A)}
    {G' K : Matrix (Fin a) (Fin a) (k ⊗[k] A)} (hK : G' * K * G' = G')
    {Γ' : Matrix (Fin a) (Fin a) (E ⊗[k] A)} {Γ : (Matrix (Fin a) (Fin a) E)ˣ}
    (hψ : G.map (Algebra.TensorProduct.map ψ (AlgHom.id k A)) =
      Γ' * G'.map (Algebra.TensorProduct.map (Algebra.ofId k E) (AlgHom.id k A)) *
        Γ.1.map (algebraMap E (E ⊗[k] A))) {φ : k ⊗[k] A →ₐ[k] F} (hφ : Function.Injective φ)
    (p : Module.End k (Fin a → k)) :
    finrank k (compatibleMaps F (columnMap φ G') (columnMap φ G') p) ≤
      finrank k (compatibleMaps F (columnMap φ G')
        (columnMap φ (G.map (Algebra.TensorProduct.map z (AlgHom.id k A)))) p) := by
  have := φ.toRingHom.domain_nontrivial
  rw [← LinearEquiv.finrank_map_eq LinearMap.toMatrix', ← LinearEquiv.finrank_map_eq
    LinearMap.toMatrix', ← Fintype.card_fin (finrank k _)]
  let b := finBasis k ((compatibleMaps F (columnMap φ G') (columnMap φ G') p).map
    (LinearMap.toMatrix' (R := k) (m := Fin a) (n := Fin a)).toLinearMap)
  have hb := fun j ↦ (mem_compatibleMaps_iff hφ hK _).1 ((Submodule.mem_map_equiv _).1 (b j).2)
  refine card_le_finrank_of_mul_mul (A := A) (β := Bool) h (fun b ↦ cond b G 1) (fun b ↦ cond b
    ((1 - K * G').map (Algebra.TensorProduct.map (Algebra.ofId k R) (AlgHom.id k A)))
      ((LinearMap.toMatrix' p - 1).map (algebraMap k (R ⊗[k] A)))) (linearIndependent_mul_map Γ⁻¹
        (b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _))) ?_ fun N hN ↦
      (Submodule.mem_map_equiv _).2 ((mem_compatibleMaps_iff hφ hK _).2 ⟨?_, ?_⟩)
  · have h1 : ∀ X : Matrix (Fin a) (Fin a) (k ⊗[k] A),
        (X.map (Algebra.TensorProduct.map (Algebra.ofId k R) (AlgHom.id k A))).map
          (Algebra.TensorProduct.map ψ (AlgHom.id k A)) =
            X.map (Algebra.TensorProduct.map (Algebra.ofId k E) (AlgHom.id k A)) := fun X ↦ by
      rw [Matrix.map_map, ← AlgHom.coe_comp, ← Algebra.TensorProduct.map_comp,
        Subsingleton.elim (ψ.comp (Algebra.ofId k R)) (Algebra.ofId k E), AlgHom.id_comp]
    have h2 : ∀ (S : Type u) [CommRing S] [Algebra k S] (χ : S →ₐ[k] E ⊗[k] A)
        (X : Matrix (Fin a) (Fin a) k), (X.map (algebraMap k S)).map χ =
          (X.map (algebraMap k E)).map (algebraMap E (E ⊗[k] A)) := fun S _ _ χ X ↦ by
      ext i j
      simp
    rintro j (_ | _)
    · have h3 := congrArg LinearMap.toMatrix' (hb j).1
      rw [LinearMap.toMatrix'_mul, LinearEquiv.apply_symm_apply] at h3
      simp only [cond_false, h2]
      rw [Matrix.mul_assoc, ← Matrix.map_mul, Matrix.mul_assoc, ← Matrix.map_mul, mul_sub, mul_one,
        Function.comp_apply, Submodule.subtype_apply, h3]
      simp [Matrix.map_zero]
    · have h3 := (hb j).2
      rw [LinearEquiv.apply_symm_apply] at h3
      simp only [cond_true, h1, hψ, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Γ.1.map _), ← Matrix.map_mul, Units.mul_inv_cancel_left, ← h2 _
        (Algebra.TensorProduct.map (Algebra.ofId k E) (AlgHom.id k A)), ← Matrix.map_mul,
        ← Matrix.map_mul, ← Matrix.mul_assoc G', Function.comp_apply, Submodule.subtype_apply, h3]
      simp [Matrix.map_zero]
  · have h1 := hN false
    have h2 : ∀ X : Matrix (Fin a) (Fin a) k, (X.map (algebraMap k (R ⊗[k] A))).map
        (Algebra.TensorProduct.map z (AlgHom.id k A)) = X.map (algebraMap k (k ⊗[k] A)) :=
      fun X ↦ by
        ext i j
        simp
    simp only [cond_false, h2] at h1
    refine LinearMap.toMatrix'.injective (sub_eq_zero.1
      (Matrix.map_injective (algebraMap k (k ⊗[k] A)).injective ?_))
    dsimp only
    rw [LinearMap.toMatrix'_mul, LinearEquiv.apply_symm_apply, ← mul_sub_one, Matrix.map_mul]
    simpa [Matrix.map_zero, Matrix.map_one] using h1
  · have h1 := hN true
    rw [LinearEquiv.apply_symm_apply]
    simp only [cond_true] at h1
    rwa [Matrix.map_map, ← AlgHom.coe_comp, ← Algebra.TensorProduct.map_comp,
        Subsingleton.elim (z.comp (Algebra.ofId k R)) (AlgHom.id k k), AlgHom.id_comp,
        Algebra.TensorProduct.map_id, AlgHom.coe_id, Matrix.map_id] at h1

end BundleQuotient
