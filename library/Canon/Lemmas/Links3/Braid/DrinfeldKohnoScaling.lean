/-
The automorphisms of the Drinfeld–Kohno Lie algebra that multiply the generators by a scalar.
-/
import Canon.Lemmas.ChordDiagram.DrinfeldKohno

/-!
# Scaling the Drinfeld–Kohno Lie algebra

The relations of the Drinfeld–Kohno Lie algebra are homogeneous, so for every unit `c` of the ring
of coefficients an automorphism multiplies each generator by `c`.
-/

namespace Published3.Links.DrinfeldKohnoScaling

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra

variable {R : Type*} [CommRing R] {n : ℕ}

/-- For every scalar `c` an endomorphism multiplies each generator by `c`. -/
theorem exists_lieHom_smul_gen (c : R) :
    ∃ φ : DrinfeldKohnoLieAlgebra R n →ₗ⁅R⁆ DrinfeldKohnoLieAlgebra R n,
      ∀ (i j : Fin n) (h : i ≠ j), φ (gen R i j h) = c • gen R i j h := by
  obtain ⟨φ, hφ⟩ := exists_lieHom R (fun i j : Fin n => c • genFamily R i j)
    (fun i j _ => by rw [genFamily_comm])
    (fun i j l m h1 h2 h3 h4 h5 h6 => by
      rw [smul_lie, lie_smul, lie_genFamily_of_disjoint R i j l m h1 h2 h3 h4 h5 h6, smul_zero,
        smul_zero])
    (fun i j l h1 h2 h3 => by
      rw [← smul_add, smul_lie, lie_smul, lie_genFamily_add R i j l h1 h2 h3, smul_zero, smul_zero])
  exact ⟨φ, fun i j h => by rw [hφ i j h, genFamily_of_ne R h]⟩

/-- For every unit `c` an automorphism multiplies each generator by `c`. -/
theorem exists_lieEquiv_smul_gen (c : Rˣ) :
    ∃ φ : DrinfeldKohnoLieAlgebra R n ≃ₗ⁅R⁆ DrinfeldKohnoLieAlgebra R n,
      ∀ (i j : Fin n) (h : i ≠ j), φ (gen R i j h) = (c : R) • gen R i j h := by
  obtain ⟨φ, hφ⟩ := exists_lieHom_smul_gen (n := n) (c : R)
  obtain ⟨ψ, hψ⟩ := exists_lieHom_smul_gen (n := n) ((c⁻¹ : Rˣ) : R)
  have h1 : ψ.comp φ = LieHom.id := lieHom_ext R fun i j h => by
    rw [LieHom.comp_apply, hφ, map_smul, hψ, smul_smul, Units.mul_inv, one_smul, LieHom.id_apply]
  have h2 : φ.comp ψ = LieHom.id := lieHom_ext R fun i j h => by
    rw [LieHom.comp_apply, hψ, map_smul, hφ, smul_smul, Units.inv_mul, one_smul, LieHom.id_apply]
  exact ⟨{ toLieHom := φ, invFun := ψ, left_inv := fun x => LieHom.congr_fun h1 x,
           right_inv := fun x => LieHom.congr_fun h2 x }, hφ⟩

end Published3.Links.DrinfeldKohnoScaling
