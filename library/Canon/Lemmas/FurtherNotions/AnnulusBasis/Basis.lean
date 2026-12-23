/-
The basis of the skein of the solid torus on which the meridians act diagonally.
-/
import Canon.Lemmas.FurtherNotions.AnnulusBasis.MeridianFamily
import Canon.Lemmas.FurtherNotions.AnnulusBasis.SchurPairs
import Canon.Lemmas.FurtherNotions.SolidTorus.Action
import Canon.Lemmas.SkeinStructure.Independence.FractionField
import Canon.Lemmas.SkeinStructure.SolidTorus.PowerSumImage

/-!
# The basis `Q_(μ,ν)` of the skein of the solid torus

Over `ℚ(s, v)` the skein of the solid torus has a basis indexed by pairs of diagrams on which both
meridians act by numbers, and the core, run either way, adds a cell to one diagram or takes one from
the other.  Its members `Q_(μ,⊥)` are the closed idempotents.

## Main definitions

* `FurtherNotions.AnnulusBasis.meridianEigenvalue`: the numbers of the meridians.

## Main results

* `FurtherNotions.AnnulusBasis.exists_basis_collarAction`: the basis, with `(1, 0)` along the core.
* `FurtherNotions.AnnulusBasis.exists_basis_coreAction`: the basis, with `(1, 0)` a meridian.
-/

noncomputable section

open Homfly Homfly.FramedAnnulus Homfly.Cables Homfly.TorusAlgebra MvPolynomial SymmetricFunction
open SkeinStructure.Macdonald (powerSumCoords)
open EllipticHall (SatisfiesBracket qDiff qDiff_neg qDiff_ne_zero)

namespace FurtherNotions.AnnulusBasis

section Flip

variable {K : Type*} [Field K] {v s : Kˣ}
  {ρ : TorusAlgebra v s →ₐ[K] Module.End K (AnnulusAlgebra v s)}
  (hρ : ρ.toLinearMap = FramedSkein.collarAction (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) Skein.Lens.isCollarOfEnd_shell)

include hρ in
/-- The half turn of the solid torus and the action of the boundary torus. -/
theorem flip_apply (x : TorusAlgebra v s) (c : AnnulusAlgebra v s) :
    Cables.flip _ _ _ (ρ x c) = ρ (mappingClassMap _ _ _ (-1) x) (Cables.flip _ _ _ c) := by
  have hone : ∀ y, ρ y 1 = shellMap _ _ _ y := fun y => by
    rw [← collarAction_shell_one]
    exact LinearMap.congr_fun (LinearMap.congr_fun hρ y) 1
  have hflip : ∀ y, Cables.flip _ _ _ (ρ y 1) = ρ (mappingClassMap _ _ _ (-1) y) 1 := fun y => by
    rw [hone, hone, ← map_flipUp_eq, map_flipUp_shellMap]
  have hc : c = ρ (decorate _ _ _ 1 c) 1 := by rw [hone, map_shell_decorate_one]
  have hmul : ∀ y z, ρ y (ρ z 1) = ρ (y * z) 1 := fun y z => by
    rw [map_mul]
    rfl
  rw [hc, hmul, hflip, hflip, hmul]
  exact congrArg (fun y => ρ y 1) (map_mul (SkeinStructure.mappingClassAlgEquiv _ _ _ (-1)) x _)

end Flip

/-- The eigenvalue `s_(μ,ν)` of the meridian. -/
def meridianEigenvalue {K : Type*} [Field K] (v s : Kˣ) (μ ν : YoungDiagram) : K :=
  ((s : K) - ↑s⁻¹) * (↑v⁻¹ * ∑ a ∈ μ.cells, ((s ^ (2 * ((a.2 : ℤ) - a.1)) : Kˣ) : K) -
    v * ∑ a ∈ ν.cells, ((s ^ (-(2 * ((a.2 : ℤ) - a.1))) : Kˣ) : K)) +
      ((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)

/-- The eigenvalues add, up to the value of the circle. -/
theorem meridianEigenvalue_add {K : Type*} [Field K] (v s : Kˣ) (μ ν : YoungDiagram) :
    meridianEigenvalue v s μ ⊥ + meridianEigenvalue v s ⊥ ν -
      ((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹) = meridianEigenvalue v s μ ν := by
  simp only [meridianEigenvalue, YoungDiagram.cells_bot, Finset.sum_empty]
  ring

section Generic

variable {K : Type} [Field K] [Algebra (MvPolynomial (Fin 2) ℚ) K]
  [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] {s v : Kˣ}
  (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 0))
  (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1))

include hs hv

/-- The generators of the skein of the solid torus and the closed idempotents. -/
theorem exists_algEquiv_schur [CharZero K] : ∃ Θ : MvPolynomial (ℕ ⊕ ℕ) K ≃ₐ[K] AnnulusAlgebra v s,
    (∀ i, Θ (X i) = signedPowerSum v s (degree i)) ∧
    (∀ μ, IsIdempotentClosure v s μ (Θ (rename Sum.inl (powerSumCoords K (schur K μ))))) ∧
    ∀ f, Θ (rename Sum.inr f) = Cables.flip _ _ _ (Θ (rename Sum.inl f)) := by
  obtain ⟨Θ, hΘ⟩ := exists_algEquiv_signedPowerSum hs hv
  obtain ⟨hst, -⟩ := SkeinStructure.exists_subfield_transcendental_parameters hs hv
  obtain ⟨τ, hτ, htr, hblock⟩ := SkeinStructure.AnnulusClosure.exists_closureMap (v := v) (s := s)
  obtain ⟨ι, -, -, hschur⟩ := SkeinStructure.exists_schurEmbedding_parameters s v hs hv
  have hl : ∀ k, Θ (X (Sum.inl k)) = powerSum v s (k + 1) := fun k => by
    rw [hΘ, degree, Sum.elim_inl, signedPowerSum, if_pos (by omega)]
    congr 1
  have hr : ∀ k, Θ (X (Sum.inr k)) = Cables.flip _ _ _ (powerSum v s (k + 1)) := fun k => by
    rw [hΘ, degree, Sum.elim_inr, signedPowerSum, if_neg (by omega)]
    congr 2
  refine ⟨Θ, hΘ, fun μ => ?_, fun f => ?_⟩
  · have e : Θ.toAlgHom.comp (rename Sum.inl) = ι.comp (powerSumCoords K).symm.toAlgHom :=
      algHom_ext fun k => by
        have h : (powerSumCoords K).symm (X k) = SymmetricFunction.powerSum K (k + 1) := by
          rw [AlgEquiv.symm_apply_eq, FurtherTheory.powerSumCoords_powerSum]
        have h' := SkeinStructure.map_powerSum τ hτ htr hblock ι hschur hst (k + 1) k.succ_pos
        rw [← h, ← hl] at h'
        simpa using h'.symm
    have h : Θ (rename Sum.inl (powerSumCoords K (schur K μ))) = ι (schur K μ) :=
      (AlgHom.congr_fun e (powerSumCoords K (schur K μ))).trans
        (congrArg ι ((powerSumCoords K).symm_apply_apply _))
    exact h ▸ hschur μ
  · have e : Θ.toAlgHom.comp (rename Sum.inr) =
        flipAlgHom.comp (Θ.toAlgHom.comp (rename Sum.inl)) :=
      algHom_ext fun k => by simpa [hl, hr] using (flipAlgHom_apply _).symm
    exact AlgHom.congr_fun e f

/-- The Schur functions on either side are eigenvectors of the meridians. -/
theorem meridian_schur [CharZero K] {P : ℤ × ℤ → TorusAlgebra v s}
    (hP : ∀ x, x ≠ 0 → IsSlopePowerSum v s x (P x))
    {ρ : TorusAlgebra v s →ₐ[K] Module.End K (AnnulusAlgebra v s)}
    (hρ : ρ.toLinearMap = FramedSkein.collarAction (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
      (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) Skein.Lens.isCollarOfEnd_shell)
    {Θ : MvPolynomial (ℕ ⊕ ℕ) K ≃ₐ[K] AnnulusAlgebra v s}
    (hl : ∀ μ, IsIdempotentClosure v s μ (Θ (rename Sum.inl (powerSumCoords K (schur K μ)))))
    (hr : ∀ f, Θ (rename Sum.inr f) = Cables.flip _ _ _ (Θ (rename Sum.inl f)))
    (μ : YoungDiagram) :
    meridianOperator ρ P Θ (-1) 0 (rename Sum.inl (powerSumCoords K (schur K μ))) =
        meridianEigenvalue v s μ ⊥ • rename Sum.inl (powerSumCoords K (schur K μ)) ∧
      meridianOperator ρ P Θ 1 0 (rename Sum.inl (powerSumCoords K (schur K μ))) =
        meridianEigenvalue v s ⊥ μ • rename Sum.inl (powerSumCoords K (schur K μ)) ∧
      meridianOperator ρ P Θ (-1) 0 (rename Sum.inr (powerSumCoords K (schur K μ))) =
        meridianEigenvalue v s ⊥ μ • rename Sum.inr (powerSumCoords K (schur K μ)) ∧
      meridianOperator ρ P Θ 1 0 (rename Sum.inr (powerSumCoords K (schur K μ))) =
        meridianEigenvalue v s μ ⊥ • rename Sum.inr (powerSumCoords K (schur K μ)) := by
  have hact : ∀ x, ρ x = boundaryAction v s x := fun x => by
    rw [boundaryAction_eq_collarAction]
    exact LinearMap.congr_fun hρ x
  have h1 : ρ (P (0, -1)) (Θ (rename Sum.inl (powerSumCoords K (schur K μ)))) =
      meridianEigenvalue v s μ ⊥ • Θ (rename Sum.inl (powerSumCoords K (schur K μ))) := by
    rw [hact, SolidTorusAction.boundaryAction_reversed_meridian_idempotent hs hv
      (hP (0, -1) (by simp)) (hl μ), meridianEigenvalue]
    congr 1
    simp only [YoungDiagram.cells_bot, Finset.sum_empty, mul_zero, sub_zero, zpow_mul]
    ring
  have h2 : ρ (P (0, 1)) (Θ (rename Sum.inl (powerSumCoords K (schur K μ)))) =
      meridianEigenvalue v s ⊥ μ • Θ (rename Sum.inl (powerSumCoords K (schur K μ))) := by
    rw [hact, SolidTorusAction.boundaryAction_meridian_idempotent hs hv (hP (0, 1) (by simp))
      (hl μ), meridianEigenvalue]
    congr 1
    simp only [YoungDiagram.cells_bot, Finset.sum_empty, mul_zero, zero_sub, ← neg_mul, zpow_mul]
    ring
  have hflip : ∀ (e : ℤ) (c : AnnulusAlgebra v s), e ≠ 0 →
      ρ (P (0, e)) (Cables.flip _ _ _ c) = Cables.flip _ _ _ (ρ (P (0, -e)) c) := fun e c he => by
    rw [flip_apply hρ]
    have h := SkeinStructure.isSlopePowerSum_map v s (hP (0, -e) (by simpa using he)) (-1)
    rw [← eq_slopeFamily hP (x := (0, e)) (by simpa [EllipticHall.moveVec] using h)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [meridianOperator, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
  · rw [h1, map_smul, Θ.symm_apply_apply]
  · rw [h2, map_smul, Θ.symm_apply_apply]
  · rw [hr, hflip _ _ (by simp), neg_neg, h2, map_smul, map_smul, ← hr, Θ.symm_apply_apply]
  · rw [hr, hflip _ _ one_ne_zero, h1, map_smul, map_smul, ← hr, Θ.symm_apply_apply]

/-- **The basis `Q_(μ,ν)`**, for the boundary torus parametrised so that `(1, 0)` follows the core:
the core adds a cell to `μ` or takes one from `ν`, the core run backwards the other way round, and
the meridians multiply by numbers. -/
theorem exists_basis_collarAction :
    ∃ Q : Module.Basis (YoungDiagram × YoungDiagram) K (AnnulusAlgebra v s),
      (∀ μ, IsIdempotentClosure v s μ (Q (μ, ⊥))) ∧
      ∀ {A B C D : TorusAlgebra v s}, IsSlopePowerSum v s (1, 0) A → IsSlopePowerSum v s (-1, 0) B →
        IsSlopePowerSum v s (0, -1) C → IsSlopePowerSum v s (0, 1) D → ∀ μ ν,
          FramedSkein.collarAction _ _ _ Skein.Lens.isCollarOfEnd_shell A (Q (μ, ν)) =
              ∑ α ∈ μ.upperCovers, Q (α, ν) + ∑ β ∈ ν.lowerCovers, Q (μ, β) ∧
            FramedSkein.collarAction _ _ _ Skein.Lens.isCollarOfEnd_shell B (Q (μ, ν)) =
              ∑ β ∈ μ.lowerCovers, Q (β, ν) + ∑ α ∈ ν.upperCovers, Q (μ, α) ∧
            FramedSkein.collarAction _ _ _ Skein.Lens.isCollarOfEnd_shell C (Q (μ, ν)) =
              meridianEigenvalue v s μ ν • Q (μ, ν) ∧
            FramedSkein.collarAction _ _ _ Skein.Lens.isCollarOfEnd_shell D (Q (μ, ν)) =
              meridianEigenvalue v s ν μ • Q (μ, ν) := by
  have : CharZero K := SkeinStructure.charZero_of_algebra_mvPolynomial K
  have hgen : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1 := fun n hn => SkeinStructure.zpow_parameter_ne_one hs hn
  obtain ⟨P, h0, hP⟩ := exists_slopeFamily (v := v) hgen
  have hbr := satisfiesBracket_slopeFamily hgen h0 hP
  obtain ⟨ρ, hρ⟩ := FramedSkein.exists_algHom_collarAction (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) Skein.Lens.isCollarOfEnd_shell
  obtain ⟨Θ, hΘ, hl, hr⟩ := exists_algEquiv_schur hs hv
  obtain ⟨U, h1, hU, hUd⟩ := exists_twist (K := K) (τ := (Sum.swap : ℕ ⊕ ℕ → ℕ ⊕ ℕ)) (w := weight)
    Sum.swap_swap (by rintro (i | i) <;> rfl)
  set Q := (schurPairBasis K).map (U.trans Θ.toLinearEquiv) with hQ
  have hQa : ∀ μ ν, Q (μ, ν) = Θ (U (schurPair K μ ν)) := fun μ ν => by
    rw [hQ, Module.Basis.map_apply, schurPairBasis_apply]
    rfl
  have hact : ∀ x c, FramedSkein.collarAction _ _ _ Skein.Lens.isCollarOfEnd_shell x c = ρ x c :=
    fun x c => (LinearMap.congr_fun (LinearMap.congr_fun hρ x) c).symm
  have hbox : ∀ i f, signedPowerSum v s (degree i) * Θ (U f) =
      Θ (U (X i * f + (weight i : K) • pderiv i.swap f)) := fun i f => by
    rw [map_add U, hU, map_smul, hUd, sub_add_cancel, map_mul, hΘ]
  have hmer : ∀ e c, ρ (P (0, e)) (Θ c) = Θ (meridianOperator ρ P Θ e 0 c) := fun e c =>
    (Θ.apply_symm_apply _).symm
  refine ⟨Q, fun μ => ?_, fun {A B C D} hA hB hC hD μ ν => ?_⟩
  · rw [hQa, schurPair, SmallDiagrams.schur_bot, map_one, map_one, mul_one,
      twist_of_mem_supported hU h1 (S := Set.range Sum.inl) (by rintro _ ⟨i, rfl⟩; simp)
        (rename_mem_supported _ _)]
    exact hl μ
  · rw [eq_slopeFamily hP hA, eq_slopeFamily hP hB, eq_slopeFamily hP hC, eq_slopeFamily hP hD]
    have hμ := meridian_schur hs hv hP hρ hl hr μ
    have hν := meridian_schur hs hv hP hρ hl hr ν
    simp only [hact, hQa, hmer]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [apply_horizontal hP hgen hρ one_ne_zero]
      have h := hbox (Sum.inl 0) (schurPair K μ ν)
      simp only [degree, weight, Sum.elim_inl, Sum.swap_inl, Nat.cast_zero, zero_add, one_smul,
        (X_mul_schurPair μ ν).1, (pderiv_schurPair μ ν).2, map_add, map_sum] at h
      exact h
    · rw [apply_horizontal hP hgen hρ (by simp)]
      have h := hbox (Sum.inr 0) (schurPair K μ ν)
      simp only [degree, weight, Sum.elim_inr, Sum.swap_inr, Nat.cast_zero, zero_add, one_smul,
        (X_mul_schurPair μ ν).2, (pderiv_schurPair μ ν).1, map_add, map_sum] at h
      rw [h, add_comm]
    · rw [schurPair, meridian_twist_mul hP hgen hρ hbr hΘ (Or.inr rfl) h1 hU hUd hμ.1 hν.2.2.1,
        map_smul, meridianEigenvalue_add]
    · rw [schurPair, meridian_twist_mul hP hgen hρ hbr hΘ (Or.inl rfl) h1 hU hUd hμ.2.1 hν.2.2.2,
        map_smul, add_comm (meridianEigenvalue v s ⊥ μ), meridianEigenvalue_add]

/-- **The basis `Q_(μ,ν)`**, for the boundary torus parametrised so that `(0, 1)` follows the core
and `(1, 0)` is a meridian. -/
theorem exists_basis_coreAction :
    ∃ Q : Module.Basis (YoungDiagram × YoungDiagram) K (AnnulusAlgebra v s),
      (∀ μ, IsIdempotentClosure v s μ (Q (μ, ⊥))) ∧
      ∀ {A B C D : TorusAlgebra v s}, IsSlopePowerSum v s (1, 0) A → IsSlopePowerSum v s (-1, 0) B →
        IsSlopePowerSum v s (0, 1) C → IsSlopePowerSum v s (0, -1) D → ∀ μ ν,
          coreAction v s A (Q (μ, ν)) = meridianEigenvalue v s μ ν • Q (μ, ν) ∧
            coreAction v s B (Q (μ, ν)) = meridianEigenvalue v s ν μ • Q (μ, ν) ∧
            coreAction v s C (Q (μ, ν)) =
              ∑ α ∈ μ.upperCovers, Q (α, ν) + ∑ β ∈ ν.lowerCovers, Q (μ, β) ∧
            coreAction v s D (Q (μ, ν)) =
              ∑ β ∈ μ.lowerCovers, Q (β, ν) + ∑ α ∈ ν.upperCovers, Q (μ, α) := by
  obtain ⟨Q, hQ, h⟩ := exists_basis_collarAction hs hv
  refine ⟨Q, hQ, fun {A B C D} hA hB hC hD μ ν => ?_⟩
  have key : ∀ {x y : ℤ × ℤ} {A : TorusAlgebra v s}, IsSlopePowerSum v s x A → (x.2, -x.1) = y →
      IsSlopePowerSum v s y (mappingClassMap _ _ _ coreTurn A) := fun {x y A} hA e => by
    have h := SkeinStructure.isSlopePowerSum_map v s hA coreTurn
    rw [← e]
    simpa [EllipticHall.moveVec, coreTurn] using h
  rw [coreAction_eq_comp]
  obtain ⟨h1, h2, h3, h4⟩ := h (key hC (by simp)) (key hD (by simp)) (key hA (by simp))
    (key hB (by simp)) μ ν
  exact ⟨h3, h4, h1, h2⟩

end Generic

end FurtherNotions.AnnulusBasis
