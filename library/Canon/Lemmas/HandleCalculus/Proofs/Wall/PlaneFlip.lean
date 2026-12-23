/-
The reflection of a plane summand.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyForms
import Canon.Lemmas.HandleCalculus.Proofs.Wall.PlaneConjugation
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SumMoves

/-!
# The reflection of a plane summand

In a sum with a projective plane of either orientation, complex conjugation of the plane gives a
positive diffeomorphism of the sum which reflects the class of the line.

## Main results

* `HandleCalculus.Wall.exists_planeReflection`: the reflection.
-/

open Set Function Manifold BordismB
open Kirby (ProjectivePlane)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- A definite form of rank one has a generator of square one or minus one. -/
theorem exists_unit_generator {S : ClosedFour} (h : HasDiagForm S 1 0 ∨ HasDiagForm S 0 1) :
    ∃ (P : LinearMap.BilinForm ℤ (H₂ S.carrier)) (g : H₂ S.carrier) (ε : ℤ),
      IsHomologyIntersectionForm S.orientation P ∧ (ε = 1 ∨ ε = -1) ∧ P g g = ε ∧
      ∀ x, ∃ n : ℤ, x = n • g := by
  rcases h with ⟨P, φ, hP, hφ⟩ | ⟨P, φ, hP, hφ⟩
  · refine ⟨P, φ.symm (fun _ => 1, 0), 1, hP, Or.inl rfl, by simp [hφ, dotProduct],
      fun x => ⟨(φ x).1 0, φ.injective ?_⟩⟩
    rw [map_zsmul, φ.apply_symm_apply]
    refine Prod.ext (funext fun i => ?_) (funext fun i => i.elim0)
    rw [Fin.fin_one_eq_zero i]
    simp
  · refine ⟨P, φ.symm (0, fun _ => 1), -1, hP, Or.inr rfl, by simp [hφ, dotProduct],
      fun x => ⟨(φ x).2 0, φ.injective ?_⟩⟩
    rw [map_zsmul, φ.apply_symm_apply]
    refine Prod.ext (funext fun i => i.elim0) (funext fun i => ?_)
    rw [Fin.fin_one_eq_zero i]
    simp

variable {M₀ M S : ClosedFour}

/-- **The reflection of a plane summand.** -/
theorem exists_planeReflection [SimplyConnectedSpace M₀.carrier] (hs : IsInteriorSum S M₀ M)
    {o : Manifold.Orientation (𝓡 4) ProjectivePlane}
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡 4⟯ ProjectivePlane) (hψ : S.orientation.Preserves o ψ)
    (hS : HasDiagForm S 1 0 ∨ HasDiagForm S 0 1) {Q : LinearMap.BilinForm ℤ (H₂ M.carrier)}
    (hQ : IsHomologyIntersectionForm M.orientation Q) :
    ∃ (q : H₂ M.carrier) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ Q q q = ε ∧
      ∃ φ : M.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ M.carrier, M.orientation.Preserves M.orientation φ ∧
        ∀ y, push₂ (⟨φ, φ.continuous⟩ : C(M.carrier, M.carrier)) y =
          y - (2 * ε * Q y q) • q := by
  have := simplyConnectedSpace_projectivePlane
  have : SimplyConnectedSpace S.carrier := ψ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨P, g, ε, hP, hε, hgg, hgen⟩ := exists_unit_generator hS
  obtain ⟨Q₀, hQ₀, -⟩ := existsUnique_form M₀.orientation
  obtain ⟨o', i₁, i₂, j₁, j₂, hd⟩ := hs.exists_sumData
  obtain ⟨Φ, hΦ, hΦ₁, hΦ₂⟩ :=
    exists_sumData_formEquiv hd hQ₀ hP hQ (form_injective hQ₀) (form_injective hP)
  obtain ⟨ψ', hψ', hact⟩ := exists_diffeomorph_projectivePlane_neg ψ hψ
  obtain ⟨φ, hφ, hφz⟩ := exists_rightDiffeo hd Φ hΦ₁ hΦ₂ ψ' hψ'
  refine ⟨Φ.symm (0, g), ε, hε, ?_, φ, hφ, fun y => Φ.injective ?_⟩
  · simp [hΦ, hgg]
  · obtain ⟨n, hn⟩ := hgen (Φ y).2
    have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
    have hy : Q y (Φ.symm (0, g)) = n * ε := by
      rw [hΦ, Φ.apply_symm_apply, hn]
      simp [hgg]
    rw [hφz, hact, hy, map_sub, map_zsmul, Φ.apply_symm_apply]
    refine Prod.ext (eq_sub_of_add_eq ?_) ?_
    · show (Φ y).1 + (2 * ε * (n * ε)) • (0 : H₂ M₀.carrier) = (Φ y).1
      exact add_eq_left.2 (zsmul_zero _)
    show -(Φ y).2 = (Φ y).2 - (2 * ε * (n * ε)) • g
    rw [show 2 * ε * (n * ε) = 2 * n by linear_combination 2 * n * hεε, hn, two_mul, add_zsmul]
    abel

end HandleCalculus.Wall
