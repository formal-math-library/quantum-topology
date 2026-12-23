/-
The holonomy of shapes and the developing map on the universal covering.
-/
import Canon.KnotResurgence.ShapeHolonomy
import Canon.Lemmas.Hyperbolic.SphereMoebiusAction

/-!
# The developing map of shapes on the universal covering

A lift of the tetrahedron `t` to the universal covering is given by a homotopy class of paths from
the base point to the centre of `t`.

## Main result

* `TuraevViro.GluedTetrahedra.hasDevelopingHolonomy_iff_exists_developingMap`
-/

open Hyperbolic
open scoped MatrixGroups

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {x₀ : M} {z : T.Tet → ℂ}
  {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- **The developing map of shapes, on the universal covering.** The shapes `z` develop with the
holonomy `ρ` if and only if every lift `γ` of every tetrahedron `t` to the universal covering gets
four points `v t γ` on the sphere at infinity that span an ideal tetrahedron of shape `z t`, such
that a deck transformation moves these points by `ρ` and neighbouring lifts have the vertices of
their common face in common. -/
theorem hasDevelopingHolonomy_iff_exists_developingMap [PathConnectedSpace M] :
    T.HasDevelopingHolonomy z ρ ↔ (∀ t, z t ≠ 0 ∧ z t ≠ 1) ∧
      ∃ v : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t) → Fin 4 → OnePoint ℂ,
        (∀ t γ, ∃ g : SL(2, ℂ), ∀ b, v t γ b = moebiusAtInfinity g (idealVertices (z t) b)) ∧
        (∀ t γ (p : FundamentalGroup M x₀) b,
          sphereMoebius (ρ p) (v t (p.toPath.trans γ) b) = v t γ b) ∧
        ∀ f γ, ∀ b ≠ (T.side (f, false)).2,
          v (T.side (f, true)).1 (γ.trans (.mk (T.crossingPath f))) (T.perm f b) =
            v (T.side (f, false)).1 γ b := by
  constructor
  · rintro ⟨hz, γ₀, g, hg⟩
    refine ⟨hz, fun t γ b => sphereMoebius (ρ (.fromPath (γ.trans (γ₀ t).symm)))⁻¹
      (moebiusAtInfinity (g t) (idealVertices (z t) b)), fun t γ => ?_, fun t γ p b => ?_,
      fun f γ b hb => ?_⟩
    · obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (ρ (.fromPath (γ.trans (γ₀ t).symm)))⁻¹
      refine ⟨A * g t, fun b => ?_⟩
      dsimp only
      rw [← hA, ← sphereMoebius_mk, ← sphereMoebius_mk, ← Equiv.Perm.mul_apply, ← map_mul]
      rfl
    · have e : FundamentalGroup.fromPath ((p.toPath.trans γ).trans (γ₀ t).symm) =
          .fromPath (γ.trans (γ₀ t).symm) * p :=
        Path.Homotopic.Quotient.trans_assoc _ _ _
      dsimp only
      rw [e, map_mul, mul_inv_rev, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left]
    · obtain ⟨A, hA, h⟩ := hg f
      have e : FundamentalGroup.fromPath ((γ.trans (.mk (T.crossingPath f))).trans
          (γ₀ (T.side (f, true)).1).symm) =
          T.crossingLoop γ₀ f * .fromPath (γ.trans (γ₀ (T.side (f, false)).1).symm) := by
        rw [crossingLoop, FundamentalGroup.mul_def]
        simp only [FundamentalGroup.fromPath, Path.Homotopic.Quotient.trans_assoc]
        rw [← Path.Homotopic.Quotient.trans_assoc (γ₀ _).symm, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.refl_trans]
      dsimp only
      rw [e, map_mul, mul_inv_rev, ← h b hb, ← sphereMoebius_mk, ← sphereMoebius_mk,
        ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul, ← hA,
        QuotientGroup.mk_mul, mul_assoc, inv_mul_cancel_left]
  · rintro ⟨hz, v, hv, hρ, hf⟩
    have γ₀ (t : T.Tet) : Path.Homotopic.Quotient x₀ (T.centre t) :=
      .mk (PathConnectedSpace.somePath _ _)
    choose g hg using fun t => hv t (γ₀ t)
    refine ⟨hz, γ₀, g, fun f => ?_⟩
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (ρ (T.crossingLoop γ₀ f))
    refine ⟨A, hA, fun b hb => ?_⟩
    have e : (γ₀ (T.side (f, false)).1).trans (.mk (T.crossingPath f)) =
        (T.crossingLoop γ₀ f).toPath.trans (γ₀ (T.side (f, true)).1) := by
      simp only [crossingLoop, FundamentalGroup.fromPath, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
    rw [← hg, ← hρ _ _ (T.crossingLoop γ₀ f), ← e, hf f _ b hb, hg, ← hA, ← sphereMoebius_mk,
      ← sphereMoebius_mk, ← Equiv.Perm.mul_apply, ← map_mul, QuotientGroup.mk_mul]

end TuraevViro.GluedTetrahedra
