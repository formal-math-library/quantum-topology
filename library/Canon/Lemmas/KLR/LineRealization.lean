/-
The realization of type `A₁` on a line, with its invariant form.
-/
import Canon.Lemmas.QuantumGroup.RealizationStandard
import Canon.QuantumGroup.InvariantForm

/-!
# The realization of `A₁` on a line

The coordinate of the line is the fundamental weight; the invariant form gives it the square
length `1 / 2`. These serve as examples of the degrees of crossings of red strands.

## Main definitions

* `KLR.LineRealization.line`: the realization.
* `KLR.LineRealization.halfForm`: its invariant form.
-/

namespace KLR.LineRealization

open QuantumGroup

/-- The realization of `A₁` on a line. -/
noncomputable def line : Realization (CartanDatum.typeA 1) (Fin 1 → ℂ) :=
  Realization.ofDetNeZero (CartanDatum.typeA 1) Realization.det_typeA_one_ne_zero

/-- The root takes the value `2` on the coroot. -/
theorem root_coroot (i : Fin 1) :
    line.root i (Pi.single 0 1) = 2 ∧ line.coroot i = Pi.single 0 1 := by
  obtain rfl := Subsingleton.elim i 0
  refine ⟨?_, rfl⟩
  have h := line.root_coroot 0 0
  rw [(CartanDatum.typeA 1).cartan_diag] at h
  exact_mod_cast h

/-- A linear form on a line is a multiple of the coordinate. -/
theorem apply_eq (γ : Module.Dual ℂ (Fin 1 → ℂ)) (x : Fin 1 → ℂ) :
    γ x = x 0 * γ (Pi.single 0 1) := by
  conv_lhs => rw [show x = x 0 • (Pi.single 0 1 : Fin 1 → ℂ) from
    funext fun i => by simp [Subsingleton.elim i 0]]
  rw [map_smul, smul_eq_mul]

/-- The invariant form of `A₁`: half the product of the coordinates. -/
noncomputable def halfForm : line.InvariantForm where
  form := (1 / 2 : ℂ) • LinearMap.BilinForm.linMulLin
    (Module.Dual.eval ℂ (Fin 1 → ℂ) (Pi.single 0 1)) (Module.Dual.eval ℂ _ (Pi.single 0 1))
  form_root i γ := by
    simp [(root_coroot i).1, (root_coroot i).2, CartanDatum.typeA, CartanDatum.ofSymm]
  form_reflection i γ δ := by
    simp [(root_coroot i).1, (root_coroot i).2]
    ring
  isSymm := ⟨fun γ δ => by simp; ring⟩
  nondegenerate := by
    refine ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩
    all_goals
      have h := hγ γ
      simp at h
      exact LinearMap.ext fun x => by rw [apply_eq γ x, h]; simp

/-- The coordinate takes the value `1` on the coroot: it is the fundamental weight. -/
theorem proj_coroot (i : Fin 1) : (LinearMap.proj 0 : Module.Dual ℂ (Fin 1 → ℂ)) (line.coroot i) =
    ((1 : ℕ) : ℂ) := by
  simp [(root_coroot i).2]

/-- The fundamental weight has square length `1 / 2`. -/
theorem halfForm_proj : halfForm.form (LinearMap.proj 0) (LinearMap.proj 0) = 1 / 2 := by
  simp [halfForm]

end KLR.LineRealization
