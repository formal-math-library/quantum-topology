import Canon.Lemmas.Analysis.WeylSystem.Basic
import Canon.Published.Quantum.WeylSystem

/-!
# Weyl systems in two versions

`WeylSystem` is about isometries `W u` of a complex inner product space, with `W 0 = 1`, and
`Published.Quantum.IsWeylSystem` about unitary operators of a Hilbert space. On a Hilbert space the
isometries of a Weyl system are unitary, since `W (-u)` is inverse to `W u`.

## Main results

* `Published.Links.WeylSystem.mem_unitary`: the operators of a Weyl system are unitary.
* `Published.Links.WeylSystem.isWeylSystem_iff`, `Published.Links.WeylSystem.weylSystem_iff`: the
  two notions agree on Hilbert spaces.
-/

namespace Published.Links.WeylSystem

open Published.Quantum

variable {V H : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {ω : LinearMap.BilinForm ℝ V}

/-- The operators of a Weyl system `WeylSystem` on a Hilbert space are unitary. -/
theorem mem_unitary {W : V → H →L[ℂ] H} (h : _root_.WeylSystem ω W) (u : V) :
    W u ∈ unitary (H →L[ℂ] H) := by
  have hl : star (W u) * W u = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (W u)).1 (h.norm_map u)
  have hr : W u * W (-u) = 1 := by
    rw [h.map_mul, add_neg_cancel, h.map_zero, map_neg, h.alt]
    simp
  exact Unitary.mem_iff.2 ⟨hl, left_inv_eq_right_inv hl hr ▸ hr⟩

/-- **Weyl systems.** A family of unitary operators of a Hilbert space is a Weyl system in the sense
of `Published.Quantum.IsWeylSystem` exactly when it is one in the sense of `WeylSystem`. -/
theorem isWeylSystem_iff (W : V → unitary (H →L[ℂ] H)) :
    IsWeylSystem ω W ↔ _root_.WeylSystem ω fun u => (W u : H →L[ℂ] H) := by
  have he : ∀ u v, Complex.exp (-(ω u v / 2 : ℝ) * Complex.I) =
      Complex.exp ((-(ω u v) / 2 : ℝ) * Complex.I) := fun u v => by
    rw [neg_div, Complex.ofReal_neg]
  refine ⟨fun h => ⟨h.isAlt, ?_, fun u v => he u v ▸ h.mul_eq u v, fun u => Unitary.norm_map (W u),
    h.continuous⟩, fun h => ⟨h.alt, fun u v => (he u v).symm ▸ h.map_mul u v, h.continuous⟩⟩
  have h0 : W 0 * W 0 = W 0 := Subtype.ext (by simpa using h.mul_eq 0 0)
  exact congrArg Subtype.val (mul_eq_left.1 h0)

/-- **Weyl systems.** The Weyl systems `WeylSystem` on a Hilbert space are the families of unitary
operators with `Published.Quantum.IsWeylSystem`. -/
theorem weylSystem_iff (W : V → H →L[ℂ] H) :
    _root_.WeylSystem ω W ↔
      ∃ U : V → unitary (H →L[ℂ] H), (∀ u, (U u : H →L[ℂ] H) = W u) ∧ IsWeylSystem ω U :=
  ⟨fun h => ⟨fun u => ⟨W u, mem_unitary h u⟩, fun _ => rfl, (isWeylSystem_iff _).2 h⟩,
    fun ⟨U, hU, h⟩ => funext hU ▸ (isWeylSystem_iff U).1 h⟩

end Published.Links.WeylSystem
