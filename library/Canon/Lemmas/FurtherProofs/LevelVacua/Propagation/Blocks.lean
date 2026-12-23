/-
A point of weight zero may be forgotten in the vacua of a simple Lie algebra.
-/
import Canon.Lemmas.ConformalBlock.Propagation.SpecialLinear
import Canon.Lemmas.FurtherProofs.AffineModules.HighestRoot
import Canon.Lemmas.FurtherProofs.AffineModules.Vacuum
import Canon.Lemmas.FurtherProofs.LevelVacua.Components.Finite

/-!
# Propagation of vacua

The highest vector of the integrable module of weight `0` is killed by the loops without poles, and
the module is universal with such a vector.  So inserting it identifies the vacua with the weight
`0` at one more point with those at the other points.

## Main results

* `LevelVacua.op_highestVector_eq_zero`, `exists_hom_of_weight_zero`: the module of weight `0`.
* `LevelVacua.exists_equiv_forgetNone`: propagation of vacua.
-/

noncomputable section

open scoped Manifold ContDiff
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable (D : LevelData)

variable {D} in
/-- The highest vector of weight `0` is killed by the loops without poles. -/
theorem op_highestVector_eq_zero {w : D.Label} (hw : w.1 = 0) (f : LaurentSeries ℂ)
    (hf : VanishesBelow 0 f) (x : D.algebra) : op (D.rep w) f x (D.highestVector w) = 0 := by
  have h := D.isIntegrable w
  rw [show (fun i => (w.1 i : ℂ)) = 0 from funext fun i => by simp [hw]] at h
  exact h.regular_apply f hf x

variable {D} in
/-- The module of weight `0` is universal with a vector that the loops without poles and a power of
the loop of the highest root with a simple pole kill. -/
theorem exists_hom_of_weight_zero {w : D.Label} (hw : w.1 = 0) {N : Type} [AddCommGroup N]
    [Module ℂ N] (π : D.datum.LevelModule (D.level : ℂ) N) {u : N}
    (hu : ∀ f, VanishesBelow 0 f → ∀ x, op π f x u = 0) {k : ℕ}
    (hk : (lowering π D.datum.E ^ k) u = 0) :
    ∃ G : D.module w →ₗ[ℂ] N, G (D.highestVector w) = u ∧
      ∀ f x m, G (op (D.rep w) f x m) = op π f x (G m) := by
  have h0 : ∀ x, π.toLieHom (D.datum.mono 0 x) u = 0 := fun x =>
    hu _ (fun m hm => HahnSeries.coeff_single_of_ne hm.ne) x
  obtain ⟨G, hG, h⟩ := D.exists_hom w π (u := u)
    { pos := fun c x hc => hu c (fun m hm => hc m hm.le) x
      raise := fun i => h0 _
      weight := fun i => by rw [h0, hw, Pi.zero_apply, Nat.cast_zero, zero_smul] }
    fun o => match o with
      | none => ⟨k, hk⟩
      | some i => ⟨1, h0 _⟩
  exact ⟨G, hG, fun f x => h _⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Propagation of vacua.**  A point of weight `0` may be forgotten: inserting its highest vector
identifies the vacua with those at the other points. -/
theorem exists_equiv_forgetNone [Nonempty ι] (P : InsertionData X (Option ι))
    (lab : Option ι → D.Label) (h0 : (lab none).1 = 0) :
    ∃ e : conformalBlocks P (fun j => D.rep (lab j)) ≃ₗ[ℂ]
        conformalBlocks P.forgetNone (fun i => D.rep (lab (some i))),
      ∀ ψ t, (e ψ).1 t =
        ψ.1 (insertNone (H := fun j => D.module (lab j)) (D.highestVector (lab none)) t) := by
  choose V hfg hV hstab using fun i : ι => D.exists_fg_stable (lab (some i))
  exact exists_conformalBlocks_equiv_forgetNone (ρ := fun j => D.rep (lab j)) P (F := D.datum.F)
    D.datum.E_lie_E_lie D.datum.form_E_E (by rw [D.datum.form_E_F]; exact one_ne_zero)
    (fun i => exists_pow_loop_apply_eq_zero _ (D.isSmoothModule_rep _) D.datum.form_E_E
      fun m => D.exists_pow_apply_eq_zero _ D.E_mem_nilpotents m) hfg hstab
    (fun i S hS => eq_top_of_loop_apply_mem D _ S (hS (hV i))) D.span_nilpotents
    (fun i x hx n => D.exists_pow_apply_eq_zero _ hx _) (op_highestVector_eq_zero h0)
    (eq_top_of_loop_apply_mem D _) fun N _ _ π u hu hk => exists_hom_of_weight_zero h0 π hu hk

end LevelVacua

end
