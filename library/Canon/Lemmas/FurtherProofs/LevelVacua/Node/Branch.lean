/-
Highest forms at one branch of a node extend to a module at this branch.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.LevelBound
import Canon.Lemmas.FurtherProofs.AffineModules.Borel
import Canon.Lemmas.FurtherProofs.LevelVacua.Propagation.Blocks

/-!
# One branch of a node

A form on the integrable modules at the old points which has a highest weight for the functions at
a new point, and satisfies the relations of an integrable module there, extends to a joint form
with a module at the new point.  Its weight is a label: the level bound holds of itself.

## Main results

* `LevelVacua.exists_stable_generators`: finite-dimensional generating subspaces.
* `LevelVacua.exists_hom_of_isHighestVector`: the universal property of the modules.
* `LevelVacua.exists_jointBlock`: the extension of highest forms.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable (D : LevelData)

/-- The loops of the highest root vector act locally nilpotently. -/
theorem exists_pow_op_E_eq_zero (a : D.Label) (f : LaurentSeries ℂ) (w : D.module a) :
    ∃ n, ((op (D.rep a) f D.datum.E) ^ n) w = 0 :=
  exists_pow_loop_apply_eq_zero _ (D.isSmoothModule_rep _) D.datum.form_E_E
    (fun m => D.exists_pow_apply_eq_zero _ D.E_mem_nilpotents m) f w

/-- The weight of a label is a level weight. -/
theorem isLevelWeight_label (a : D.Label) :
    IsLevelWeight D.form (D.level : ℂ) D.datum.borel (D.datum.weightForm fun i => a.1 i) D.datum.E
      (D.level - ∑ i, D.datum.comark i * a.1 i) :=
  AffineDatum.isLevelWeight (by
    rw [Nat.cast_sub a.2, sub_sub_cancel]
    push_cast
    rfl)

/-- The module of a label is universal for highest weight vectors with the relations of an
integrable module. -/
theorem exists_hom_of_isHighestVector (a : D.Label) {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : D.datum.LevelModule (D.level : ℂ) W) {w : W}
    (hw : IsHighestVector π D.datum.borel (D.datum.weightForm fun i => a.1 i) w) {k : ℕ}
    (hE : (lowering π D.datum.E ^ k) w = 0)
    (hR : ∀ i, (op π (HahnSeries.single 0 (1 : ℂ)) (D.datum.gen.f i) ^ (a.1 i + 1)) w = 0) :
    ∃ G : D.module a →ₗ[ℂ] W, G (D.highestVector a) = w ∧
      ∀ f x m, G (op (D.rep a) f x m) = op π f x (G m) := by
  obtain ⟨G, hG, hG'⟩ := D.exists_hom a π (AffineDatum.isHighest_iff.2 hw) fun o => by
    cases o with
    | none => exact ⟨_, hE⟩
    | some i => exact ⟨_, hR i⟩
  exact ⟨G, hG, fun f x => hG' _⟩

variable {ι : Type*} (lab : ι → D.Label)

/-- Finite-dimensional subspaces which generate the modules and are stable under the loops without
poles. -/
theorem exists_stable_generators : ∃ V : ∀ i, Submodule ℂ (D.module (lab i)), (∀ i, (V i).FG) ∧
    (∀ i, D.highestVector (lab i) ∈ V i) ∧
    (∀ i, ∀ f, VanishesBelow 0 f → ∀ x, ∀ w ∈ V i, op (D.rep (lab i)) f x w ∈ V i) ∧
    (∀ i, ∀ S : Submodule ℂ (D.module (lab i)), V i ≤ S →
      (∀ f x, ∀ w ∈ S, op (D.rep (lab i)) f x w ∈ S) → S = ⊤) := by
  choose V hfg hV hstab using fun i => D.exists_fg_stable (lab i)
  exact ⟨V, hfg, hV, hstab, fun i S hS => eq_top_of_loop_apply_mem D _ S (hS (hV i))⟩

variable [Fintype ι] [DecidableEq ι]

/-- **Highest forms at one branch.**  A form at the old points of highest weight `n`, with the
relations of an integrable module, has a label as weight and extends to the module of the label. -/
theorem exists_jointBlock {O : Submodule ℂ (Option ι → LaurentSeries ℂ)} (hO : IsExpansionIdeal O)
    (hfin : ∃ T : Submodule ℂ (⨂[ℂ] i, D.module (lab i)), T.FG ∧ T ⊔ Submodule.span ℂ
      {w | ∃ (c : O) (x : D.algebra) (v : ⨂[ℂ] i, D.module (lab i)), VanishesBelow 2 (newPart O c) ∧
        w = tupleAction (fun i => D.rep (lab i)) (oldPart O c) x v} = ⊤)
    (hjet : ∃ c ∈ O, VanishesBelow 2 (c none - HahnSeries.single (1 : ℤ) (1 : ℂ)))
    {n : D.index → ℕ} {φ : Module.Dual ℂ (⨂[ℂ] i, D.module (lab i))} (h0 : φ ≠ 0)
    (hφ : IsHighestBlock (fun i => D.rep (lab i)) O D.datum.borel
      (D.datum.weightForm fun i => n i) φ)
    (hR : ∀ i, ∃ c : O, VanishesBelow 1 (newPart O c - HahnSeries.single 0 1) ∧
      φ ∘ₗ (tupleAction (fun i => D.rep (lab i)) (oldPart O c) (D.datum.gen.f i) ^ (n i + 1)) = 0) :
    ∃ a : D.Label, a.1 = n ∧ ∃! Φ : D.module a →ₗ[ℂ] Module.Dual ℂ (⨂[ℂ] i, D.module (lab i)),
      IsJointBlock (fun i => D.rep (lab i)) O (D.rep a) Φ ∧ Φ (D.highestVector a) = φ := by
  set m : ℂ := ∑ i, D.datum.comark i * (n i : ℂ) with hm
  have hEF : D.datum.form D.datum.E D.datum.F ≠ 0 := by
    rw [D.datum.form_E_F]
    exact one_ne_zero
  have hlam : ∀ x ∈ D.datum.borel, ∀ y ∈ D.datum.borel,
      D.datum.weightForm (fun i => n i) ⁅x, y⁆ = 0 := fun x hx y hy =>
    AffineDatum.weightForm_eq_zero _ (D.datum.lie_mem_upper hx hy)
  have hxE : ∀ x, ⁅x, D.datum.E⁆ ∈ D.datum.borel ∧
      D.datum.weightForm (fun i => n i) ⁅x, D.datum.E⁆ = -m * D.datum.form D.datum.E x := by
    intro x
    rw [← lie_skew, map_neg, AffineDatum.weightForm_E_lie, neg_mul]
    exact ⟨neg_mem (AffineDatum.E_lie_mem_borel x), rfl⟩
  -- the level bound
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (D.level : ℂ) - m = N := by
    by_contra! hne
    exact h0 (hφ.eq_zero_of_forall_ne hO hlam D.datum.E_lie_E_lie D.datum.form_E_E hEF
      AffineDatum.E_mem_borel (AffineDatum.weightForm_E _) (hxE _) hne
      (fun i => exists_pow_op_E_eq_zero D (lab i)) hfin hjet)
  have hle : ∑ i, D.datum.comark i * n i ≤ D.level := by
    have h1 : D.level = N + ∑ i, D.datum.comark i * n i := by
      rw [sub_eq_iff_eq_add, hm] at hN
      exact_mod_cast hN
    omega
  have hv := D.isIntegrable ⟨n, hle⟩
  refine ⟨⟨n, hle⟩, rfl, existsUnique_extension_highestWeight hO hlam D.datum.E_lie_E_lie
    D.datum.form_E_E hEF AffineDatum.E_mem_borel (AffineDatum.weightForm_E _) hN hxE
    (fun i => exists_pow_op_E_eq_zero D (lab i)) hfin hjet
    (Set.range fun i => (D.datum.gen.f i, n i + 1)) (AffineDatum.isHighest_iff.1 hv.toIsHighest)
    (eq_top_of_loop_apply_mem D _) (fun W _ _ π w hw hE hR =>
      exists_hom_of_isHighestVector D ⟨n, hle⟩ π hw hE fun i => hR _ ⟨i, rfl⟩) hφ (by
        rintro _ ⟨i, rfl⟩
        exact hR i)⟩

end LevelVacua

end
