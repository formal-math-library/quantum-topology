/-
The Casimir element of a simple Lie algebra with its normalised form.
-/
import Canon.Lemmas.FurtherProofs.AffineModules.HighestCasimir
import Canon.Lemmas.FurtherProofs.AffineModules.Module

/-!
# The Casimir element of a simple Lie algebra

The normalised form of a simple Lie algebra is nondegenerate.  Its Casimir element acts on the
adjoint representation by twice the dual Coxeter number, and the difference of its values at two
highest weight vectors is given by the coefficients of the difference of the weights.

## Main results

* `LieAlgebra.AffineDatum.form_nondegenerate`
* `LieAlgebra.AffineDatum.sum_lie_lie_dualBasis`
* `LieAlgebra.AffineDatum.exists_casimir`
* `LieAlgebra.AffineDatum.casimir_sub`
-/

noncomputable section

open LinearMap.BilinForm

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineDatum

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- The form at the simple coroots. -/
theorem form_h_h (D : AffineDatum ι g) (i j : ι) :
    D.form (D.gen.h i) (D.gen.h j) = D.gen.A j i * D.ratio j := by
  have h := D.form_inv (D.gen.e j) (D.gen.h i) (D.gen.f j)
  rw [← lie_skew, D.gen.lie_h_e, (D.gen.sl2 j).lie_e_f, map_neg, LinearMap.neg_apply, neg_inj,
    ← Int.cast_smul_eq_zsmul ℂ, map_smul, LinearMap.smul_apply, D.form_e_f] at h
  exact h.symm

/-- The values of the highest root at the simple coroots. -/
theorem mark_eq (D : AffineDatum ι g) (i : ι) :
    (D.mark i : ℂ) = ∑ j, ((D.comark j * D.ratio j : ℕ) : ℂ) * D.gen.A j i := by
  have h := D.form_inv D.E (D.gen.h i) D.F
  rw [← lie_skew, D.h_lie_E, D.E_lie_F, map_neg, LinearMap.neg_apply, neg_inj,
    ← Int.cast_smul_eq_zsmul ℂ, map_smul, LinearMap.smul_apply, D.form_E_F, smul_eq_mul,
    mul_one, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_nsmul, D.form_h_h, nsmul_eq_mul]
  push_cast
  ring

variable [LieAlgebra.IsSimple ℂ g]

/-- The normalised form is nondegenerate. -/
theorem form_nondegenerate (D : AffineDatum ι g) : D.form.Nondegenerate := by
  refine (D.form_symm.isRefl.nondegenerate_iff_separatingRight).2 fun y hy => ?_
  have h := LieAlgebra.IsSimple.eq_bot_or_eq_top
    (LieAlgebra.InvariantForm.orthogonal D.form D.form_inv ⊤ : LieIdeal ℂ g)
  rcases h with h | h
  · have : y ∈ (LieAlgebra.InvariantForm.orthogonal D.form D.form_inv ⊤ : LieIdeal ℂ g) :=
      fun n _ => hy n
    rwa [h] at this
  · have : D.F ∈ (LieAlgebra.InvariantForm.orthogonal D.form D.form_inv ⊤ : LieIdeal ℂ g) := by
      rw [h]
      trivial
    exact absurd (D.form_E_F.symm.trans (this D.E trivial)) one_ne_zero

variable [FiniteDimensional ℂ g] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The Casimir element multiplies a highest weight vector by a number. -/
theorem exists_casimir (D : AffineDatum ι g) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (R : g →ₗ⁅ℂ⁆ Module.End ℂ V) {v : V} {w : ι → ℂ} (b : Module.Basis κ ℂ g)
    (he : ∀ i, R (D.gen.e i) v = 0) (hw : ∀ i, R (D.gen.h i) v = w i • v) :
    ∃ q : ℂ, ∑ a, R (b a) (R (D.form.dualBasis D.form_nondegenerate b a) v) = q • v := by
  obtain ⟨t, -, ht⟩ := D.gen.exists_form_eq D.form_inv D.form_symm D.form_nondegenerate 2
  obtain ⟨x, hxH, hx⟩ := D.gen.exists_form_eq D.form_inv D.form_symm D.form_nondegenerate w
  exact ⟨_, D.gen.sum_apply_eq D.form_inv D.form_symm D.form_nondegenerate b R hxH ht he
    fun i => by rw [hx, hw]⟩

/-- The difference of the Casimir numbers of two highest vectors whose weights differ by a
combination of simple roots. -/
theorem casimir_sub (D : AffineDatum ι g) {V V' : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] (R : g →ₗ⁅ℂ⁆ Module.End ℂ V) (R' : g →ₗ⁅ℂ⁆ Module.End ℂ V')
    {v : V} {v' : V'} {w w' : ι → ℂ} {q q' : ℂ} (b : Module.Basis κ ℂ g)
    (hv : v ≠ 0) (hv' : v' ≠ 0) (he : ∀ i, R (D.gen.e i) v = 0) (he' : ∀ i, R' (D.gen.e i) v' = 0)
    (hw : ∀ i, R (D.gen.h i) v = w i • v) (hw' : ∀ i, R' (D.gen.h i) v' = w' i • v')
    (hq : ∑ a, R (b a) (R (D.form.dualBasis D.form_nondegenerate b a) v) = q • v)
    (hq' : ∑ a, R' (b a) (R' (D.form.dualBasis D.form_nondegenerate b a) v') = q' • v')
    (c : ι → ℂ) (hc : ∀ i, w' i = w i - ∑ j, c j * D.gen.A j i) :
    q - q' = ∑ j, c j * (w j + w' j + 2) / D.ratio j := by
  obtain ⟨t, htH, ht⟩ := D.gen.exists_form_eq D.form_inv D.form_symm D.form_nondegenerate 2
  obtain ⟨x, hxH, hx⟩ := D.gen.exists_form_eq D.form_inv D.form_symm D.form_nondegenerate w
  obtain ⟨x', hxH', hx'⟩ := D.gen.exists_form_eq D.form_inv D.form_symm D.form_nondegenerate w'
  have h1 := hq.symm.trans (D.gen.sum_apply_eq D.form_inv D.form_symm D.form_nondegenerate b R hxH
    ht he fun i => by rw [hx, hw])
  have h2 := hq'.symm.trans (D.gen.sum_apply_eq D.form_inv D.form_symm D.form_nondegenerate b R'
    hxH' ht he' fun i => by rw [hx', hw'])
  rw [smul_left_injective _ hv h1, smul_left_injective _ hv' h2]
  have h3 {y : g} (hy : y ∈ D.cartan) :
      D.form (x - x') y = ∑ j, (c j / D.ratio j) * D.form y (D.gen.h j) := by
    refine (D.gen.eq_of_mem_cartan (F := D.form (x - x'))
      (G := D.form (∑ j, (c j / D.ratio j) • D.gen.h j)) (fun i => ?_) hy).trans ?_
    · rw [map_sub, LinearMap.sub_apply, hx, hx', hc, sub_sub_cancel, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := Nat.cast_ne_zero (R := ℂ).2 (D.ratio_pos j).ne'
      rw [map_smul, LinearMap.smul_apply, D.form_symm.eq, D.form_h_h, smul_eq_mul]
      field_simp
    · rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, LinearMap.smul_apply, D.form_symm.eq, smul_eq_mul]
  have h4 : D.form x (x + t) - D.form x' (x' + t) = D.form (x - x') (x + x' + t) := by
    have := D.form_symm.eq x x'
    simp only [map_add, map_sub, LinearMap.sub_apply, this]
    ring
  rw [h4, h3 (add_mem (add_mem hxH hxH') htH)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hx', ht]
  simp only [Pi.ofNat_apply]
  ring

/-- The Casimir element acts on `g` by twice the dual Coxeter number. -/
theorem sum_lie_lie_dualBasis (D : AffineDatum ι g) (b : Module.Basis κ ℂ g) (x : g) :
    ∑ a, ⁅b a, ⁅D.form.dualBasis D.form_nondegenerate b a, x⁆⁆ = (2 * (D.coxeter : ℂ)) • x := by
  set b' := D.form.dualBasis D.form_nondegenerate b
  have lie (x y : g) : ∑ a, ⁅b a, ⁅b' a, ⁅y, x⁆⁆⁆ = ⁅y, ∑ a, ⁅b a, ⁅b' a, x⁆⁆⁆ := by
    have h := sum_lie_apply_dualBasis D.form_nondegenerate D.form_inv b
      ((LieAlgebra.ad ℂ g : g →ₗ[ℂ] Module.End ℂ g).compl₂
        (LinearMap.applyₗ x ∘ₗ (LieAlgebra.ad ℂ g : g →ₗ[ℂ] Module.End ℂ g))) y
    rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib] at h
    rw [lie_sum, ← sub_eq_zero, ← neg_eq_zero, neg_sub, ← Finset.sum_sub_distrib, ← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    change _ = ⁅⁅y, b a⁆, ⁅b' a, x⁆⁆ + ⁅b a, ⁅⁅y, b' a⁆, x⁆⁆
    rw [leibniz_lie y, leibniz_lie y (b' a) x, lie_add]
    abel
  let I : LieIdeal ℂ g :=
    { carrier := {x | ∑ a, ⁅b a, ⁅b' a, x⁆⁆ = (2 * (D.coxeter : ℂ)) • x}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, lie_add, Finset.sum_add_distrib, smul_add] at hx hy ⊢
        rw [hx, hy]
      zero_mem' := by simp
      smul_mem' := fun a x hx => by
        simp only [Set.mem_ofPred_eq, lie_smul, ← Finset.smul_sum] at hx ⊢
        rw [hx, smul_comm]
      lie_mem := fun {y x} hx => by
        change _ = _
        rw [lie, show _ = _ from hx, lie_smul] }
  have hE : D.E ∈ I := by
    obtain ⟨t, -, ht⟩ := D.gen.exists_form_eq D.form_inv D.form_symm D.form_nondegenerate 2
    obtain ⟨x, hx, hx'⟩ := D.gen.exists_form_eq D.form_inv D.form_symm D.form_nondegenerate
      fun i => D.mark i
    have hE0 : D.E ≠ 0 := fun h => zero_ne_one ((by rw [h, map_zero, LinearMap.zero_apply] :
      (0 : ℂ) = D.form D.E D.F).trans D.form_E_F)
    have hw (i : ι) : LieAlgebra.ad ℂ g (D.gen.h i) D.E = (D.mark i : ℂ) • D.E :=
      (D.h_lie_E i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm
    have h := D.gen.sum_apply_eq D.form_inv D.form_symm D.form_nondegenerate b (LieAlgebra.ad ℂ g)
      hx ht D.e_lie_E fun i => by rw [hx', hw]
    have hq := D.casimir_sub (LieAlgebra.ad ℂ g) (0 : g →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (v' := 1) (w' := 0)
      (q' := 0) b hE0 one_ne_zero D.e_lie_E (fun i => rfl) hw (fun i => by simp) h (by simp)
      (fun j => (D.comark j * D.ratio j : ℕ)) fun i => by rw [D.mark_eq, sub_self, Pi.zero_apply]
    refine h.trans (congrArg (· • D.E) ((sub_zero _).symm.trans (hq.trans ?_)))
    have h2 : (∑ i, (D.comark i : ℂ) * D.mark i) = 2 := by exact_mod_cast D.sum_comark_mul_mark
    have h3 : 2 * (D.coxeter : ℂ) = ∑ j, (D.comark j : ℂ) * (D.mark j + 2) := by
      rw [coxeter]
      push_cast
      simp only [mul_add, Finset.sum_add_distrib, h2, ← Finset.sum_mul]
      ring
    rw [h3]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := Nat.cast_ne_zero (R := ℂ).2 (D.ratio_pos j).ne'
    push_cast
    rw [Pi.zero_apply]
    field_simp
    ring
  have hI : I = ⊤ := (LieAlgebra.IsSimple.eq_bot_or_eq_top I).resolve_left fun h => by
    have hE0 : D.E = 0 := by rwa [h] at hE
    exact zero_ne_one ((by rw [hE0, map_zero, LinearMap.zero_apply] :
      (0 : ℂ) = D.form D.E D.F).trans D.form_E_F)
  exact (hI ▸ trivial : x ∈ I)

end LieAlgebra.AffineDatum
