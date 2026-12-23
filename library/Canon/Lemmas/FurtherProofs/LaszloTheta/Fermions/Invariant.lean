/-
Forms on frames which are invariant under functions off a point.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.Determinant
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.Module

/-!
# Invariant forms on frames

Let `W` be a complement of the power series in the `r`-tuples of Laurent series. The projection to
the power series along `W` gives a determinant on frames. If the series `f` maps `W` to itself,
then the loops `f ⊗ x` of traceless matrices kill this form.

## Main definitions

* `LaszloTheta.columnProjection`: the projection along `W`, column by column.
* `LaszloTheta.complementForm`: the determinant of the projection.

## Main results

* `LaszloTheta.loopAction_complementForm`: the invariance.
-/

noncomputable section

open Function
open CFT LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloTheta

variable {N r : ℕ} {W : Submodule ℂ (Fin r → LaurentSeries ℂ)}

/-- The projection to the power series along `W`, column by column. -/
def columnProjection (N : ℕ) (hW : IsCompl W (regularSeries (Fin r) 0)) :
    (Fin r × Fin N → LaurentSeries ℂ) →ₗ[ℂ] (Fin r × Fin N → LaurentSeries ℂ) where
  toFun v k := (regularSeries (Fin r) 0).projection W hW.symm (fun a => v (a, k.2)) k.1
  map_add' v w := funext fun k => congrFun
    (map_add ((regularSeries (Fin r) 0).projection W hW.symm) (fun a => v (a, k.2))
      fun a => w (a, k.2)) k.1
  map_smul' c v := funext fun k => congrFun
    (map_smul ((regularSeries (Fin r) 0).projection W hW.symm) c fun a => v (a, k.2)) k.1

variable (hW : IsCompl W (regularSeries (Fin r) 0))

theorem columnProjection_apply_of_mem {v : Fin r × Fin N → LaurentSeries ℂ}
    (hv : v ∈ regularSeries _ 0) : columnProjection N hW v = v := by
  funext k
  exact congrFun (Submodule.projection_apply_of_mem_left hW.symm (x := fun a => v (a, k.2))
    fun a => hv (a, k.2)) k.1

theorem columnProjection_mem (v : Fin r × Fin N → LaurentSeries ℂ) :
    columnProjection N hW v ∈ regularSeries _ 0 := fun k =>
  Submodule.projection_apply_mem hW.symm (fun a => v (a, k.2)) k.1

theorem columnProjection_eq_zero_iff {v : Fin r × Fin N → LaurentSeries ℂ} :
    columnProjection N hW v = 0 ↔ v ∈ columnsIn N W := by
  refine ⟨fun h j => (Submodule.projection_apply_eq_zero_iff hW.symm).1 (funext fun a =>
    congrFun h (a, j)), fun h => funext fun k => congrFun
      ((Submodule.projection_apply_eq_zero_iff hW.symm).2 (h k.2)) k.1⟩

/-- The coordinates of the projection along `W`. -/
def columnCoordinates (N : ℕ) : (Fin r × Fin N → LaurentSeries ℂ) →ₗ[ℂ] ℕ × (Fin r × Fin N) → ℂ :=
  LinearMap.pi fun l => coordinate l ∘ₗ columnProjection N hW

/-- **The determinant of the projection along `W`**, a form on frames. -/
def complementForm (N : ℕ) : frameForms (Fin r × Fin N) :=
  determinantForm (c := columnCoordinates hW N) fun v hv l => by
    change coordinate l (columnProjection N hW v) = _
    rw [columnProjection_apply_of_mem hW hv]

theorem complementForm_apply {u : ℕ × (Fin r × Fin N) → Fin r × Fin N → LaurentSeries ℂ} {n : ℕ}
    (hu : IsStandardFrom n u) :
    (complementForm hW N).1 u = (frameMatrix (columnCoordinates hW N) n u).det :=
  determinantForm_apply _ hu

/-- The determinant vanishes on frames with a vector along `W`. -/
theorem complementForm_update_eq_zero
    {u : ℕ × (Fin r × Fin N) → Fin r × Fin N → LaurentSeries ℂ} {n : ℕ} (hu : IsStandardFrom n u)
    {k : ℕ × (Fin r × Fin N)} (hk : k.1 < n) {v : Fin r × Fin N → LaurentSeries ℂ}
    (hv : columnProjection N hW v = 0) : (complementForm hW N).1 (update u k v) = 0 := by
  rw [complementForm_apply hW (hu.update hk v), frameMatrix_update hk]
  refine Matrix.det_eq_zero_of_row_eq_zero (⟨k.1, hk⟩, k.2) fun l => ?_
  rw [Matrix.updateRow_self]
  exact (congrArg (coordinate _) hv).trans (map_zero _)

/-- Loops of functions which preserve `W` multiply the determinant by a number. -/
theorem exists_loopAction_complementForm {f : LaurentSeries ℂ}
    (hf : ∀ w ∈ W, f • w ∈ W) (x : sl (Fin N) ℂ) :
    ∃ c : ℂ, loopAction f x (complementForm hW N) = c • complementForm hW N := by
  refine ⟨(loopAction f x (complementForm hW N)).1 standardFrame,
    frameForms_ext fun n u hu => ?_⟩
  rw [frameForms_eq_det_mul (loopAction f x (complementForm hW N)).2
    (fun v => columnProjection_apply_of_mem hW) (columnProjection_mem hW)
    (fun n u k v hu hk hv => ?_) hu, mul_comm]
  · exact congrArg (_ * ·) (complementForm_apply hW hu).symm
  · set q := (-f.order).toNat
    rw [loopAction_apply (fun _ => coeff_eq_zero_of_lt_neg f) x _ (hu.update hk v) le_rfl]
    refine Finset.sum_eq_zero fun l hl => ?_
    rcases eq_or_ne l k with rfl | hlk
    · rw [update_idem, update_self]
      refine complementForm_update_eq_zero hW hu hk
        ((columnProjection_eq_zero_iff hW).2 fun i => ?_)
      rw [show (fun a => rowsMul r (tensorMatrix f x) v (a, i)) =
          ∑ j, x.1 i j • fun a => f * v (a, j) by
        funext a
        rw [rowsMul_apply, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by
          rw [tensorMatrix_apply, mul_assoc, HahnSeries.C_mul_eq_smul]
          rfl]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (hf _ ((columnProjection_eq_zero_iff hW).1 hv j))
    · rw [update_comm hlk.symm]
      exact complementForm_update_eq_zero hW
        ((hu.mono (Nat.le_add_right n q)).update (mem_window.1 hl) _) (by omega) hv

/-- A linear map which vanishes on brackets of traceless matrices is zero. -/
theorem eq_zero_of_lie_eq_zero {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (T : sl (Fin (n + 2)) ℂ →ₗ[ℂ] M) (hT : ∀ x y : sl (Fin (n + 2)) ℂ, T ⁅x, y⁆ = 0) :
    T = 0 := by
  have hdiag : ∀ i j : Fin (n + 2), i ≠ j → T (singleSubSingle i j (1 : ℂ)) = 0 := fun i j h => by
    rw [← single_lie_single_self h, hT]
  have hoff : ∀ (i j : Fin (n + 2)) (h : i ≠ j), T (single i j h (1 : ℂ)) = 0 := fun i j h => by
    have h2 := hT (singleSubSingle i j (1 : ℂ)) (single i j h (1 : ℂ))
    rw [singleSubSingle_lie_single h, map_smul] at h2
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  refine LinearMap.ker_eq_top.1 (eq_top_iff.2 (diagonalPart_sup_span_single_eq_top.ge.trans
    (sup_le (diagonalPart_le_span_coroot.trans (Submodule.span_le.2 ?_)) (Submodule.span_le.2 ?_))))
  · rintro _ ⟨i, rfl⟩
    exact hdiag _ _ Fin.castSucc_lt_succ.ne
  · rintro _ ⟨p, rfl⟩
    exact hoff _ _ p.2

/-- **The determinant of the projection along `W` is killed by the loops of functions which
preserve `W`.** -/
theorem loopAction_complementForm (hN : 2 ≤ N) {f : LaurentSeries ℂ}
    (hf : ∀ w ∈ W, f • w ∈ W) (x : sl (Fin N) ℂ) :
    loopAction f x (complementForm hW N) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  refine LinearMap.congr_fun (eq_zero_of_lie_eq_zero
    ((LinearMap.applyₗ (complementForm hW (n + 2))).comp (loopActionHom (n + 2) r f))
    fun x y => ?_) x
  have h := LinearMap.congr_fun (loopAction_commutator (r := r) f 1 x y) (complementForm hW (n + 2))
  obtain ⟨c, hc⟩ := exists_loopAction_complementForm hW hf x
  obtain ⟨c', hc'⟩ := exists_loopAction_complementForm hW (f := 1)
    (fun w hw => by rwa [one_smul]) y
  rw [mul_one, residuePairing_one_right, zero_mul, zero_mul, zero_smul, add_zero,
    LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hc, hc', map_smul, map_smul,
    hc, hc', smul_smul, smul_smul, mul_comm, sub_self] at h
  exact h.symm

end LaszloTheta

end
