/-
Winged grids with a part whose ends are in one wing only.
-/
import Canon.Lemmas.Dowlin.CommuteEquiv
import Canon.Lemmas.Dowlin.Vertex
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.WingedDeletion

/-!
# Contractible winged grids

Let the weights of a winged grid be units where the degree is zero and let the corner weigh zero.
If some part has at least two ends in one wing and none in the other, exchanges and
destabilisations keep it so until two of its ends are one cell of degree two, where the
derivative of the potential is a unit: the derivative of the boundary in the weight of this cell,
divided by it, is a contracting homotopy (`Grid.IsWinged.exists_contractingHomotopy`).  It then
contracts every extension by pairs as well (`LinearMap.exists_contractingHomotopy_pairExtend`).

## Main results

* `Grid.IsWinged.exists_contractingHomotopy`.
-/

open Finset

namespace LinearMap

variable {R : Type*} [CommRing R] {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] {D : M →ₗ[R] M} {D' : M' →ₗ[R] M'}

/-- A contracting homotopy gives one of every extension by a pair. -/
theorem exists_contractingHomotopy_pairExtend (h : ∃ h : M →ₗ[R] M, ∀ v, D (h v) + h (D v) = v)
    (f g : R) : ∃ h : M × M →ₗ[R] M × M,
      ∀ v, D.pairExtend f g (h v) + h (D.pairExtend f g v) = v := by
  obtain ⟨h, hh⟩ := h
  refine ⟨h.prodMap (-h), fun v => Prod.ext ?_ ?_⟩ <;>
    simp only [pairExtend_apply, prodMap_apply, Prod.fst_add, Prod.snd_add, neg_apply, map_add,
      map_sub, map_neg, map_smul]
  · nth_rewrite 3 [← hh v.1]
    module
  · nth_rewrite 3 [← hh v.2]
    module

/-- A contracting homotopy passes along a homotopy equivalence. -/
theorem HomotopyEquivalence.exists_contractingHomotopy (e : HomotopyEquivalence D D')
    (h : ∃ h : M →ₗ[R] M, ∀ v, D (h v) + h (D v) = v) :
    ∃ h : M' →ₗ[R] M', ∀ v, D' (h v) + h (D' v) = v := by
  obtain ⟨h, hh⟩ := h
  refine ⟨e.toMap ∘ₗ h ∘ₗ e.invMap - e.homotopy', fun v => ?_⟩
  have h1 := e.toMap_invMap v
  rw [← hh (e.invMap v), map_add, ← e.toMap_comm, e.invMap_comm] at h1
  simp only [sub_apply, comp_apply, map_sub]
  linear_combination (norm := module) h1

end LinearMap

namespace Grid

variable {A : Type*} [CommRing A]

/-- **A unit derivative of the potential** gives a contracting homotopy. -/
theorem exists_contractingHomotopy_of_isUnit {n : ℕ} (S : SignAssignment n) (hn : 2 ≤ n)
    {w : Fin n × Fin n → A} {v : Fin n × Fin n} (hv : IsUnit (potentialDerivative w v)) :
    ∃ h : (Equiv.Perm (Fin n) →₀ A) →ₗ[A] (Equiv.Perm (Fin n) →₀ A),
      ∀ x, weightedBoundary S w (h x) + h (weightedBoundary S w x) = x := by
  let b : EmptyRectB n → A := fun r =>
    (r.rect.chain v : A) * cellWeight (Function.update w v 1) r.rect.chain
  have key : weightedBoundary S w ∘ₗ rectCount S b + rectCount S b ∘ₗ weightedBoundary S w =
      potentialDerivative w v • LinearMap.id := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
    have h := congrFun (congrFun (weightedMatrix_mul_cellDerivative_add S hn w v) x) y
    rw [Matrix.add_apply, weightedMatrix, cellDerivative, rectMatrix_mul_apply,
      rectMatrix_mul_apply, add_comm] at h
    refine h.trans ?_
    simp [Finsupp.single_apply, Matrix.one_apply]
  refine ⟨(↑hv.unit⁻¹ : A) • rectCount S b, fun x => ?_⟩
  have h := LinearMap.congr_fun key x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, map_smul,
    LinearMap.id_apply] at h ⊢
  rw [← smul_add, h, smul_smul, IsUnit.val_inv_mul, one_smul]

/-- **A winged grid with a part whose ends are all in one wing**, two or more, has a contracting
homotopy. -/
theorem IsWinged.exists_contractingHomotopy {N : ℕ} {d : Fin (N + 1) × Fin (N + 1) → ℕ}
    (hd : IsWinged d) (w : Fin (N + 1) × Fin (N + 1) → A) (S : SignAssignment (N + 1))
    (hu : ∀ p, d p = 0 → IsUnit (w p)) (hw0 : w (0, Fin.last N) = 0)
    (hends : ∃ T, IsWingPart d T ∧
      (2 ≤ colEnds d T ∧ rowEnds d T = 0 ∨ colEnds d T = 0 ∧ 2 ≤ rowEnds d T)) :
    ∃ h : (Equiv.Perm (Fin (N + 1)) →₀ A) →ₗ[A] (Equiv.Perm (Fin (N + 1)) →₀ A),
      ∀ v, weightedBoundary S w (h v) + h (weightedBoundary S w v) = v := by
  induction N with
  | zero =>
    obtain ⟨T, hT, hcases⟩ := hends
    have hT0 : ∀ p, T.indicator d p = 0 := fun p =>
      Set.indicator_of_notMem (fun hp => hT.ne_corner p hp
        (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim (α := Fin 1) _ _))) _
    simp [colEnds, rowEnds, hT0] at hcases
  | succ n ih =>
    revert w S hends
    refine IsWinged.induction_on (P := fun d => ∀ w S, (∀ p, d p = 0 → IsUnit (w p)) →
      w (0, Fin.last (n + 1)) = 0 →
      (∃ T, IsWingPart d T ∧
        (2 ≤ colEnds d T ∧ rowEnds d T = 0 ∨ colEnds d T = 0 ∧ 2 ≤ rowEnds d T)) →
      ∃ h : (Equiv.Perm (Fin (n + 1 + 1)) →₀ A) →ₗ[A] (Equiv.Perm (Fin (n + 1 + 1)) →₀ A),
        ∀ v, weightedBoundary S w (h v) + h (weightedBoundary S w v) = v) ?_ ?_ ?_ hd
    · intro d hd ⟨c, r, hrl, hr⟩ w S hu hw0 ⟨T, hT, hTE⟩
      by_cases hd0 : d (0, r) = 2
      · exact exists_contractingHomotopy_of_isUnit S (by omega)
          (hd.isUnit_potentialDerivative_double hu hw0 (v := (0, r))
            (fun e => hrl (congrArg Prod.snd e)) (Or.inl rfl) hd0)
      obtain ⟨j, up, rfl⟩ : ∃ (j : Fin (n + 1)) (up : Bool), r = blockRow j up :=
        ⟨⟨r, Fin.val_lt_last hrl⟩, false, rfl⟩
      obtain ⟨zi, hz⟩ : ∃ zi, zi * rowProd (c.succ, j.succ) w (blockRow j up) = 1 :=
        isUnit_iff_exists_inv'.1 (hd.isUnit_rowProd hrl hr hu)
      obtain ⟨S', e, -⟩ := exists_destabEquiv c j S w hz
      obtain ⟨δ, h1, h2⟩ := hT.exists_ends_pushCells hd hrl hr hd0
      exact e.exists_contractingHomotopy (LinearMap.exists_contractingHomotopy_pairExtend
        (ih (hd.deleteRowDegree hrl hr) _ S'
          (hd.isUnit_deletedWeight hrl hr hu (IsUnit.of_mul_eq_one _ hz))
          (deletedWeight_corner hrl hw0) ⟨_, hT.pushCells hd hrl hr, by omega⟩) _ _)
    · intro d hd x hx hd2 w S hu hw0 _
      exact exists_contractingHomotopy_of_isUnit S (by omega)
        (hd.isUnit_potentialDerivative_double hu hw0 (v := (x, Fin.last (n + 1)))
          (fun e => hx (congrArg Prod.fst e)) (Or.inr rfl) hd2)
    · intro d i j ra rb hd hi hij hab hia hjb _ hP w S hu hw0 ⟨T, hT, hTE⟩
      have hj : j ≠ 0 := fun e => by simp [e] at hij
      obtain ⟨h1, h2⟩ := ends_swapWeight (d := d) (S := T) hi hj
      have hU : IsUnit (hexWeight (Grid.swapWeight i j w) i j rb ra) := by
        refine isUnit_hexWeight hij hab.symm (fun ρ hρ => ?_) fun ρ hρ => ?_
        · simpa [Grid.swapWeight] using hu _ (hjb ρ hρ)
        · simpa [Grid.swapWeight] using hu _ (hia ρ hρ)
      have hih := hP (Grid.swapWeight i j w) S (fun p => hu _)
        (by simpa [Grid.swapWeight, Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm] using hw0)
        ⟨_, hT.swapWeight hi hj, by rwa [h1, h2]⟩
      simpa using (weightedBoundarySwapEquiv (T := S) hij hab.symm hU).exists_contractingHomotopy
        hih

end Grid
