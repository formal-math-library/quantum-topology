/-
The boundary formula on the cylinder over one slice.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Losses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularLevel

/-!
# The boundary formula on cylinders

Conditions on the monopoles on the cylinder over a slice give a matrix of numbers.  At the ends of a
family of dimension one a trajectory is lost, and so this matrix commutes with the differential of
the slice, up to a sign.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.smul_comp_add_smul_comp_eq_zero`.
-/

open scoped Manifold ContDiff
open Set Manifold Function Module MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot AdmissibleFloer

variable {D : SliceDatum} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
  {P : D.spinc.Family Λ} {C : Λ → (ℝ × D.Slice → PairSpace) → Φ}

/-- The numbers of monopoles on the cylinder with parameters in `U`. -/
def cylinderNumber (o : ∀ x, P.Signs (withLimits D.cylinder.toEnd x))
    (C : Λ → (ℝ × D.Slice → PairSpace) → Φ) (U : Set Λ) (s t : D.CriticalClass) : ℤ :=
  (P.problem C).number {z | z.2 ∈ withLimits D.cylinder.toEnd (limits s t) ∧ z.1 ∈ U}
    (o (limits s t)).sgn

section Losses

variable (d : ∀ k, (Sum.elim (fun _ : Unit => D) (fun _ : Unit => D)
  k).CriticalClass → ZMod 2) (n : D.CriticalClass → D.CriticalClass → ℤ)
  (m : (∀ k, (Sum.elim (fun _ : Unit => D) (fun _ : Unit => D) k).CriticalClass) → ℤ)
  (x y s : D.CriticalClass)

private theorem changeSign_eq (z k s) : D.cylinder.changeSign (fun _ => 0) d z k s = 1 := by
  simp [SpincBundle.Ends.changeSign]

private theorem update_inl {_ : DecidableEq (Unit ⊕ Unit)} :
    update (limits x y) (.inl ()) s = limits s y := funext fun k => by
  rcases k with k | k
  · exact update_self ..
  · exact update_of_ne (by simp) ..

private theorem update_inr {_ : DecidableEq (Unit ⊕ Unit)} :
    update (limits x y) (.inr ()) s = limits x s := funext fun k => by
  rcases k with k | k
  · exact update_of_ne (by simp) ..
  · exact update_self ..

variable [Fintype D.CriticalClass]

/-- Trajectories which are lost at the incoming end. -/
private theorem lossNumber_inl : D.cylinder.lossNumber (fun _ => 0) d
    (fun | .inl _ => n | .inr _ => n) m (limits x y) (.inl ()) = ∑ s, n x s * m (limits s y) := by
  refine (finsum_eq_sum_of_fintype (α := D.CriticalClass) _).trans
    (Finset.sum_congr rfl fun s _ => ?_)
  refine congrArg₂ (· * ·) ((congrArg₂ (· * ·) (changeSign_eq d _ _ _) (if_neg ?_)).trans
    (one_mul _)) (congrArg m (update_inl x y s))
  norm_num

/-- Trajectories which are lost at the outgoing end. -/
private theorem lossNumber_inr : D.cylinder.lossNumber (fun _ => 0) d
    (fun | .inl _ => n | .inr _ => n) m (limits x y) (.inr ()) = ∑ s, n s y * m (limits x s) := by
  refine (finsum_eq_sum_of_fintype (α := D.CriticalClass) _).trans
    (Finset.sum_congr rfl fun s _ => ?_)
  refine congrArg₂ (· * ·) ((congrArg₂ (· * ·) (changeSign_eq d _ _ _) (if_pos ?_)).trans
    (one_mul _)) (congrArg m (update_inr x y s))
  norm_num

end Losses

/-- **The boundary formula on the cylinder** commutes the numbers with the differential. -/
theorem smul_comp_add_smul_comp_eq_zero (hP : P.HasRegularEnds D.cylinder C)
    {o : ∀ x, P.Signs (withLimits D.cylinder.toEnd x)} (ho : ∀ x, (o x).IsInvariant) {φ : Λ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {c : ℝ} (hc : 0 < c) (hφc : IsCompact {l | φ l ≤ c})
    (h1 : ∀ x, (P.problem C).IsRegularTo
      {z | z.2 ∈ withLimits D.cylinder.toEnd x ∧ φ z.1 ≤ c} 1)
    (h0 : ∀ x, ∀ z ∈ (P.problem C).solutions {z | z.2 ∈ withLimits D.cylinder.toEnd x}, ∀ d ≤ 1,
      (P.problem C).HasDimension z d → φ z.1 ≠ 0)
    {d : ∀ k, (Sum.elim (fun _ : Unit => D) (fun _ : Unit => D) k).CriticalClass → ZMod 2}
    {n : D.CriticalClass → D.CriticalClass → ℤ} {s s' : ℤ}
    (hloss : ∀ x k, D.cylinder.HasLoss x (P.problem C) {l | φ l < 0} ((o x).sgn (Ψ := Φ × ℝ)) k
      ((if 0 < (Sum.elim (fun _ => -1) fun _ => 1 : Unit ⊕ Unit → ℝ) k then s' else s) *
        D.cylinder.lossNumber (fun _ => 0) d (fun | .inl _ => n | .inr _ => n)
        (fun y => (P.problem C).number {z | z.2 ∈ withLimits D.cylinder.toEnd y ∧ φ z.1 < 0}
          (o y).sgn) x k)) :
    s • mapOfMatrix (cylinderNumber o C {l | φ l < 0}) ∘ₗ mapOfMatrix n +
      s' • mapOfMatrix n ∘ₗ mapOfMatrix (cylinderNumber o C {l | φ l < 0}) = 0 := by
  have : Finite D.CriticalClass := (hP.isRegular (.inl ())).finite_criticalClass
  have := Fintype.ofFinite D.CriticalClass
  have hE : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by simp
  have h2 {x z d} (hz : z ∈ ((P.problem C).level (fun l _ => φ l) 0).solutions
      {z | z.2 ∈ withLimits D.cylinder.toEnd x}) (hd : d ≤ 0) :
      ¬((P.problem C).level (fun l _ => φ l) 0).HasDimension z d := fun h =>
    have h2 := Problem.mem_solutions_level.1 hz
    h0 x z h2.1 (d + 1) (by linarith) h.of_level h2.2
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  have h3 := (hP.number_level_add_sum_eq_zero hE hφ hc hφc h1 (fun x z hz L hL hF hi =>
    absurd ⟨L, hL, hF, rfl⟩ (h2 hz hi)) (limits x y) (ho _)).2 (hloss (limits x y))
  have h4 : ((P.problem C).level (fun l _ => φ l) 0).number
      {z | z.2 ∈ withLimits D.cylinder.toEnd (limits x y)}
      ((o (limits x y)).sgn (Ψ := Φ × ℝ)) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun c => if_neg fun hr => h2 c.out.2 le_rfl hr.hasDimension
  rw [h4, zero_add, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique] at h3
  have h5 := lossNumber_inl d n (fun y => (P.problem C).number
    {z | z.2 ∈ withLimits D.cylinder.toEnd y ∧ φ z.1 < 0} (o y).sgn) x y
  have h6 := lossNumber_inr d n (fun y => (P.problem C).number
    {z | z.2 ∈ withLimits D.cylinder.toEnd y ∧ φ z.1 < 0} (o y).sgn) x y
  have h7 : s * ∑ t, n x t * cylinderNumber o C {l | φ l < 0} t y +
      s' * ∑ t, n t y * cylinderNumber o C {l | φ l < 0} x t = 0 := by
    refine Eq.trans ?_ h3
    refine congrArg₂ (· + ·) (congrArg₂ (· * ·) (if_neg ?_).symm h5.symm)
      (congrArg₂ (· * ·) (if_pos ?_).symm h6.symm)
    all_goals norm_num
  rw [mapOfMatrix_comp, mapOfMatrix_comp]
  simpa [mapOfMatrix_single_apply, mul_comm (cylinderNumber ..)] using h7

end FurtherProofs.MonopoleKnot.SliceDatum
