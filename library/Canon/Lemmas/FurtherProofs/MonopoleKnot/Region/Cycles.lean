/-
The trajectories with a clock in a region form a cycle.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.ChainMaps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.RegularClock

/-!
# Cycles of trajectories with a clock

The trajectories of index one which satisfy a clock `h = 0` in a region `b < 0` are a part of those
which the differential counts.  Those of index two form curves.  A curve ends where a trajectory
breaks or leaves the region.  So if no trajectory leaves the region, the numbers of trajectories in
the region anticommute with the differential.

## Main result

* `FurtherProofs.MonopoleKnot.CountedDatum.IsClock.differential_comp_clockEntries`
-/

open scoped Manifold ContDiff
open Set Manifold Module MonopoleFloer
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

private theorem mapOfMatrix_eq_smul {α : Type*} [Finite α] {m n : α → α → ℤ} {c : ℤ}
    (h : ∀ a b, m a b = c * n a b) : mapOfMatrix m = c • mapOfMatrix n :=
  Finsupp.lhom_ext fun a r => Finsupp.ext fun b => by
    simp [mapOfMatrix_single_apply, h, mul_left_comm]

/-- **Trajectories in a region form cycles.**  The numbers of trajectories with the clock `h = 0` in
the region `b < 0` anticommute with the differential, where no trajectory of index two from `s` to
`t` satisfies the clock on the border of the region. -/
theorem CountedDatum.IsClock.differential_comp_clockEntries {N : CountedDatum}
    {h b : (ℝ × N.Slice → PairSpace) → ℝ} (hN : N.IsClock h b) {s t : N.CriticalClass}
    (hst : ∀ z, z ∉ ((N.family Unit).problem fun _ v => (h v, b v)).solutions
      (N.cylinder.ofDimension ((N.family Unit).problem fun _ v => (h v, b v))
        (SliceDatum.limits s t) 0)) :
    let f := mapOfMatrix (N.clockEntries h b)
    (N.differential ∘ₗ f + f ∘ₗ N.differential) (.single s 1) t = 0 := by
  -- The values of `b` in the region are those at which `φ` is negative.
  obtain ⟨r, hrb⟩ := hN.exists_lt
  obtain ⟨φ, hφ, hφc, hφr⟩ := exists_border r
  have hφ0 (v) : φ ((), b v) = 0 → b v = 0 := (hφr _ (hrb v)).2
  have hU := hN.isRegularOver hφ.continuous hφc hφ0
  -- The trajectories with the value of `b` as a parameter.
  let P := (N.family (Unit × ℝ)).problem fun l v => (h v, b v - l.2)
  have hP := hU.hasRegularEnds
  have hr (x) : P.IsRegularTo {z | z.2 ∈ withLimits N.cylinder.toEnd x} 1 :=
    (hN.isRegularTo x).withValue hN.isCondition_region fun z hz => hz
  have h2 {z} (hz : P.IsSolution z) (h2 : φ z.1 = 0) : b z.2 = 0 := by
    have h3 : b z.2 = z.1.2 := sub_eq_zero.1 (congrArg Prod.snd hz.condition_eq_zero)
    exact hφ0 _ (h3 ▸ h2)
  -- Those of dimension one from `s` to `t` stay in the region.
  let x : ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => N.toSliceDatum) (fun _ => N.toSliceDatum)
    k).CriticalClass := SliceDatum.limits s t
  have hx {z d} (hz : z ∈ (P.level (fun l _ => φ l) 0).solutions
      {z | z.2 ∈ withLimits N.cylinder.toEnd x}) (hd : d ≤ 0) :
      ¬(P.level (fun l _ => φ l) 0).HasDimension z d := fun h3 => by
    obtain ⟨h4, h5⟩ := Problem.mem_solutions_level.1 hz
    exact hst _ (hN.mem_solutions_of_eq_zero h4.1 h4.2 (h2 h4.1 h5) (by linarith) h3.of_level).2
  have ho := N.isCoherent_normalSigns.withParameter
  have h3 := SpincBundle.Ends.number_level_add_sum_eq_zero (by simp) hP.toHasRegularSlices hφ
    one_pos (hP.breaksAtMostOnce hφc (fun x => (hr x).mono fun z hz => hz.1) x) (ho.isInvariant x)
      (fun U hU => hP.hasSecondSlices x 1 hU) ((hr x).mono fun z hz => hz.1) (fun k s z hz h3 => ?_)
        (fun z hz L hL hF hi => absurd ⟨L, hL, hF, rfl⟩ (hx hz hi)) fun k =>
          N.isCount_normalSigns.hasLoss N.integralRigid_self N.isCoherent_normalSigns.isInvariant ho
            hU x k
  · have h4 : (P.level (fun l _ => φ l) 0).number {z | z.2 ∈ withLimits N.cylinder.toEnd x}
        ((N.normalSigns.signs.withParameter x).sgn (Ψ := (ℝ × ℝ) × ℝ)) = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun c => if_neg fun hr =>
        hx c.out.2 le_rfl hr.hasDimension
    rw [h4, zero_add, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique] at h3
    -- The lost trajectories are counted by the differential.
    let m (x) : ℤ := P.number {z | z.2 ∈ withLimits N.cylinder.toEnd x ∧ z.1 ∈ {l | φ l < 0}}
      (N.normalSigns.signs.withParameter x).sgn
    let n (a b : N.CriticalClass) : ℤ := integralRigid N.orientation a b
    have h5 : N.cylinder.lossNumber (fun _ => 0) (fun | .inl _ => N.parity | .inr _ => N.parity)
        (fun | .inl _ => n | .inr _ => n) m x (.inl ()) =
      (mapOfMatrix (fun a b => m (SliceDatum.limits a b)) ∘ₗ N.differential) (.single s 1) t :=
        SpincBundle.Continuation.lossNumber_inl (W := N.cylinder) (N := N) (N' := N) _ m s t
    have h6 : N.cylinder.lossNumber (fun _ => 0) (fun | .inl _ => N.parity | .inr _ => N.parity)
        (fun | .inl _ => n | .inr _ => n) m x (.inr ()) =
      (N.differential ∘ₗ mapOfMatrix (fun a b => m (SliceDatum.limits a b))) (.single s 1) t :=
        SpincBundle.Continuation.lossNumber_inr (W := N.cylinder) (N := N) (N' := N) _ m s t
    have := N.isRegular.finite_criticalClass
    rw [mapOfMatrix_eq_smul (hN.number_eq fun v => (hφr _ (hrb v)).1)] at h5 h6
    have h7 := (congrArg₂ (· + ·) (congrArg (_ * ·) h5) (congrArg (_ * ·) h6)).symm.trans h3
    have h8 : lastSign Unit * lastSign ℝ ≠ 0 := by
      rcases lastSign_eq Unit with h | h <;> rcases lastSign_eq ℝ with h' | h' <;> simp [h, h']
    have h9 : productSign (ℝ × ℝ) ℝ ≠ 0 := left_ne_zero_of_mul_eq_one productSign_mul_self
    rw [if_neg (by norm_num), if_pos (by norm_num)] at h7
    simp only [finrank_prod, finrank_self, finrank_zero_of_subsingleton, LinearMap.smul_comp,
      LinearMap.comp_smul, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul] at h7
    refine (mul_eq_zero.1 (Eq.trans ?_ h7)).resolve_left (mul_ne_zero h9 (neg_ne_zero.2 h8))
    simp only [LinearMap.add_apply, Finsupp.add_apply]
    ring
  · have h4 := (hN.mem_solutions_of_eq_zero hz.1 hz.2.1 (h2 hz.1 h3) zero_le_one hz.2.2).1
    norm_num at h4

end FurtherProofs.MonopoleKnot
