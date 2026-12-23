/-
The square of the differential in the complex of a regular slice is zero.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.EndLosses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.OneSlice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CylinderParameter
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Clocks
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Winding.Flow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Winding.Number
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Winding.Regular

/-!
# The square of the differential

On each trajectory of index one a suitable winding function takes integral values once, if the signs
are counted.  So the map which these values cut out is the differential, up to a sign.  As it
anticommutes with the differential, the square of the differential is zero.

## Main results

* `FurtherProofs.MonopoleKnot.FramedSlice.FloerData.mapOfMatrix_count_comp_self`: one slice.
* `FurtherProofs.MonopoleKnot.Bordism.boundary_comp_boundary`: a family of slices.
-/

open scoped Manifold ContDiff
open Set Manifold Module MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot AdmissibleFloer

namespace SliceDatum

variable {D : SliceDatum}

/-- The square of a matrix is zero if it is a multiple of the matrix which conditions cut out. -/
private theorem mapOfMatrix_comp_self_of_number_eq (hD : D.IsRegular)
    {C : Unit × ℝ → (ℝ × D.Slice → PairSpace) → ℝ × ℝ} (hC : D.spinc.theory.IsCondition C)
    {o : ∀ x, (D.family (Unit × ℝ)).Signs (withLimits D.cylinder.toEnd x)}
    (ho : ∀ x, (o x).IsInvariant)
    (hr : ∀ x, ((D.family (Unit × ℝ)).problem C).IsRegularTo
      {u | u.2 ∈ withLimits D.cylinder.toEnd x ∧ -2 < u.1.2} 1)
    (h0 : ∀ x, ∀ u ∈ ((D.family (Unit × ℝ)).problem C).solutions
      {u | u.2 ∈ withLimits D.cylinder.toEnd x}, ∀ d,
        ((D.family (Unit × ℝ)).problem C).HasDimension u d → -2 < u.1.2 → u.1.2 = 0)
    {n : D.CriticalClass → D.CriticalClass → ℤ} {c : ℤ} (hc : c ≠ 0)
    (hn : ∀ s t, cylinderNumber o C {l | l.2 ^ 2 - 1 < 0} s t = c * n s t)
    {δ : ∀ k, (Sum.elim (fun _ : Unit => D) (fun _ : Unit => D) k).CriticalClass → ZMod 2}
    {s s' : ℤ} (hs : s ≠ 0) (hs' : s' = s)
    (hloss : ∀ x k, D.cylinder.HasLoss x ((D.family (Unit × ℝ)).problem C)
      {l | l.2 ^ 2 - 1 < 0} ((o x).sgn (Ψ := (ℝ × ℝ) × ℝ)) k
        ((if 0 < (Sum.elim (fun _ => -1) fun _ => 1 : Unit ⊕ Unit → ℝ) k then s' else s) *
          D.cylinder.lossNumber (fun _ => 0) δ (fun | .inl _ => n | .inr _ => n)
            (fun y => ((D.family (Unit × ℝ)).problem C).number
              {z | z.2 ∈ withLimits D.cylinder.toEnd y ∧ z.1.2 ^ 2 - 1 < 0} (o y).sgn) x k)) :
    mapOfMatrix n ∘ₗ mapOfMatrix n = 0 := by
  have : Finite D.CriticalClass := hD.finite_criticalClass
  have h2 {l : Unit × ℝ} (hl : l.2 ^ 2 - 1 ≤ 1) : l.2 ∈ Icc (-(3 / 2) : ℝ) (3 / 2) :=
    abs_le.1 (abs_le_of_sq_le_sq (by linarith) (by norm_num))
  have h3 : IsCompact {l : Unit × ℝ | l.2 ^ 2 - 1 ≤ 1} :=
    (isCompact_univ.prod isCompact_Icc).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun l hl => ⟨trivial, h2 hl⟩
  have h1 := smul_comp_add_smul_comp_eq_zero (hD.hasRegularEnds_family hC) ho
    (φ := fun l => l.2 ^ 2 - 1) (c := 1) (by fun_prop) one_pos h3
      (fun x => (hr x).mono fun u hu => ⟨hu.1, by linarith [(h2 hu.2).1]⟩)
        (fun x z hz d _ hd h4 => ?_) hloss
  · have h5 : mapOfMatrix (cylinderNumber o C {l | l.2 ^ 2 - 1 < 0}) = c • mapOfMatrix n :=
      Finsupp.lhom_ext fun x r => Finsupp.ext fun y => by
        rw [LinearMap.smul_apply, Finsupp.smul_apply, mapOfMatrix_single_apply,
          mapOfMatrix_single_apply, hn, smul_eq_mul, mul_left_comm]
    rw [hs', h5, LinearMap.smul_comp, LinearMap.comp_smul, ← two_nsmul] at h1
    exact (smul_eq_zero.1 ((smul_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left
      two_ne_zero)).resolve_left hs)).resolve_left hc
  · have h5 := h0 x z hz d hd (by nlinarith)
    rw [h5] at h4
    norm_num at h4

/-- A winding function whose values at monopoles differ by the flow and are no integers, and for
which the trajectories with integral values at time zero are regular. -/
private theorem IsRegular.exists_isWinding_isRegularTo (hD : D.IsRegular) : ∃ f, D.IsWinding f ∧
    (∀ {x y : MonopoleFloer.Field D.Slice},
      D.IsGenerator x → D.IsGenerator y → f y = f x + D.flow x y) ∧
    (∀ {x : MonopoleFloer.Field D.Slice}, D.IsGenerator x → ∀ m : ℤ, f x ≠ m) ∧
    ∀ s, ((D.family (Unit × ℝ)).problem (windingCondition f)).IsRegularTo
      {u | u.2 ∈ withLimits D.cylinder.toEnd s ∧ -2 < u.1.2} 1 := by
  have := hD.finite_criticalClass
  obtain ⟨f, hf, h⟩ := hD.exists_isWinding_eq_add_flow
  choose y hy using fun s : D.CriticalClass => s.exists_isRepresentedBy
  obtain ⟨θ, hθ, hr⟩ := hf.exists_isRegularTo hD
    (countable_range fun p : D.CriticalClass × ℤ => f (y p.1) + p.2)
  refine ⟨_, hf.sub_const θ, fun {x x'} hx hx' => ?_, fun {x} hx m hm => hθ ?_, hr⟩
  · rw [h hx hx']
    ring
  · obtain ⟨s, hs⟩ := hx.exists_isRepresentedBy
    refine ⟨(s, D.flow (y s) x - m), ?_⟩
    rw [h (hy s).isGenerator hx] at hm
    push_cast
    linarith

/-- **The square of the differential** of a regular slice is zero. -/
theorem IsRegular.mapOfMatrix_comp_self (hD : D.IsRegular) {d : D.OrientationData}
    {o : D.Signs} (ho : D.HasOfficialSigns d o) {n : D.CriticalClass → D.CriticalClass → ℤ}
    (hnd : ∀ s t, n s t = integralRigid d s t) (hn : D.IsCount o n) (hn₀ : ∀ s, n s s = 0)
    {δ : D.CriticalClass → ZMod 2} (hc : IsCoherent δ o) : mapOfMatrix n ∘ₗ mapOfMatrix n = 0 := by
  obtain ⟨f, hf, hfl, hf0, hr⟩ := hD.exists_isWinding_isRegularTo
  have h0 (x) (u) (hu : u ∈ ((D.family (Unit × ℝ)).problem (windingCondition f)).solutions
      {u | u.2 ∈ withLimits D.cylinder.toEnd x}) (e : ℤ)
      (he : ((D.family (Unit × ℝ)).problem (windingCondition f)).HasDimension u e)
      (hl : -2 < u.1.2) : u.1 = ((), 0) := by
    obtain ⟨a, b, z, ha, hb, hz, huz⟩ := hD.exists_isFlowLine_of_mem_withLimits hu.1 hu.2
    exact (hf.eq_zero hu.1 hl he (hD.isNondegenerate ha.1) (hD.isNondegenerate hb.1) hz huz).1
  have hU : closure {l : Unit × ℝ | l.2 ^ 2 - 1 < 0} ⊆ {l | l.2 ∈ Icc (-1) 1} :=
    closure_minimal (fun l hl => abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (sub_neg.1 hl).le))
      (isClosed_Icc.preimage continuous_snd)
  have h1 : (D.family (Unit × ℝ)).IsRegularOver D.cylinder (windingCondition f)
      {l | l.2 ^ 2 - 1 < 0} 1 := by
    have ho : IsOpen {l : Unit × ℝ | l.2 ^ 2 - 1 < 0} := isOpen_lt (by fun_prop) continuous_const
    refine ⟨hD.hasRegularEnds_family hf.isCondition, ho, (isCompact_univ.prod
      isCompact_Icc).of_isClosed_subset isClosed_closure fun l hl => ⟨trivial, hU hl⟩,
        fun x => (hr x).mono fun u hu => ⟨hu.1, by linarith [(hU hu.2).1]⟩, fun x u hu hl => ?_⟩
    have h2 := h0 x u ⟨hu.1, hu.2.1⟩ 0 hu.2.2 (by linarith [(hU (frontier_subset_closure hl)).1])
    refine hl.2 (ho.interior_eq.superset ?_)
    rw [h2]
    norm_num
  have h2 : -(lastSign Unit * lastSign ℝ) ≠ 0 := by
    rcases lastSign_eq Unit with h | h <;> rcases lastSign_eq ℝ with h' | h' <;> simp [h, h']
  have h3 : -(-1) ^ finrank ℝ (Unit × ℝ) * productSign (ℝ × ℝ) ℝ ≠ 0 :=
    mul_ne_zero (by simp) (left_ne_zero_of_mul_eq_one productSign_mul_self)
  exact mapOfMatrix_comp_self_of_number_eq hD hf.isCondition hc.withParameter.isInvariant hr
    (fun x u hu e he hl => congrArg Prod.snd (h0 x u hu e he hl)) h2 (fun a b => hnd a b ▸
      hf.number_eq hD hfl hf0 (fun u hu L hL hF hi => hr _ u hu L hL hF (hi.trans zero_le_one)) ho
        (hc.withParameter.isInvariant _) (by norm_num)
          fun l hl => by linarith [(hU (subset_closure hl)).1]) h3
            (by simp [finrank_zero_of_subsingleton (M := Unit)])
              (hn.hasLoss hn₀ hc.isInvariant hc.withParameter h1)

end SliceDatum

/-- **The square of the differential** of one slice is zero. -/
theorem FramedSlice.FloerData.mapOfMatrix_count_comp_self {Y : FramedSlice} (N : Y.FloerData)
    {o : N.toSliceDatum.Signs} (ho : N.toSliceDatum.HasOfficialSigns N.orientation o)
    (hc : SliceDatum.IsCoherent N.parity o) : mapOfMatrix N.count ∘ₗ mapOfMatrix N.count = 0 :=
  N.isRegular.mapOfMatrix_comp_self ho (fun _ _ => rfl) (N.isOfficial ho hc).toIsCount
    (fun s => by_contra fun h => absurd (parity_of_count_ne_zero (N := N) h) (by simp)) hc

/-- **The square of the differential** of a family of slices is zero. -/
theorem Bordism.boundary_comp_boundary {m : ℕ} {Y : Fin m → FramedSlice}
    (N : ∀ i, (Y i).FloerData) (h : ∀ i, ∃ o : (N i).toSliceDatum.Signs,
      (N i).toSliceDatum.HasOfficialSigns (N i).orientation o ∧
        SliceDatum.IsCoherent (N i).parity o) : boundary N ∘ₗ boundary N = 0 :=
  have (i : Fin m) := (N i).isRegular.finite_criticalClass
  mapOfMatrix_familyCount_comp_self (fun i => (h i).elim fun _ h =>
    (N i).mapOfMatrix_count_comp_self h.1 h.2) fun _ _ _ =>
      FramedSlice.FloerData.parity_of_count_ne_zero

end FurtherProofs.MonopoleKnot
