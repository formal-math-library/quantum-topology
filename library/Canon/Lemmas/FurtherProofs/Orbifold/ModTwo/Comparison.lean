/-
Numbers of solutions modulo two for families of data over an orbifold which are homotopic.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.RegularPaths
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Boundary
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Number

/-!
# Comparison of data modulo two

Two regular data on a four-orbifold with ends, each a metric and a perturbation, are joined by a
regular path.  The difference of their numbers of solutions modulo two is the boundary of the number
of solutions on the path.  So the number of solutions for one datum is a cycle, and up to homotopy
it does not depend on the datum.

## Main results

* `FurtherProofs.Orbifold.ModTwoSlice.boundary_parity_eq_zero`: the numbers are a cycle.
* `FurtherProofs.Orbifold.ModTwoSlice.exists_parity_add_eq`: **two data are homotopic**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Metric Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

variable [T2Space M]

/-- The number modulo two over the two sides of a homotopy `R` between `P 1` and `P (-1)`. -/
private theorem parity_level_eq_add {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {R : Family F (Λ × ℝ)} {P : ℤˣ → Family F Λ}
    (hRP : ∀ i l, ∀ᶠ m in 𝓝 (l, ((i : ℤ) : ℝ)), R.AgreesAt m (P i) m.1) {h : Λ → ℝ}
    {X : Set (M → FormSpace)}
    (hh : ∀ z ∈ (R.problem fun _ _ => ()).solutions {z | z.2 ∈ X}, ∀ d ≤ 1,
      (R.problem fun _ _ => ()).HasDimension z d → h =ᶠ[𝓝 z.1.1] 0)
    (hf : Finite (Quotient (((R.problem fun _ _ => ()).level (fun p _ => h p.1 + p.2 ^ 2 - 1)
      0).setoid {z | z.2 ∈ X ∧ (R.problem fun _ _ => ()).HasDimension z 1}))) :
    ((R.problem fun _ _ => ()).level (fun p _ => h p.1 + p.2 ^ 2 - 1) 0).parity {z | z.2 ∈ X} =
      ((P 1).problem fun _ _ => ()).parity {z | z.2 ∈ X} +
        ((P (-1)).problem fun _ _ => ()).parity {z | z.2 ∈ X} := by
  set R' := (R.problem fun _ _ => ()).level (fun p _ => h p.1 + p.2 ^ 2 - 1) 0
  let P' (i : ℤˣ) : Problem F.theory Λ Unit := (P i).problem fun _ _ => ()
  let K' := {z : Λ × (M → FormSpace) | z.2 ∈ X}
  have h1 (i : ℤˣ) (l : Λ) :
      (R.problem fun _ _ => ()).AgreesNear ((P' i).comp Prod.fst) (l, ((i : ℤ) : ℝ)) :=
    (hRP i l).mono fun m hm => ⟨hm.1, hm.2, rfl⟩
  have h2 {i : ℤˣ} {z : Λ × (M → FormSpace)} (hz : z ∈ (P' i).solutions K')
      (hr : (P' i).IsRegular z) : ((z.1, ((i : ℤ) : ℝ)), z.2) ∈
        R'.solutions {z | z.2 ∈ X ∧ (R.problem fun _ _ => ()).HasDimension z 1} := by
    have h2 := (h1 i z.1).isSolution_iff.2 hz.1
    have h3 := (h1 i z.1).hasDimension_iff.2 hr.hasDimension
    refine Problem.mem_solutions_level.2 ⟨⟨h2, hz.2, h3⟩, ?_⟩
    simp only
    rw [(hh _ ⟨h2, hz.2⟩ 1 le_rfl h3).self_of_nhds, Pi.zero_apply, zero_add]
    rcases Int.units_eq_one_or i with rfl | rfl <;> norm_num
  have h3 (i : ℤˣ) : (P' i).IsCounted K' fun _ => (i : ℤ) := by
    refine Problem.isCounted_of_finite (fun z hz w hw h4 h5 hr =>
      ⟨(P i).isRegular_of_isGaugeEquivalent (F.theory.isCondition_of_contDiff contDiff_const) hz.1
        hw.1 h4 h5 hr, rfl⟩) ?_
    refine .of_injective (fun c => (⟦⟨_, h2 c.1.out.2 c.2⟩⟧ : Quotient (R'.setoid _)))
      fun c c' hc => Subtype.ext ?_
    obtain ⟨h4, h5⟩ := Quotient.exact (s := R'.setoid _) hc
    rw [← c.1.out_eq, ← c'.1.out_eq]
    exact Quotient.sound (s := (P' i).setoid K') ⟨(Prod.ext_iff.1 h4).1, h5⟩
  have h4 := Problem.number_level_eq_sum h1 hh (σ := fun i _ _ => (i : ℤ)) h3 (sgn := 1) (s := 1)
    fun i z hz L hL hLi => by
      rw [one_mul, ← Units.val_mul, Int.units_mul_self]
      rfl
  have h5 (i : ℤˣ) : (((i : ℤ) * (P' i).number K' fun _ _ => (i : ℤ) : ℤ) : ZMod 2) =
      (P' i).parity K' := by
    refine congrArg Int.cast ?_
    rw [Problem.number, Problem.count, ← smul_eq_mul, smul_finsum]
    refine finsum_congr fun c => ?_
    split_ifs
    · rw [smul_eq_mul, ← Units.val_mul, Int.units_mul_self]
      rfl
    · exact smul_zero _
  rw [Problem.parity, h4, one_mul, UnitsInt.univ, Finset.sum_pair (by decide), Int.cast_add, h5, h5]

namespace ModTwoSlice

variable {κ : Type*} [Fintype κ] {N : κ → ModTwoSlice} {ε : κ → ℝ}
  {W : F.Ends (fun k => (N k).datum) ε} [SigmaCompactSpace M] {ν : ℕ} (hM : HasIndexStep ν I M)
  (hν : 1 < ν) (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
include hM hν hW

/-- **The boundary of a homotopy** `R` between the families `P 1` and `P (-1)`. -/
theorem parity_add_eq_of_homotopy {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {R : Family F (Λ × ℝ)} (hR : R.IsCylindrical W)
    {P : ℤˣ → Family F Λ} (hRP : ∀ i l, ∀ᶠ m in 𝓝 (l, ((i : ℤ) : ℝ)), R.AgreesAt m (P i) m.1)
    (hRr : ∀ x, (R.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 1) {ρ : ℝ}
    (hρ : 0 < ρ)
    (hd : ∀ x, ∀ z ∈ (R.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x}, ∀ d ≤ 1,
      (R.problem fun _ _ => ()).HasDimension z d → ‖z.1.1‖ < ρ)
    (hd0 : ∀ x, ∀ z ∈ (R.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x},
      (R.problem fun _ _ => ()).HasDimension z 0 → |z.1.2| < 1) (x : ∀ k, (N k).Generator) :
    ((P 1).problem fun _ _ => ()).parity {z | z.2 ∈ W.withLimits x} +
        ((P (-1)).problem fun _ _ => ()).parity {z | z.2 ∈ W.withLimits x} =
      EndFunction.boundary ε
        (fun y => (R.problem fun _ _ => ()).parity {z | z.2 ∈ W.withLimits y}) x := by
  let f : ContDiffBump (0 : Λ) := ⟨ρ, ρ + 1, hρ, by linarith⟩
  let g (l : Λ) : ℝ := 2 * (1 - f l)
  have h3 (x) : ∀ z ∈ (R.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x}, ∀ d ≤ 1,
      (R.problem fun _ _ => ()).HasDimension z d → g =ᶠ[𝓝 z.1.1] 0 := by
    intro z hz d hd1 hzd
    have h4 := hd x z hz d hd1 hzd
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const h4] with l hl
    have h4 : f l = 1 := f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hl.le)
    simp [g, h4]
  have h4 : ContDiff ℝ ∞ fun z : Λ × ℝ => g z.1 + z.2 ^ 2 - 1 := by
    have h4 : ContDiff ℝ ∞ fun z : Λ × ℝ => f z.1 := f.contDiff.comp contDiff_fst
    exact ((contDiff_const.mul (contDiff_const.sub h4)).add (contDiff_snd.pow 2)).sub contDiff_const
  have h5 : IsCompact {z : Λ × ℝ | g z.1 + z.2 ^ 2 - 1 ≤ 1 / 2} := by
    refine ((isCompact_closedBall (0 : Λ) (ρ + 1)).prod (isCompact_closedBall (0 : ℝ)
      2)).of_isClosed_subset (isClosed_le h4.continuous continuous_const) fun z hz => ?_
    have hz : 2 * (1 - f z.1) + z.2 ^ 2 - 1 ≤ 1 / 2 := hz
    refine ⟨?_, mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq (by
      linarith [f.le_one (x := z.1)]) zero_le_two)⟩
    by_contra hc
    rw [f.zero_of_le_dist (not_le.1 hc).le] at hz
    nlinarith
  have h6 (i : ℤˣ) (l : Λ) : (R.problem fun _ _ => ()).AgreesNear
      (((P i).problem fun _ _ => ()).comp Prod.fst) (l, ((i : ℤ) : ℝ)) :=
    (hRP i l).mono fun m hm => ⟨hm.1, hm.2, rfl⟩
  have h7 (i : ℤˣ) (x) : ((P i).problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0 :=
    fun z hz => (h6 i z.1).isRegularTo_iff (k := 0) (A := z.2).1
      ((hRr x).mono (singleton_subset_iff.2 hz.2)) z ⟨hz.1, rfl⟩
  obtain ⟨h7, h8⟩ := parity_level_eq hR hM hν hW h4 one_half_pos h5
    (fun x => (hRr x).mono fun z hz => hz.1) (fun x => Problem.isRegularTo_level
      (P := fun i => (P i).problem fun _ _ => ()) h6 (h3 x) fun i => h7 i x) x
  refine (parity_level_eq_add hRP (h3 x) h7).symm.trans (h8.trans (congrArg
    (fun c => EndFunction.boundary ε c x) (funext fun y => R.parity_congr
      (F.theory.isCondition_of_contDiff contDiff_const) fun z hz h9 => ⟨fun h => h.1, fun h =>
        ⟨h, ?_⟩⟩)))
  have h10 : g z.1.1 = 0 := (h3 _ z ⟨hz, h⟩ 0 zero_le_one h9).self_of_nhds
  have h11 := (sq_lt_one_iff_abs_lt_one z.1.2).2 (hd0 _ z ⟨hz, h⟩ h9)
  show g z.1.1 + z.1.2 ^ 2 - 1 < 0
  linarith

/-- **Two regular data are homotopic**: the difference of their numbers of solutions is the boundary
of the number of solutions on a path. -/
theorem exists_parity_add_eq {Q : Perturbation F}
    {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))} (h : W.IsAmple Q 𝒟)
    {p q : Family F Unit} (hp : p.IsRegularIn W Q 𝒟 0) (hq : q.IsRegularIn W Q 𝒟 0) :
    ∃ R : Family F (Unit × ℝ), R.IsIn W Q 𝒟 ∧ ∀ x : ∀ k, (N k).Generator,
      (q.problem fun _ _ => ()).parity {z | z.2 ∈ W.withLimits x} +
          (p.problem fun _ _ => ()).parity {z | z.2 ∈ W.withLimits x} =
        EndFunction.boundary ε
          (fun y => (R.problem fun _ _ => ()).parity {z | z.2 ∈ W.withLimits y}) x := by
  obtain ⟨R, hR, h1⟩ := h.exists_isPathTo hp hq
  obtain ⟨P, rfl, rfl⟩ : ∃ P : ℤˣ → Family F Unit, P (-1) = p ∧ P 1 = q :=
    ⟨fun i => if i = 1 then q else p, if_neg (by decide), if_pos rfl⟩
  refine ⟨R, hR.toIsIn, parity_add_eq_of_homotopy hM hν hW hR.toIsCylindrical h1.eventually_agreesAt
    hR.isRegularTo one_pos (fun x z hz d hd hzd => ?_)
      fun x z hz h0 => h1.abs_lt_one (hR.isRegularTo x) hz h0⟩
  rw [Subsingleton.elim z.1.1 0, norm_zero]
  exact one_pos

/-- **The numbers of solutions for one datum are a cycle.** -/
theorem boundary_parity_eq_zero {P : Family F Unit} (hP : P.IsCylindrical W)
    (hr : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 1) :
    EndFunction.boundary (N := N) ε
      (fun x => (P.problem fun _ _ => ()).parity {z | z.2 ∈ W.withLimits x}) = 0 := by
  funext x
  have h1 (x) : IsEmpty (((P.problem fun _ _ => ()).level (fun _ _ => (-1 : ℝ)) 0).solutions
      {z | z.2 ∈ W.withLimits x}) :=
    ⟨fun z => absurd (Problem.mem_solutions_level.1 z.2).2 (by norm_num)⟩
  have h2 := (parity_level_eq hP hM hν hW (φ := fun _ => -1) (c := 1) contDiff_const one_pos
    (toFinite _).isCompact (fun x => (hr x).mono fun z hz => hz.1)
    (fun x z hz => ((h1 x).false ⟨z, hz⟩).elim) x).2
  have h3 : ((P.problem fun _ _ => ()).level (fun _ _ => (-1 : ℝ)) 0).parity
      {z | z.2 ∈ W.withLimits x} = 0 := by
    have := h1 x
    exact (congrArg Int.cast (finsum_of_isEmpty _)).trans Int.cast_zero
  simpa using h2.symm.trans h3

end ModTwoSlice

end FurtherProofs.Orbifold
