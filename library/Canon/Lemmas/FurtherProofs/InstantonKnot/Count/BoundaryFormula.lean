/-
The boundary formula for families of solutions of dimension one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Boundary
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.LevelDimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Regular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Subset
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Boundary
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Convergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Dimension

/-!
# The boundary formula

The solutions of dimension one whose parameters satisfy `φ ≤ 0` form a curve.  Its boundary consists
of the solutions with `φ = 0` and of those which lose a trajectory at an end.  So the numbers of
these solutions add up to zero.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasLoss`: the number of the solutions which
  lose a trajectory at an end.

## Main results

* `FurtherProofs.InstantonKnot.Family.Signs.IsInvariant.number_level_congr`: the numbers on two
  levels.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.number_level_add_sum_eq_zero`: **the boundary
  formula**.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter Function Module
open FurtherProofs.PropertyP (FormSpace Invariance.IsRegular)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Family F Λ}
  {C : Λ → (M → FormSpace) → Φ}

/-- **The numbers of solutions on two levels agree** if the levels have the same regular solutions
with the same signs. -/
theorem Family.Signs.IsInvariant.number_level_congr [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ]
    {S : Set (M → FormSpace)} {o : P.Signs S} (ho : o.IsInvariant) (hC : F.theory.IsCondition C)
    {u u' : Λ → (M → FormSpace) → ℝ} (hu : F.theory.IsCondition u) (hu' : F.theory.IsCondition u')
    {a a' : ℝ} {K K' : Set (Λ × (M → FormSpace))} (hK : ∀ z ∈ K, z.2 ∈ S) (hK' : ∀ z ∈ K', z.2 ∈ S)
    (h : ∀ z ∈ ((P.problem C).level u a).solutions K, ((P.problem C).level u a).IsRegular z →
      z ∈ ((P.problem C).level u' a').solutions K' ∧ ((P.problem C).level u' a').IsRegular z ∧
        o.sgn (Ψ := Φ × ℝ) z (((P.problem C).level u' a').linearization z) =
          o.sgn (Ψ := Φ × ℝ) z (((P.problem C).level u a).linearization z))
    (h' : ∀ z ∈ ((P.problem C).level u' a').solutions K', ((P.problem C).level u' a').IsRegular z →
      z ∈ ((P.problem C).level u a).solutions K ∧ ((P.problem C).level u a).IsRegular z) :
    ((P.problem C).level u a).number K (o.sgn (Ψ := Φ × ℝ)) =
      ((P.problem C).level u' a').number K' (o.sgn (Ψ := Φ × ℝ)) := by
  have hCu {u : Λ → (M → FormSpace) → ℝ} (hu : F.theory.IsCondition u) (a : ℝ) :
      F.theory.IsCondition fun l A => (C l A, u l A - a) :=
    hC.prodMk (hu.comp (f := fun y => y.2 - a) (by fun_prop))
  refine Problem.count_congr (fun z hz w hw h1 h2 hr => ?_) (fun z hz w hw h1 h2 hr => ?_)
    (fun z hz hr => ?_) fun w hw hr => ?_
  · exact ho.sgn_eq (hCu hu a) hz.1.isField hw.1.isField (hK _ hz.2) (hK _ hw.2) h1 h2 hr
  · exact ho.sgn_eq (hCu hu' a') hz.1.isField hw.1.isField (hK' _ hz.2) (hK' _ hw.2) h1 h2 hr
  · obtain ⟨h1, h2, h3⟩ := h z hz hr
    exact ⟨z, h1, rfl, F.theory.equivalence.refl _, h2, h3⟩
  · obtain ⟨h1, h2⟩ := h' w hw hr
    exact ⟨w, h1, rfl, F.theory.equivalence.refl _, h2⟩

namespace QuaternionBundle.Ends

variable {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)
  (x : ∀ k, (N k).CriticalClass)

omit [J.Boundaryless] in
/-- Gauge transforms of the solutions with given limits and dimension. -/
theorem isInvariant_ofDimension (hC : F.theory.IsCondition C) (d : ℤ) (U : Set Λ) :
    (P.problem C).IsInvariant {z | z ∈ W.ofDimension (P.problem C) x d ∧ z.1 ∈ U} where
  mem_solutions {z _} hz hA h := by
    have hP := P.isGaugeInvariant_problem hC
    obtain ⟨A₀, R, hA₀, h0, hR⟩ := hz.2.1.1
    exact ⟨((hP.isInvariant (K := univ) fun _ _ _ _ => trivial).mem_solutions
      ⟨hz.1, trivial⟩ hA h).1, ⟨⟨A₀, R, hA₀, h0.of_isGaugeEquivalent h, hR⟩,
        Problem.HasDimension.of_isGaugeEquivalent hP hz.1.isField hA h hz.2.1.2⟩, hz.2.2⟩

/-- The number of the solutions of dimension one which lose a trajectory at the end `k` is `b`, if
their parameters are in `U`: these are the solutions at which the clock of the end shows the time
`ρ`, for windows far out. -/
def HasLoss (P : Problem F.theory Λ Φ) (U : Set Λ)
    (sgn : Λ × (M → FormSpace) →
      (Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ × ℝ) → ℤ)
    (k : κ) (b : ℂ) : Prop :=
  ∀ S, (N k).IsClock S (x k) → ∀ᶠ ρ : ℝ in atTop, ∀ᶠ R : ℝ in atTop,
    let K := {z : Λ × (M → FormSpace) | z.2 ∈ W.withLimits x ∧ z.1 ∈ U}
    (P.level (fun _ A => W.clock S ρ R A) ρ).IsRegularTo K 0 ∧
      ((P.level (fun _ A => W.clock S ρ R A) ρ).number K sgn : ℂ) = b

variable {W x} [Fintype κ] [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ]

open Classical in
/-- **The boundary formula.**  The numbers of the solutions with `φ = 0` and of those which lose a
trajectory at an end add up to zero. -/
theorem number_level_add_sum_eq_zero (hC : F.theory.IsCondition C) {φ : Λ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {c : ℝ} (hc : 0 < c)
    (hP : W.BreaksAtMostOnce (P.problem C) {l | φ l ≤ c} x) {o : P.Signs (W.withLimits x)}
    (ho : o.IsInvariant)
    (hs : ∀ U : Set Λ, IsOpen U → haveI := W.isInvariant_ofDimension (P := P) x hC 1 U
      (P.problem C).HasSlices (F.sliceSpaces P.isSmoothFamily_metric P.isCompact_core
        fun l _ hx => P.metric_eq_one l hx) {z | z ∈ W.ofDimension (P.problem C) x 1 ∧ z.1 ∈ U}
          F.boundedGaugeGroup fun y : (P.problem C).SolutionSpace
            {z | z ∈ W.ofDimension (P.problem C) x 1 ∧ z.1 ∈ U} => (y.parameter, y.field))
    (h1 : (P.problem C).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ φ z.1 ≤ 0} 1)
    (h0 : ∀ k s, ∀ z ∈ (P.problem C).solutions (W.ofDimension (P.problem C) (update x k s) 0),
      φ z.1 ≠ 0)
    (hr : ((P.problem C).level (fun l _ => φ l) 0).IsRegularTo {z | z.2 ∈ W.withLimits x} 0)
    (hS : ∀ k, ∃ S, (N k).IsClock S (x k)) {b : κ → ℂ}
    (hb : ∀ k, W.HasLoss x (P.problem C) {l | φ l < 0} (o.sgn (Ψ := Φ × ℝ)) k (b k)) :
    (((P.problem C).level (fun l _ => φ l) 0).number {z | z.2 ∈ W.withLimits x}
      (o.sgn (Ψ := Φ × ℝ)) : ℂ) + ∑ k, b k = 0 := by
  choose S hS using hS
  obtain ⟨ρ, hρb, hρ⟩ := ((eventually_all.2 fun k => hb k (S k) (hS k)).and
    (eventually_gt_atTop 2)).exists
  obtain ⟨δ, hδ, R₀, hR₀⟩ := hP.exists_forall_boundary hc hS hρ hφ h0
  obtain ⟨R, hRb, hR⟩ := ((eventually_all.2 hρb).and (eventually_ge_atTop R₀)).exists
  obtain ⟨h2, h3, h4⟩ := hR₀ R hR
  set Q := P.problem C
  let K : Set (Λ × (M → FormSpace)) := {z | z ∈ W.ofDimension Q x 1 ∧ z.1 ∈ {l | φ l < δ}}
  have : Q.IsInvariant K := W.isInvariant_ofDimension x hC 1 _
  have hK : ∀ z ∈ K, z.2 ∈ W.withLimits x := fun z hz => hz.1.1
  have hφC : F.theory.IsCondition fun (l : Λ) (_ : M → FormSpace) => φ l :=
    F.theory.isCondition_of_contDiff hφ
  have h5 {l} (hl : φ l / δ ≤ 0) : φ l ≤ 0 := by simpa using (div_le_iff₀ hδ).1 hl
  have h6 {z} (hz : z ∈ (Q.level (fun l _ => φ l) 0).solutions K) :
      (Q.level (fun l _ => φ l) 0).IsRegular z :=
    hr.isRegular ⟨hz.1, hK z hz.2⟩ (hz.2.1.2.level hz.1.isField hφC 0) le_rfl
  have h7 {z} (hz : z ∈ (Q.level (fun l _ => φ l / δ) 0).solutions K) :
      z ∈ (Q.level (fun l _ => φ l) 0).solutions K := by
    rw [Problem.mem_solutions_level] at hz ⊢
    exact ⟨hz.1, (div_eq_zero_iff.1 hz.2).resolve_right hδ.ne'⟩
  have h8 {k z} (hz : z ∈ (Q.level (fun _ A => W.clock (S k) ρ R A) ρ).solutions K) :
      φ z.1 < 0 := by
    obtain ⟨h9, h10⟩ := Problem.mem_solutions_level.1 hz
    have h11 := h3 z h9 (some k) ((sub_le_self _ zero_le_one).trans h10.ge) none (by simp)
    have h12 : φ z.1 / δ < 0 := h11.trans_le (by norm_num [boundaryValue])
    exact (div_neg_iff.1 h12).elim (fun h => absurd h.2 hδ.not_gt) And.left
  have h9 : ∑ i, (Q.level (W.boundaryFunction S ρ R φ δ i) (boundaryValue κ ρ i)).number K
      (o.sgn (Ψ := Φ × ℝ)) = 0 := by
    have h9 := hs {l | φ l < δ} (isOpen_lt hφ.continuous continuous_const)
    refine h9.sum_number_level_eq_zero (K := K) h2 h3 (fun u _ => o.isSign hK u 0)
      (fun u hu g => ⟨_, _, _, ho.isEquivariant _ _ _ hC hK hu g⟩) (fun y hy => ?_) (fun y hy => ?_)
      fun i z hz => ?_
    · obtain ⟨L, hL, hF, hi⟩ := y.mem.1.2
      have h10 := h1 (y.parameter, y.field) ⟨y.isSolution, y.mem.1.1, h5 (hy none)⟩ L hL hF hi.le
      rw [LinearMap.index_of_surjective (f := L.toLinearMap) h10] at hi
      rw [hL.linearization_eq]
      exact ⟨h10, by exact_mod_cast hi⟩
    · obtain ⟨ψ, hψ, z', hz', h10⟩ := h4 (fun n => (y n).1) fun n => ⟨(y n).2, hy n⟩
      have h11 : φ z'.1 ≤ 0 := le_of_tendsto ((hφ.continuous.tendsto _).comp hz')
        (.of_forall fun n => h5 (hy (ψ n) none))
      let z₀ : Q.SolutionSpace K := ⟨z', h10.mem.1, h10.mem.2, h11.trans_lt hδ⟩
      obtain ⟨g, hg⟩ := Problem.SolutionSpace.exists_tendsto_smul (y := y ∘ ψ) (z := z₀) hz'
        fun δ hδ => h10.exists_isClose hδ
      exact ⟨z₀, ψ, g, hψ, hg⟩
    · cases i with
      | none =>
        exact (o.isRegular_level_div hφC hδ (hK z hz.2) hz.1.isField (h6 (h7 hz))).1
      | some k =>
        exact (hRb k).1.isRegular ⟨hz.1, hK z hz.2, h8 hz⟩
          (hz.2.1.2.level hz.1.isField (h2 (some k)) ρ) le_rfl
  rw [Fintype.sum_option] at h9
  simp only [← (hRb _).2]
  rw [← Int.cast_sum, ← Int.cast_add, Int.cast_eq_zero]
  refine Eq.trans (congrArg₂ _ ?_ (Finset.sum_congr rfl fun k _ => ?_)) h9
  · refine (ho.number_level_congr hC (h2 none) hφC hK (fun z hz => hz) (fun z hz hr => ?_)
      fun z hz hr => ?_).symm
    · exact ⟨⟨(h7 hz).1, hK z hz.2⟩, h6 (h7 hz),
        (o.isRegular_level_div hφC hδ (hK z hz.2) hz.1.isField (h6 (h7 hz))).2.symm⟩
    · obtain ⟨h10, h11⟩ := Problem.mem_solutions_level.1 hz
      exact ⟨Problem.mem_solutions_level.2 ⟨⟨h10.1, ⟨h10.2, hr.hasDimension.of_level⟩,
        h11.trans_lt hδ⟩, div_eq_zero_iff.2 (.inl h11)⟩,
          (o.isRegular_level_div hφC hδ hz.2 hz.1.isField hr).1⟩
  · refine (ho.number_level_congr hC (h2 (some k)) (h2 (some k)) hK (fun z hz => hz.1)
      (fun z hz hr => ?_) fun z hz hr => ?_).symm
    · exact ⟨⟨hz.1, hK z hz.2, h8 hz⟩, hr, rfl⟩
    · exact ⟨⟨hz.1, ⟨hz.2.1, hr.hasDimension.of_level⟩, hz.2.2.trans hδ⟩, hr⟩

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
