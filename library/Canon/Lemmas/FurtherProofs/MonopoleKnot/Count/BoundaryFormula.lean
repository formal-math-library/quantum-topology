/-
The boundary formula for families of monopoles of dimension one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.LevelDimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Subset
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Boundary
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Boundary
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceClock
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.WithLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FiniteClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.Convergence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.Slices

/-!
# The boundary formula for monopoles

The monopoles of dimension one whose parameters satisfy `φ ≤ 0` form a curve.  Its boundary consists
of the monopoles with `φ = 0` and of those which lose a trajectory at an end.  So the numbers of
these monopoles add up to zero.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.HasLoss`: the number of the monopoles which lose a
  trajectory at an end.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.Signs.IsInvariant.number_level_congr`: the
  numbers on two levels.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_isBounded`: monopoles are bounded with their
  derivatives after a gauge transformation.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.sum_number_level_eq_zero`: the boundary of a family
  of dimension one.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.number_level_add_sum_eq_zero`: **the boundary
  formula**.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter Function Module
open FurtherProofs.PropertyP (Invariance.IsRegular)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The terms of a family are smooth. -/
private theorem isSmooth_term (P : S.Family Λ) (l : Λ) {v : M → PairSpace}
    (hv : S.pairs.IsSmooth v) : S.targets.IsSmooth (P.term l v) :=
  (MetricBundle.IsSmoothFamily.isSmooth (F := S.targets) (P.contMDiffOn_form ·) (mem_univ l)).add
    (MetricBundle.isSmooth_sum _ fun m => ((P.neckTerm m).isSmooth_term hv).const_smul _)

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : S.Family Λ}
  {C : Λ → (M → PairSpace) → Φ}

/-- **The numbers of monopoles on two levels agree** if the levels have the same regular monopoles
with the same signs. -/
theorem SpincBundle.Family.Signs.IsInvariant.number_level_congr [FiniteDimensional ℝ Λ]
    [FiniteDimensional ℝ Φ] {V : Set (M → PairSpace)} {o : P.Signs V} (ho : o.IsInvariant)
    (hC : S.theory.IsCondition C) {u u' : Λ → (M → PairSpace) → ℝ} (hu : S.theory.IsCondition u)
    (hu' : S.theory.IsCondition u') {a a' : ℝ} {K K' : Set (Λ × (M → PairSpace))}
    (hK : ∀ z ∈ K, z.2 ∈ V) (hK' : ∀ z ∈ K', z.2 ∈ V)
    (h : ∀ z ∈ ((P.problem C).level u a).solutions K, ((P.problem C).level u a).IsRegular z →
      z ∈ ((P.problem C).level u' a').solutions K' ∧ ((P.problem C).level u' a').IsRegular z ∧
        o.sgn (Ψ := Φ × ℝ) z (((P.problem C).level u' a').linearization z) =
          o.sgn (Ψ := Φ × ℝ) z (((P.problem C).level u a).linearization z))
    (h' : ∀ z ∈ ((P.problem C).level u' a').solutions K', ((P.problem C).level u' a').IsRegular z →
      z ∈ ((P.problem C).level u a).solutions K ∧ ((P.problem C).level u a).IsRegular z) :
    ((P.problem C).level u a).number K (o.sgn (Ψ := Φ × ℝ)) =
      ((P.problem C).level u' a').number K' (o.sgn (Ψ := Φ × ℝ)) := by
  have hCu {u : Λ → (M → PairSpace) → ℝ} (hu : S.theory.IsCondition u) (a : ℝ) :
      S.theory.IsCondition fun l A => (C l A, u l A - a) :=
    hC.prodMk (hu.comp (f := fun y => y.2 - a) (by fun_prop))
  have h3 {u : Λ → (M → PairSpace) → ℝ} {a : ℝ} {z} (hz : ((P.problem C).level u a).IsSolution z)
      (h : z.2 ∈ V) : z ∈ P.solutions V := ⟨⟨hz.isField, hz.equation_eq_zero, rfl⟩, h⟩
  refine Problem.count_congr (fun z hz w hw h1 h2 hr => ?_) (fun z hz w hw h1 h2 hr => ?_)
    (fun z hz hr => ?_) fun w hw hr => ?_
  · exact ho.sgn_eq (hCu hu a) (h3 hz.1 (hK _ hz.2)) (h3 hw.1 (hK _ hw.2)) h1 h2 hr
  · exact ho.sgn_eq (hCu hu' a') (h3 hz.1 (hK' _ hz.2)) (h3 hw.1 (hK' _ hw.2)) h1 h2 hr
  · obtain ⟨h1, h2, h3⟩ := h z hz hr
    exact ⟨z, h1, rfl, S.theory.equivalence.refl _, h2, h3⟩
  · obtain ⟨h1, h2⟩ := h' w hw hr
    exact ⟨w, h1, rfl, S.theory.equivalence.refl _, h2⟩

namespace SpincBundle.Ends

variable {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ} (W : S.Ends N ε)
  (x : ∀ k, (N k).CriticalClass)

/-- **Monopoles are bounded with their derivatives** after a gauge transformation. -/
theorem exists_isBounded [Finite κ] [SigmaCompactSpace M] (hP : P.HasRegularSlices W C)
    {z : Λ × (M → PairSpace)} (hz : (P.problem C).IsSolution z) :
    ∃ w, IsGaugeEquivalent T z.2 w ∧ S.pairs.IsBounded w := by
  obtain ⟨w, hw, y, hy, h⟩ := W.exists_isAsymptotic_of_isSolution hP.isRegular hP.hasEnds hz
  obtain ⟨B, hB⟩ := exists_orderSize_le_of_isAsymptotic W.isEndSystem h.1
    (fun k => (hy k).smooth) h.2 1
  have h1 (x : M) : ‖S.pairs.gradient w x‖ₑ ≤ S.pairs.orderSize 1 w x := by
    rw [MetricBundle.orderSize_succ, MetricBundle.orderSize_zero]
    exact le_add_self
  exact ⟨w, hw, h.1, B, fun x => ⟨enorm_le_coe.1 ((S.pairs.enorm_le_orderSize 1 w x).trans (hB x)),
    enorm_le_coe.1 ((h1 x).trans (hB x))⟩⟩

section Sum

variable {W} [Finite κ] [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ]
  {V : Set (M → PairSpace)} {o : P.Signs V} {K : Set (Λ × (M → PairSpace))}
  [(P.problem C).IsInvariant K]

/-- **The number of monopoles** is that of monopoles which are bounded with their derivatives. -/
theorem number_level_inter_isBounded (hP : P.HasRegularSlices W C) (ho : o.IsInvariant)
    (hK : ∀ z ∈ K, z.2 ∈ V) {u : Λ → (M → PairSpace) → ℝ} (hu : S.theory.IsCondition u) (a : ℝ) :
    ((P.problem C).level u a).number (K ∩ {z | S.pairs.IsBounded z.2}) (o.sgn (Ψ := Φ × ℝ)) =
      ((P.problem C).level u a).number K (o.sgn (Ψ := Φ × ℝ)) := by
  refine Problem.number_eq_of_subset inter_subset_left (fun z hz => ?_)
    fun z hz w hw h h' hr => ho.sgn_eq
      (hP.isCondition.prodMk (hu.comp (f := fun y => y.2 - a) (by fun_prop)))
      ⟨⟨hz.1.isField, hz.1.equation_eq_zero, rfl⟩, hK _ hz.2⟩
      ⟨⟨hw.1.isField, hw.1.equation_eq_zero, rfl⟩, hK _ hw.2⟩ h h' hr
  obtain ⟨h1, h2⟩ := Problem.mem_solutions_level.1 hz
  obtain ⟨w, hw, hwb⟩ := W.exists_isBounded hP h1.1
  have hwf : S.theory.IsField w := ⟨hwb.isSmooth, hwb.exists_bound.imp fun C hC x => (hC x).1⟩
  have h3 := Problem.IsInvariant.mem_solutions h1 hwf hw
  exact ⟨(z.1, w), Problem.mem_solutions_level.2 ⟨⟨h3.1, h3.2, hwb⟩,
    (hu.eq_of_isGaugeEquivalent z.1 hz.1.isField hw).symm.trans h2⟩, rfl,
      (equivalence_isGaugeEquivalent T).symm hw⟩

omit [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] in
/-- The space of bounded monopoles has slices. -/
theorem hasSlices_problem (hE : finrank ℝ E = 4) (hP : P.HasRegularSlices W C)
    (hs : HasSecondSlices (P.problem C) K) :
    (P.problem C).HasSlices (S.sliceSpaces P.isSmoothFamily_metric P.isCompact_core
      fun l _ hx => P.metric_eq_one l hx) (K ∩ {z | S.pairs.IsBounded z.2}) (secondGaugeGroup T)
        (boundedPair (P := P.problem C) (K := K)) :=
  hasSlices (P := P.problem C) hE W.isEndSystem P.isSmoothFamily_metric P.isCompact_core
    (fun l _ hx => P.metric_eq_one l hx) (P.isGaugeInvariant_problem hP.isCondition)
    P.term_fst_zero (fun l _ hv => isSmooth_term P l hv) hs

omit [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] in
/-- A sequence of bounded monopoles which converges after gauge transformations does so in the space
of bounded monopoles. -/
theorem exists_tendsto_boundedPair (hE : finrank ℝ E = 4) (hP : P.HasRegularSlices W C)
    (hs : HasSecondSlices (P.problem C) K) {y : ℕ → boundedSolutions (P.problem C) K}
    {z : Λ × (M → PairSpace)} (hz : z ∈ (P.problem C).solutions K)
    (hl : Tendsto (fun n => (boundedPair (y n)).1) atTop (𝓝 z.1))
    (h : ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ n in atTop, ∃ v, IsGaugeEquivalent T (boundedPair (y n)).2 v ∧
      S.distance v z.2 ≤ δ) :
    ∃ (z' : boundedSolutions (P.problem C) K) (g : ℕ → secondGaugeGroup T),
      Tendsto (fun n => g n • y n) atTop (𝓝 z') := by
  obtain ⟨w, hw, hwb⟩ := W.exists_isBounded hP hz.1
  exact ⟨⟨⟨(z.1, w), Problem.IsInvariant.mem_solutions hz
    ⟨hwb.isSmooth, hwb.exists_bound.imp fun C hC x => (hC x).1⟩ hw⟩, hwb⟩,
    hs.exists_tendsto_smul hE W.isEndSystem P.isSmoothFamily_metric P.isCompact_core
      (fun l _ hx => P.metric_eq_one l hx) (P.isGaugeInvariant_problem hP.isCondition)
      hz.1.isField hw hl h⟩

/-- **The monopoles at the boundary of a family of dimension one cancel.**  At most one of the
conditions `b i` comes near its value `r i` at a time.  The monopoles at which no condition exceeds
its value are compact after gauge transformations, and there the linearised problem is onto with a
kernel of dimension one. -/
theorem sum_number_level_eq_zero (hE : finrank ℝ E = 4) (hP : P.HasRegularSlices W C)
    (ho : o.IsInvariant) (hK : ∀ z ∈ K, z.2 ∈ V) (hs : HasSecondSlices (P.problem C) K)
    {ι : Type*} [Fintype ι] {b : ι → Λ → (M → PairSpace) → ℝ} {r : ι → ℝ}
    (hb : ∀ i, S.theory.IsCondition (b i))
    (hd : ∀ z ∈ (P.problem C).solutions K, ∀ i, r i - 1 ≤ b i z.1 z.2 →
      ∀ j ≠ i, b j z.1 z.2 < r j - 1)
    (hreg : ∀ z ∈ (P.problem C).solutions K, (∀ i, b i z.1 z.2 ≤ r i) →
      Invariance.IsRegular ((P.problem C).linearization z))
    (hcompact : ∀ z : ℕ → Λ × (M → PairSpace),
      (∀ n, z n ∈ (P.problem C).solutions K ∧ ∀ i, b i (z n).1 (z n).2 ≤ r i) →
        ∃ z' ∈ (P.problem C).solutions K, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          Tendsto (fun n => (z (ψ n)).1) atTop (𝓝 z'.1) ∧ ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ n in atTop,
            ∃ v, IsGaugeEquivalent T (z (ψ n)).2 v ∧ S.distance v z'.2 ≤ δ)
    (hr : ∀ i, ∀ z ∈ ((P.problem C).level (b i) (r i)).solutions K,
      ((P.problem C).level (b i) (r i)).IsRegular z) :
    ∑ i, ((P.problem C).level (b i) (r i)).number K (o.sgn (Ψ := Φ × ℝ)) = 0 := by
  have h1 := hasSlices_problem hE hP hs
  have h2 (i : ι) := number_level_inter_isBounded hP ho hK (hb i) (r i)
  rw [← Finset.sum_congr rfl fun i _ => h2 i]
  refine h1.sum_number_level_eq_zero hb (fun z hz => hd z ⟨hz.1, hz.2.1⟩)
    (fun u _ => o.isSign W.isEndSystem hK u 0)
    (fun u hu g => ⟨_, _, _, ho.isEquivariant _ _ _ hP.isCondition hK hu g⟩)
    (fun y => hreg _ ⟨y.1.isSolution, y.1.mem⟩) (fun y hy => ?_)
    fun i z hz => hr i z ⟨hz.1, hz.2.1⟩
  obtain ⟨z, hz, ψ, hψ, hl, h2⟩ := hcompact (fun n => boundedPair (y n))
    fun n => ⟨⟨(y n).1.isSolution, (y n).1.mem⟩, hy n⟩
  obtain ⟨z', g, hg⟩ := exists_tendsto_boundedPair (y := y ∘ ψ) hE hP hs hz hl h2
  exact ⟨z', ψ, g, hψ, hg⟩

end Sum

/-- The number of the monopoles of dimension one which lose a trajectory at the end `k` is `b`, if
their parameters are in `U`: these are the monopoles at which the clock of the end shows the time
`ρ`, for windows far out. -/
def HasLoss (P : Problem S.theory Λ Φ) (U : Set Λ)
    (sgn : Λ × (M → PairSpace) →
      (Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ × ℝ) → ℤ) (k : κ) (b : ℤ) : Prop :=
  ∀ f, (N k).IsInvariantFunction f → (N k).IsClock f (x k) → ∀ᶠ ρ : ℝ in atTop, ∀ᶠ R : ℝ in atTop,
    let K := {z : Λ × (M → PairSpace) | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ U}
    (P.level (fun _ u => W.clock f ρ R u) ρ).IsRegularTo K 0 ∧
      (P.level (fun _ u => W.clock f ρ R u) ρ).number K sgn = b

variable {W x} [Fintype κ] [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ]

open Classical in
/-- **The boundary formula.**  The numbers of the monopoles with `φ = 0` and of those which lose a
trajectory at an end add up to zero. -/
theorem number_level_add_sum_eq_zero (hE : finrank ℝ E = 4) (hPW : P.HasRegularSlices W C)
    {φ : Λ → ℝ} (hφ : ContDiff ℝ ∞ φ) {c : ℝ} (hc : 0 < c)
    (hP : W.BreaksAtMostOnce (P.problem C) {l | φ l ≤ c} x) {o : P.Signs (withLimits W.toEnd x)}
    (ho : o.IsInvariant) (hs : ∀ U : Set Λ, IsOpen U → HasSecondSlices (P.problem C)
      {z | z ∈ W.ofDimension (P.problem C) x 1 ∧ z.1 ∈ U})
    (h1 : (P.problem C).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x ∧ φ z.1 ≤ 0} 1)
    (h0 : ∀ k s, ∀ z ∈ (P.problem C).solutions (W.ofDimension (P.problem C) (update x k s) 0),
      φ z.1 ≠ 0)
    (hr : ((P.problem C).level (fun l _ => φ l) 0).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 0)
    {b : κ → ℤ} (hb : ∀ k, W.HasLoss x (P.problem C) {l | φ l < 0} (o.sgn (Ψ := Φ × ℝ)) k (b k)) :
    ((P.problem C).level (fun l _ => φ l) 0).number {z | z.2 ∈ withLimits W.toEnd x}
      (o.sgn (Ψ := Φ × ℝ)) + ∑ k, b k = 0 := by
  have hC := hPW.isCondition
  have hf (k : κ) : ∃ f, (N k).IsInvariantFunction f ∧ (N k).IsClock f (x k) :=
    have := (hPW.isRegular k).finite_criticalClass
    SliceDatum.exists_isClock (x k)
  choose f hf using hf
  obtain ⟨ρ, hρb, hρ⟩ := ((eventually_all.2 fun k => hb k (f k) (hf k).1 (hf k).2).and
    (eventually_gt_atTop 2)).exists
  obtain ⟨δ, hδ, R₀, hR₀⟩ := hP.exists_forall_boundary hc hf hρ hφ h0
  obtain ⟨R, hRb, hR⟩ := ((eventually_all.2 hρb).and (eventually_ge_atTop R₀)).exists
  obtain ⟨h2, h3, h4⟩ := hR₀ R hR
  set Q := P.problem C
  let r (i : Option κ) : ℝ := i.elim 0 fun _ => ρ
  let K : Set (Λ × (M → PairSpace)) := {z | z ∈ W.ofDimension Q x 1 ∧ z.1 ∈ {l | φ l < δ}}
  have : Q.IsInvariant K := W.isInvariant_ofDimension hC x 1 _
  have hK : ∀ z ∈ K, z.2 ∈ withLimits W.toEnd x := fun z hz => hz.1.1
  have hS {u : Λ → (M → PairSpace) → ℝ} {a : ℝ} {z} (hz : (Q.level u a).IsSolution z)
      (h : z.2 ∈ withLimits W.toEnd x) : z ∈ P.solutions (withLimits W.toEnd x) :=
    ⟨⟨hz.isField, hz.equation_eq_zero, rfl⟩, h⟩
  have hφC : S.theory.IsCondition fun (l : Λ) (_ : M → PairSpace) => φ l :=
    S.theory.isCondition_of_contDiff hφ
  have h5 {l} (hl : φ l / δ ≤ 0) : φ l ≤ 0 := by simpa using (div_le_iff₀ hδ).1 hl
  have h6 {z} (hz : z ∈ (Q.level (fun l _ => φ l) 0).solutions K) :
      (Q.level (fun l _ => φ l) 0).IsRegular z :=
    hr.isRegular ⟨hz.1, hK z hz.2⟩ (hz.2.1.2.level hz.1.isField hφC 0) le_rfl
  have h7 {z} (hz : z ∈ (Q.level (fun l _ => φ l / δ) 0).solutions K) :
      z ∈ (Q.level (fun l _ => φ l) 0).solutions K := by
    rw [Problem.mem_solutions_level] at hz ⊢
    exact ⟨hz.1, (div_eq_zero_iff.1 hz.2).resolve_right hδ.ne'⟩
  have h8 {k z} (hz : z ∈ (Q.level (fun _ u => W.clock (f k) ρ R u) ρ).solutions K) :
      φ z.1 < 0 := by
    obtain ⟨h9, h10⟩ := Problem.mem_solutions_level.1 hz
    have h11 : φ z.1 / δ < 0 - 1 := h3 z h9 (some k) ((sub_le_self _ zero_le_one).trans h10.ge) none
      (by simp)
    exact (div_neg_iff.1 (h11.trans (by norm_num))).elim (fun h => absurd h.2 hδ.not_gt) And.left
  have h9 : ∑ i, (Q.level (W.boundaryFunction f ρ R φ δ i) (r i)).number K
      (o.sgn (Ψ := Φ × ℝ)) = 0 := by
    refine sum_number_level_eq_zero hE hPW ho hK
      (hs {l | φ l < δ} (isOpen_lt hφ.continuous continuous_const)) h2 h3 (fun z hz hzr => ?_)
      (fun z hz => ?_) fun i z hz => ?_
    · obtain ⟨L, hL, hF, hi⟩ := hz.2.1.2
      have h10 := h1 z ⟨hz.1, hK z hz.2, h5 (hzr none)⟩ L hL hF hi.le
      rw [LinearMap.index_of_surjective (f := L.toLinearMap) h10] at hi
      rw [hL.linearization_eq]
      exact ⟨h10, by exact_mod_cast hi⟩
    · obtain ⟨ψ, hψ, z', hz', h10⟩ := h4 z hz
      have h11 : φ z'.1 ≤ 0 := le_of_tendsto ((hφ.continuous.tendsto _).comp hz')
        (.of_forall fun n => h5 ((hz (ψ n)).2 none))
      exact ⟨z', ⟨h10.mem.1, h10.mem.2, h11.trans_lt hδ⟩, ψ, hψ, hz', fun δ hδ =>
        h10.exists_distance_le hδ⟩
    · cases i with
      | none =>
        exact (o.isRegular_level_div hφC hδ (hS hz.1 (hK z hz.2)) (h6 (h7 hz))).1
      | some k =>
        exact (hRb k).1.isRegular ⟨hz.1, hK z hz.2, h8 hz⟩
          (hz.2.1.2.level hz.1.isField (h2 (some k)) ρ) le_rfl
  rw [Fintype.sum_option] at h9
  simp only [← (hRb _).2]
  refine Eq.trans (congrArg₂ _ ?_ (Finset.sum_congr rfl fun k _ => ?_)) h9
  · refine (ho.number_level_congr hC (h2 none) hφC hK (fun z hz => hz) (fun z hz hr => ?_)
      fun z hz hr => ?_).symm
    · exact ⟨⟨(h7 hz).1, hK z hz.2⟩, h6 (h7 hz),
        (o.isRegular_level_div hφC hδ (hS hz.1 (hK z hz.2)) (h6 (h7 hz))).2.symm⟩
    · obtain ⟨h10, h11⟩ := Problem.mem_solutions_level.1 hz
      exact ⟨Problem.mem_solutions_level.2 ⟨⟨h10.1, ⟨h10.2, hr.hasDimension.of_level⟩,
        h11.trans_lt hδ⟩, div_eq_zero_iff.2 (.inl h11)⟩,
          (o.isRegular_level_div hφC hδ (hS hz.1 hz.2) hr).1⟩
  · refine (ho.number_level_congr hC (h2 (some k)) (h2 (some k)) hK (fun z hz => hz.1)
      (fun z hz hr => ?_) fun z hz hr => ?_).symm
    · exact ⟨⟨hz.1, hK z hz.2, h8 hz⟩, hr, rfl⟩
    · exact ⟨⟨hz.1, ⟨hz.2.1, hr.hasDimension.of_level⟩, hz.2.2.trans hδ⟩, hr⟩

end SpincBundle.Ends

end FurtherProofs.MonopoleKnot
