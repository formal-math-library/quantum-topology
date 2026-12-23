/-
The boundary formula for families of solutions of dimension one, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Boundary
import Canon.Lemmas.FurtherProofs.Orbifold.Count.LevelDimension
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Subset
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.Convergence
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Dimension
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Level

/-!
# The boundary formula over orbifolds

The solutions of dimension one whose parameters satisfy `φ ≤ 0` form a curve.  Its boundary consists
of the solutions with `φ = 0` and of those which lose a trajectory at an end.  So the numbers of
these solutions add up to zero.  Without signs this holds modulo two.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasLoss`: the number of the solutions which lose a
  trajectory at an end.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasBalancedCurves`: the points at the boundary of
  a curve of solutions add up to zero.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.number_level_add_sum_eq_zero`: **the boundary
  formula**.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasBalancedCurves.number_level_add_sum_eq_zero`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.parity_level_add_sum_eq_zero`: the boundary
  formula without signs, and modulo two.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter Function Module
open FurtherProofs.PropertyP (FormSpace Invariance.IsRegular)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (ImaginaryForm isInvertible_withCondition_iff)
open FurtherProofs.InstantonKnot.QuaternionBundle.Ends (boundaryValue)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Family F Λ}
  {C : Λ → (M → FormSpace) → Φ}

namespace QuaternionBundle.Ends

variable {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)
  (x : ∀ k, (N k).CriticalClass)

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
def HasLoss {A : Type*} [AddGroupWithOne A] (P : Problem F.theory Λ Φ) (U : Set Λ)
    (sgn : Λ × (M → FormSpace) →
      (Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ × ℝ) → ℤ)
    (k : κ) (b : A) : Prop :=
  ∀ S, (N k).IsClock S (x k) → ∀ᶠ ρ : ℝ in atTop, ∀ᶠ R : ℝ in atTop,
    let K := {z : Λ × (M → FormSpace) | z.2 ∈ W.withLimits x ∧ z.1 ∈ U}
    (P.level (fun _ A => W.clock S ρ R A) ρ).IsRegularTo K 0 ∧
      ((P.level (fun _ A => W.clock S ρ R A) ρ).number K sgn : A) = b

variable [Fintype κ]

/-- The conditions in `𝒞` may give the boundary of a curve of solutions with the limits `x`.  Then
the numbers of the points at the boundary add up to zero in the ring `A`. -/
def HasBalancedCurves (A : Type*) [Ring A] (hC : F.theory.IsCondition C)
    (𝒞 : Set (Λ → (M → FormSpace) → ℝ)) (sgn : Λ × (M → FormSpace) →
      (Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ × ℝ) → ℤ) : Prop :=
  ∀ U : Set Λ, IsOpen U → haveI := W.isInvariant_ofDimension (P := P) x hC 1 U
    let K := {z | z ∈ W.ofDimension (P.problem C) x 1 ∧ z.1 ∈ U}
    ∀ (b : Option κ → Λ → (M → FormSpace) → ℝ) (r : Option κ → ℝ), (∀ i, b i ∈ 𝒞) →
      (∀ i, F.theory.IsCondition (b i)) →
      (∀ z ∈ (P.problem C).solutions K, ∀ i, r i - 1 ≤ b i z.1 z.2 →
        ∀ j ≠ i, b j z.1 z.2 < r j - 1) →
      (∀ y : (P.problem C).SolutionSpace K, (∀ i, b i y.parameter y.field ≤ r i) →
        Invariance.IsRegular ((P.problem C).linearization (y.parameter, y.field))) →
      (∀ y : ℕ → (P.problem C).SolutionSpace K,
        (∀ n i, b i (y n).parameter (y n).field ≤ r i) →
          ∃ (z : (P.problem C).SolutionSpace K) (ψ : ℕ → ℕ) (g : ℕ → F.boundedGaugeGroup),
            StrictMono ψ ∧ Tendsto (fun n => g n • y (ψ n)) atTop (𝓝 z)) →
      (∀ i, ∀ z ∈ ((P.problem C).level (b i) (r i)).solutions K,
        ((P.problem C).level (b i) (r i)).IsRegular z) →
      ((∑ i, ((P.problem C).level (b i) (r i)).number K sgn : ℤ) : A) = 0

variable {W x} [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] {A : Type*} [Ring A]

open Classical in
/-- The boundary formula for numbers in a ring, with signs for which the numbers of the points at
the boundary of a curve add up to zero. -/
private theorem number_add_sum_eq_zero (hC : F.theory.IsCondition C) {φ : Λ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {c : ℝ} (hc : 0 < c)
    (hP : W.BreaksAtMostOnce (P.problem C) {l | φ l ≤ c} x)
    {S : ∀ k, SliceTerm (N k).bundle} (hS : ∀ k, (N k).IsClock (S k) (x k))
    {𝒞 : Set (Λ → (M → FormSpace) → ℝ)}
    (h𝒞 : ∀ ρ δ, ∀ᶠ R in atTop, ∀ i, W.boundaryFunction S ρ R φ δ i ∈ 𝒞)
    {sgn : Λ × (M → FormSpace) →
      (Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ × ℝ) → ℤ}
    (hsgn : ∀ u, F.theory.IsCondition u → ∀ a : ℝ, ∀ z w : Λ × (M → FormSpace),
      F.theory.IsField z.2 → F.theory.IsField w.2 → z.2 ∈ W.withLimits x → w.2 ∈ W.withLimits x →
      z.1 = w.1 → F.IsGaugeEquivalent z.2 w.2 → ((P.problem C).level u a).IsRegular z →
        ((P.problem C).level u a).IsRegular w ∧
          sgn z (((P.problem C).level u a).linearization z) =
            sgn w (((P.problem C).level u a).linearization w))
    (hdiv : ∀ δ : ℝ, 0 < δ → ∀ z : Λ × (M → FormSpace), z.2 ∈ W.withLimits x →
      F.theory.IsField z.2 → ((P.problem C).level (fun l _ => φ l) 0).IsRegular z →
        ((P.problem C).level (fun l _ => φ l / δ) 0).IsRegular z ∧
          sgn z (((P.problem C).level (fun l _ => φ l / δ) 0).linearization z) =
            sgn z (((P.problem C).level (fun l _ => φ l) 0).linearization z))
    (hsum : W.HasBalancedCurves (P := P) x A hC 𝒞 sgn)
    (h1 : (P.problem C).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ φ z.1 ≤ 0} 1)
    (h0 : ∀ k s, ∀ z ∈ (P.problem C).solutions (W.ofDimension (P.problem C) (update x k s) 0),
      φ z.1 ≠ 0)
    (hr : ((P.problem C).level (fun l _ => φ l) 0).IsRegularTo {z | z.2 ∈ W.withLimits x} 0)
    {b : κ → A}
    (hb : ∀ k, W.HasLoss x (P.problem C) {l | φ l < 0} sgn k (b k)) :
    (((P.problem C).level (fun l _ => φ l) 0).number {z | z.2 ∈ W.withLimits x} sgn : A) +
      ∑ k, b k = 0 := by
  obtain ⟨ρ, hρb, hρ⟩ := ((eventually_all.2 fun k => hb k (S k) (hS k)).and
    (eventually_gt_atTop 2)).exists
  obtain ⟨δ, hδ, R₀, hR₀⟩ := hP.exists_forall_boundary hc hS hρ hφ h0
  obtain ⟨R, ⟨hRb, hR⟩, hR𝒞⟩ := (((eventually_all.2 hρb).and (eventually_ge_atTop R₀)).and
    (h𝒞 ρ δ)).exists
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
  have h9 : ((∑ i, (Q.level (W.boundaryFunction S ρ R φ δ i) (boundaryValue κ ρ i)).number K
      sgn : ℤ) : A) = 0 := by
    refine hsum {l | φ l < δ} (isOpen_lt hφ.continuous continuous_const) _ _ hR𝒞 h2 h3
      (fun y hy => ?_) (fun y hy => ?_) fun i z hz => ?_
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
      | none => exact (hdiv δ hδ z (hK z hz.2) hz.1.isField (h6 (h7 hz))).1
      | some k =>
        exact (hRb k).1.isRegular ⟨hz.1, hK z hz.2, h8 hz⟩
          (hz.2.1.2.level hz.1.isField (h2 (some k)) ρ) le_rfl
  have hcongr {u u' : Λ → (M → FormSpace) → ℝ} (hu : F.theory.IsCondition u)
      (hu' : F.theory.IsCondition u') {a a' : ℝ} {K' : Set (Λ × (M → FormSpace))}
      (hK' : ∀ z ∈ K', z.2 ∈ W.withLimits x)
      (h : ∀ z ∈ (Q.level u a).solutions K, (Q.level u a).IsRegular z →
        z ∈ (Q.level u' a').solutions K' ∧ (Q.level u' a').IsRegular z ∧
          sgn z ((Q.level u' a').linearization z) = sgn z ((Q.level u a).linearization z))
      (h' : ∀ z ∈ (Q.level u' a').solutions K', (Q.level u' a').IsRegular z →
        z ∈ (Q.level u a).solutions K ∧ (Q.level u a).IsRegular z) :
      (Q.level u a).number K sgn = (Q.level u' a').number K' sgn := by
    refine Problem.count_congr (fun z hz w hw => ?_) (fun z hz w hw => ?_) (fun z hz hz' => ?_)
      fun w hw hw' => ?_
    · exact hsgn u hu a z w hz.1.isField hw.1.isField (hK _ hz.2) (hK _ hw.2)
    · exact hsgn u' hu' a' z w hz.1.isField hw.1.isField (hK' _ hz.2) (hK' _ hw.2)
    · obtain ⟨h1, h2⟩ := h z hz hz'
      exact ⟨z, h1, rfl, F.theory.equivalence.refl _, h2⟩
    · obtain ⟨h1, h2⟩ := h' w hw hw'
      exact ⟨w, h1, rfl, F.theory.equivalence.refl _, h2⟩
  rw [Fintype.sum_option, Int.cast_add, Int.cast_sum] at h9
  simp only [← (hRb _).2]
  refine Eq.trans (congrArg₂ _ (congrArg _ ?_) (Finset.sum_congr rfl fun k _ => congrArg _ ?_)) h9
  · refine (hcongr (h2 none) hφC (fun z hz => hz) (fun z hz hr => ?_) fun z hz hr => ?_).symm
    · exact ⟨⟨(h7 hz).1, hK z hz.2⟩, h6 (h7 hz),
        (hdiv δ hδ z (hK z hz.2) hz.1.isField (h6 (h7 hz))).2.symm⟩
    · obtain ⟨h10, h11⟩ := Problem.mem_solutions_level.1 hz
      exact ⟨Problem.mem_solutions_level.2 ⟨⟨h10.1, ⟨h10.2, hr.hasDimension.of_level⟩,
        h11.trans_lt hδ⟩, div_eq_zero_iff.2 (.inl h11)⟩,
          (hdiv δ hδ z hz.2 hz.1.isField hr).1⟩
  · refine (hcongr (h2 (some k)) (h2 (some k)) (fun z hz => hz.1) (fun z hz hr => ?_)
      fun z hz hr => ?_).symm
    · exact ⟨⟨hz.1, hK z hz.2, h8 hz⟩, hr, rfl⟩
    · exact ⟨⟨hz.1, ⟨hz.2.1, hr.hasDimension.of_level⟩, hz.2.2.trans hδ⟩, hr⟩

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
    (hS : ∀ k, ∃ S, (N k).IsClock S (x k)) {b : κ → A}
    (hb : ∀ k, W.HasLoss x (P.problem C) {l | φ l < 0} (o.sgn (Ψ := Φ × ℝ)) k (b k)) :
    (((P.problem C).level (fun l _ => φ l) 0).number {z | z.2 ∈ W.withLimits x}
      (o.sgn (Ψ := Φ × ℝ)) : A) + ∑ k, b k = 0 := by
  have hCu {u : Λ → (M → FormSpace) → ℝ} (hu : F.theory.IsCondition u) (a : ℝ) :
      F.theory.IsCondition fun l A => (C l A, u l A - a) :=
    hC.prodMk (hu.comp (f := fun y => y.2 - a) (by fun_prop))
  choose S hS using hS
  refine number_add_sum_eq_zero (𝒞 := univ) hC hφ hc hP hS
    (fun _ _ => .of_forall fun _ _ => trivial)
    (fun u hu a z w hz hw hz' hw' h h' hr => ho.sgn_eq (hCu hu a) hz hw hz' hw' h h' hr)
    (fun δ hδ z hz hz' hr =>
      o.isRegular_level_div (F.theory.isCondition_of_contDiff hφ) hδ hz hz' hr)
    (fun U hU b r _ hb hd hreg hcompact hr => ?_) h1 h0 hr hb
  have := W.isInvariant_ofDimension (P := P) x hC 1 U
  rw [(hs U hU).sum_number_level_eq_zero hb hd (fun u _ => o.isSign (fun z hz => hz.1.1) u 0)
    (fun u hu g => ⟨_, _, _, ho.isEquivariant _ _ _ hC (fun z hz => hz.1.1) hu g⟩) hreg hcompact hr,
    Int.cast_zero]

omit [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] in
/-- Gauge transformations carry the linearised problems along. -/
theorem isEquivariant_one (hC : F.theory.IsCondition C) {K : Set (Λ × (M → FormSpace))}
    [(P.problem C).IsInvariant K] {u : Λ → (M → FormSpace) → ℝ} (hu : F.theory.IsCondition u)
    (g : F.boundedGaugeGroup) :
    ((P.problem C).level u 0).IsEquivariant
      (F.sliceSpaces P.isSmoothFamily_metric P.isCompact_core fun l _ hx => P.metric_eq_one l hx)
      (fun y : (P.problem C).SolutionSpace K => (y.parameter, y.field)) 1 g
      (conjugateJets g) (conjugateLp g.1) (conjugateLp g.1) where
  jetValue_apply J := by
    refine MetricBundle.jets_induction (P := fun J => F.imaginaryForms.jetValue
      (conjugateJets g J) = conjugateLp g.1 (F.imaginaryForms.jetValue J)) (isClosed_eq ?_ ?_)
        (fun J w _ hJ => Lp.ext ?_) J
    · exact F.imaginaryForms.jetValue.continuous.comp (conjugateJets g).continuous
    · exact (conjugateLp g.1).continuous.comp F.imaginaryForms.jetValue.continuous
    · filter_upwards [(isJet_conjugateJets g hJ).fst_ae_eq, hJ.fst_ae_eq,
        coeFn_conjugateLp g.1 (F.imaginaryForms.jetValue J)] with x h2 h3 h4
      exact h2.trans ((congrArg _ h3.symm).trans h4.symm)
  embedding_apply l w := F.embedding_conjugateLp _ _ _ l g.1 w
  difference_smul y y' := difference_gaugeTransform g.1 _ _
  isLinearization {y L L'} hL hL' := by
    have h2 := hL.gaugeTransform (((P.isGaugeInvariant_problem hC).level hu 0))
      y.isSolution.isField g
    have h3 : L' = (Problem.conjugateValue (Φ × ℝ) g.1).toContinuousLinearMap ∘L L ∘L
        (Problem.conjugateVariation Λ g).symm.toContinuousLinearMap :=
      ContinuousLinearMap.ext fun x => (congrArg (fun J => L' (x.1, J))
        ((conjugateJets g).apply_symm_apply x.2)).symm.trans (hL' x.1 _)
    exact h3 ▸ h2
  sgn_eq _ _ _ _ := rfl

open Classical in
/-- **The boundary formula without signs**, in a ring in which the numbers of the points at the
boundary of a curve add up to zero. -/
theorem HasBalancedCurves.number_level_add_sum_eq_zero {hC : F.theory.IsCondition C}
    {𝒞 : Set (Λ → (M → FormSpace) → ℝ)} (hsum : W.HasBalancedCurves (P := P) x A hC 𝒞 1) {φ : Λ → ℝ}
    {S : ∀ k, SliceTerm (N k).bundle} (hS : ∀ k, (N k).IsClock (S k) (x k))
    (h𝒞 : ∀ ρ δ, ∀ᶠ R in atTop, ∀ i, W.boundaryFunction S ρ R φ δ i ∈ 𝒞)
    (hφ : ContDiff ℝ ∞ φ) {c : ℝ} (hc : 0 < c)
    (hP : W.BreaksAtMostOnce (P.problem C) {l | φ l ≤ c} x)
    (h1 : (P.problem C).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ φ z.1 ≤ 0} 1)
    (h0 : ∀ k s, ∀ z ∈ (P.problem C).solutions (W.ofDimension (P.problem C) (update x k s) 0),
      φ z.1 ≠ 0)
    (hr : ((P.problem C).level (fun l _ => φ l) 0).IsRegularTo {z | z.2 ∈ W.withLimits x} 0)
    {b : κ → A}
    (hb : ∀ k, W.HasLoss x (P.problem C) {l | φ l < 0} 1 k (b k)) :
    (((P.problem C).level (fun l _ => φ l) 0).number {z | z.2 ∈ W.withLimits x} 1 : A) +
      ∑ k, b k = 0 := by
  have hCu {u : Λ → (M → FormSpace) → ℝ} (hu : F.theory.IsCondition u) (a : ℝ) :
      F.theory.IsCondition fun l A => (C l A, u l A - a) :=
    hC.prodMk (hu.comp (f := fun y => y.2 - a) (by fun_prop))
  refine number_add_sum_eq_zero hC hφ hc hP hS h𝒞
    (fun u hu a z w hz hw hz' hw' h h' hr => ⟨?_, rfl⟩) (fun δ hδ z hz hz' hr => ⟨?_, rfl⟩) hsum h1
    h0 hr hb
  · obtain ⟨l, A⟩ := z
    obtain ⟨l', B⟩ := w
    obtain rfl : l = l' := h
    exact hr.of_isGaugeEquivalent (P.isGaugeInvariant_problem (hCu hu a)) hz hw h'
  · obtain ⟨L, hL, hi⟩ := hr
    obtain ⟨k, hk, hku⟩ := (F.theory.isCondition_of_contDiff hφ).exists_contDiff hz'
    have hd := hk.differentiable two_ne_zero (z.1, 0)
    have h1 := hL.of_level.level (u := fun l _ => φ l) hku hd 0
    have h2 := hL.of_level.level (u := fun l _ => φ l / δ) (c := δ⁻¹ • k)
      (fun l J w hJ => by
        have h3 := hku l J w hJ
        rw [div_eq_inv_mul, h3]
        rfl) (hd.const_smul δ⁻¹) 0
    rw [fderiv_const_smul hd] at h2
    refine ⟨_, h2, isInvertible_withCondition_iff.2 ?_⟩
    rw [hL.eq h1, isInvertible_withCondition_iff] at hi
    exact (ContinuousLinearMap.isInvertible_equiv_comp (e := (ContinuousLinearEquiv.refl ℝ
      _).prodCongr (ContinuousLinearEquiv.smulLeft (Units.mk0 δ⁻¹ (inv_pos.2 hδ).ne')))).2 hi

open Classical in
/-- **The boundary formula modulo two.** -/
theorem parity_level_add_sum_eq_zero (hC : F.theory.IsCondition C) {φ : Λ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {c : ℝ} (hc : 0 < c)
    (hP : W.BreaksAtMostOnce (P.problem C) {l | φ l ≤ c} x)
    (hs : ∀ U : Set Λ, IsOpen U → haveI := W.isInvariant_ofDimension (P := P) x hC 1 U
      (P.problem C).HasSlices (F.sliceSpaces P.isSmoothFamily_metric P.isCompact_core
        fun l _ hx => P.metric_eq_one l hx) {z | z ∈ W.ofDimension (P.problem C) x 1 ∧ z.1 ∈ U}
          F.boundedGaugeGroup fun y : (P.problem C).SolutionSpace
            {z | z ∈ W.ofDimension (P.problem C) x 1 ∧ z.1 ∈ U} => (y.parameter, y.field))
    (h1 : (P.problem C).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ φ z.1 ≤ 0} 1)
    (h0 : ∀ k s, ∀ z ∈ (P.problem C).solutions (W.ofDimension (P.problem C) (update x k s) 0),
      φ z.1 ≠ 0)
    (hr : ((P.problem C).level (fun l _ => φ l) 0).IsRegularTo {z | z.2 ∈ W.withLimits x} 0)
    (hS : ∀ k, ∃ S, (N k).IsClock S (x k)) {b : κ → ZMod 2}
    (hb : ∀ k, W.HasLoss x (P.problem C) {l | φ l < 0} 1 k (b k)) :
    ((P.problem C).level (fun l _ => φ l) 0).parity {z | z.2 ∈ W.withLimits x} + ∑ k, b k = 0 := by
  choose S hS using hS
  refine HasBalancedCurves.number_level_add_sum_eq_zero (𝒞 := univ) (hC := hC)
    (fun U hU b r _ hb hd hreg hcompact hr => ?_) hS (fun _ _ => .of_forall fun _ _ => trivial) hφ
    hc hP h1 h0 hr hb
  have := W.isInvariant_ofDimension (P := P) x hC 1 U
  exact (Int.cast_sum _ _).trans ((hs U hU).sum_parity_level_eq_zero hb hd
    (fun u hu g => ⟨_, _, _, isEquivariant_one hC hu g⟩) hreg hcompact hr)

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
