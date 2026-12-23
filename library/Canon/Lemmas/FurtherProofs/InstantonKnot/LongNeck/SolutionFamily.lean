/-
Families of solutions on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedMembers
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NearFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SmallZeros

/-!
# Families of solutions on long necks

The solutions near a pair of solutions on the halves of a long neck are sums of the glued connection
and of small forms.  If the small forms for the halves have parameters, those on the long neck have
the pairs of parameters.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.IsSolutionFamily`: solutions with parameters.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_isSolutionFamily`: they exist.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold Filter MeasureTheory Metric
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η] [Finite κ] [Finite κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')}
  {P' : Perturbation F'} {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)}

/-- Solutions with trivial parameters are solutions without parameters. -/
theorem isSolution_prod_iff {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {P : Perturbation F} {z : (Unit × Unit) × (M → FormSpace)} :
    ((P.family (Unit × Unit)).problem fun _ _ => ((), ())).IsSolution z ↔
      P.problem.IsSolution ((), z.2) :=
  Problem.isSolution_change_iff (P := P.problem) (ContinuousLinearEquiv.prodUnique ℝ Unit Unit)
    (ContinuousLinearEquiv.prodUnique ℝ Unit Unit).symm

section

variable (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
    (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
  {k k' : ℕ} (hW' : W'.IsRegularUpTo P' k) (hW'' : W''.IsRegularUpTo P'' k')
  {u : ∀ k, (K k).CriticalClass} {x : ∀ k, (N k).CriticalClass} {y : ∀ k, (N' k).CriticalClass}
  {a : L → FormSpace} {b : R → FormSpace}
  (ha : ((), a) ∈ P'.problem.solutions (W'.ofDimension P'.problem (Sum.rec u x) k))
  (hb : ((), b) ∈ P''.problem.solutions (W''.ofDimension P''.problem (Sum.rec u y) k'))
  (hab : W'.AreMatched W'' a b) (hC' : ∃ C, F'.HasGap a C) (hC'' : ∃ C, F''.HasGap b C)
  {S : ∀ i, (Unit × Unit) × (F i).imaginaryForms.jets →
    Lp (ImaginaryForm 4) 2 (T i).volume × (Unit × Unit)}
  (hS : ∀ᶠ i in l, (((P i).family (Unit × Unit)).problem fun _ _ => ((), ())).IsSliceMap
    (((), ()), (X i).glue a b) (S i))
include h hW' hW'' ha hb hab hC' hC'' hS

set_option linter.unusedSectionVars false in
/-- **The small zeros** of the equation with gauge fixing near glued solutions are solutions with
the same limits at the outer ends. -/
theorem IsStretching.exists_eventually_mem_solutions : ∃ ρ > 0, ∀ᶠ i in l, ∀ v, ‖v‖ ≤ ρ →
    S i v = 0 → ∃ w, (F i).imaginaryForms.IsJet v.2.1 w ∧
      ((), (X i).glue a b + fun p => toForm (w p)) ∈ (P i).problem.solutions
        ((W i).ofDimension (P i).problem (Sum.rec x y) (k + k' : ℕ)) ∧
      (F i).theory.fixing (((P i).family (Unit × Unit)).metric ((), ())) ((X i).glue a b)
        (fun p => toForm (w p)) = 0 := by
  refine exists_eventually_forall fun l' hl' hv h0 => ?_
  have h1 := (h.comp hl').eventually_exists_isSolution ha.1 hb.1 hab hC' hC''
    (x := fun v => v.2) hv (S := fun v => S v.1) (hl'.eventually hS) h0
  have h2 := skolem.1 h1
  obtain ⟨w, hw⟩ := h2
  have h3 := (h.comp hl').eventually_mem_solutions hW' hW'' ha hb hab
    (A := fun v => (X v.1).glue a b + fun p => toForm (w v p)) (v := fun v => v.2.2)
    (squeeze_zero (fun _ => norm_nonneg _) (fun v => norm_snd_le v.2) hv)
    (hw.mono fun v hv => ⟨⟨_, hv.1, rfl⟩, isSolution_prod_iff.1 hv.2.1⟩)
  filter_upwards [hw, h3] with v h4 h5 using ⟨w v, h4.1, h5, h4.2.2⟩

set_option linter.unusedSectionVars false in
/-- **The solutions near glued solutions** are equivalent to sums with zeros that belong to a given
family. -/
theorem IsStretching.exists_eventually_mem_family {Θ : Type*} {U : Set Θ}
    {θ : ∀ i, Θ → (Unit × Unit) × (F i).imaginaryForms.jets} {ρ : ℝ} (hρ : 0 < ρ)
    (hθ : ∀ᶠ i in l, ∀ v, ‖v‖ ≤ ρ → S i v = 0 → ∃ p ∈ U, θ i p = v) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ᶠ i in l, ∀ A, (P i).problem.IsSolution ((), A) →
      (∃ u ∈ (F i).gaugeGroup,
        (T i).IsClose univ ((F i).gaugeTransform u A) ((X i).glue a b) ρ) →
      ∃ p ∈ U, ∃ w, (F i).imaginaryForms.IsJet (θ i p).2.1 w ∧
        (F i).IsGaugeEquivalent A ((X i).glue a b + fun p => toForm (w p)) := by
  obtain ⟨_, hC'⟩ := hC'
  obtain ⟨_, hC''⟩ := hC''
  have h1 := h.exists_eventually_exists_zero ha.1 hb.1 hab hS hC' hC'' (δ := ⟨ρ, hρ.le⟩) hρ
  obtain ⟨ρ₁, hρ₁, h1⟩ := h1
  refine ⟨ρ₁, hρ₁, ?_⟩
  filter_upwards [hθ, h1] with i h2 h3 A hA hA'
  have h3 := h3 (((), ()), A) (isSolution_prod_iff.2 hA)
    ((norm_eq_zero.2 (Subsingleton.elim _ _)).trans_le ρ₁.2) hA'
  obtain ⟨v, w, hv, hw, hAw, h0⟩ := h3
  have h4 : ‖((((), ()), v) : (Unit × Unit) × (F i).imaginaryForms.jets)‖ ≤ ρ :=
    (Prod.norm_mk _ _).trans_le
      (max_le ((norm_eq_zero.2 (Subsingleton.elim _ _)).trans_le hρ.le) hv)
  have h5 := h2 _ h4 h0
  obtain ⟨p, hp, h5⟩ := h5
  exact ⟨p, hp, w, by rwa [h5], hAw⟩

end

/-- **A family of solutions on long necks** with the parameters `Θ`, near the connections which are
glued from `a` and `b`.  The solution `γ i p` is the sum of the glued connection and of the form
`θ i p`, which tends to the one glued from `j' p.1` and `j'' p.2`.  Each solution near the glued
connections is equivalent to exactly one solution of the family. -/
structure IsSolutionFamily (l : Filter ι) (X : ∀ i, LongNeck T' s T'' s' (T i) (r i))
    (hF' : ∀ i, F'.imaginaryForms.IsIdentification (F i).imaginaryForms (X i).left)
    (hF'' : ∀ i, F''.imaginaryForms.IsIdentification (F i).imaginaryForms (X i).right)
    (P : ∀ i, Perturbation (F i)) (K : ∀ i, Set (Unit × (M i → FormSpace))) (a : L → FormSpace)
    (b : R → FormSpace) {Θ' Θ'' : Type*} [NormedAddCommGroup Θ'] [NormedSpace ℝ Θ']
    [NormedAddCommGroup Θ''] [NormedSpace ℝ Θ''] (j' : Θ' → F'.imaginaryForms.jets)
    (j'' : Θ'' → F''.imaginaryForms.jets) (Θ : Set (Θ' × Θ''))
    (θ : ∀ i, Θ' × Θ'' → (F i).imaginaryForms.jets) (γ : ∀ i, Θ' × Θ'' → M i → FormSpace) :
    Prop where
  mem : ∀ᶠ i in l, ∀ p ∈ Θ, ((), γ i p) ∈ (P i).problem.solutions (K i)
  isTranslate : ∀ᶠ i in l, ∀ p ∈ Θ,
    (F i).theory.IsTranslate ((), (X i).glue a b) ((), θ i p) ((), γ i p)
  contDiffAt : ∀ᶠ i in l, ∀ p ∈ Θ, ContDiffAt ℝ 1 (θ i) p
  eq_of_isGaugeEquivalent : ∀ᶠ i in l, ∀ p ∈ Θ, ∀ q ∈ Θ,
    (F i).IsGaugeEquivalent (γ i p) (γ i q) → p = q
  tendsto : ∀ p ∈ Θ, Tendsto (fun x : ι × (Θ' × Θ'') => ‖θ x.1 x.2 -
    ((X x.1).glueLeft (hF' x.1) (j' p.1) + (X x.1).swap.glueLeft (hF'' x.1) (j'' p.2))‖)
      (l ×ˢ 𝓝 p) (𝓝 0)
  tendsto_fderiv : ∀ p ∈ Θ, ∀ v, Tendsto (fun x : ι × (Θ' × Θ'') => ‖fderiv ℝ (θ x.1) x.2 v -
    ((X x.1).glueLeft (hF' x.1) (fderiv ℝ j' p.1 v.1) +
      (X x.1).swap.glueLeft (hF'' x.1) (fderiv ℝ j'' p.2 v.2))‖) (l ×ˢ 𝓝 p) (𝓝 0)
  exists_eventually_mem : ∀ U ∈ 𝓝 (0 : Θ' × Θ''), ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ᶠ i in l, ∀ A,
    (P i).problem.IsSolution ((), A) → (∃ u ∈ (F i).gaugeGroup,
      (T i).IsClose univ ((F i).gaugeTransform u A) ((X i).glue a b) ρ) →
        ∃ p ∈ U ∩ Θ, (F i).IsGaugeEquivalent A (γ i p)

set_option linter.unusedSectionVars false in
/-- **Families of solutions on long necks** from families of zeros on the halves. -/
theorem IsStretching.exists_isSolutionFamily [l.NeBot]
    (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
      (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    {k k' : ℕ} (hW' : W'.IsRegularUpTo P' k) (hW'' : W''.IsRegularUpTo P'' k')
    {u : ∀ k, (K k).CriticalClass} {x : ∀ k, (N k).CriticalClass} {y : ∀ k, (N' k).CriticalClass}
    {a : L → FormSpace} {b : R → FormSpace}
    (ha : ((), a) ∈ P'.problem.solutions (W'.ofDimension P'.problem (Sum.rec u x) k))
    (hb : ((), b) ∈ P''.problem.solutions (W''.ofDimension P''.problem (Sum.rec u y) k'))
    (hab : W'.AreMatched W'' a b) (hC' : ∃ C, F'.HasGap a C) (hC'' : ∃ C, F''.HasGap b C)
    {Θ' Θ'' : Type*} [NormedAddCommGroup Θ'] [NormedSpace ℝ Θ'] [FiniteDimensional ℝ Θ']
    [NormedAddCommGroup Θ''] [NormedSpace ℝ Θ''] [FiniteDimensional ℝ Θ'']
    {j' : Θ' → F'.imaginaryForms.jets} {j'' : Θ'' → F''.imaginaryForms.jets}
    (hj' : ∃ S', ContDiff ℝ 2 S' ∧ P'.problem.IsSliceMap ((), a) S' ∧
      IsRegularFamily S' (fun s => ((), j' s)) 0)
    (hj'' : ∃ S'', ContDiff ℝ 2 S'' ∧ P''.problem.IsSliceMap ((), b) S'' ∧
      IsRegularFamily S'' (fun s => ((), j'' s)) 0) {U : Set (Θ' × Θ'')} (hU : U ∈ 𝓝 0) :
    ∃ r > 0, closedBall 0 r ⊆ U ∧ ∃ θ γ, IsSolutionFamily l X
      (fun i => (h.isGluedProblem i).left.isIdentification_imaginaryForms)
      (fun i => (h.isGluedProblem i).right.isIdentification_imaginaryForms) P
      (fun i => (W i).ofDimension (P i).problem (Sum.rec x y) (k + k' : ℕ)) a b j' j''
      (closedBall 0 r) θ γ := by
  have : ProperSpace (Θ' × Θ'') := FiniteDimensional.proper_real _
  obtain ⟨S', hS'2, hS', hj'⟩ := hj'
  obtain ⟨S'', hS''2, hS'', hj''⟩ := hj''
  have h1 := h.exists_isSliceMap ha.1 hb.1 hab
  obtain ⟨S, hS⟩ := h1
  have h1 := h.exists_isZeroFamily ha.1 hb.1 hab hS ⟨hS'2, hS'⟩ ⟨hS''2, hS''⟩ hj' hj''
  obtain ⟨V, θ, h0, hθ, hnear⟩ := h1
  have h1 := h.exists_eventually_mem_solutions hW' hW'' ha hb hab hC' hC''
    (hS.mono fun _ hi => hi.2)
  obtain ⟨ρ₁, hρ₁, h1⟩ := h1
  have h2 := h.exists_eventually_eq_of_isGaugeEquivalent ha.1 hb.1 hab hC' hC''
  obtain ⟨ρ₂, hρ₂, h2⟩ := h2
  have h3 := hθ.exists_eventually_norm_le h.tendsto h0 hj'.contDiffAt.continuousAt
    hj'.apply_eq_zero hj''.contDiffAt.continuousAt hj''.apply_eq_zero (ρ := min ρ₁ ρ₂)
    (lt_min hρ₁ hρ₂)
  obtain ⟨V', hV', hV'V, h3⟩ := h3
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hU hV')
  have h3 := h3 _ (hrU.trans inter_subset_right) (isCompact_closedBall 0 r)
  have h6 (i : ι) (p : Θ' × Θ'') : ∃ w : M i → ImaginaryForm 4, ∀ w',
      (F i).imaginaryForms.IsJet (θ i p).2.1 w' → w' = w := by
    by_cases h : ∃ w, (F i).imaginaryForms.IsJet (θ i p).2.1 w
    · exact h.imp fun w hw w' hw' => hw'.section_eq hw
    · exact ⟨0, fun w hw => (h ⟨w, hw⟩).elim⟩
  choose w hw using h6
  have h7 : ∀ᶠ i in l, ∀ p ∈ closedBall 0 r, (F i).imaginaryForms.IsJet (θ i p).2.1 (w i p) ∧
      ((), (X i).glue a b + fun x => toForm (w i p x)) ∈ (P i).problem.solutions
        ((W i).ofDimension (P i).problem (Sum.rec x y) (k + k' : ℕ)) ∧
      (F i).theory.fixing (((P i).family (Unit × Unit)).metric ((), ())) ((X i).glue a b)
        (fun x => toForm (w i p x)) = 0 := by
    filter_upwards [h1, h3, hθ.apply_eq_zero] with i h1 h3 h6 p hp
    have h7 := h1 _ ((h3 p hp).trans (min_le_left _ _)) (h6 p (hV'V (hrU hp).2))
    obtain ⟨w', hw', h7⟩ := h7
    obtain rfl := hw i p w' hw'
    exact ⟨hw', h7⟩
  refine ⟨r, hr, hrU.trans inter_subset_left, fun i p => (θ i p).2,
    fun i p => (X i).glue a b + fun x => toForm (w i p x), h7.mono fun i hi p hp => (hi p hp).2.1,
    h7.mono fun i hi p hp => ⟨w i p, (hi p hp).1, rfl⟩,
    hθ.contDiffAt.mono fun i hi p hp => (hi p (hV'V (hrU hp).2)).snd, ?_, fun p hp => ?_,
    fun p hp v => ?_, fun N hN => ?_⟩
  · filter_upwards [h7, h3, h2, hθ.injOn] with i h7 h3 h2 h8 p hp q hq hpq
    have h9 {p} (hp : p ∈ closedBall 0 r) : ‖(θ i p).2‖ ≤ ρ₂ :=
      (norm_snd_le _).trans ((h3 p hp).trans (min_le_right _ _))
    have h10 := h2 _ _ _ _ (h7 p hp).1 (h7 q hq).1 (h9 hp) (h9 hq) (h7 p hp).2.2 (h7 q hq).2.2 hpq
    exact h8 (hV'V (hrU hp).2) (hV'V (hrU hq).2) (Prod.ext (Subsingleton.elim _ _) h10)
  · exact (hθ.tendsto_jets (hV'V (hrU hp).2)).1
  · exact (hθ.tendsto_jets (hV'V (hrU hp).2)).2 v
  · have h4 := hnear _ (inter_mem hN (closedBall_mem_nhds 0 hr))
    obtain ⟨ρ₃, hρ₃, h4⟩ := h4
    have h5 := h.exists_eventually_mem_family hW' hW'' ha hb hab hC' hC''
      (hS.mono fun _ hi => hi.2) (U := N ∩ closedBall 0 r) hρ₃ (h4.mono fun i hi v hv hv0 =>
        (hi v hv hv0).imp fun p hp => ⟨hp.1.1, hp.2⟩)
    obtain ⟨ρ₄, hρ₄, h5⟩ := h5
    refine ⟨ρ₄, hρ₄, ?_⟩
    filter_upwards [h5] with i h5 A hA hA'
    have h8 := h5 A hA hA'
    obtain ⟨p, hp, w', hw', h8⟩ := h8
    obtain rfl := hw i p w' hw'
    exact ⟨p, hp, h8⟩

end FurtherProofs.InstantonKnot.LongNeck
