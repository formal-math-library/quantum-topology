/-
Pairs of monopoles whose limits on a neck differ by gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.Energy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.WithLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.MatchedPairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.EndLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Transfer

/-!
# Twisted pairs

Two monopoles on the halves of a neck whose limits there have the same classes are matched after a
gauge transformation of the slices.  It is unique up to gauge transformations of the halves.  If one
half is changed by it, then the monopoles are matched, so each pair belongs to one spin-c structure
on the union.

## Main definition

* `FurtherProofs.MonopoleKnot.IsMatchedBy W W' v c c' a b`: the limits on the neck differ by the
  gauge transformations `v`.

## Main results

* `FurtherProofs.MonopoleKnot.exists_isMatchedBy`: monopoles with limits of the same classes.
* `FurtherProofs.MonopoleKnot.IsMatchedBy.exists_gauge`,
  `FurtherProofs.MonopoleKnot.IsMatchedBy.twist`: other gauge transformations of the slices.
* `FurtherProofs.MonopoleKnot.IsMatched.isMatchedBy`,
  `FurtherProofs.MonopoleKnot.IsMatchedBy.exists_isMatched`: matched pairs on the changed half.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H L] [IsManifold I ∞ L]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H' R] [IsManifold I' ∞ R]
  {T : MetricFrame I L 4} {T' : MetricFrame I' R 4} {S : SpincBundle T} {S' : SpincBundle T'}
  {K κ κ' : Type*} {N : K → SliceDatum} {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum}
  {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}

/-- After gauge transformations the fields `a` and `b` have limits on the neck which differ by the
gauge transformations `v k` of the slices, and limits of the classes `c` and `c'` at the other
ends. -/
def IsMatchedBy (W : S.Ends (Sum.elim N N₁) (Sum.elim ε ε₁))
    (W' : S'.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)) (v : ∀ k, (N k).Slice → ℂ)
    (c : ∀ k, (N₁ k).CriticalClass) (c' : ∀ k, (N₂ k).CriticalClass) (a : L → PairSpace)
    (b : R → PairSpace) : Prop :=
  ∃ (a' : L → PairSpace) (b' : R → PairSpace) (x : ∀ k, MonopoleFloer.Field (N k).Slice)
    (y : ∀ k, MonopoleFloer.Field (N₁ k).Slice) (z : ∀ k, MonopoleFloer.Field (N₂ k).Slice),
    IsGaugeEquivalent T a a' ∧ IsGaugeEquivalent T' b b' ∧ (∀ k, (N k).IsGenerator (x k)) ∧
    (∀ k, (c k).IsRepresentedBy (y k)) ∧
    (∀ k, (c' k).IsRepresentedBy (z k)) ∧
    SpincBundle.IsAsymptotic W.toEnd a' (fun | .inl k => x k | .inr k => y k) ∧
    SpincBundle.IsAsymptotic W'.toEnd b' (fun
      | .inl k => (gaugeField (N k).isLocalFrameOn (N k).field (v k) (x k) :
        MonopoleFloer.Field (N k).Slice)
      | .inr k => z k)

variable {W : S.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)}
  {W' : S'.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)} {v v' : ∀ k, (N k).Slice → ℂ}
  {c d : ∀ k, (N₁ k).CriticalClass} {c' d' : ∀ k, (N₂ k).CriticalClass} {a : L → PairSpace}
  {b : R → PairSpace}

/-- **The twist is unique** up to gauge transformations of the halves. -/
theorem IsMatchedBy.exists_gauge [Finite K] (h : IsMatchedBy W W' v c c' a b)
    (h' : IsMatchedBy W W' v' d d' a b) (hv : ∀ k, v k ∈ gaugeGroup (N k).Slice)
    (hv' : ∀ k, v' k ∈ gaugeGroup (N k).Slice) :
    ∃ (g : L → ℂ) (g' : R → ℂ), (ContMDiff I 𝓘(ℝ, ℂ) ∞ g ∧ ∀ x, ‖g x‖ = 1) ∧
      (ContMDiff I' 𝓘(ℝ, ℂ) ∞ g' ∧ ∀ x, ‖g' x‖ = 1) ∧ ∃ t₀, ∀ k t y, t₀ ≤ t →
        v' k y * g (W.map (.inl k) (ε k * t, y)) = g' (W'.map (.inl k) (ε' k * t, y)) * v k y := by
  obtain ⟨a₁, b₁, x, y, z, ha₁, hb₁, hx, -, -, h1, h2⟩ := h
  obtain ⟨a₂, b₂, x', y', z', ha₂, hb₂, hx', -, -, h1', h2'⟩ := h'
  obtain ⟨g, hg, hg1, hga⟩ := (equivalence_isGaugeEquivalent T).trans
    ((equivalence_isGaugeEquivalent T).symm ha₁) ha₂
  obtain ⟨g', hg', hg1', hgb⟩ := (equivalence_isGaugeEquivalent T').trans
    ((equivalence_isGaugeEquivalent T').symm hb₁) hb₂
  have hn (k : K) := SeibergWitten.contMDiff_direction (N k).isLocalFrameOn (N k).field
    (N k).contMDiff_field (N k).field_ne_zero
  have h3 (k : K) : ∃ q ∈ gaugeGroup (N k).Slice,
      gaugeField (N k).isLocalFrameOn (N k).field q (x k) = x' k ∧
        ∃ t₀, ∀ t y, t₀ ≤ ε k * t → g (W.map (.inl k) (t, y)) = q y := by
    obtain ⟨r, δ, hδ, h3⟩ := h1.2 (.inl k)
    obtain ⟨r', δ', hδ', h4⟩ := h1'.2 (.inl k)
    exact (W.toEnd (.inl k)).exists_gauge_map_eq h1.1 hg hg1 (hx k).smooth (hx' k).smooth
      hδ hδ' h3 (hga ▸ h4)
  have h4 (k : K) : ∃ q ∈ gaugeGroup (N k).Slice,
      gaugeField (N k).isLocalFrameOn (N k).field q
          (gaugeField (N k).isLocalFrameOn (N k).field (v k) (x k)) =
        gaugeField (N k).isLocalFrameOn (N k).field (v' k) (x' k) ∧
        ∃ t₀, ∀ t y, t₀ ≤ ε' k * t → g' (W'.map (.inl k) (t, y)) = q y := by
    obtain ⟨r, δ, hδ, h3⟩ := h2.2 (.inl k)
    obtain ⟨r', δ', hδ', h4⟩ := h2'.2 (.inl k)
    exact (W'.toEnd (.inl k)).exists_gauge_map_eq h2.1 hg' hg1'
      (isSmoothField_gaugeField (hn k) (hv k) (hx k).smooth)
      (isSmoothField_gaugeField (hn k) (hv' k) (hx' k).smooth) hδ hδ' h3 (hgb ▸ h4)
  choose q hq hqx t₀ ht₀ using h3
  choose q' hq' hqx' t₀' ht₀' using h4
  obtain ⟨B, hB⟩ := Finite.bddAbove_range t₀
  obtain ⟨B', hB'⟩ := Finite.bddAbove_range t₀'
  refine ⟨g, g', ⟨hg, hg1⟩, ⟨hg', hg1'⟩, max B B', fun k t y ht => ?_⟩
  have h5 : (fun y => v k y * q' k y) = fun y => q k y * v' k y := by
    refine eq_of_gaugeField_eq (he := (N k).isLocalFrameOn) (N k).field_ne_zero
      (mul_mem_gaugeGroup (hv k) (hq' k)) (mul_mem_gaugeGroup (hq k) (hv' k))
      (hx k).spinor_ne_zero ?_
    rw [← gaugeField_gaugeField (N k).field_ne_zero (hq' k) (hv k), hqx', ← hqx,
      gaugeField_gaugeField (N k).field_ne_zero (hv' k) (hq k)]
  rw [ht₀ k _ y, ht₀' k _ y, mul_comm, mul_comm (q' k y)]
  · exact (congrFun h5 y).symm
  · rw [← mul_assoc, show ε' k * ε' k = 1 from W'.sign_mul_self (.inl k), one_mul]
    exact (hB' ⟨k, rfl⟩).trans ((le_max_right B B').trans ht)
  · rw [← mul_assoc, show ε k * ε k = 1 from W.sign_mul_self (.inl k), one_mul]
    exact (hB ⟨k, rfl⟩).trans ((le_max_left B B').trans ht)

/-- Transforms by gauge transformations which do not depend on the time on the ends. -/
private theorem exists_isAsymptotic_gauge {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {ι : Type*} {N : ι → SliceDatum}
    {ε : ι → ℝ} {W : S.Ends N ε} {a : M → PairSpace} {x : ∀ k, MonopoleFloer.Field (N k).Slice}
    (h : SpincBundle.IsAsymptotic W.toEnd a x) (hx : ∀ k, IsSmoothField (x k)) {g : M → ℂ}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ x, ‖g x‖ = 1) {p : ∀ k, (N k).Slice → ℂ}
    (hp : ∀ k t y, 1 ≤ ε k * t → g (W.map k (t, y)) = p k y) :
    (∀ k, p k ∈ gaugeGroup (N k).Slice) ∧ SpincBundle.IsAsymptotic W.toEnd (gauge T g a) fun k =>
      (gaugeField (N k).isLocalFrameOn (N k).field (p k) (x k) :
        MonopoleFloer.Field (N k).Slice) := by
  have h1 (k : ι) : p k ∈ gaugeGroup (N k).Slice := by
    have h2 : ε k * ε k = 1 := W.sign_mul_self k
    have h3 := (W.toEnd k).mem_gaugeGroup hg hg1 (t := ε k) (h2.symm ▸ one_pos : 0 < ε k * ε k)
    exact (funext fun y => hp k (ε k) y h2.ge) ▸ h3
  refine ⟨h1, SpincBundle.isSmooth_gauge h.1 hg hg1, fun k => ?_⟩
  obtain ⟨r, δ, hδ, h2⟩ := h.2 k
  exact ⟨_, δ, hδ, h2.gauge h.1 (hx k) hg (h1 k) (hp k)⟩

/-- **Another twist** of the same fields, if there are gauge transformations of the halves with the
right limits. -/
theorem IsMatchedBy.twist (h : IsMatchedBy W W' v c c' a b)
    (hv : ∀ k, v k ∈ gaugeGroup (N k).Slice) (hv' : ∀ k, v' k ∈ gaugeGroup (N k).Slice)
    {g : L → ℂ} (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ x, ‖g x‖ = 1)
    {p : ∀ k, (Sum.elim N N₁ k).Slice → ℂ}
    (hp : ∀ k t y, 1 ≤ Sum.elim ε ε₁ k * t → g (W.map k (t, y)) = p k y)
    {g' : R → ℂ} (hg' : ContMDiff I' 𝓘(ℝ, ℂ) ∞ g') (hg1' : ∀ x, ‖g' x‖ = 1)
    {p' : ∀ k, (Sum.elim N N₂ k).Slice → ℂ}
    (hp' : ∀ k t y, 1 ≤ Sum.elim ε' ε₂ k * t → g' (W'.map k (t, y)) = p' k y)
    (hpp : ∀ k y, p (.inl k) y * v' k y = v k y * p' (.inl k) y) :
    IsMatchedBy W W' v' c c' a b := by
  obtain ⟨a₁, b₁, x, y, z, ha, hb, hx, hy, hz, h1, h2⟩ := h
  have hn (D : SliceDatum) := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field
    D.contMDiff_field D.field_ne_zero
  obtain ⟨hpg, h3⟩ := exists_isAsymptotic_gauge h1 (by
    rintro (k | k)
    exacts [(hx k).smooth, (hy k).isMonopole.smooth]) hg hg1 hp
  obtain ⟨hpg', h4⟩ := exists_isAsymptotic_gauge h2 (by
    rintro (k | k)
    exacts [isSmoothField_gaugeField (hn _) (hv k) (hx k).smooth, (hz k).isMonopole.smooth])
      hg' hg1' hp'
  refine ⟨gauge T g a₁, gauge T' g' b₁,
    fun k => gaugeField (N k).isLocalFrameOn (N k).field (p (.inl k)) (x k),
    fun k => gaugeField (N₁ k).isLocalFrameOn (N₁ k).field (p (.inr k)) (y k),
    fun k => gaugeField (N₂ k).isLocalFrameOn (N₂ k).field (p' (.inr k)) (z k),
    (equivalence_isGaugeEquivalent T).trans ha ⟨g, hg, hg1, rfl⟩,
    (equivalence_isGaugeEquivalent T').trans hb ⟨g', hg', hg1', rfl⟩,
    fun k => (hx k).gaugeField (hpg (.inl k)), fun k => (hy k).gaugeField (hpg (.inr k)),
    fun k => (hz k).gaugeField (hpg' (.inr k)), ?_, ?_⟩
  · exact (congrArg (SpincBundle.IsAsymptotic W.toEnd (gauge T g a₁)) (funext (by
      rintro (k | k) <;> rfl))).mp h3
  · refine (congrArg (SpincBundle.IsAsymptotic W'.toEnd (gauge T' g' b₁)) (funext ?_)).mp h4
    rintro (k | k)
    · exact (gaugeField_gaugeField (N k).field_ne_zero (hpg' (.inl k)) (hv k) _).trans
        (((gaugeField_gaugeField (N k).field_ne_zero (hv' k) (hpg (.inl k)) _).trans
          (congrArg (gaugeField _ _ · _) (funext (hpp k)))).symm)
    · rfl

section Twisted

variable {U : MetricFrame I' R 4} {S'' : SpincBundle U} {F : S'.Transport S''}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)} {η : ∀ k, (Sum.elim N N₂ k).Slice → Circle}
  (hF : F.IsFlat W' W'' η) (hη : ∀ k y, (η (.inl k) y : ℂ) = v k y)
include hF hη

/-- **Matched fields** on halves one of which is twisted. -/
theorem IsMatched.isMatchedBy {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Φ] [NormedAddCommGroup Φ']
    {P : Problem S.theory Λ Φ} {P' : Problem S''.theory Λ' Φ'} {z : Λ × (L → PairSpace)}
    {z' : Λ' × (R → PairSpace)} (h : IsMatched W W'' P P' c c' z z') :
    IsMatchedBy W W' v c c' z.2 (F.carry z'.2) := by
  obtain ⟨x, y, w, hx, hy, hw, h1, h2⟩ := h.exists_limits
  have hn (D : SliceDatum) := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field
    D.contMDiff_field D.field_ne_zero
  refine ⟨_, _, x, y, fun k => gaugeField (N₂ k).isLocalFrameOn (N₂ k).field
    (fun y => (η (.inr k) y : ℂ)) (w k), (equivalence_isGaugeEquivalent T).refl _,
    (equivalence_isGaugeEquivalent T').refl _, hx, hy, fun k =>
      (hw k).gaugeField (hF.mem_gaugeGroup (.inr k)), h1, (hF.isAsymptotic_carry_iff ?_ ?_).2 h2⟩
  · rintro (k | k)
    exacts [(hx k).smooth, (hw k).isMonopole.smooth]
  · rintro (k | k)
    · exact congrArg (gaugeField (N k).isLocalFrameOn (N k).field · (x k)) (funext (hη k))
    · rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I L] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I' R] [SigmaCompactSpace R] [T2Space R]

/-- **Solutions which are matched** after a twist. -/
theorem IsMatchedBy.exists_isMatched [Finite K] [Finite κ] [Finite κ']
    (h : IsMatchedBy W W' v c c' a b) {Λ Λ' Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    {P : S.Family Λ} {C : Λ → (L → PairSpace) → Φ} (hC : S.theory.IsCondition C)
    {P' : S'.Family Λ'} {P'' : S''.Family Λ'} (hP : F.Carries P' P'')
    {l : Λ} {l' : Λ'} (ha : (P.problem C).IsSolution (l, a))
    (hb : (P'.problem fun _ _ => ()).IsSolution (l', b)) :
    ∃ a' b', IsGaugeEquivalent T a a' ∧ IsGaugeEquivalent T' b (F.carry b') ∧
      IsMatched W W'' (P.problem C) (P''.problem fun _ _ => ()) c c' (l, a') (l', b') := by
  obtain ⟨a', b', x, y, z, ha', hb', hx, hy, hz, h1, h2⟩ := h
  let e := hP.transfer.isomorphism
  obtain ⟨b', rfl⟩ := e.field.surjective b'
  have hn (D : SliceDatum) := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field
    D.contMDiff_field D.field_ne_zero
  have hg (k : κ') := inv_mem_gaugeGroup (hF.mem_gaugeGroup (.inr k))
  have hv (k : K) : v k ∈ gaugeGroup (N k).Slice := funext (hη k) ▸ hF.mem_gaugeGroup (.inl k)
  have hy' (k : κ) : IsSmoothField (y k) := (hy k).isMonopole.smooth
  have hz' (k : κ') : IsSmoothField (z k) := (hz k).isMonopole.smooth
  have h3 : SpincBundle.IsAsymptotic W''.toEnd b' (fun
      | .inl k => x k
      | .inr k => (gaugeField (N₂ k).isLocalFrameOn (N₂ k).field (fun y => (η (.inr k) y : ℂ)⁻¹)
        (z k) : MonopoleFloer.Field (N₂ k).Slice)) := by
    refine (hF.isAsymptotic_carry_iff ?_ ?_).1 h2
    · rintro (k | k)
      exacts [(hx k).smooth, isSmoothField_gaugeField (hn _) (hg k) (hz' k)]
    · rintro (k | k)
      · exact congrArg (gaugeField (N k).isLocalFrameOn (N k).field · (x k)) (funext (hη k))
      · refine (gaugeField_gaugeField (N₂ k).field_ne_zero (hF.mem_gaugeGroup (.inr k)) (hg k)
          _).trans ((congrArg (gaugeField _ _ · (z k)) (funext fun y =>
            inv_mul_cancel₀ (η (.inr k) y).coe_ne_zero)).trans (gaugeField_one (z k)))
  have h4 : S.theory.IsField a' :=
    ⟨h1.1, SpincBundle.exists_norm_le_of_isAsymptotic W.isEndSystem h1.1 (by
      rintro (k | k)
      exacts [(hx k).smooth, hy' k]) h1.2⟩
  have h5 : S'.theory.IsField (e.field b') :=
    ⟨h2.1, SpincBundle.exists_norm_le_of_isAsymptotic W'.isEndSystem h2.1 (by
      rintro (k | k)
      exacts [isSmoothField_gaugeField (hn _) (hv k) (hx k).smooth, hz' k]) h2.2⟩
  exact ⟨a', b', ha', hb', {
    left := (((P.isGaugeInvariant_problem hC).isInvariant (K := univ) fun _ _ _ _ =>
      trivial).mem_solutions (z := (l, a)) ⟨ha, trivial⟩ h4 ha').1
    right := (e.isSolution_iff l' b').1 (((P'.isGaugeInvariant_problem
      (S'.theory.isCondition_of_contDiff contDiff_const)).isInvariant (K := univ)
      fun _ _ _ _ => trivial).mem_solutions (z := (l', b)) ⟨hb, trivial⟩ h5 hb').1
    exists_limits := ⟨x, y, _, hx, hy, fun k => (hz k).gaugeField (hg k), h1, h3⟩ }⟩

end Twisted

section Existence

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I L] [T2Space L] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I' R] [T2Space R]

omit [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I' R] [T2Space R] in
/-- **The limits of a solution are unique.** -/
theorem SpincBundle.Family.HasRegularSlices.eq_of_mem_withLimits [Finite κ] {Λ Φ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    {P : S.Family Λ} {C : Λ → (L → PairSpace) → Φ} {W : S.Ends N₁ ε₁} (hP : P.HasRegularSlices W C)
    {z : Λ × (L → PairSpace)} (hz : (P.problem C).IsSolution z)
    (hc : z.2 ∈ withLimits W.toEnd c) (hd : z.2 ∈ withLimits W.toEnd d) : c = d := by
  obtain ⟨R, -, hR⟩ := hP.hasEnds.isAdapted.exists_equation_eq W.isEndSystem
  refine MonopoleKnot.eq_of_mem_withLimits W.isEndSystem hP.isRegular hz.isField.1 hc hd (R := R)
    fun k t y ht => ?_
  have h1 := hR k z.1 z.2 _ y hz.isField.1 ht
  rw [← mul_assoc, (W.toEnd k).sign_mul_self, one_mul] at h1
  exact h1.symm.trans (congrFun hz.equation_eq_zero _)

/-- **Solutions with limits of the same classes** on the neck are matched by some twist. -/
theorem exists_isMatchedBy [Finite K] [Finite κ] [Finite κ'] {Λ Λ' Φ Φ' : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
    {P : S.Family Λ} {C : Λ → (L → PairSpace) → Φ} (hP : P.HasRegularSlices W C) {P' : S'.Family Λ'}
    {C' : Λ' → (R → PairSpace) → Φ'} (hP' : P'.HasRegularSlices W' C') {z : Λ × (L → PairSpace)}
    (hz : (P.problem C).IsSolution z) {z' : Λ' × (R → PairSpace)}
    (hz' : (P'.problem C').IsSolution z') {s : ∀ k, (N k).CriticalClass}
    (h : z.2 ∈ withLimits W.toEnd (Sum.rec s c)) (h' : z'.2 ∈ withLimits W'.toEnd (Sum.rec s c')) :
    ∃ v, (∀ k, v k ∈ gaugeGroup (N k).Slice) ∧ IsMatchedBy W W' v c c' z.2 z'.2 := by
  obtain ⟨a, -, ha, x, hx, h1⟩ := SpincBundle.Ends.exists_isAsymptotic_isRepresentedBy hP hz h
  obtain ⟨b, -, hb, y, hy, h2⟩ := SpincBundle.Ends.exists_isAsymptotic_isRepresentedBy hP' hz' h'
  have hx' (k : K) : (s k).IsRepresentedBy (x (.inl k)) := hx (.inl k)
  choose v hv hvx using fun k => (hx' k).iff.1 (hy (.inl k))
  refine ⟨v, hv, a, b, fun k => x (.inl k), fun k => x (.inr k), fun k => y (.inr k), ha, hb,
    fun k => (hx' k).isGenerator, fun k => hx (.inr k), fun k => hy (.inr k), ?_, ?_⟩
  · exact (congrArg (SpincBundle.IsAsymptotic W.toEnd a) (funext (by rintro (k | k) <;> rfl))).mp h1
  · refine (congrArg (SpincBundle.IsAsymptotic W'.toEnd b) (funext ?_)).mp h2
    rintro (k | k)
    exacts [hvx k, rfl]

end Existence

end FurtherProofs.MonopoleKnot
