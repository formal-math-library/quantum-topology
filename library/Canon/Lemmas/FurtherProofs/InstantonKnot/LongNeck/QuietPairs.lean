/-
Solutions on longer and longer necks with little energy far from the cores tend to pairs of
solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.QuietHalves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.CoordinateChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ClosedJumps
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.PairLimits

/-!
# Quiet solutions on long necks

On longer and longer necks let the solutions on both halves be regular.  Solutions of dimension at
most seven tend to pairs of solutions with the same limits on the neck, or they have much energy in
some window of length one far from the cores.  This holds also for closed connected manifolds.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_areMatched_of_farWindows`: the pairs.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_areMatched_of_isRegularUpTo`: the same
  for equations without parameters.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

section Regular

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {P : Perturbation F}

/-- **Regular equations** are regular families. -/
theorem QuaternionBundle.Ends.IsRegularUpTo.isRegularOver {d : ℤ} (h : W.IsRegularUpTo P d)
    (hd : -1 ≤ d) : (P.family Unit).IsRegularOver W (fun _ _ => ()) univ d where
  isCylindrical := h.isCylindrical
  isCondition := F.theory.isCondition_of_subsingleton _
  isOpen := isOpen_univ
  isCompact_closure := isClosed_closure.isCompact
  isRegularTo x := (h.isRegularTo x).mono fun z hz => hz.1
  isRegularTo_neg x z hz L hL hF hi := h.isRegularTo x z ⟨hz.1, hz.2.1⟩ L hL hF (hi.trans hd)
  notMem_frontier x z _ := by simp

omit [J.Boundaryless] in
/-- Solutions without parameters are solutions with trivial parameters. -/
theorem mem_solutions_prod {A : M → FormSpace} {x : ∀ k, (N k).CriticalClass} {d : ℤ}
    (h : ((), A) ∈ P.problem.solutions (W.ofDimension P.problem x d)) :
    (((), ()), A) ∈ ((P.family (Unit × Unit)).problem fun _ _ => ((), ())).solutions
      (W.ofDimension ((P.family (Unit × Unit)).problem fun _ _ => ((), ())) x d) := by
  obtain ⟨hz, hx, L, hL, hF, rfl⟩ := h
  let e : (Unit × Unit) ≃L[ℝ] Unit := .equivOfInverse 0 0 (fun _ => rfl) fun _ => rfl
  obtain ⟨h1, h2⟩ := FloerAnalysis.isFredholm_equiv_comp hF
    (e.prodCongr (.refl ℝ F.theory.bundle.jets))
    ((ContinuousLinearEquiv.refl ℝ (Lp _ 2 T.volume)).prodCongr e.symm)
  exact ⟨(Problem.isSolution_change_iff e e.symm (z := (((), ()), A))).2 hz, hx,
    _, hL.change (z := (((), ()), A)) e e.symm, h1, h2⟩

end Regular

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R]
  [T2Space R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η]
  [Finite κ] [Finite κ'] {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ'']
  [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [Subsingleton Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ''] [Subsingleton Φ'']
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Λ'} {Q'' : Family F'' Λ''}
  {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}

/-- **Solutions on longer and longer necks tend to pairs of solutions**, or they have much energy in
some window far from the cores. -/
theorem IsStretching.exists_areMatched_of_farWindows
    (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c) (hK : ∀ k, (K k).IsMorse)
    (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse)
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hM : (∀ i, ∀ U : Set (M i), IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < (W i).time y) ∨
      IsEmpty κ ∧ IsEmpty κ' ∧ ∀ i, PreconnectedSpace (M i)) (hE : finrank ℝ E = 4)
    (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hE' : finrank ℝ E' = 3) {U' : Set Λ'}
    {U'' : Set Λ''}
    (hQ' : Q'.IsRegularOver W' c' U' 0) (hQ'' : Q''.IsRegularOver W'' c'' U'' 0) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∀ (x : ∀ k, (N k).CriticalClass) (y : ∀ k, (N' k).CriticalClass) (d : ℕ)
      (D : ℝ) (l' : Ultrafilter ι) (z : ∀ i, (Λ' × Λ'') × (M i → FormSpace)), d ≤ 7 → ↑l' ≤ l →
      (∀ᶠ i in l', (z i ∈ ((Q i).problem (c i)).solutions
        ((W i).ofDimension ((Q i).problem (c i)) (Sum.rec x y) d) ∧
          (z i).1 ∈ closure U' ×ˢ closure U'') ∧ ∀ U ∈ (X i).farWindows W' W'' D,
            ∫⁻ x in U, (F i).endDensity (fun _ => 1) (z i).2 x ∂(T i).volume ≤ e) →
      ∃ (u : ∀ k, (K k).CriticalClass) (d' d'' : ℕ), d' + d'' = d ∧
        ∃ z' ∈ (Q'.problem c').solutions (W'.ofDimension (Q'.problem c') (Sum.rec u x) d'),
        ∃ z'' ∈ (Q''.problem c'').solutions (W''.ofDimension (Q''.problem c'') (Sum.rec u y) d''),
          W'.AreMatched W'' z'.2 z''.2 ∧ Tendsto (fun i => (z i).1) l' (𝓝 (z'.1, z''.1)) ∧
          ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ i in l', ∃ g ∈ (F i).gaugeGroup,
            (T i).IsClose univ ((F i).gaugeTransform g (z i).2) ((X i).glue z'.2 z''.2) δ := by
  have hKN : ∀ k, (Sum.elim K N k).IsMorse := Sum.rec hK hN
  have hKN' : ∀ k, (Sum.elim K N' k).IsMorse := Sum.rec hK hN'
  have hc (k) : ConnectedSpace (Sum.elim K N k).Slice := (hKN k).connectedSpace
  have hc' (k) : ConnectedSpace (Sum.elim K N' k).Slice := (hKN' k).connectedSpace
  have hcK (k) : ConnectedSpace (K k).Slice := (hK k).connectedSpace
  obtain ⟨e₁, he₁, h1⟩ := SliceDatum.exists_forall_isQuietEnergy fun k => (hKN k).isRegular
  obtain ⟨e₂, he₂, h2⟩ := SliceDatum.exists_forall_isQuietEnergy fun k => (hKN' k).isRegular
  refine ⟨ENNReal.ofReal (min e₁ e₂), ENNReal.ofReal_pos.2 (lt_min he₁ he₂),
    fun x y d D l' z hd hl hz => ?_⟩
  obtain ⟨S, l₁, hl₁, hS⟩ :=
    exists_ultrafilter (((h.tendsto.mono_left hl).eventually_gt_atTop 2).and hz)
  have h₁ := h.comp ((tendsto_map.mono_right hl₁.le).mono_right hl)
  obtain ⟨u, d', d'', hdd, z', hz', z'', hz'', ht, hch, B, B', hB, ha, hb⟩ :=
    h₁.exists_isCalmLimit_of_isQuietEnergy (fun i => one_lt_two.trans (hS i).1) hK hN hN' hL hR hE
      hE₁ hE₂ hE' hQ' hQ'' (lt_min he₁ he₂).le (fun k => (h1 (.inl k)).mono (min_le_left _ _))
      (fun k => (h1 (.inr k)).mono (min_le_left _ _))
      (fun k => (h2 (.inr k)).mono (min_le_right _ _)) hd (fun i => (hS i).2.1)
      ⟨D, .of_forall fun i => (hS i).2.2⟩
  have hj : W'.CanBeJoined W'' z'.2 z''.2 := by
    rcases hM with hM | ⟨hκ, hκ', hM⟩
    · obtain ⟨i₀⟩ := l₁.nonempty_of_neBot
      exact (X i₀).canBeJoined (h.joinsEnds i₀) (h.hasOuterEnds i₀)
        ((W i₀).exists_mem_target (hM i₀)) _ _
    · obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.1 hch 1 one_pos).exists
      exact (X i).canBeJoined_of_charge (h.joinsEnds i) (h.hasOuterEnds i)
        (fun k => (hK k).isRegular) hz'.1.isField.1 hz'.2.1
        (hQ'.isCylindrical.isAdapted.exists_isSolutionAfter hz'.1.isField.1 hz'.1.equation_eq_zero)
        hz''.1.isField.1 hz''.2.1 (hQ''.isCylindrical.isAdapted.exists_isSolutionAfter
          hz''.1.isField.1 hz''.1.equation_eq_zero) (hS i).2.1.1.1.isField.1
            (by rwa [Real.dist_eq, abs_sub_comm] at hi)
  obtain ⟨a, b, ha', hb', hab, hc⟩ := exists_areMatched h₁.tendsto h₁.joinsEnds hj
    (fun k => (hKN k).isRegular) (fun k => (hKN' k).isRegular)
    (fun i => (hS i).2.1.1.1.isField.1)
    (fun i x hx => (hB i).eventuallyEq_left x (by linarith [(hS i).1]))
    (fun i x hx => (hB i).eventuallyEq_right x (by linarith [(hS i).1])) (fun k => rfl) ha hb
  obtain ⟨C, C', hC, hC', -⟩ := id hab
  refine ⟨u, d', d'', hdd, (z'.1, a),
    Ends.mem_solutions_of_isAsymptotic hQ'.isCylindrical hQ'.isCondition hKN hz' ha' hC, (z''.1, b),
    Ends.mem_solutions_of_isAsymptotic hQ''.isCylindrical hQ''.isCondition hKN' hz'' hb' hC', hab,
    ?_, fun δ hδ => ?_⟩
  · rwa [← hl₁, tendsto_map'_iff]
  · rw [← hl₁, eventually_map]
    exact hc δ hδ

variable {P' : Perturbation F'} {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)}

/-- **Solutions of regular equations on longer and longer necks** tend to pairs of solutions, or
they have much energy in some window far from the cores. -/
theorem IsStretching.exists_areMatched_of_isRegularUpTo
    (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
      (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hM : (∀ i, ∀ U : Set (M i), IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < (W i).time y) ∨
      IsEmpty κ ∧ IsEmpty κ' ∧ ∀ i, PreconnectedSpace (M i)) (hE : finrank ℝ E = 4)
    (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hE' : finrank ℝ E' = 3)
    (hP' : W'.IsRegularUpTo P' 0) (hP'' : W''.IsRegularUpTo P'' 0) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∀ (x : ∀ k, (N k).CriticalClass) (y : ∀ k, (N' k).CriticalClass) (d : ℕ)
      (D : ℝ) (l' : Ultrafilter ι) (A : ∀ i, M i → FormSpace), d ≤ 7 → ↑l' ≤ l →
      (∀ᶠ i in l', ((), A i) ∈ (P i).problem.solutions
        ((W i).ofDimension (P i).problem (Sum.rec x y) d) ∧ ∀ U ∈ (X i).farWindows W' W'' D,
          ∫⁻ x in U, (F i).endDensity (fun _ => 1) (A i) x ∂(T i).volume ≤ e) →
      ∃ (u : ∀ k, (K k).CriticalClass) (d' d'' : ℕ) (a : L → FormSpace) (b : R → FormSpace),
        d' + d'' = d ∧ ((), a) ∈ P'.problem.solutions (W'.ofDimension P'.problem (Sum.rec u x) d') ∧
        ((), b) ∈ P''.problem.solutions (W''.ofDimension P''.problem (Sum.rec u y) d'') ∧
          W'.AreMatched W'' a b ∧ ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ i in l', ∃ g ∈ (F i).gaugeGroup,
            (T i).IsClose univ ((F i).gaugeTransform g (A i)) ((X i).glue a b) δ := by
  obtain ⟨e, he, h1⟩ := h.exists_areMatched_of_farWindows (fun k => hP'.isMorse (.inl k))
    (fun k => hP'.isMorse (.inr k)) (fun k => hP''.isMorse (.inr k)) hL hR hM hE hE₁ hE₂ hE'
      (hP'.isRegularOver (by norm_num)) (hP''.isRegularOver (by norm_num))
  refine ⟨e, he, fun x y d D l' A hd hl hA => ?_⟩
  obtain ⟨u, d', d'', hdd, z', hz', z'', hz'', hm, -, hc⟩ := h1 x y d D l'
    (fun i => (((), ()), A i)) hd hl (hA.mono fun i hi =>
      ⟨⟨mem_solutions_prod hi.1, by simp⟩, hi.2⟩)
  exact ⟨u, d', d'', z'.2, z''.2, hdd, hz', hz'', hm, hc⟩

end LongNeck

end FurtherProofs.InstantonKnot
