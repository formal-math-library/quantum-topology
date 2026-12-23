/-
Solutions on four-orbifolds with longer and longer necks tend to pairs of solutions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.CalmHalves
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.FoundPairs
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NumberSum

/-!
# Regular families on long necks

On longer and longer necks let the families on both halves be regular, and let solutions of small
dimension have limits without bubbles there.  Then solutions of dimension at most zero tend to pairs
of solutions of dimension zero with the same limits on the neck, and in the end the families on the
whole are regular.  If there are several necks, this needs that each pair can be joined.

## Main results

* `FurtherProofs.Orbifold.LongNeck.IsStretching.hasPairLimits_of_hasInnerLimits`: the pairs.
* `FurtherProofs.Orbifold.LongNeck.IsStretching.eventually_isRegularOver_of_hasInnerLimits`:
  regular families.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I₂ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {ι : Type} {l : Filter ι}
  {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η]
  [Finite κ] [Finite κ'] {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ'']
  [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [FiniteDimensional ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ''] [FiniteDimensional ℝ Φ'']
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Λ'} {Q'' : Family F'' Λ''}
  {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}

/-- A property which holds in the end holds for all indices of a subset. -/
theorem exists_ultrafilter {l : Ultrafilter ι} {p : ι → Prop} (h : ∀ᶠ i in l, p i) :
    ∃ (S : Set ι) (l' : Ultrafilter S), map Subtype.val (l' : Filter S) = l ∧ ∀ i : S, p i := by
  have hS : range (Subtype.val : {i | p i} → ι) ∈ l := by
    rw [Subtype.range_val]
    exact h
  exact ⟨{i | p i}, l.comap Subtype.val_injective hS,
    by rw [Ultrafilter.coe_comap, map_comap_of_mem hS], fun i => i.2⟩

section One

variable {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {W : F.Ends N ε} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {P : Family F Λ}
  {C : Λ → (M → FormSpace) → Φ} {U : Set Λ} {x : ∀ k, (N k).CriticalClass}
  {z : Λ × (M → FormSpace)}

/-- The dimension with conditions and without them. -/
private theorem exists_hasDimension_trivial (hP : P.IsAdapted W)
    (hpos : ∀ y, IsStraight ((P.metric z.1).toFun y)) (hC : F.theory.IsCondition C)
    (hN : ∀ k, (N k).IsMorse) (hz : F.theory.IsField z.2) (h0 : (P.problem C).equation z = 0)
    (hx : z.2 ∈ W.withLimits x) :
    ∃ d : ℤ, (P.problem C).HasDimension z d ∧
      (P.problem fun _ _ => ()).HasDimension z (d + finrank ℝ Φ) := by
  have (k : κ) := (hN k).connectedSpace
  have hN' (k : κ) := (hN k).isRegular
  obtain ⟨c₀, c, h₀, -⟩ := Ends.exists_hasIndices W hN' hP
    (Q := fun k => (N k).perturbation) fun k => ⟨0, fun i A _ t y _ => by
      rcases i with i | i <;> exact one_smul ℝ _⟩
  obtain ⟨d, hd, h1⟩ := h₀.exists_hasDimension hN' hP hC hpos hz h0 hx
  obtain ⟨d', hd', h2⟩ := h₀.exists_hasDimension hN' hP
    (F.theory.isCondition_of_subsingleton fun (_ : Λ) _ => ()) hpos hz h0 hx
  have h3 : (d' : ℝ) = ((d + finrank ℝ Φ : ℤ) : ℝ) := by
    push_cast
    rw [h1, h2, finrank_zero_of_subsingleton (M := Unit), Nat.cast_zero]
    ring
  exact ⟨d, hd, by rwa [← show d' = d + finrank ℝ Φ by exact_mod_cast h3]⟩

end One

variable (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c) (hK : ∀ k, (K k).IsMorse)
  (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse) {ν ν' : ℕ} {U' : Set Λ'} {U'' : Set Λ''}
  (hL : Q'.HasInnerLimits W' (closure U') ν)
  (hR : Q''.HasInnerLimits W'' (closure U'') ν')
  (hΦ' : finrank ℝ Φ' < ν) (hΦ'' : finrank ℝ Φ'' < ν') (hQ' : Q'.IsRegularOver W' c' U' 0)
  (hQ'' : Q''.IsRegularOver W'' c'' U'' 0) {x : ∀ k, (N k).CriticalClass}
  {y : ∀ k, (N' k).CriticalClass}
include h hK hN hN' hL hR hΦ' hΦ'' hQ' hQ''

/-- **Pairs of solutions as limits** on one longer and longer neck, or if all pairs can be
joined. -/
theorem IsStretching.hasPairLimits_of_hasInnerLimits
    (hJ : Subsingleton η ∨ ∀ a b, W'.CanBeJoined W'' a b) :
    HasPairLimits l X W' W'' W (Q'.problem c') (Q''.problem c'')
      (fun i => (Q i).problem (c i)) (closure U' ×ˢ closure U'') x y := by
  intro l' z hl hz
  have hKN : ∀ k, (Sum.elim K N k).IsMorse := Sum.rec hK hN
  have hKN' : ∀ k, (Sum.elim K N' k).IsMorse := Sum.rec hK hN'
  have hc (k) : ConnectedSpace (Sum.elim K N k).Slice := (hKN k).connectedSpace
  have hc' (k) : ConnectedSpace (Sum.elim K N' k).Slice := (hKN' k).connectedSpace
  obtain ⟨S, l₁, hl₁, hS⟩ :=
    exists_ultrafilter (((h.tendsto.mono_left hl).eventually_gt_atTop 2).and hz)
  have h₁ := h.comp ((tendsto_map.mono_right hl₁.le).mono_right hl)
  obtain ⟨u, z', hz', z'', hz'', ht, B, B', hB, ha, hb⟩ := h₁.exists_isCalmLimit
    (fun i => one_lt_two.trans (hS i).1) hK hN hN' hL hR hQ' hQ'' hΦ' hΦ'' fun i => (hS i).2
  have hU : (z'.1, z''.1) ∈ closure U' ×ˢ closure U'' :=
    (isClosed_closure.prod isClosed_closure).mem_of_tendsto ht (.of_forall fun i => (hS i).2.1.2.2)
  have hB₁ (i : S) (x : L) (hx : s x < r i + 1) :=
    (hB i).eventuallyEq_left x (by linarith [(hS i).1])
  have hB₂ (i : S) (x : R) (hx : s' x < r i + 1) :=
    (hB i).eventuallyEq_right x (by linarith [(hS i).1])
  obtain ⟨a, b, ha', hb', hab, hc⟩ := exists_areMatched h₁.tendsto h₁.joinsEnds
    (hJ.elim (fun _ => canBeJoined_of_isCalmLimit h₁.tendsto h₁.joinsEnds
      (fun k => (hKN k).isRegular) (fun k => (hKN' k).isRegular) hB₁ hB₂ ha hb) fun hJ => hJ _ _)
    (fun k => (hKN k).isRegular) (fun k => (hKN' k).isRegular) (fun i => (hS i).2.1.1.isField.1)
    hB₁ hB₂ (fun k => rfl) ha hb
  obtain ⟨C, C', hC, hC', -⟩ := id hab
  refine ⟨u, (z'.1, a), (z''.1, b),
    Ends.mem_solutions_of_isAsymptotic hQ'.isCylindrical hQ'.isCondition hKN hz' ha' hC,
    Ends.mem_solutions_of_isAsymptotic hQ''.isCylindrical hQ''.isCondition hKN' hz'' hb' hC', hab,
    ?_, fun δ hδ => ?_⟩
  · rwa [← hl₁, tendsto_map'_iff]
  · rw [← hl₁, eventually_map]
    exact hc δ hδ

omit hΦ' hΦ'' in
/-- **Without conditions no dimension is negative** on long necks. -/
private theorem IsStretching.eventually_isRegularTo_neg (x : ∀ k, (N k).CriticalClass)
    (y : ∀ k, (N' k).CriticalClass) : ∀ᶠ i in l, ((Q i).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ (W i).withLimits (Sum.rec x y) ∧ z.1 ∈ closure U' ×ˢ closure U''} (-1) := by
  refine mem_iff_ultrafilter.2 fun l' hl => by_contra fun hn => ?_
  have h1 := Ultrafilter.eventually_not.2 hn
  simp only [Problem.IsRegularTo, not_forall] at h1
  obtain ⟨S, l₁, hl₁, hS⟩ :=
    exists_ultrafilter (((h.tendsto.mono_left hl).eventually_gt_atTop 1).and h1)
  have h₁ := h.comp ((tendsto_map.mono_right hl₁.le).mono_right hl)
  choose hr z hz D hD hF hd hs using hS
  have hNN' : ∀ k, (Sum.elim N N' k).IsMorse := Sum.rec hN hN'
  choose d hdc hdt using fun i => exists_hasDimension_trivial (h₁.isAdapted i)
    ((h₁.isGluedProblem i).forall_metric h₁.isCylindrical_left.isStraight
      h₁.isCylindrical_right.isStraight _) (h₁.isCondition i) hNN' (hz i).1.isField
      (hz i).1.equation_eq_zero (hz i).2.1
  have h2 (i : S) : d i + finrank ℝ (Φ' × Φ'') ≤ -1 :=
    (Ends.hasDimension_eq (hdt i) ⟨_, hD i, hF i, rfl⟩).trans_le (hd i)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, a, b, e, -, -, h3, h4, h5, -⟩ :=
    h₁.exists_hasDimension hr hK hN hN' hL hR hQ' hQ'' (fun i => (hz i).1.isField)
      (fun i => (hz i).1.equation_eq_zero) (fun i => (hz i).2.1) (fun i => (hz i).2.2) hdc
        ⟨-1, fun i => by linarith [h2 i]⟩
  have h6 : a + b + e ≤ -1 - (finrank ℝ Φ' + finrank ℝ Φ'') :=
    le_of_tendsto h3 (.of_forall fun i => by
      have h6 : (d i : ℝ) + finrank ℝ (Φ' × Φ'') ≤ -1 := by exact_mod_cast h2 i
      rw [finrank_prod] at h6
      push_cast at h6
      linarith)
  have h7 : -(finrank ℝ Φ' : ℝ) ≤ a := by
    by_contra ha
    obtain ⟨_, _, d, -, rfl, h7, -⟩ := h4 (by linarith [(ν.cast_nonneg : (0 : ℝ) ≤ ν)])
    exact ha (by exact_mod_cast h7)
  have h8 : -(finrank ℝ Φ'' : ℝ) ≤ b := by
    by_contra hb
    obtain ⟨_, _, d, -, rfl, h8, -⟩ := h5 (by linarith [(ν'.cast_nonneg : (0 : ℝ) ≤ ν')])
    exact hb (by exact_mod_cast h8)
  linarith [(e.cast_nonneg : (0 : ℝ) ≤ e)]

/-- **Families on long necks** are regular if the families on both halves are. -/
theorem IsStretching.eventually_isRegularOver_of_hasInnerLimits
    (hW' : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hW'' : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hJ : Subsingleton η ∨ ∀ a b, W'.CanBeJoined W'' a b)
    (hQ : ∀ i, (Q i).IsCylindrical (W i)) :
    ∀ᶠ i in l, (Q i).IsRegularOver (W i) (c i) (U' ×ˢ U'') 0 := by
  have hf (k) : Finite (N k).CriticalClass := (hN k).finite
  have hf' (k) : Finite (N' k).CriticalClass := (hN' k).finite
  have h1 : ∀ᶠ i in l, ∀ (x : ∀ k, (N k).CriticalClass) (y : ∀ k, (N' k).CriticalClass), _ ∧ _ :=
    eventually_all.2 fun x => eventually_all.2 fun y =>
      (h.eventually_isRegular_of_hasPairLimits hQ' hQ'' (h.hasPairLimits_of_hasInnerLimits hK hN hN'
        hL hR hΦ' hΦ'' hQ' hQ'' (x := x) (y := y) hJ) hK hN hN' hW' hW'').and
          (h.eventually_isRegularTo_neg hK hN hN' hL hR hQ' hQ'' x y)
  filter_upwards [h1] with i h1
  have hx (x : ∀ k, (Sum.elim N N' k).CriticalClass) :
      x = Sum.rec (fun k => x (.inl k)) fun k => x (.inr k) :=
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  refine ⟨hQ i, h.isCondition i, hQ'.isOpen.prod hQ''.isOpen, ?_, fun x z hz D hD hF hd => ?_,
    fun x => ?_, fun x z hz hfr => ?_⟩
  · rw [closure_prod_eq]
    exact hQ'.isCompact_closure.prod hQ''.isCompact_closure
  · rw [closure_prod_eq, hx x] at hz
    obtain ⟨D', hD', e, rfl⟩ := ((h1 _ _).1 z ⟨hz, _, hd, D, hD, hF, rfl⟩).1
    rw [hD.eq hD']
    exact e.surjective
  · rw [closure_prod_eq, hx x]
    exact (h1 _ _).2
  · have h2 : z.1 ∈ closure (U' ×ˢ U'') := hfr.1
    rw [closure_prod_eq] at h2
    rw [hx x] at hz
    refine hfr.2 ?_
    rw [(hQ'.isOpen.prod hQ''.isOpen).interior_eq]
    exact ((h1 _ _).1 z ⟨⟨hz.1, hz.2.1, h2⟩, 0, le_rfl, hz.2.2⟩).2

end FurtherProofs.Orbifold.LongNeck
