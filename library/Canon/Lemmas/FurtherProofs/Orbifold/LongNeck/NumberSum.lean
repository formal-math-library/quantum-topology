/-
The numbers of solutions on four-orbifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JointGlue
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NearPairs
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OuterLimits
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.SeparatePairs
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.SolutionPairs
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.UniqueSolution

/-!
# The sum formula for long necks over orbifolds

On a four-orbifold with a long neck the number of solutions is a sum over the limits on the neck.
Each term is the product of the numbers of solutions on the halves with these limits, times a sign.

## Main definition

* `FurtherProofs.Orbifold.LongNeck.HasPairLimits`: solutions on longer and longer necks tend
  to pairs of solutions on the halves.

## Main results

* `FurtherProofs.Orbifold.LongNeck.IsStretching.eventually_isRegular_of_hasPairLimits`: the
  solutions are regular.
* `FurtherProofs.Orbifold.LongNeck.IsStretching.eventually_number_eq`: the sum formula.
* `FurtherProofs.Orbifold.LongNeck.IsStretching.eventually_number_one_eq`: the sum formula for
  numbers without signs.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

open QuaternionBundle
open FurtherProofs.InstantonKnot (ImaginaryForm Orientation gluedSign)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I₂ R] [MeasurableSpace R] [BorelSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η] [Finite κ] [Finite κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
  [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ''] [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ'] [FiniteDimensional ℝ Φ'] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
  [FiniteDimensional ℝ Φ''] {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Λ'} {Q'' : Family F'' Λ''}
  {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}

/-- A statement about all elements in the end may be proved for sequences along ultrafilters. -/
theorem eventually_forall_of_ultrafilter {l : Filter ι} {Y : ι → Type*}
    [∀ i, Nonempty (Y i)] {p q : ∀ i, Y i → Prop}
    (h : ∀ (l' : Ultrafilter ι) (y : ∀ i, Y i), ↑l' ≤ l → (∀ᶠ i in l', p i (y i)) →
      ∃ᶠ i in l', q i (y i)) : ∀ᶠ i in l, ∀ y, p i y → q i y := by
  by_contra hcon
  simp only [not_eventually, not_forall] at hcon
  have h0 := frequently_iff_neBot.1 hcon
  have h1 := Ultrafilter.of_le (l ⊓ 𝓟 {i | ∃ y, ∃ (_ : p i y), ¬q i y})
  choose! y hy hy' using fun i (hi : i ∈ {i | ∃ y, ∃ (_ : p i y), ¬q i y}) => hi
  have h2 : ∀ᶠ i in (Ultrafilter.of (l ⊓ 𝓟 {i | ∃ y, ∃ (_ : p i y), ¬q i y}) : Filter ι),
      i ∈ {i | ∃ y, ∃ (_ : p i y), ¬q i y} := h1 (mem_inf_of_right (mem_principal_self _))
  exact h _ y (h1.trans inf_le_left) (h2.mono hy) (h2.mono hy')

/-- The solutions `z i` on longer and longer necks **arise from the pair `p`** of solutions on the
halves. -/
structure IsGluedFrom (X : ∀ i, LongNeck T' s T'' s' (T i) (r i))
    (P : ∀ i, Problem (F i).theory (Λ' × Λ'') (Φ' × Φ'')) (l : Filter ι)
    (p : (Λ' × (L → FormSpace)) × (Λ'' × (R → FormSpace)))
    (z : ∀ i, (Λ' × Λ'') × (M i → FormSpace)) : Prop where
  exists_isTranslate : ∃ w : ∀ i, (Λ' × Λ'') × (F i).imaginaryForms.jets,
    Tendsto (fun i => ‖w i‖) l (𝓝 0) ∧ ∀ᶠ i in l,
      (F i).theory.IsTranslate ((p.1.1, p.2.1), (X i).glue p.1.2 p.2.2) (w i) (z i) ∧
        (P i).IsSolution (z i)
  tendsto : Tendsto (fun i => (z i).1) l (𝓝 (p.1.1, p.2.1))
  eventually_isClose (δ : ℝ≥0) : 0 < δ →
    ∀ᶠ i in l, (T i).IsClose univ (z i).2 ((X i).glue p.1.2 p.2.2) δ

section Pair

variable (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c) (hK : ∀ k, (K k).IsMorse)
  (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse)
  (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
  (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
  {U' : Set Λ'} {U'' : Set Λ''} {x : ∀ k, (N k).CriticalClass} {y : ∀ k, (N' k).CriticalClass}
  {u : ∀ k, (K k).CriticalClass} {p : (Λ' × (L → FormSpace)) × (Λ'' × (R → FormSpace))}
  (hp : IsRegularPair W' W'' (Q'.problem c') (Q''.problem c'') U' U'' x y u p)
include h hK hN hN' hL hR hp

omit [∀ i, T2Space (M i)] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Λ'']
  [FiniteDimensional ℝ Φ'] [FiniteDimensional ℝ Φ''] in
/-- The limits of the solutions of a pair. -/
theorem exists_limits_of_isRegularPair :
    ((∃ C, F'.HasGap p.1.2 C) ∧ ∃ C, F''.HasGap p.2.2 C) ∧
      ∃ (B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B})
        (B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}), (∀ k, B (.inl k) = B' (.inl k)) ∧
      (W'.IsAsymptotic p.1.2 (fun k => (B k).1) ∧ W''.IsAsymptotic p.2.2 fun k => (B' k).1) ∧
      (p.1.2 ∈ W'.near B ∧ p.2.2 ∈ W''.near B') ∧
      (fun k => (⟦B k⟧ : (Sum.elim K N k).CriticalClass)) = Sum.rec u x ∧
        (fun k => (⟦B' k⟧ : (Sum.elim K N' k).CriticalClass)) = Sum.rec u y := by
  obtain ⟨B₁, B₁', hB₁, hB₁', hBB₁⟩ := hp.areMatched
  obtain ⟨⟨-, -, hC'⟩, B, hB, hBu, hBn⟩ := Ends.exists_isCritical_of_isRegular h.isCylindrical_left
    h.isCondition_left (Sum.rec hK hN) hL hp.mem_left.1 hp.mem_left.2.1 hp.isRegular_left (.refl _)
    hB₁
  obtain ⟨⟨-, -, hC''⟩, B', hB', hBu', hBn'⟩ := Ends.exists_isCritical_of_isRegular
    h.isCylindrical_right h.isCondition_right (Sum.rec hK hN') hR hp.mem_right.1 hp.mem_right.2.1
    hp.isRegular_right (.refl _) hB₁'
  obtain rfl : (fun k => (B k).1) = B₁ := funext hB
  obtain rfl : (fun k => (B' k).1) = B₁' := funext hB'
  exact ⟨⟨hC', hC''⟩, B, B', fun k => Subtype.ext (hBB₁ k), ⟨hB₁, hB₁'⟩, ⟨hBn, hBn'⟩, hBu, hBu'⟩

omit [T2Space L] [T2Space R] [Finite η] [Finite κ] [Finite κ'] [FiniteDimensional ℝ Λ']
  [FiniteDimensional ℝ Λ''] [FiniteDimensional ℝ Φ'] [FiniteDimensional ℝ Φ''] hK hN hN' hL hR in
/-- Solutions which arise from a pair have its limits. -/
private theorem IsGluedFrom.eventually_mem_near {z : ∀ i, (Λ' × Λ'') × (M i → FormSpace)}
    (hz : IsGluedFrom X (fun i => (Q i).problem (c i)) l p z)
    {B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B}}
    {B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}} (hB : p.1.2 ∈ W'.near B)
    (hB' : p.2.2 ∈ W''.near B') : ∀ᶠ i in l, (z i).2 ∈ (W i).near (outerLimits B B') := by
  obtain ⟨w, -, hw⟩ := hz.exists_isTranslate
  filter_upwards [hw, hz.eventually_isClose 1 one_pos] with i hi h1
  have h2 := (hi.2.isField.1.1.sub ((X i).isConnection_glue
    (h.joinsEnds i).isIdentification_left (h.joinsEnds i).isIdentification_right
    hp.mem_left.1.isField.1 hp.mem_right.1.isField.1).1).stronglyMeasurable
  exact (h.hasOuterEnds i).mem_near (h.joinsEnds i) hB hB' ⟨⟨h2.aestronglyMeasurable,
    (h1.eLpNorm_le 2 (.inl rfl)).trans_lt ENNReal.coe_lt_top⟩, h1.exists_norm_le⟩

/-- **Solutions near a pair** of regular solutions on the halves. -/
theorem exists_solutions (hU' : IsOpen U') (hU'' : IsOpen U'') :
    ∃ z : ∀ i, (Λ' × Λ'') × (M i → FormSpace), IsGluedFrom X (fun i => (Q i).problem (c i)) l p z ∧
      (∀ᶠ i in l, z i ∈ ((Q i).problem (c i)).solutions
        {z | z.2 ∈ (W i).withLimits (Sum.rec x y) ∧ z.1 ∈ U' ×ˢ U''} ∧
      ((Q i).problem (c i)).IsRegular (z i)) ∧
      ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ᶠ i in l, ∀ y, ((Q i).problem (c i)).IsSolution y →
        ‖y.1 - (p.1.1, p.2.1)‖ ≤ ρ → (∃ u ∈ (F i).gaugeGroup,
          (T i).IsClose univ ((F i).gaugeTransform u y.2) ((X i).glue p.1.2 p.2.2) ρ) →
            y.1 = (z i).1 ∧ (F i).IsGaugeEquivalent y.2 (z i).2 := by
  obtain ⟨⟨hC', hC''⟩, B, B', hBB', -, ⟨hBn, hBn'⟩, hu, hu'⟩ :=
    exists_limits_of_isRegularPair h hK hN hN' hL hR hp
  obtain ⟨z, w, hw, hzt, hz, hzc, hzu⟩ := h.exists_isSolution hp.mem_left.1 hp.mem_right.1
    hp.isRegular_left hp.isRegular_right hp.areMatched hC' hC''
  have hg : IsGluedFrom X (fun i => (Q i).problem (c i)) l p z :=
    ⟨⟨w, hw, hz.mono fun i hi => ⟨hi.1, hi.2.1⟩⟩, hzt, hzc⟩
  refine ⟨z, hg, ?_, hzu⟩
  have hxy : (fun k => ⟦outerLimits B B' k⟧) =
      (Sum.rec x y : ∀ k, (Sum.elim N N' k).CriticalClass) :=
    funext (Sum.rec (fun k => congrFun hu (.inr k)) fun k => congrFun hu' (.inr k))
  filter_upwards [hz, hg.eventually_mem_near h hp hBn hBn', hzt.eventually
    ((hU'.prod hU'').mem_nhds ⟨hp.mem_left.2.2, hp.mem_right.2.2⟩)] with i hi h1 h2
  exact ⟨⟨hi.2.1, hxy ▸ (W i).near_subset _ h1, h2⟩, hi.2.2⟩

omit [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Λ''] [FiniteDimensional ℝ Φ']
  [FiniteDimensional ℝ Φ''] in
/-- Pairs of solutions which give near connections are jointly equivalent. -/
private theorem isJointlyEquivalent_of_frequently_isClose {u' : ∀ k, (K k).CriticalClass}
    {q : (Λ' × (L → FormSpace)) × (Λ'' × (R → FormSpace))}
    (hq : IsRegularPair W' W'' (Q'.problem c') (Q''.problem c'') U' U'' x y u' q)
    (hpq : ∀ δ : ℝ≥0, 0 < δ → ∃ᶠ i in l, ∃ u ∈ (F i).gaugeGroup,
      (T i).IsClose univ ((F i).gaugeTransform u ((X i).glue p.1.2 p.2.2))
        ((X i).glue q.1.2 q.2.2) δ) :
    W'.IsJointlyEquivalent W'' (p.1.2, p.2.2) (q.1.2, q.2.2) := by
  obtain ⟨-, B, B', hBB', hB, -⟩ := exists_limits_of_isRegularPair h hK hN hN' hL hR hp
  obtain ⟨-, B₁, B₁', hBB₁', hB₁, -⟩ := exists_limits_of_isRegularPair h hK hN hN' hL hR hq
  have (k : η) : ConnectedSpace (K k).Slice := (hK k).connectedSpace
  exact isJointlyEquivalent_of_frequently h.tendsto h.joinsEnds hp.mem_left.1.isField.1
    hp.mem_right.1.isField.1 hq.mem_left.1.isField.1 hq.mem_right.1.isField.1 hB.1 hB.2
    (fun k => congrArg Subtype.val (hBB' k)) hB₁.1 hB₁.2 (fun k => congrArg Subtype.val (hBB₁' k))
    (fun k => ⟨(B (.inl k)).2.1, (hK k).isRegular.exists_hasGap (B (.inl k)).2⟩) hpq

end Pair

/-- Solutions of dimension at most zero on longer and longer necks, with the limits `x` and `y` at
the outer ends and with parameters in `U`, tend to matched pairs of solutions of dimension zero. -/
def HasPairLimits (l : Filter ι) (X : ∀ i, LongNeck T' s T'' s' (T i) (r i))
    (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε'))
    (W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε'))
    (P' : Problem F'.theory Λ' Φ') (P'' : Problem F''.theory Λ'' Φ'')
    (P : ∀ i, Problem (F i).theory (Λ' × Λ'') (Φ' × Φ'')) (U : Set (Λ' × Λ''))
    (x : ∀ k, (N k).CriticalClass) (y : ∀ k, (N' k).CriticalClass) : Prop :=
  ∀ (l' : Ultrafilter ι) (z : ∀ i, (Λ' × Λ'') × (M i → FormSpace)), ↑l' ≤ l →
    (∀ᶠ i in l', z i ∈ (P i).solutions {z | z.2 ∈ (W i).withLimits (Sum.rec x y) ∧ z.1 ∈ U} ∧
      ∃ d ≤ 0, (P i).HasDimension (z i) d) →
    ∃ (u : ∀ k, (K k).CriticalClass) (z' : Λ' × (L → FormSpace)) (z'' : Λ'' × (R → FormSpace)),
      z' ∈ P'.solutions (W'.ofDimension P' (Sum.rec u x) 0) ∧
      z'' ∈ P''.solutions (W''.ofDimension P'' (Sum.rec u y) 0) ∧
      W'.AreMatched W'' z'.2 z''.2 ∧ Tendsto (fun i => (z i).1) l' (𝓝 (z'.1, z''.1)) ∧
      ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ i in l', ∃ g ∈ (F i).gaugeGroup,
        (T i).IsClose univ ((F i).gaugeTransform g (z i).2) ((X i).glue z'.2 z''.2) δ

section Regular

variable {U' : Set Λ'} {U'' : Set Λ''} (hQ' : Q'.IsRegularOver W' c' U' 0)
  (hQ'' : Q''.IsRegularOver W'' c'' U'' 0) {x : ∀ k, (N k).CriticalClass}
  {y : ∀ k, (N' k).CriticalClass}
  (hlim : HasPairLimits l X W' W'' W (Q'.problem c') (Q''.problem c'')
    (fun i => (Q i).problem (c i)) (closure U' ×ˢ closure U'') x y)
include hQ' hQ'' hlim

omit [T2Space L] [T2Space R] [∀ i, T2Space (M i)] [Finite η] [Finite κ] [Finite κ'] in
/-- The limits are regular pairs. -/
theorem exists_isRegularPair {l' : Ultrafilter ι} (hl' : ↑l' ≤ l)
    {w : ∀ i, (Λ' × Λ'') × (M i → FormSpace)}
    (hw : ∀ᶠ i in l', w i ∈ ((Q i).problem (c i)).solutions
      {z | z.2 ∈ (W i).withLimits (Sum.rec x y) ∧ z.1 ∈ closure U' ×ˢ closure U''} ∧
        ∃ d ≤ 0, ((Q i).problem (c i)).HasDimension (w i) d) :
    ∃ u p, IsRegularPair W' W'' (Q'.problem c') (Q''.problem c'') U' U'' x y u p ∧
      Tendsto (fun i => (w i).1) l' (𝓝 (p.1.1, p.2.1)) ∧ ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ i in l',
        ∃ g ∈ (F i).gaugeGroup, (T i).IsClose univ ((F i).gaugeTransform g (w i).2)
          ((X i).glue p.1.2 p.2.2) δ := by
  have : CompleteSpace Λ' := FiniteDimensional.complete ℝ Λ'
  have : CompleteSpace Λ'' := FiniteDimensional.complete ℝ Λ''
  have : CompleteSpace Φ' := FiniteDimensional.complete ℝ Φ'
  have : CompleteSpace Φ'' := FiniteDimensional.complete ℝ Φ''
  obtain ⟨u, z', z'', hz', hz'', hm, ht, hc⟩ := hlim l' w hl' hw
  obtain ⟨hc₁, hc₂⟩ : (z'.1, z''.1) ∈ closure U' ×ˢ closure U'' :=
    (isClosed_closure.prod isClosed_closure).mem_of_tendsto ht (hw.mono fun i hi => hi.1.2.2)
  refine ⟨u, (z', z''), ⟨⟨hz'.1, hz'.2.1, ?_⟩, ⟨hz''.1, hz''.2.1, ?_⟩, (hQ'.isRegularTo _).isRegular
    ⟨hz'.1, hz'.2.1, hc₁⟩ hz'.2.2 le_rfl, (hQ''.isRegularTo _).isRegular
      ⟨hz''.1, hz''.2.1, hc₂⟩ hz''.2.2 le_rfl, hm⟩, ht, hc⟩
  · exact not_not.1 fun h1 => hQ'.notMem_frontier _ z' hz' ⟨hc₁, by rwa [hQ'.isOpen.interior_eq]⟩
  · exact not_not.1 fun h1 => hQ''.notMem_frontier _ z'' hz''
      ⟨hc₂, by rwa [hQ''.isOpen.interior_eq]⟩

/-- **Solutions of dimension at most zero on long necks** are regular, and their parameters do not
come near the boundary. -/
theorem IsStretching.eventually_isRegular_of_hasPairLimits
    (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c) (hK : ∀ k, (K k).IsMorse)
    (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse)
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y) :
    ∀ᶠ i in l, ∀ z, z ∈ ((Q i).problem (c i)).solutions
      {z | z.2 ∈ (W i).withLimits (Sum.rec x y) ∧ z.1 ∈ closure U' ×ˢ closure U''} ∧
        (∃ d ≤ 0, ((Q i).problem (c i)).HasDimension z d) →
          ((Q i).problem (c i)).IsRegular z ∧ z.1 ∈ U' ×ˢ U'' := by
  refine eventually_forall_of_ultrafilter fun l' w hl' hw => Eventually.frequently ?_
  obtain ⟨u, p, hp, ht, hc⟩ := exists_isRegularPair hQ' hQ'' hlim hl' hw
  obtain ⟨⟨hC', hC''⟩, -⟩ := exists_limits_of_isRegularPair h hK hN hN' hL hR hp
  obtain ⟨z, _, -, -, hz, -, ρ, hρ, hzu⟩ := h.exists_isSolution hp.mem_left.1 hp.mem_right.1
    hp.isRegular_left hp.isRegular_right hp.areMatched hC' hC''
  filter_upwards [hw, (tendsto_iff_norm_sub_tendsto_zero.1 ht).eventually_le_const
    (NNReal.coe_pos.2 hρ), ht.eventually ((hQ'.isOpen.prod hQ''.isOpen).mem_nhds
      ⟨hp.mem_left.2.2, hp.mem_right.2.2⟩), hc ρ hρ, hz.filter_mono hl', hzu.filter_mono hl']
    with i hw h1 h2 h3 h4 h5
  obtain ⟨h6, h7⟩ := h5 _ hw.1.1 h1 h3
  refine ⟨?_, h2⟩
  have h8 := h4.2.2.of_isGaugeEquivalent ((Q i).isGaugeInvariant_problem (h.isCondition i))
    h4.2.1.isField hw.1.1.isField h7.symm
  rwa [← h6] at h8

end Regular

variable [SigmaCompactSpace L] [SigmaCompactSpace R] [∀ i, SigmaCompactSpace (M i)]

/-- The sum formula for numbers with the signs `σ i`.  The sign of a solution which arises from a
pair with the limits `u` on the neck is the product of the signs of the pair and of `a i u`. -/
private theorem IsStretching.eventually_count_eq (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
    (hK : ∀ k, (K k).IsMorse) (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse)
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hJ : ∀ a b, W'.CanBeJoined W'' a b)
    {U' : Set Λ'} {U'' : Set Λ''} (hQ' : Q'.IsRegularOver W' c' U' 0)
    (hQ'' : Q''.IsRegularOver W'' c'' U'' 0)
    {x : ∀ k, (N k).CriticalClass} {y : ∀ k, (N' k).CriticalClass}
    (hlim : HasPairLimits l X W' W'' W (Q'.problem c') (Q''.problem c'')
      (fun i => (Q i).problem (c i)) (closure U' ×ˢ closure U'') x y)
    {σ' : (∀ k, (K k).CriticalClass) → Λ' × (L → FormSpace) → ℤ}
    {σ'' : (∀ k, (K k).CriticalClass) → Λ'' × (R → FormSpace) → ℤ}
    {σ : ∀ i, (Λ' × Λ'') × (M i → FormSpace) → ℤ}
    (hσ' : ∀ u, (Q'.problem c').IsCounted
      {z | z.2 ∈ W'.withLimits (Sum.rec u x) ∧ z.1 ∈ U'} (σ' u))
    (hσ'' : ∀ u, (Q''.problem c'').IsCounted
      {z | z.2 ∈ W''.withLimits (Sum.rec u y) ∧ z.1 ∈ U''} (σ'' u))
    (hσ : ∀ i, ∀ z w : (Λ' × Λ'') × (M i → FormSpace), (F i).theory.IsField z.2 →
      (F i).theory.IsField w.2 → z.2 ∈ (W i).withLimits (Sum.rec x y) →
      w.2 ∈ (W i).withLimits (Sum.rec x y) → z.1 = w.1 → (F i).IsGaugeEquivalent z.2 w.2 →
      ((Q i).problem (c i)).IsRegular z → ((Q i).problem (c i)).IsRegular w ∧ σ i z = σ i w)
    {a : ι → (∀ k, (K k).CriticalClass) → ℤ}
    (ha : ∀ u p, IsRegularPair W' W'' (Q'.problem c') (Q''.problem c'') U' U'' x y u p → ∀ z,
      IsGluedFrom X (fun i => (Q i).problem (c i)) l p z → ∀ᶠ i in l,
        σ i (z i) = a i u * (σ' u p.1 * σ'' u p.2)) :
    ∀ᶠ i in l, ((Q i).problem (c i)).IsRegularTo
        {z | z.2 ∈ (W i).withLimits (Sum.rec x y) ∧ z.1 ∈ closure U' ×ˢ closure U''} 0 ∧
      (∀ z ∈ ((Q i).problem (c i)).solutions
        ((W i).ofDimension ((Q i).problem (c i)) (Sum.rec x y) 0), z.1 ∉ frontier (U' ×ˢ U'')) ∧
      ((Q i).problem (c i)).count {z | z.2 ∈ (W i).withLimits (Sum.rec x y) ∧ z.1 ∈ U' ×ˢ U''}
        (σ i) = Nat.card ((η → ℤˣ) ⧸ W'.neckSigns W'') * ∑ᶠ u : ∀ k, (K k).CriticalClass, a i u *
            ((Q'.problem c').count {z | z.2 ∈ W'.withLimits (Sum.rec u x) ∧ z.1 ∈ U'} (σ' u) *
              (Q''.problem c'').count {z | z.2 ∈ W''.withLimits (Sum.rec u y) ∧ z.1 ∈ U''}
                (σ'' u)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  have : CompleteSpace Λ' := FiniteDimensional.complete ℝ Λ'
  have : CompleteSpace Λ'' := FiniteDimensional.complete ℝ Λ''
  have : CompleteSpace Φ' := FiniteDimensional.complete ℝ Φ'
  have : CompleteSpace Φ'' := FiniteDimensional.complete ℝ Φ''
  obtain ⟨S, hS, hS', hS'', hsum⟩ := exists_regularPairs hK hN hN' hL hR h.isCylindrical_left
    h.isCylindrical_right hJ h.isCondition_left h.isCondition_right hσ' hσ''
  choose z hzg hz ρ hρ hzu using fun j : S => exists_solutions h hK hN hN' hL hR (hS j j.2)
    hQ'.isOpen hQ''.isOpen
  have hglue {u p} (hp : IsRegularPair W' W'' (Q'.problem c') (Q''.problem c'') U' U'' x y u p)
      (i : ι) : (F i).IsConnection ((X i).glue p.1.2 p.2.2) := (X i).isConnection_glue
    (h.joinsEnds i).isIdentification_left (h.joinsEnds i).isIdentification_right
    hp.mem_left.1.isField.1 hp.mem_right.1.isField.1
  -- there are no other solutions
  have key : ∀ᶠ i in l, ∀ w, w ∈ ((Q i).problem (c i)).solutions
      {z | z.2 ∈ (W i).withLimits (Sum.rec x y) ∧ z.1 ∈ closure U' ×ˢ closure U''} ∧
      (∃ d ≤ 0, ((Q i).problem (c i)).HasDimension w d) →
        ∃ j : S, (z j i).1 = w.1 ∧ (F i).IsGaugeEquivalent (z j i).2 w.2 := by
    refine eventually_forall_of_ultrafilter fun l' w hl' hw => ?_
    obtain ⟨u, p, hp, ht, hc⟩ := exists_isRegularPair hQ' hQ'' hlim hl' hw
    obtain ⟨j, hj, h1, h2, h3⟩ := hS'' u p hp
    have hρ' : 0 < ρ ⟨j, hj⟩ / 2 := half_pos (hρ _)
    have h4 := (eventually_exists_isClose_glue h.tendsto h.joinsEnds (hS j hj).mem_left.1.isField.1
      (hS j hj).mem_right.1.isField.1 (hS j hj).areMatched hp.areMatched h3 hρ').filter_mono hl'
    have h5 : ∀ᶠ i in l', ‖(w i).1 - (j.2.1.1, j.2.2.1)‖ ≤ ρ ⟨j, hj⟩ := by
      rw [h1, h2]
      exact ((tendsto_iff_norm_sub_tendsto_zero.1 ht).eventually_lt_const
        (NNReal.coe_pos.2 (hρ _))).mono fun _ => le_of_lt
    refine Eventually.frequently ?_
    filter_upwards [hw, h4, h5, hc _ hρ', (hzu ⟨j, hj⟩).filter_mono hl'] with i hw h4 h5 h6 h7
    have h8 := exists_isClose_trans hw.1.1.isField.1 (hglue hp i) (hglue (hS j hj) i) h6
      (exists_isClose_symm h4)
    rw [← ENNReal.coe_add, add_halves] at h8
    obtain ⟨h9, h10⟩ := h7 (w i) hw.1.1 h5 h8
    exact ⟨⟨j, hj⟩, h9.symm, h10.symm⟩
  -- different pairs give different solutions
  have hne (j k : S) (hjk : ∃ᶠ i in l, (z j i).1 = (z k i).1 ∧
      (F i).IsGaugeEquivalent (z j i).2 (z k i).2) : j = k := by
    have h1 := tendsto_nhds_unique_of_frequently_eq (hzg j).tendsto (hzg k).tendsto
      (hjk.mono fun i hi => hi.1)
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    refine Subtype.ext (hS' j j.2 k k.2 h2 h3 ?_)
    refine isJointlyEquivalent_of_frequently_isClose h hK hN hN' hL hR (hS j j.2) (hS k k.2)
      fun δ hδ => ?_
    refine (hjk.and_eventually ((hz j).and ((hz k).and
      (((hzg j).eventually_isClose _ (half_pos hδ)).and
        ((hzg k).eventually_isClose _ (half_pos hδ)))))).mono ?_
    rintro i ⟨⟨-, g, hg, h4⟩, h5, h6, h7, h8⟩
    have h9 := exists_isClose_trans (hglue (hS j j.2) i) h5.1.1.isField.1 (hglue (hS k k.2) i)
      (exists_isClose_symm ⟨1, one_mem _, by rwa [gaugeTransform_one]⟩) ⟨g, hg, by rwa [h4]⟩
    rwa [← ENNReal.coe_add, add_halves] at h9
  have hcount := Problem.eventually_count_eq_sum (P := fun i => (Q i).problem (c i))
    (K := fun i => {z | z.2 ∈ (W i).withLimits (Sum.rec x y) ∧ z.1 ∈ U' ×ˢ U''})
    (σ := σ) (z := z) (.of_forall fun i z hz w hw => hσ i z w hz.1.isField hw.1.isField hz.2.1
      hw.2.1) hz hne
    (key.mono fun i hi w hw hr => hi w ⟨⟨hw.1, hw.2.1, subset_closure hw.2.2.1,
      subset_closure hw.2.2.2⟩, 0, le_rfl, hr.hasDimension⟩)
  filter_upwards [h.eventually_isRegular_of_hasPairLimits hQ' hQ'' hlim hK hN hN' hL hR, hcount,
    eventually_all.2 fun j : S => ha _ _ (hS j j.2) _ (hzg j)] with i h1 h2 h3
  refine ⟨fun w hw L hL hF hd => ?_, fun w hw hfr => ?_, ?_⟩
  · obtain ⟨L', hL', e, rfl⟩ := (h1 w ⟨hw, _, hd, L, hL, hF, rfl⟩).1
    rw [hL.eq hL']
    exact e.surjective
  · have h4 : w.1 ∈ closure (U' ×ˢ U'') := hfr.1
    rw [closure_prod_eq] at h4
    refine hfr.2 ?_
    rw [(hQ'.isOpen.prod hQ''.isOpen).interior_eq]
    exact (h1 w ⟨⟨hw.1, hw.2.1, h4⟩, 0, le_rfl, hw.2.2⟩).2
  · refine h2.trans ((Finset.sum_congr rfl fun j _ => h3 j).trans (Eq.trans ?_ (hsum (a i))))
    exact Finset.sum_coe_sort S fun j => a i j.1 * (σ' j.1 j.2.1 * σ'' j.1 j.2.2)

/-- **The sum formula.**  On long necks the solutions of dimension at most zero are regular, and
their number is a sum over the limits `u` on the neck.  The terms are the products of the numbers of
solutions on the halves, times the signs `χ i u`.  Each pair of solutions on the halves counts as
often as there are signs on the necks, up to locally constant signs on the halves. -/
theorem IsStretching.eventually_number_eq (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
    (hK : ∀ k, (K k).IsMorse) (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse)
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hJ : ∀ a b, W'.CanBeJoined W'' a b)
    {U' : Set Λ'} {U'' : Set Λ''} (hQ' : Q'.IsRegularOver W' c' U' 0)
    (hQ'' : Q''.IsRegularOver W'' c'' U'' 0)
    {x : ∀ k, (N k).CriticalClass} {y : ∀ k, (N' k).CriticalClass}
    (hlim : HasPairLimits l X W' W'' W (Q'.problem c') (Q''.problem c'')
      (fun i => (Q i).problem (c i)) (closure U' ×ˢ closure U'') x y)
    {o' : ∀ x, Q'.Signs (W'.withLimits x)} {o'' : ∀ x, Q''.Signs (W''.withLimits x)}
    {o : ∀ i x, (Q i).Signs ((W i).withLimits x)} (ho : ∀ i x, (o i x).IsInvariant)
    (hf' : ∀ x, (Q'.problem c').IsCounted {z | z.2 ∈ W'.withLimits x ∧ z.1 ∈ U'}
      fun z => (o' x).sgn z ((Q'.problem c').linearization z))
    (hf'' : ∀ x, (Q''.problem c'').IsCounted {z | z.2 ∈ W''.withLimits x ∧ z.1 ∈ U''}
      fun z => (o'' x).sgn z ((Q''.problem c'').linearization z))
    {χ : ι → (∀ k, (K k).CriticalClass) → ℤ}
    (hχ : ∀ (l₁ : Λ') (l₂ : Λ'') (B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B})
      (B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}), (∀ k, B (.inl k) = B' (.inl k)) →
      (∀ k, (⟦B (.inr k)⟧ : (N k).CriticalClass) = x k) →
      (∀ k, (⟦B' (.inr k)⟧ : (N' k).CriticalClass) = y k) → ∃ U₁ ∈ 𝓝 l₁, ∃ U₂ ∈ 𝓝 l₂,
        Orientation.IsGlued l (fun i => (X i).pieces (ImaginaryForm 4)
          (h.isGluedProblem i).left.isIdentification_imaginaryForms
          (h.isGluedProblem i).right.isIdentification_imaginaryForms)
          (fun i _ _ => χ i fun k => ⟦B (.inl k)⟧)
          (fun i => (W i).nearSigns (o i) (U₁ ×ˢ U₂) (outerLimits B B'))
          (W'.nearSigns o' U₁ B) (W''.nearSigns o'' U₂ B')) :
    ∀ᶠ i in l, ((Q i).problem (c i)).IsRegularTo
        {z | z.2 ∈ (W i).withLimits (Sum.rec x y) ∧ z.1 ∈ closure U' ×ˢ closure U''} 0 ∧
      (∀ z ∈ ((Q i).problem (c i)).solutions
        ((W i).ofDimension ((Q i).problem (c i)) (Sum.rec x y) 0), z.1 ∉ frontier (U' ×ˢ U'')) ∧
      ((Q i).problem (c i)).number {z | z.2 ∈ (W i).withLimits (Sum.rec x y) ∧ z.1 ∈ U' ×ˢ U''}
        (o i (Sum.rec x y)).sgn = gluedSign Λ' Λ'' Φ' Φ'' *
          Nat.card ((η → ℤˣ) ⧸ W'.neckSigns W'') * ∑ᶠ u : ∀ k, (K k).CriticalClass, χ i u *
            ((Q'.problem c').number {z | z.2 ∈ W'.withLimits (Sum.rec u x) ∧ z.1 ∈ U'}
                (o' (Sum.rec u x)).sgn *
              (Q''.problem c'').number {z | z.2 ∈ W''.withLimits (Sum.rec u y) ∧ z.1 ∈ U''}
                (o'' (Sum.rec u y)).sgn) := by
  have hf (k) : Finite (K k).CriticalClass := (hK k).finite
  have := Fintype.ofFinite (∀ k, (K k).CriticalClass)
  refine (h.eventually_count_eq hK hN hN' hL hR hJ hQ' hQ'' hlim (fun u => hf' (Sum.rec u x))
    (fun u => hf'' (Sum.rec u y))
    (σ := fun i z => (o i (Sum.rec x y)).sgn z (((Q i).problem (c i)).linearization z))
    (fun i z w hz hw h1 h2 h3 h4 hr => (ho i _).sgn_eq (h.isCondition i) hz hw h1 h2 h3 h4 hr)
    (a := fun i u => gluedSign Λ' Λ'' Φ' Φ'' * χ i u) fun u p hp z hz => ?_).mono fun i hi =>
      ⟨hi.1, hi.2.1, hi.2.2.trans ?_⟩
  rotate_left
  · simp only [finsum_eq_sum_of_fintype, mul_assoc, ← Finset.mul_sum]
    exact mul_left_comm _ _ _
  · obtain ⟨⟨hC', hC''⟩, B, B', hBB', -, ⟨hBn, hBn'⟩, hu, hu'⟩ :=
      exists_limits_of_isRegularPair h hK hN hN' hL hR hp
    have hxy : (fun k => ⟦outerLimits B B' k⟧) =
        (Sum.rec x y : ∀ k, (Sum.elim N N' k).CriticalClass) :=
      funext (Sum.rec (fun k => congrFun hu (.inr k)) fun k => congrFun hu' (.inr k))
    obtain ⟨U₁, hU₁, U₂, hU₂, hg⟩ := hχ p.1.1 p.2.1 B B' hBB' (fun k => congrFun hu (.inr k))
      fun k => congrFun hu' (.inr k)
    obtain ⟨w, hw, hwz⟩ := hz.exists_isTranslate
    have hzn := hz.eventually_mem_near h hp hBn hBn'
    have hzU : ∀ᶠ i in l, (z i).1 ∈ U₁ ×ˢ U₂ := hz.tendsto.eventually (prod_mem_nhds hU₁ hU₂)
    filter_upwards [hzn, hzU, h.eventually_sgn_eq hp.mem_left.1 hp.mem_right.1 hp.isRegular_left
      hp.isRegular_right hp.areMatched hw (hwz.mono fun i hi => ⟨hi.1, hi.2.isField⟩) hg
      ⟨mem_of_mem_nhds hU₁, hBn⟩ ⟨mem_of_mem_nhds hU₂, hBn'⟩
      (hzU.mp (hzn.mono fun i h1 h2 => ⟨h2, h1⟩))] with i h1 h2 h3
    rw [Ends.sgn_nearSigns hxy h2 h1, Ends.sgn_nearSigns hu (mem_of_mem_nhds hU₁) hBn,
      Ends.sgn_nearSigns hu' (mem_of_mem_nhds hU₂) hBn'] at h3
    exact (funext fun k => congrFun hu (.inl k) :
      (fun k => (⟦B (.inl k)⟧ : (K k).CriticalClass)) = u) ▸ h3

/-- **The sum formula for numbers without signs.** -/
theorem IsStretching.eventually_number_one_eq (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
    (hK : ∀ k, (K k).IsMorse) (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse)
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hJ : ∀ a b, W'.CanBeJoined W'' a b)
    {U' : Set Λ'} {U'' : Set Λ''} (hQ' : Q'.IsRegularOver W' c' U' 0)
    (hQ'' : Q''.IsRegularOver W'' c'' U'' 0)
    {x : ∀ k, (N k).CriticalClass} {y : ∀ k, (N' k).CriticalClass}
    (hlim : HasPairLimits l X W' W'' W (Q'.problem c') (Q''.problem c'')
      (fun i => (Q i).problem (c i)) (closure U' ×ˢ closure U'') x y)
    (hf' : ∀ x, (Q'.problem c').IsCounted {z | z.2 ∈ W'.withLimits x ∧ z.1 ∈ U'} 1)
    (hf'' : ∀ x, (Q''.problem c'').IsCounted {z | z.2 ∈ W''.withLimits x ∧ z.1 ∈ U''} 1) :
    ∀ᶠ i in l, ((Q i).problem (c i)).IsRegularTo
        {z | z.2 ∈ (W i).withLimits (Sum.rec x y) ∧ z.1 ∈ closure U' ×ˢ closure U''} 0 ∧
      (∀ z ∈ ((Q i).problem (c i)).solutions
        ((W i).ofDimension ((Q i).problem (c i)) (Sum.rec x y) 0), z.1 ∉ frontier (U' ×ˢ U'')) ∧
      ((Q i).problem (c i)).number {z | z.2 ∈ (W i).withLimits (Sum.rec x y) ∧ z.1 ∈ U' ×ˢ U''} 1 =
        Nat.card ((η → ℤˣ) ⧸ W'.neckSigns W'') * ∑ᶠ u : ∀ k, (K k).CriticalClass,
          (Q'.problem c').number {z | z.2 ∈ W'.withLimits (Sum.rec u x) ∧ z.1 ∈ U'} 1 *
            (Q''.problem c'').number {z | z.2 ∈ W''.withLimits (Sum.rec u y) ∧ z.1 ∈ U''} 1 := by
  refine (h.eventually_count_eq hK hN hN' hL hR hJ hQ' hQ'' hlim (fun u => hf' (Sum.rec u x))
    (fun u => hf'' (Sum.rec u y)) (σ := fun _ => 1) (fun i z w hz hw _ _ h1 h2 hr => ⟨?_, rfl⟩)
    (a := 1) fun u p hp z hz => .of_forall fun i => by simp).mono fun i hi =>
      ⟨hi.1, hi.2.1, hi.2.2.trans (by simp only [Pi.one_apply, one_mul]; rfl)⟩
  obtain ⟨k, A⟩ := z
  obtain ⟨k', B⟩ := w
  obtain rfl : k = k' := h1
  exact hr.of_isGaugeEquivalent ((Q i).isGaugeInvariant_problem (h.isCondition i)) hz hw h2

end FurtherProofs.Orbifold.LongNeck
