/-
On two long necks the least dimensions of solutions have sums.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.DoubleLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.RegularFamilies
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.DimensionsFrom
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckIndices
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.OuterFamily

/-!
# Dimensions on two long necks

Three four-manifolds are joined in a row by two necks, and both lengths tend to infinity,
independently of each other.  The equations are those of the pieces.  If the solutions on the pieces
have at least the dimensions `m₁`, `m₂` and `m₃`, then those on the whole have at least the
dimension `m₁ + m₂ + m₃` once both necks are long enough.

Otherwise there are solutions of small dimension on longer and longer necks.  Their dimensions bound
their charges, so they have limits on the pieces.  In the limit they lose only instantons and
trajectories, which do not have negative dimension.

## Main results

* `FurtherProofs.InstantonKnot.Family.HasDimensionsFrom.le_add`: least dimensions and charges.
* `FurtherProofs.InstantonKnot.LongNeck.IsDoubleStretching.eventually_hasDimensionsFrom`.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

/-- Ultrafilters for properties which hold frequently. -/
private theorem exists_ultrafilter {ι : Type*} {l : Filter ι} {p : ι → Prop}
    (h : ∃ᶠ i in l, p i) : ∃ (S : Set ι) (l' : Ultrafilter S) (ψ : S → ι), Tendsto ψ l' l ∧
      ∀ i, p (ψ i) := by
  have : (comap (Subtype.val : {i | p i} → ι) l).NeBot :=
    comap_neBot_iff_frequently.2 (h.mono fun i hi => ⟨⟨i, hi⟩, rfl⟩)
  exact ⟨{i | p i}, .of (comap Subtype.val l), Subtype.val,
    tendsto_comap.mono_left (Ultrafilter.of_le _), fun i => i.2⟩

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section One

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ]

variable [I.Boundaryless] [J.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} {U : Set Λ} {m : ℤ} {z' : Λ × (M → FormSpace)}

/-- **The least dimension of solutions** bounds their charges. -/
theorem Family.HasDimensionsFrom.le_add {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
    [∀ k, ConnectedSpace (N k).Slice] {W : F.Ends N ε} (hU : P.HasDimensionsFrom W U m)
    (hN : ∀ k, (N k).term.IsRegular) (hP : P.IsCylindrical W)
    {c₀ : (∀ k, (N k).CriticalClass) → ℝ} (h₀ : W.HasIndices P.fixedTerm c₀)
    {z : Λ × (M → FormSpace)} (hz : z.1 ∈ U) {x : ∀ k, (N k).CriticalClass}
    (hA : F.theory.IsField z.2) (he : (P.problem fun _ _ => (0 : Unit)).equation z = 0)
    (hx : z.2 ∈ W.withLimits x) : (m : ℝ) ≤ 8 * F.charge z.2 + c₀ x + finrank ℝ Λ := by
  obtain ⟨d, hd, hd'⟩ := h₀.exists_hasDimension hN hP.isAdapted
    (F.theory.isCondition_of_subsingleton fun (_ : Λ) _ => ()) (hP.posDef z.1) hA he hx
  have h1 : m ≤ d := hU z ⟨⟨hA, he, rfl⟩, hx, hd⟩ hz
  rw [finrank_zero_of_subsingleton (M := Unit), Nat.cast_zero, sub_zero] at hd'
  rw [← hd']
  exact_mod_cast h1

/-- The dimension of a limit on one half. -/
private theorem QuaternionBundle.Ends.IsHalfLimit.le_add {η κ : Type*} [Finite η] [Finite κ]
    {K : η → SliceDatum J} {N : κ → SliceDatum J} {σ : ℝ} {ε : κ → ℝ}
    [∀ k, ConnectedSpace (Sum.elim K N k).Slice]
    {W : F.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}
    (hN : ∀ k, (Sum.elim K N k).term.IsRegular) (hP : P.IsCylindrical W)
    (hU : P.HasDimensionsFrom W U m) {c₀ : (∀ k, (Sum.elim K N k).CriticalClass) → ℝ}
    (h₀ : W.HasIndices P.fixedTerm c₀)
    {c : ∀ k, (Sum.elim K N k).CriticalClass → (Sum.elim K N k).CriticalClass → ℝ}
    (hc : ∀ k, (Sum.elim K N k).IsGrading (c k))
    (hadd : ∀ x y, c₀ y = c₀ x + ∑ᶠ k, if 0 < (Sum.elim (fun _ => σ) ε k : ℝ) then c k (x k) (y k)
      else c k (y k) (x k)) {ι : Type*} {l : Filter ι} {z : ι → Λ × (M → FormSpace)} {t : ι → ℝ}
    {x : ∀ k, (N k).CriticalClass} {u : ∀ k, (Sum.elim K N k).CriticalClass} {n : ℕ} {q : κ → ℝ}
    (h : W.IsHalfLimit (P.problem fun _ _ => (0 : Unit)) l z t x z' u n q) (hz' : z'.1 ∈ U)
    {ξ : ∀ k, (K k).CriticalClass} {p : η → ℝ}
    (hp : ∀ k, ∃ D a b, if 0 < σ then (K k).IsChain l D b (ξ k) a (u (.inl k)) (p k) else
      (K k).IsChain l D b (u (.inl k)) a (ξ k) (p k)) :
    (m : ℝ) ≤ 8 * (F.charge z'.2 + n + ∑ᶠ k, q k + ∑ᶠ k, p k) + c₀ (Sum.rec ξ x) +
      finrank ℝ Λ := by
  have := Fintype.ofFinite η
  have := Fintype.ofFinite κ
  have h1 := hU.le_add hN hP h₀ hz' h.isField h.equation_eq_zero h.mem_withLimits
  have h2 (k : η) : 0 ≤ 8 * p k + if 0 < σ then c (.inl k) (u (.inl k)) (ξ k) else
      c (.inl k) (ξ k) (u (.inl k)) := by
    obtain ⟨D, a, b, h2⟩ := hp k
    split_ifs at h2 ⊢ <;> obtain ⟨d, hd⟩ := h2.exists_nat (hc (.inl k)) <;> rw [hd] <;>
      exact d.cast_nonneg
  have h3 (k : κ) : 0 ≤ 8 * q k + if 0 < ε k then c (.inr k) (u (.inr k)) (x k) else
      c (.inr k) (x k) (u (.inr k)) := by
    obtain ⟨d, hd⟩ := (h.isBrokenAfter k).exists_nat (hc (.inr k))
    exact d.cast_nonneg.trans_eq hd.symm
  have h4 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => h2 k
  have h5 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => h3 k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h4 h5
  have h6 := hadd u (Sum.rec ξ x)
  rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type] at h6
  have h7 : c₀ (Sum.rec ξ x) = c₀ u + ((∑ k, if 0 < σ then c (.inl k) (u (.inl k)) (ξ k) else
      c (.inl k) (ξ k) (u (.inl k))) + ∑ k, if 0 < ε k then c (.inr k) (u (.inr k)) (x k) else
        c (.inr k) (x k) (u (.inr k))) := h6
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have h8 : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

end One

variable {L₁ : Type*} [TopologicalSpace L₁] [ChartedSpace H L₁] [IsManifold I ∞ L₁]
  [MeasurableSpace L₁] [BorelSpace L₁] [T2Space L₁] [SigmaCompactSpace L₁]
  {L₂ : Type*} [TopologicalSpace L₂] [ChartedSpace H L₂] [IsManifold I ∞ L₂]
  [MeasurableSpace L₂] [BorelSpace L₂] [T2Space L₂] [SigmaCompactSpace L₂]
  {L₃ : Type*} [TopologicalSpace L₃] [ChartedSpace H L₃] [IsManifold I ∞ L₃]
  [MeasurableSpace L₃] [BorelSpace L₃] [T2Space L₃] [SigmaCompactSpace L₃]
  {T₁ : MetricFrame I L₁ 4} {T₂ : MetricFrame I L₂ 4} {T₃ : MetricFrame I L₃ 4} {s₁ : L₁ → ℝ}
  {s₂ : L₂ → ℝ} {s₃ : L₃ → ℝ} {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂}
  {F₃ : QuaternionBundle T₃} {η η' κ κ' : Type*} {K : η → SliceDatum J} {K' : η' → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W₁ : F₁.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W₂ : F₂.Ends (Sum.elim K' K) (Sum.elim (fun _ => 1) fun _ => -1)}
  {W₃ : F₃.Ends (Sum.elim K' N') (Sum.elim (fun _ => -1) ε')} {ι : Type*} {l : Filter ι}
  {r r' : ι → ℝ} {R : ι → Type*} [∀ i, TopologicalSpace (R i)] [∀ i, ChartedSpace H (R i)]
  [∀ i, IsManifold I ∞ (R i)] [∀ i, MeasurableSpace (R i)] [∀ i, BorelSpace (R i)]
  [∀ i, T2Space (R i)] [∀ i, SigmaCompactSpace (R i)] {T' : ∀ i, MetricFrame I (R i) 4}
  {s' : ∀ i, R i → ℝ} {F' : ∀ i, QuaternionBundle (T' i)} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, T2Space (M i)]
  [∀ i, SigmaCompactSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {X : ∀ i, LongNeck T₁ s₁ (T' i) (s' i) (T i) (r i)} {Y : ∀ i, LongNeck T₂ s₂ T₃ s₃ (T' i) (r' i)}
  {W' : ∀ i, (F' i).Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Λ₁ Λ₂ Λ₃ : Type*} [NormedAddCommGroup Λ₁]
  [NormedSpace ℝ Λ₁] [NormedAddCommGroup Λ₂] [NormedSpace ℝ Λ₂] [NormedAddCommGroup Λ₃]
  [NormedSpace ℝ Λ₃]
  {P₁ : Family F₁ Λ₁} {P₂ : Family F₂ Λ₂} {P₃ : Family F₃ Λ₃}
  {P' : ∀ i, Family (F' i) (Λ₂ × Λ₃)} {P : ∀ i, Family (F i) (Λ₁ × Λ₂ × Λ₃)}
  [Finite η] [Finite η'] [Finite κ] [Finite κ'] [I.Boundaryless] [J.Boundaryless]

/-- The numbers of the whole are the sums of those of the pieces.  They do not depend on the lengths
of the necks, also if there are no limits on these. -/
private theorem LongNeck.IsDoubleStretching.exists_forall_eq
    (h : IsDoubleStretching l X Y W₁ W₂ W₃ W' W P₁ P₂ P₃ P' P)
    (hK : ∀ k, (K k).term.IsRegular) (hK' : ∀ k, (K' k).term.IsRegular)
    (hN : ∀ k, (N k).term.IsRegular) (hN' : ∀ k, (N' k).term.IsRegular)
    (hP : ∀ i, (P i).IsAdapted (W i)) {c₁ : (∀ k, (Sum.elim K N k).CriticalClass) → ℝ}
    (h₁ : W₁.HasIndices P₁.fixedTerm c₁) {c₂ : (∀ k, (Sum.elim K' K k).CriticalClass) → ℝ}
    (h₂ : W₂.HasIndices P₂.fixedTerm c₂) {c₃ : (∀ k, (Sum.elim K' N' k).CriticalClass) → ℝ}
    (h₃ : W₃.HasIndices P₃.fixedTerm c₃) (x : ∀ k, (Sum.elim N N' k).CriticalClass) :
    ∃ C, (∀ i c, (W i).HasIndices (P i).fixedTerm c → c x = C) ∧
      ∀ u : ∀ k, (Sum.elim K' K k).CriticalClass,
        c₁ (Sum.rec (fun k => u (.inr k)) fun k => x (.inl k)) + (c₂ u +
          c₃ (Sum.rec (fun k => u (.inl k)) fun k => x (.inr k))) = C := by
  cases nonempty_fintype η
  cases nonempty_fintype η'
  cases nonempty_fintype κ
  cases nonempty_fintype κ'
  obtain ⟨δ, g, g', f, f'⟩ := ((eventually_all.2 fun k => (K k).eventually_hasGap).and
    ((eventually_all.2 fun k => (K' k).eventually_hasGap).and
      ((eventually_all.2 fun k => (N k).eventually_hasGap).and
        (eventually_all.2 fun k => (N' k).eventually_hasGap)))).exists
  refine ⟨W₁.innerPart δ + (W₂.innerPart δ + W₃.innerPart δ) +
    ∑ k, Sum.elim ε ε' k * (Sum.elim N N' k).limitPart δ (x k), fun i c hc => ?_, fun u => ?_⟩
  · rw [hc.eq_innerPart_add (Sum.rec hN hN') (hP i) (Sum.rec f f'),
      (h.joinsEnds_left i).innerPart_eq_add (h.hasOuterEnds_left i) g f f',
      (h.joinsEnds_right i).innerPart_eq_add (h.hasOuterEnds_right i) g' g f']
  · rw [h₁.eq_innerPart_add (Sum.rec hK hN) h.isCylindrical₁.isAdapted (Sum.rec g f),
      h₂.eq_innerPart_add (Sum.rec hK' hK) h.isCylindrical₂.isAdapted (Sum.rec g' g),
      h₃.eq_innerPart_add (Sum.rec hK' hN') h.isCylindrical₃.isAdapted (Sum.rec g' f')]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, neg_one_mul,
      Finset.sum_neg_distrib]
    ring

variable [FiniteDimensional ℝ Λ₁] [FiniteDimensional ℝ Λ₂] [FiniteDimensional ℝ Λ₃]

/-- There are no sequences of solutions of small dimension. -/
private theorem LongNeck.IsDoubleStretching.false_of_lt {l : Ultrafilter ι}
    (h : IsDoubleStretching l X Y W₁ W₂ W₃ W' W P₁ P₂ P₃ P' P) (hr : ∀ i, 1 < r i)
    (hr' : ∀ i, 1 < r' i) (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hK : ∀ k, (K k).IsMorse) (hK' : ∀ k, (K' k).IsMorse) (hN : ∀ k, (N k).IsMorse)
    (hN' : ∀ k, (N' k).IsMorse)
    (hL₁ : ∀ U : Set L₁, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₁.time y)
    (hL₂ : ∀ U : Set L₂, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₂.time y)
    (hL₃ : ∀ U : Set L₃, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₃.time y)
    {U₁ : Set Λ₁} {U₂ : Set Λ₂} {U₃ : Set Λ₃} (hU₁ : IsCompact U₁) (hU₂ : IsCompact U₂)
    (hU₃ : IsCompact U₃) {m₁ m₂ m₃ : ℤ} (h₁ : P₁.HasDimensionsFrom W₁ U₁ m₁)
    (h₂ : P₂.HasDimensionsFrom W₂ U₂ m₂) (h₃ : P₃.HasDimensionsFrom W₃ U₃ m₃)
    {x : ∀ k, (Sum.elim N N' k).CriticalClass} {d : ι → ℤ}
    {z : ∀ i, (Λ₁ × Λ₂ × Λ₃) × (M i → FormSpace)}
    (hz : ∀ i, z i ∈ ((P i).problem fun _ _ => ()).solutions
      ((W i).ofDimension ((P i).problem fun _ _ => ()) x (d i)))
    (hzU : ∀ i, (z i).1 ∈ U₁ ×ˢ U₂ ×ˢ U₃) (hd : ∀ i, d i < m₁ + m₂ + m₃) : False := by
  have k₁ (k : η) := (hK k).connectedSpace
  have k₂ (k : η') := (hK' k).connectedSpace
  have k₃ (k : κ) := (hN k).connectedSpace
  have k₄ (k : κ') := (hN' k).connectedSpace
  have e₁ : ∀ k, (Sum.elim K N k).IsMorse := Sum.rec hK hN
  have e₂ : ∀ k, (Sum.elim K' K k).IsMorse := Sum.rec hK' hK
  have e₃ : ∀ k, (Sum.elim K' N' k).IsMorse := Sum.rec hK' hN'
  have e₄ : ∀ k, (Sum.elim N N' k).IsMorse := Sum.rec hN hN'
  have k₅ k := (e₁ k).connectedSpace
  have k₆ k := (e₂ k).connectedSpace
  have k₇ k := (e₃ k).connectedSpace
  have k₈ k := (e₄ k).connectedSpace
  -- the equations on the outer ends
  have hP' (i : ι) : (P' i).IsAdapted (W' i) := (h.isGluedProblem_right i).isAdapted
    (h.joinsEnds_right i) (h.hasOuterEnds_right i) h.isCylindrical₂.isAdapted
    h.isCylindrical₃.isAdapted
  have hP (i : ι) : (P i).IsAdapted (W i) := (h.isGluedProblem_left i).isAdapted
    (h.joinsEnds_left i) (h.hasOuterEnds_left i) h.isCylindrical₁.isAdapted (hP' i)
  have hp (i : ι) := (h.isGluedProblem_left i).posDef h.isCylindrical₁.posDef
    ((h.isGluedProblem_right i).posDef h.isCylindrical₂.posDef h.isCylindrical₃.posDef)
  -- the numbers
  have hS (N : SliceDatum J) : ∃ R, ∀ i, (N.cylinder.toEnd i).IsSliceTermAfter
      N.perturbation.toFun R :=
    ⟨0, fun i A _ t y _ => by rcases i with i | i <;> exact one_smul ℝ _⟩
  obtain ⟨c₁, g₁, a₁, d₁, d₁', j₁⟩ := W₁.exists_hasIndices hE hE' (fun k => (e₁ k).isRegular)
    h.isCylindrical₁.isAdapted fun k => hS _
  obtain ⟨c₂, -, a₂, -⟩ := W₂.exists_hasIndices hE hE' (fun k => (e₂ k).isRegular)
    h.isCylindrical₂.isAdapted fun k => hS _
  obtain ⟨c₃, g₃, a₃, d₃, d₃', j₃⟩ := W₃.exists_hasIndices hE hE' (fun k => (e₃ k).isRegular)
    h.isCylindrical₃.isAdapted fun k => hS _
  obtain ⟨C, hC, hC'⟩ := h.exists_forall_eq (fun k => (hK k).isRegular) (fun k => (hK' k).isRegular)
    (fun k => (hN k).isRegular) (fun k => (hN' k).isRegular) hP a₁ a₂ a₃ x
  have hq (i : ι) : (F i).charge (z i).2 ≤ 8⁻¹ * (m₁ + m₂ + m₃ - 1 - C -
      (finrank ℝ Λ₁ + (finrank ℝ Λ₂ + finrank ℝ Λ₃))) := by
    obtain ⟨c₀, -, a₀, -⟩ := (W i).exists_hasIndices hE hE' (fun k => (e₄ k).isRegular) (hP i)
      fun k => hS _
    obtain ⟨d', h7, h8⟩ := a₀.exists_hasDimension (fun k => (e₄ k).isRegular) (hP i)
      ((F i).theory.isCondition_of_subsingleton fun (_ : Λ₁ × Λ₂ × Λ₃) _ => ()) (hp i (z i).1)
        (hz i).1.isField (hz i).1.equation_eq_zero (hz i).2.1
    obtain rfl := Ends.hasDimension_eq (hz i).2.2 h7
    have h9 : (d i : ℝ) ≤ m₁ + m₂ + m₃ - 1 := by exact_mod_cast Int.le_sub_one_of_lt (hd i)
    rw [h8, hC i c₀ a₀, finrank_prod, finrank_prod, finrank_zero_of_subsingleton (M := Unit)] at h9
    push_cast at h9
    linarith
  -- the limits
  have hs (i : ι) (k : κ ⊕ κ') : ∃ R, ((W i).toEnd k).IsSolutionAfter (z i).2 R :=
    ((hP i).exists_forall_isSolutionAfter fun _ _ => ()).imp fun R hR =>
      hR (z i) (hz i).1.isField.1 (hz i).1.equation_eq_zero k
  obtain ⟨l₀, ⟨hl₁, hl₂, hl₃⟩, hl⟩ := (hU₁.prod (hU₂.prod hU₃)).ultrafilter_le_nhds
    (l.map fun i => (z i).1) (tendsto_principal.2 (.of_forall hzU))
  obtain ⟨z₁, t₁, b₁, u₁, n₁, q₁, z₂, t₂, b₂, u₂, n₂, z₃, t₃, b₃, u₃, n₃, q₃, p, p', v₁, v₂, v₃,
    hp₁, hp₂, hc⟩ := h.exists_isHalfLimit hr hr' (fun k => (hK k).isRegular)
    (fun k => (hK' k).isRegular) (fun k => (hN k).isRegular) (fun k => (hN' k).isRegular) hL₁ hL₂
    hL₃ (fun i => (hz i).1.isField.1) (fun i => (hz i).1.equation_eq_zero) hl (x := x)
    (fun i => Ends.integrable_chargeDensity (fun k => (e₄ k).isRegular) (hz i).1.isField.1
      (hz i).2.1 (hs i))
    (fun i δ hδ => (W i).exists_isNearAfter (hz i).1.isField.1 (hz i).2.1 (hs i) hδ)
    ⟨_, .of_forall hq⟩
  -- the dimensions
  have h4 := v₁.le_add (fun k => (e₁ k).isRegular) h.isCylindrical₁ h₁ a₁
    (fun k => (e₁ k).isGrading hE' (d₁ k) (d₁' k)) j₁ hl₁ (ξ := fun k => u₂ (.inr k)) (p := p)
      fun k => by simpa using hp₁ k
  have h5 := h₂.le_add (fun k => (e₂ k).isRegular) h.isCylindrical₂ a₂ (z := (l₀.2.1, b₂)) hl₂
    v₂.isField v₂.equation_eq_zero v₂.mem_withLimits
  have h6 := v₃.le_add (fun k => (e₃ k).isRegular) h.isCylindrical₃ h₃ a₃
    (fun k => (e₃ k).isGrading hE' (d₃ k) (d₃' k)) j₃ hl₃ (ξ := fun k => u₂ (.inl k)) (p := p')
      fun k => by simpa [show ¬(0 : ℝ) < -1 by norm_num] using hp₂ k
  have h7 := le_of_tendsto' hc hq
  have h8 : (0 : ℝ) ≤ n₂ := n₂.cast_nonneg
  linarith [hC' u₂]

/-- **Two long necks.**  If the solutions on three pieces have at least the dimensions `m₁`, `m₂`,
`m₃`, then those on the four-manifold with two long necks have at least the dimension
`m₁ + m₂ + m₃`. -/
theorem LongNeck.IsDoubleStretching.eventually_hasDimensionsFrom
    (h : IsDoubleStretching l X Y W₁ W₂ W₃ W' W P₁ P₂ P₃ P' P)
    (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hK : ∀ k, (K k).IsMorse) (hK' : ∀ k, (K' k).IsMorse) (hN : ∀ k, (N k).IsMorse)
    (hN' : ∀ k, (N' k).IsMorse)
    (hL₁ : ∀ U : Set L₁, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₁.time y)
    (hL₂ : ∀ U : Set L₂, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₂.time y)
    (hL₃ : ∀ U : Set L₃, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₃.time y)
    {U₁ : Set Λ₁} {U₂ : Set Λ₂} {U₃ : Set Λ₃} (hU₁ : IsCompact U₁) (hU₂ : IsCompact U₂)
    (hU₃ : IsCompact U₃) {m₁ m₂ m₃ : ℤ} (h₁ : P₁.HasDimensionsFrom W₁ U₁ m₁)
    (h₂ : P₂.HasDimensionsFrom W₂ U₂ m₂) (h₃ : P₃.HasDimensionsFrom W₃ U₃ m₃) :
    ∀ᶠ i in l, (P i).HasDimensionsFrom (W i) (U₁ ×ˢ U₂ ×ˢ U₃) (m₁ + m₂ + m₃) := by
  have f₁ (k : κ) := (hN k).finite
  have f₂ (k : κ') := (hN' k).finite
  have f (k : κ ⊕ κ') : Finite (Sum.elim N N' k : SliceDatum J).CriticalClass := by
    rcases k with k | k
    exacts [f₁ k, f₂ k]
  refine eventually_all.2 fun x => ?_
  by_contra hcon
  have h4 : ∃ᶠ i in l, ∃ (d : ℤ) (z : (Λ₁ × Λ₂ × Λ₃) × (M i → FormSpace)),
      z ∈ ((P i).problem fun _ _ => ()).solutions
        ((W i).ofDimension ((P i).problem fun _ _ => ()) x d) ∧ z.1 ∈ U₁ ×ˢ U₂ ×ˢ U₃ ∧
          d < m₁ + m₂ + m₃ ∧ 1 < r i ∧ 1 < r' i := by
    refine ((not_eventually.1 hcon).and_eventually ((h.tendsto_left.eventually_gt_atTop 1).and
      (h.tendsto_right.eventually_gt_atTop 1))).mono fun i ⟨h4, h5, h6⟩ => ?_
    push Not at h4
    obtain ⟨d, z, hz, hzU, hd⟩ := h4
    exact ⟨d, z, hz, hzU, hd, h5, h6⟩
  obtain ⟨S, l', ψ, hψ, h5⟩ := exists_ultrafilter h4
  choose d z hz hzU hd hr hr' using h5
  exact (h.comp hψ).false_of_lt hr hr' hE hE' hK hK' hN hN' hL₁ hL₂ hL₃ hU₁ hU₂ hU₃ h₁ h₂ h₃ hz
    hzU hd

end FurtherProofs.InstantonKnot

