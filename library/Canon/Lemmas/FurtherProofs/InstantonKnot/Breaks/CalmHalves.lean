/-
Solutions on longer and longer necks which lose nothing.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.CalmLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.RegularFamilies
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckIndices

/-!
# Calm limits on longer and longer necks

The dimensions of solutions on four-manifolds with longer and longer necks are in the end the sums
of those of their limits on both halves, of eight for each bubble, and of what they lose on the ends
and on the necks.  Solutions which lose nothing are near to their limits also in the necks.  This is
so for solutions of dimension at most zero if both halves are regular.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.isCalmLimit`: solutions which lose nothing.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_eventually_eq_add`: the dimensions of
  broken limits add up.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_hasDimension`: the dimensions.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_isCalmLimit`: solutions of dimension
  at most zero.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {L : Type*}
  [TopologicalSpace L] [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L]
  {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [MeasurableSpace R]
  [BorelSpace R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {s : L → ℝ} {s' : R → ℝ} {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {ι : Type*} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} {A : ∀ i, M i → FormSpace} {B : ι → L → FormSpace}
  {B' : ι → R → FormSpace} {t t' : ι → ℝ}

/-- **The energy on calm necks**, seen from both halves. -/
theorem LongNeck.tendsto_lintegral_neck {l : Filter ι} (hX : ∀ i, (X i).JoinsEnds (F i) W' W'')
    (hB : ∀ i, (X i).HasHalves F' F'' (A i) (B i) (B' i)) (h0 : Tendsto t l atTop)
    (h0' : Tendsto t' l atTop) (ht : ∀ᶠ i in l, t i ≤ r i / 4) (ht' : ∀ᶠ i in l, t' i ≤ r i / 4)
    {k : η}
    {D : ι → ℝ × (K k).Slice → FormSpace}
    (hDB : ∀ i (p : ℝ × (K k).Slice), 1 ≤ p.1 → D i =ᶠ[𝓝 p] B i ∘ (W'.endAt (.inl k)).map)
    {s : (K k).CriticalClass} (hD : (K k).IsCalmBetween l D t (fun i => 2 * r i + 6 - t' i) s) :
    Tendsto (fun i => ∫⁻ y in {y | t i < W'.time y ∧ W'.time y ≤ 2 * r i + 6 - t' i} ∩
        (W'.endAt (.inl k)).map.target, F'.endDensity W'.time (B i) y ∂T'.volume) l (𝓝 0) ∧
      Tendsto (fun i => ∫⁻ y in {y | t' i < W''.time y ∧ W''.time y ≤ 2 * r i + 6 - t i} ∩
        (W''.endAt (.inl k)).map.target, F''.endDensity W''.time (B' i) y ∂T''.volume) l (𝓝 0) := by
  have hE : Tendsto (fun i => ENNReal.ofReal (∫ τ in (t i)..(2 * r i + 6 - t' i),
      (K k).bundle.sliceEnergy (D i) τ)) l (𝓝 0) := by
    have h8 := hD.tendsto_energy le_rfl
    simp only [sub_zero, add_zero] at h8
    simpa using ENNReal.tendsto_ofReal h8
  refine ⟨hE.congr' ?_, hE.congr' ?_⟩
  · filter_upwards [h0.eventually_ge_atTop 4, ht, ht'] with i h2 h3 h4
    have h5 := W'.ofReal_abs_integral_sliceEnergy (k := .inl k) (hB i).isConnection_left
      (hD.isConnection i) (a := t i) (b := 2 * r i + 6 - t' i) (by linarith)
      (by linarith) fun p (hp : t i < 1 * p.1) => hDB i p (by linarith)
    refine Eq.trans ?_ h5
    show _ = ENNReal.ofReal |∫ τ in (1 * t i)..(1 * (2 * r i + 6 - t' i)),
      (K k).bundle.sliceEnergy (D i) τ|
    rw [one_mul, one_mul, abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith)
      fun τ _ => sliceEnergy_nonneg _ _)]
  · filter_upwards [h0.eventually_ge_atTop 4, h0'.eventually_ge_atTop 4, ht, ht'] with i h2 h3 h4 h5
    have h6 := (hX i).lintegral_right (hB i) k (hDB i) (a := t' i)
      (b := 2 * r i + 6 - t i) h3 (by linarith) (by linarith)
    rwa [sub_sub_cancel] at h6

namespace LongNeck.IsStretching

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [Finite η]
  [Finite κ] [Finite κ'] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ'']
  [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
  {Q' : Family F' Λ'} {Q'' : Family F'' Λ''} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')}
  {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}
  {z : ∀ i, (Λ' × Λ'') × (M i → FormSpace)} {x : ∀ k, (N k).CriticalClass}
  {y : ∀ k, (N' k).CriticalClass} {z' : Λ' × (L → FormSpace)} {z'' : Λ'' × (R → FormSpace)}
  {u : ∀ k, (Sum.elim K N k).CriticalClass} {v : ∀ k, (Sum.elim K N' k).CriticalClass}
  {q : κ → ℝ} {q' : κ' → ℝ} {p : η → ℝ}

section Calm

variable {l : Filter ι} [l.NeBot] (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
  (hr : ∀ i, 1 < r i) (hz : ∀ i, (F i).IsConnection (z i).2)
  (h0 : ∀ i, ((Q i).problem (c i)).equation (z i) = 0)
  (hB : ∀ i, (X i).HasHalves F' F'' (z i).2 (B i) (B' i))
include h hr hz h0 hB

omit [I₂.Boundaryless] [Finite κ'] in
/-- The left half of solutions which lose nothing. -/
private theorem isCalmLimit_left
    (hb : W'.IsHalfLimit (Q'.problem c') l (fun i => ((z i).1.1, B i)) t x z' u 0 q)
    (ht' : ∀ᶠ i in l, t' i ≤ r i / 4)
    (hK : ∀ k, Tendsto (fun i => ∫⁻ y in {y | t i < W'.time y ∧ W'.time y ≤ 2 * r i + 6 - t' i} ∩
      (W'.endAt (.inl k)).map.target, F'.endDensity W'.time (B i) y ∂T'.volume) l (𝓝 0))
    (hN : ∀ k, q k = 0 ∧ ∀ δ > 0, ∀ᶠ i in l, W'.IsNearAfter (B i) (.inr k) (x k) δ (t i)) :
    W'.IsCalmLimit l r B z'.2 u s := by
  obtain ⟨i₀⟩ := l.nonempty_of_neBot
  have hs := (h.joinsEnds i₀).isEndTime_left
  have h1 (a : ℝ) : ∀ᶠ i in l, ∀ y, s y < r i + a →
      (Q'.problem c').equation ((z i).1.1, B i) y = 0 := by
    filter_upwards [h.tendsto.eventually_ge_atTop (a + 1)] with i h8 w hw
    exact (hB i).equation_eq_zero (h.isGluedProblem i).left (hz i) (h0 i) (hr i) (by linarith)
  exact hb.isCalmLimit h.isCylindrical_left.isAdapted hs h.tendsto
    (fun i => (hB i).isConnection_left) h1 rfl (fun a => by
      filter_upwards [h.tendsto.eventually_ge_atTop (2 * a), ht'] with i h8 h9
      linarith [hr i]) hK fun k => hb.tendsto_lintegral_end h.isCylindrical_left.isAdapted hs
        h.tendsto (fun i => (hB i).isConnection_left) h1 (hN k).1 (hN k).2

omit [I₁.Boundaryless] [Finite κ] in
/-- The right half of solutions which lose nothing. -/
private theorem isCalmLimit_right
    (hb : W''.IsHalfLimit (Q''.problem c'') l (fun i => ((z i).1.2, B' i)) t' y z'' v 0 q')
    (ht : ∀ᶠ i in l, t i ≤ r i / 4)
    (hK : ∀ k, Tendsto (fun i => ∫⁻ y in {y | t' i < W''.time y ∧ W''.time y ≤ 2 * r i + 6 - t i} ∩
      (W''.endAt (.inl k)).map.target, F''.endDensity W''.time (B' i) y ∂T''.volume) l (𝓝 0))
    (hN : ∀ k, q' k = 0 ∧ ∀ δ > 0, ∀ᶠ i in l, W''.IsNearAfter (B' i) (.inr k) (y k) δ (t' i)) :
    W''.IsCalmLimit l r B' z''.2 v s' := by
  obtain ⟨i₀⟩ := l.nonempty_of_neBot
  have hs := (h.joinsEnds i₀).isEndTime_right
  have h1 (a : ℝ) : ∀ᶠ i in l, ∀ y, s' y < r i + a →
      (Q''.problem c'').equation ((z i).1.2, B' i) y = 0 := by
    filter_upwards [h.tendsto.eventually_ge_atTop (a + 1)] with i h8 w hw
    exact (hB i).swap.equation_eq_zero (h.isGluedProblem i).right (hz i) (h0 i) (hr i) (by linarith)
  exact hb.isCalmLimit h.isCylindrical_right.isAdapted hs h.tendsto
    (fun i => (hB i).isConnection_right) h1 rfl (fun a => by
      filter_upwards [h.tendsto.eventually_ge_atTop (2 * a), ht] with i h8 h9
      linarith [hr i]) hK fun k => hb.tendsto_lintegral_end h.isCylindrical_right.isAdapted hs
        h.tendsto (fun i => (hB i).isConnection_right) h1 (hN k).1 (hN k).2

omit hB in
/-- **Solutions which lose nothing** on the necks and on the outer ends have calm limits. -/
theorem isCalmLimit (hb : IsBrokenLimit W' W'' F X (Q'.problem c') (Q''.problem c'') l z B B' t t' x
      y z' z'' u v 0 0 q q' p)
    (hN : ∀ k, q k = 0 ∧ ∀ δ > 0, ∀ᶠ i in l, W'.IsNearAfter (B i) (.inr k) (x k) δ (t i))
    (hN' : ∀ k, q' k = 0 ∧ ∀ δ > 0, ∀ᶠ i in l, W''.IsNearAfter (B' i) (.inr k) (y k) δ (t' i))
    (hK : ∀ k, ∃ (D : ι → ℝ × (K k).Slice → FormSpace) (w : (K k).CriticalClass),
      (∀ i (p : ℝ × (K k).Slice), 1 ≤ p.1 → D i =ᶠ[𝓝 p] B i ∘ (W'.endAt (.inl k)).map) ∧
        (K k).IsCalmBetween l D t (fun i => 2 * r i + 6 - t' i) w) :
    W'.IsCalmLimit l r B z'.2 u s ∧ W''.IsCalmLimit l r B' z''.2 v s' := by
  choose D w hD hc using hK
  have ht : ∀ᶠ i in l, t i ≤ r i / 4 := by simpa using hb.le_left 0
  have ht' : ∀ᶠ i in l, t' i ≤ r i / 4 := by simpa using hb.le_right 0
  have h1 (k : η) := tendsto_lintegral_neck h.joinsEnds hb.hasHalves hb.left.tendsto
    hb.right.tendsto ht ht' (hD k) (hc k)
  exact ⟨h.isCalmLimit_left hr hz h0 hb.hasHalves hb.left ht' (fun k => (h1 k).1) hN,
    h.isCalmLimit_right hr hz h0 hb.hasHalves hb.right ht (fun k => (h1 k).2) hN'⟩

end Calm

section Dimension

variable {P' : Problem F'.theory Λ' Φ'} {P'' : Problem F''.theory Λ'' Φ''} {l : Filter ι} {m m' : ℕ}
  {V' : Set Λ'} {V'' : Set Λ''}
  {e' : ∀ k, (Sum.elim K N k).CriticalClass → (Sum.elim K N k).CriticalClass → ℝ}
  {e'' : ∀ k, (Sum.elim K N' k).CriticalClass → (Sum.elim K N' k).CriticalClass → ℝ}
  {c₀' : (∀ k, (Sum.elim K N k).CriticalClass) → ℝ}
  {c₀'' : (∀ k, (Sum.elim K N' k).CriticalClass) → ℝ} {c₀ : ι → ℝ} {d : ι → ℤ}

/-- Integers which tend to an integer. -/
private theorem eventually_eq_of_tendsto {S : ℤ} (h : Tendsto (fun i => (d i : ℝ)) l (𝓝 S)) :
    ∀ᶠ i in l, d i = S := by
  filter_upwards [Metric.tendsto_nhds.1 h 1 one_pos] with i hi
  rw [Real.dist_eq, ← Int.cast_sub, ← Int.cast_abs] at hi
  have h1 : |d i - S| < 1 := by exact_mod_cast hi
  exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h1)

omit [J.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] [I.Boundaryless] in
/-- **The dimensions of the limits** on both halves and of what is lost on the outer ends and on the
necks.  They add up, and each bubble counts eight. -/
theorem exists_eventually_eq_add [l.NeBot]
    (hb : IsBrokenLimit W' W'' F X P' P'' l z B B' t t' x y z' z'' u v m m' q q' p)
    (hg' : W'.IsGrading P' V' c₀' e') (hg'' : W''.IsGrading P'' V'' c₀'' e'') (hz' : z'.1 ∈ V')
    (hz'' : z''.1 ∈ V'') (h₀ : ∀ᶠ i in l, ∀ ξ : ∀ k, (K k).CriticalClass,
      c₀ i = c₀' (Sum.rec ξ x) + c₀'' (Sum.rec ξ y))
    (hd : ∀ i, (d i : ℝ) = 8 * (F i).charge (z i).2 + c₀ i) :
    ∃ d' d'', ∃ (e : κ → ℕ) (e₁ : κ' → ℕ) (e₂ : η → ℕ), P'.HasDimension z' d' ∧ -6 ≤ d' ∧
      (P'.condition z'.1 z'.2 = 0 → 0 ≤ d') ∧ P''.HasDimension z'' d'' ∧ -6 ≤ d'' ∧
      (P''.condition z''.1 z''.2 = 0 → 0 ≤ d'') ∧
      (∀ k, 8 * q k + (if 0 < ε k then e' (.inr k) (u (.inr k)) (x k) else
        e' (.inr k) (x k) (u (.inr k))) = e k) ∧
      (∀ k, 8 * q' k + (if 0 < ε' k then e'' (.inr k) (v (.inr k)) (y k) else
        e'' (.inr k) (y k) (v (.inr k))) = e₁ k) ∧
      (∀ k, 8 * p k + e' (.inl k) (u (.inl k)) (v (.inl k)) = e₂ k) ∧
      ∀ᶠ i in l, d i = d' + d'' + 8 * (m + m') + ∑ᶠ k, (e k : ℤ) + ∑ᶠ k, (e₁ k : ℤ) +
        ∑ᶠ k, (e₂ k : ℤ) := by
  obtain ⟨d', e, h1, h2, h3, h4, h5⟩ := hb.left.exists_hasDimension hg' hz' fun k => v (.inl k)
  obtain ⟨d'', e₁, g1, g2, g3, g4, g5⟩ :=
    hb.right.exists_hasDimension hg'' hz'' fun k => v (.inl k)
  choose D hDB hDs hD using hb.exists_isChain
  choose e₂ he₂ using fun k => (hD k).exists_nat (hg'.isGrading (.inl k))
  refine ⟨d', d'', e, e₁, e₂, h1, h2, h3, g1, g2, g3, h4, g4, he₂, eventually_eq_of_tendsto ?_⟩
  have h6 := (hb.tendsto_charge.const_mul 8).add_const
    (c₀' (Sum.rec (fun k => v (.inl k)) x) + c₀'' (Sum.rec (fun k => v (.inl k)) y))
  convert h6.congr' ?_ using 2
  · have := Fintype.ofFinite η
    have := Fintype.ofFinite κ
    have := Fintype.ofFinite κ'
    have h7 (k : η) : e'' (.inl k) (v (.inl k)) (v (.inl k)) = 0 := by
      have := (hg''.isGrading (.inl k)).add (v (.inl k)) (v (.inl k)) (v (.inl k))
      linarith
    have h8 := Finset.sum_congr (rfl : (Finset.univ : Finset η) = Finset.univ) fun k _ => he₂ k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h8
    simp only [if_pos one_pos, h7, ite_self, finsum_eq_sum_of_fintype, Finset.sum_const_zero]
      at h5 g5 ⊢
    push_cast
    linarith
  · filter_upwards [h₀] with i hi
    rw [hd, hi fun k => v (.inl k)]

/-- Solutions which lose no dimension have calm limits. -/
private theorem exists_isCalmLimit_of_eq_zero [l.NeBot]
    (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c) (hr : ∀ i, 1 < r i)
    (hz : ∀ i, (F i).IsConnection (z i).2) (h0 : ∀ i, ((Q i).problem (c i)).equation (z i) = 0)
    (hb : IsBrokenLimit W' W'' F X (Q'.problem c') (Q''.problem c'') l z B B' t t' x y z' z'' u v 0
      0 q q' p) (he' : ∀ k, (Sum.elim K N k).IsGrading (e' k))
    (he'' : ∀ k, (Sum.elim K N' k).IsGrading (e'' k))
    (hN : ∀ k, 8 * q k + (if 0 < ε k then e' (.inr k) (u (.inr k)) (x k) else
      e' (.inr k) (x k) (u (.inr k))) = 0)
    (hN' : ∀ k, 8 * q' k + (if 0 < ε' k then e'' (.inr k) (v (.inr k)) (y k) else
      e'' (.inr k) (y k) (v (.inr k))) = 0)
    (hK : ∀ k, 8 * p k + e' (.inl k) (u (.inl k)) (v (.inl k)) = 0) :
    ∃ w, W'.IsCalmLimit l r B z'.2 (Sum.rec w x) s ∧
      W''.IsCalmLimit l r B' z''.2 (Sum.rec w y) s' := by
  choose D hDB hDs hD using hb.exists_isChain
  have h1 (k : κ) : u (.inr k) = x k ∧ q k = 0 ∧
      ∀ δ > 0, ∀ᶠ i in l, W'.IsNearAfter (B i) (.inr k) (x k) δ (t i) :=
    (hb.left.isBrokenAfter k).eventually_isNearAfter hb.left.tendsto (he' (.inr k)) (hN k)
  have h2 (k : κ') : v (.inr k) = y k ∧ q' k = 0 ∧
      ∀ δ > 0, ∀ᶠ i in l, W''.IsNearAfter (B' i) (.inr k) (y k) δ (t' i) :=
    (hb.right.isBrokenAfter k).eventually_isNearAfter hb.right.tendsto (he'' (.inr k)) (hN' k)
  have h3 (k : η) := (hD k).isCalmBetween (he' (.inl k)) (hK k)
  have h4 : u = Sum.rec (fun k => u (.inl k)) x := funext (Sum.rec (fun _ => rfl) fun k => (h1 k).1)
  have h5 : v = Sum.rec (fun k => u (.inl k)) y :=
    funext (Sum.rec (fun k => (h3 k).1.symm) fun k => (h2 k).1)
  exact ⟨fun k => u (.inl k), h4 ▸ h5 ▸ h.isCalmLimit hr hz h0 hb (fun k => (h1 k).2)
    (fun k => (h2 k).2) fun k => ⟨D k, _, hDB k, (h3 k).2⟩⟩

omit [J.Boundaryless] [I.Boundaryless] [Finite η] [Finite κ] [Finite κ'] in
/-- The conditions on the limits on both halves. -/
private theorem condition_eq_zero [l.NeBot] [T2Space L] [T2Space R]
    (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
    (hz : ∀ i, (F i).theory.IsField (z i).2) (hc : ∀ i, c i (z i).1 (z i).2 = 0)
    (hb : IsBrokenLimit W' W'' F X (Q'.problem c') (Q''.problem c'') l z B B' t t' x y z' z'' u v m
      m' q q' p) : (m = 0 → c' z'.1 z'.2 = 0) ∧ (m' = 0 → c'' z''.1 z''.2 = 0) := by
  constructor
  · rintro rfl
    refine hb.left.condition_eq_zero hb.left.tendsto h.isCondition_left ?_
    filter_upwards [h.tendsto.eventually_gt_atTop 2, hb.le_left 0] with i h5 h6
    obtain ⟨C, hC, hCB, hC0⟩ := (hb.hasHalves i).exists_condition_eq (h.isGluedProblem i).left
      (hz i) (z i).1 h5
    refine ⟨C, hC, fun y hy => hCB y ((h.joinsEnds i).isEndTime_left.lt_of_lt (by linarith)
      (by linarith)), hC0.trans ?_⟩
    exact (congrArg _ (hc i)).trans (map_zero _)
  · rintro rfl
    refine hb.right.condition_eq_zero hb.right.tendsto h.isCondition_right ?_
    filter_upwards [h.tendsto.eventually_gt_atTop 2, hb.le_right 0] with i h5 h6
    obtain ⟨C, hC, hCB, hC0⟩ := (hb.hasHalves i).swap.exists_condition_eq (h.isGluedProblem i).right
      (hz i) (z i).1 h5
    refine ⟨C, hC, fun y hy => hCB y ((h.joinsEnds i).isEndTime_right.lt_of_lt (by linarith)
      (by linarith)), hC0.trans ?_⟩
    exact (congrArg _ (hc i)).trans (map_zero _)

variable [T2Space L] [SigmaCompactSpace L] [T2Space R] [SigmaCompactSpace R] [∀ i, T2Space (M i)]
  [∀ i, SigmaCompactSpace (M i)] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Λ'']
  [FiniteDimensional ℝ Φ'] [FiniteDimensional ℝ Φ'']

omit [I₁.Boundaryless] [I₂.Boundaryless] [Finite η] in
/-- The dimensions of solutions on longer and longer necks are given by their charges. -/
theorem exists_eq_charge (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
    (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse) (hE : finrank ℝ E = 4)
    (hE' : finrank ℝ E' = 3) (hz : ∀ i, (F i).theory.IsField (z i).2)
    (h0 : ∀ i, ((Q i).problem (c i)).equation (z i) = 0)
    (hx : ∀ i, (z i).2 ∈ (W i).withLimits (Sum.rec x y))
    (hd : ∀ i, ((Q i).problem (c i)).HasDimension (z i) (d i)) :
    ∃ c₀ : ι → (∀ k, (Sum.elim N N' k).CriticalClass) → ℝ,
      (∀ i, (W i).HasIndices (Q i).fixedTerm (c₀ i)) ∧
      ∀ i, (d i : ℝ) = 8 * (F i).charge (z i).2 + (c₀ i (Sum.rec x y) +
        (finrank ℝ Λ' + finrank ℝ Λ'') - (finrank ℝ Φ' + finrank ℝ Φ'')) := by
  have hNN' : ∀ k, (Sum.elim N N' k).IsMorse := Sum.rec hN hN'
  have (k : κ ⊕ κ') := (hNN' k).connectedSpace
  choose c₀ e h₀ _ using fun i => QuaternionBundle.Ends.exists_hasIndices hE hE' (W i)
    (fun k => (hNN' k).isRegular) (h.isAdapted i) (Q := fun k => (Sum.elim N N' k).perturbation)
    fun k => ⟨0, fun j A _ t y _ => by rcases j with j | j <;> exact one_smul ℝ _⟩
  refine ⟨c₀, h₀, fun i => ?_⟩
  obtain ⟨d', hd', h1⟩ := (h₀ i).exists_hasDimension (fun k => (hNN' k).isRegular) (h.isAdapted i)
    (h.isCondition i) (h.posDef i _) (hz i) (h0 i) (hx i)
  rw [QuaternionBundle.Ends.hasDimension_eq (hd i) hd', h1, finrank_prod, finrank_prod]
  push_cast
  ring

end Dimension

variable [T2Space L] [SigmaCompactSpace L] [T2Space R] [SigmaCompactSpace R] [∀ i, T2Space (M i)]
  [∀ i, SigmaCompactSpace (M i)] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Λ'']
  [FiniteDimensional ℝ Φ'] [FiniteDimensional ℝ Φ''] {l : Ultrafilter ι}
  (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c) (hr : ∀ i, 1 < r i) (hK : ∀ k, (K k).IsMorse)
  (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse)
  (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
  (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y) (hE : finrank ℝ E = 4)
  (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hE' : finrank ℝ E' = 3)
  (hΦ' : finrank ℝ Φ' ≤ 6) (hΦ'' : finrank ℝ Φ'' ≤ 6) {U' : Set Λ'} {U'' : Set Λ''}
  (hQ' : Q'.IsRegularOver W' c' U' 0) (hQ'' : Q''.IsRegularOver W'' c'' U'' 0)
include h hr hK hN hN' hL hR hE hE₁ hE₂ hE' hΦ' hΦ'' hQ' hQ''

/-- **The dimensions of solutions on longer and longer necks** are in the end the sums of those of
their limits on both halves, of eight for each bubble, and of what they lose on the ends and on the
necks.  If they lose nothing, their limits are calm.  They lose no dimension where they lose no
charge and do not change their class. -/
theorem exists_hasDimension {d : ι → ℤ}
    (hz : ∀ i, (F i).theory.IsField (z i).2) (h0 : ∀ i, ((Q i).problem (c i)).equation (z i) = 0)
    (hx : ∀ i, (z i).2 ∈ (W i).withLimits (Sum.rec x y))
    (hU : ∀ i, (z i).1 ∈ closure U' ×ˢ closure U'')
    (hd : ∀ i, ((Q i).problem (c i)).HasDimension (z i) (d i)) (hd' : ∃ D, ∀ i, d i ≤ D) :
    ∃ B B' t t' z' z'' u v m m' q q' p, ∃ (d' d'' : ℤ) (e : ℕ), IsBrokenLimit W' W'' F X
      (Q'.problem c') (Q''.problem c'') l z B B' t t' x y z' z'' u v m m' q q' p ∧
      (Q'.problem c').HasDimension z' d' ∧ -6 ≤ d' ∧ (c' z'.1 z'.2 = 0 → 0 ≤ d') ∧
      (Q''.problem c'').HasDimension z'' d'' ∧ -6 ≤ d'' ∧ (c'' z''.1 z''.2 = 0 → 0 ≤ d'') ∧
      (∀ᶠ i in l, d i = d' + d'' + 8 * (m + m') + e) ∧ (m = 0 → m' = 0 → e = 0 →
        ∃ w, W'.IsCalmLimit l r B z'.2 (Sum.rec w x) s ∧
          W''.IsCalmLimit l r B' z''.2 (Sum.rec w y) s') ∧
      ((∀ k, q k = 0 ∧ u (.inr k) = x k) → (∀ k, q' k = 0 ∧ v (.inr k) = y k) →
        (∀ k, p k = 0 ∧ u (.inl k) = v (.inl k)) → e = 0) := by
  have := Fintype.ofFinite η
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ'
  have (k : η) := (hK k).finite
  have (k : κ) := (hN k).finite
  have (k : κ') := (hN' k).finite
  have (k : η) := (hK k).connectedSpace
  have (k : κ) := (hN k).connectedSpace
  have (k : κ') := (hN' k).connectedSpace
  obtain ⟨c₀', e', h', hg'⟩ :=
    hQ'.isRegularOn.exists_hasIndices (by norm_num) (Sum.rec hK hN) hE₁ hE' hΦ'
  obtain ⟨c₀'', e'', h'', hg''⟩ :=
    hQ''.isRegularOn.exists_hasIndices (by norm_num) (Sum.rec hK hN') hE₂ hE' hΦ''
  obtain ⟨c₀, h₀, hdc⟩ := h.exists_eq_charge hN hN' hE hE' hz h0 hx hd
  have hsum := h.eventually_eq_add (fun k => (hK k).isRegular) (fun k => (hN k).isRegular)
    (fun k => (hN' k).isRegular) h' h'' h₀
  obtain ⟨C, hC⟩ := h.exists_eventually_eq (fun k => (hN k).isRegular) (fun k => (hN' k).isRegular)
    h₀ x y
  obtain ⟨l₀, hl₀, hl⟩ := (hQ'.isCompact_closure.prod hQ''.isCompact_closure).ultrafilter_le_nhds
    (l.map fun i => (z i).1) (tendsto_principal.2 (.of_forall hU))
  obtain ⟨D, hD⟩ := hd'
  choose B B' hB using fun i => exists_hasHalves (X := X i) (h.joinsEnds i).isIdentification_left
    (h.joinsEnds i).isIdentification_right (hz i).1
  obtain ⟨t, t', b, b', u, v, m, m', q, q', p, -, hb⟩ := h.exists_isBrokenLimit hr
    (fun k => (hK k).isRegular) (fun k => (hN k).isRegular) (fun k => (hN' k).isRegular) hL hR
    (fun i => (hz i).1) h0 hl hx ⟨(D - (C + (finrank ℝ Λ' + finrank ℝ Λ'') -
      (finrank ℝ Φ' + finrank ℝ Φ''))) / 8, by
        filter_upwards [hC] with i hi
        have h1 : (d i : ℝ) ≤ D := by exact_mod_cast hD i
        rw [hdc] at h1
        linarith⟩ hB h.tendsto
  obtain ⟨d', d'', e, e₁, e₂, h1, h2, h3, g1, g2, g3, h4, g4, h5, h6⟩ := exists_eventually_eq_add hb
    hg' hg'' hl₀.1 hl₀.2 (c₀ := fun i => c₀ i (Sum.rec x y) + (finrank ℝ Λ' + finrank ℝ Λ'') -
      (finrank ℝ Φ' + finrank ℝ Φ'')) (hsum.mono fun i hi ξ => by
        rw [hi ξ x y]
        ring) hdc
  refine ⟨B, B', t, t', _, _, u, v, m, m', q, q', p, d', d'', ∑ k, e k + ∑ k, e₁ k + ∑ k, e₂ k, hb,
    h1, h2, h3, g1, g2, g3, h6.mono fun i hi => ?_, ?_, fun h7 h8 h9 => ?_⟩
  · rw [hi, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    push_cast
    ring
  · rintro rfl rfl h7
    simp only [Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff, Finset.mem_univ, true_imp_iff] at h7
    obtain ⟨⟨h7, h8⟩, h9⟩ := h7
    exact h.exists_isCalmLimit_of_eq_zero hr (fun i => (hz i).1) h0 hb hg'.isGrading hg''.isGrading
      (fun k => by rw [h4, h7, Nat.cast_zero]) (fun k => by rw [g4, h8, Nat.cast_zero])
        fun k => by rw [h5, h9, Nat.cast_zero]
  · simp only [Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff, Finset.mem_univ, true_imp_iff]
    refine ⟨⟨fun k => ?_, fun k => ?_⟩, fun k => ?_⟩
    · have h10 := h4 k
      have := (hg'.isGrading (.inr k)).add (x k) (x k) (x k)
      rw [(h7 k).1, (h7 k).2, ite_self, mul_zero, zero_add] at h10
      exact_mod_cast (by linarith : (e k : ℝ) = 0)
    · have h10 := g4 k
      have := (hg''.isGrading (.inr k)).add (y k) (y k) (y k)
      rw [(h8 k).1, (h8 k).2, ite_self, mul_zero, zero_add] at h10
      exact_mod_cast (by linarith : (e₁ k : ℝ) = 0)
    · have h10 := h5 k
      have := (hg'.isGrading (.inl k)).add (v (.inl k)) (v (.inl k)) (v (.inl k))
      rw [(h9 k).1, (h9 k).2, mul_zero, zero_add] at h10
      exact_mod_cast (by linarith : (e₂ k : ℝ) = 0)

/-- **Solutions of dimension at most zero on longer and longer necks** converge on both halves to
solutions of dimension zero, and they lose nothing. -/
theorem exists_isCalmLimit
    (hz : ∀ i, z i ∈ ((Q i).problem (c i)).solutions
      {z | z.2 ∈ (W i).withLimits (Sum.rec x y) ∧ z.1 ∈ closure U' ×ˢ closure U''} ∧
        ∃ d ≤ 0, ((Q i).problem (c i)).HasDimension (z i) d) :
    ∃ w, ∃ z' ∈ (Q'.problem c').solutions (W'.ofDimension (Q'.problem c') (Sum.rec w x) 0),
      ∃ z'' ∈ (Q''.problem c'').solutions (W''.ofDimension (Q''.problem c'') (Sum.rec w y) 0),
        Tendsto (fun i => (z i).1) l (𝓝 (z'.1, z''.1)) ∧ ∃ B B',
          (∀ i, (X i).HasHalves F' F'' (z i).2 (B i) (B' i)) ∧
            W'.IsCalmLimit l r B z'.2 (Sum.rec w x) s ∧
              W''.IsCalmLimit l r B' z''.2 (Sum.rec w y) s' := by
  have hf (i : ι) : (F i).theory.IsField (z i).2 := (hz i).1.1.isField
  choose d hd0 hd using fun i => (hz i).2
  obtain ⟨B, B', t, t', z', z'', u, v, m, m', q, q', p, d', d'', e, hb, h1, h2, h3, g1, g2, g3, h4,
    h5, -⟩ := h.exists_hasDimension hr hK hN hN' hL hR hE hE₁ hE₂ hE' hΦ' hΦ'' hQ' hQ'' hf
      (fun i => (hz i).1.1.equation_eq_zero) (fun i => (hz i).1.2.1) (fun i => (hz i).1.2.2) hd
        ⟨0, hd0⟩
  obtain ⟨h6, h7⟩ := h.condition_eq_zero hf (fun i => (hz i).1.1.condition_eq_zero) hb
  obtain ⟨i, hi⟩ := h4.exists
  have hi0 := hd0 i
  have h8 (h : m = 0) : 0 ≤ d' := h3 (h6 h)
  have h9 (h : m' = 0) : 0 ≤ d'' := g3 (h7 h)
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : m = 0 ∧ m' = 0 ∧ d' = 0 ∧ d'' = 0 ∧ e = 0 := by omega
  obtain ⟨w, hw, hw'⟩ := h5 rfl rfl rfl
  exact ⟨w, z', ⟨⟨hb.left.isField, hb.left.equation_eq_zero, h6 rfl⟩, hw.mem_withLimits, h1⟩, z'',
    ⟨⟨hb.right.isField, hb.right.equation_eq_zero, h7 rfl⟩, hw'.mem_withLimits, g1⟩,
      hb.left.tendsto_fst.prodMk_nhds hb.right.tendsto_fst, B, B', hb.hasHalves, hw, hw'⟩

end LongNeck.IsStretching

end FurtherProofs.InstantonKnot
