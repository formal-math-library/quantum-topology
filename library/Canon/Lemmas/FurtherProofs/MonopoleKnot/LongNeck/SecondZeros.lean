/-
Zeros of nonlinear maps on sections of class `L²_2` over long necks.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Compared
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.GluedDifference
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.SecondHalves

/-!
# Zeros on long necks

On manifolds with longer and longer necks let nonlinear maps from sections of class `L²_2` and
parameters to sections of class `L²_1` and conditions be given.  If they tend to fixed maps on both
halves, which vanish at zero and have invertible derivatives there, they have exactly one zero in a
ball of a fixed radius, and the zeros tend to zero.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.MapsTendToHalf`: the maps tend to a fixed map on the left
  half.

## Main results

* `FurtherProofs.InstantonKnot.IsCompared.exists_zero_of_isSplit`: zeros of maps which are
  compared with maps on both halves.
* `FurtherProofs.InstantonKnot.isCompared_prod`: comparison of maps with parameters and
  conditions.
* `FurtherProofs.InstantonKnot.LongNeck.exists_second_zero`: the zeros on long necks.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

section Abstract

variable {ι : Type*} {l : Filter ι} {X Y B : ι → Type*} [∀ i, NormedAddCommGroup (X i)]
  [∀ i, NormedSpace ℝ (X i)] [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
  [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)] [∀ i, CompleteSpace (X i)]
  [∀ i, CompleteSpace (Y i)] [∀ i, CompleteSpace (B i)]
  {A' B' A'' B'' E F : Type*} [NormedAddCommGroup A'] [NormedSpace ℝ A'] [NormedAddCommGroup B']
  [NormedSpace ℝ B'] [NormedAddCommGroup A''] [NormedSpace ℝ A''] [NormedAddCommGroup B'']
  [NormedSpace ℝ B''] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k₁ k₂ : ∀ i, B i →L[ℝ] B'} {t₁ t₂ : ι → B' →L[ℝ] B'}
  {ρ₁ ρ₂ : ∀ i, X i × Y i →L[ℝ] A'} {k₃ k₄ : ∀ i, B i →L[ℝ] B''} {t₃ t₄ : ι → B'' →L[ℝ] B''}
  {ρ₃ ρ₄ : ∀ i, X i × Y i →L[ℝ] A''} {S : ∀ i, X i × Y i → B i} {S' : A' → B'} {S'' : A'' → B''}
  {D' : A' →L[ℝ] B'} {D'' : A'' →L[ℝ] B''} {P : ∀ i, Pieces (Y i × X i) (B i) E F} {T : E →L[ℝ] F}
  {C : ℝ}

/-- Zeros of maps which are compared with maps on both halves, each at two places. -/
theorem IsCompared.exists_zero_of_isSplit (h₁ : IsCompared l k₁ t₁ ρ₁ S S')
    (h₂ : IsCompared l k₂ t₂ ρ₂ S S') (h₃ : IsCompared l k₃ t₃ ρ₃ S S'')
    (h₄ : IsCompared l k₄ t₄ ρ₄ S S'') (hk : ∀ᶠ i in l, ∀ y, ‖y‖ ≤ C * (‖k₁ i y‖ + ‖k₄ i y‖))
    (hS : ∀ i, Differentiable ℝ (S i)) (hS' : HasStrictFDerivAt S' D' 0)
    (hS'' : HasStrictFDerivAt S'' D'' 0) (h0' : S' 0 = 0) (h0'' : S'' 0 = 0)
    (hP : IsExhausting l P) (hT : T.IsInvertible)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ D : X i × Y i →L[ℝ] B i,
      (∀ u, ‖k₁ i (D u) - t₁ i (D' (ρ₁ i u))‖ ≤ ε * ‖u‖) →
      (∀ u, ‖k₂ i (D u) - t₂ i (D' (ρ₂ i u))‖ ≤ ε * ‖u‖) →
      (∀ u, ‖k₃ i (D u) - t₃ i (D'' (ρ₃ i u))‖ ≤ ε * ‖u‖) →
      (∀ u, ‖k₄ i (D u) - t₄ i (D'' (ρ₄ i u))‖ ≤ ε * ‖u‖) →
        (P i).IsSplit (D ∘L (ContinuousLinearEquiv.prodComm ℝ (Y i) (X i) : _ →L[ℝ] _)) T
          (2 * (192 * ε))) :
    ∃ δ > 0, ∃ z : ∀ i, X i × Y i, Tendsto (fun i => ‖z i‖) l (𝓝 0) ∧
      ∀ᶠ i in l, S i (z i) = 0 ∧ ∀ y, ‖y‖ ≤ δ → S i y = 0 → y = z i := by
  have h5 (i : ι) (z : Y i × X i) : HasFDerivAt (fun y => S i y.swap) (fderiv ℝ (S i) z.swap ∘L
      (ContinuousLinearEquiv.prodComm ℝ (Y i) (X i) : _ →L[ℝ] _)) z :=
    (hS i z.swap).hasFDerivAt.comp z (ContinuousLinearEquiv.prodComm ℝ (Y i) (X i)).hasFDerivAt
  have h6 (i : ι) (z : Y i × X i) : ‖z.swap‖ = ‖z‖ := max_comm _ _
  have h7 (z : ∀ i, Y i × X i) (hz : Tendsto (fun i => ‖z i‖) l (𝓝 0)) :
      IsSplitting l P (fun i => fderiv ℝ (fun y => S i y.swap) (z i)) T := fun ε hε => by
    have hw : Tendsto (fun i => ‖(z i).swap‖) l (𝓝 0) := by simpa only [h6] using hz
    have h0 : ∀ᶠ i in l, HasFDerivAt (S i) (fderiv ℝ (S i) (z i).swap) (z i).swap :=
      .of_forall fun i => (hS i _).hasFDerivAt
    have hε' : 0 < ε / 384 := by positivity
    filter_upwards [h _ hε', h₁.eventually_norm_sub_le hS' hw h0 hε',
      h₂.eventually_norm_sub_le hS' hw h0 hε', h₃.eventually_norm_sub_le hS'' hw h0 hε',
      h₄.eventually_norm_sub_le hS'' hw h0 hε'] with i h8 h9 h10 h11 h12
    have h13 := h8 _ h9 h10 h11 h12
    rwa [show 2 * (192 * (ε / 384)) = ε by ring, ← (h5 i (z i)).fderiv] at h13
  obtain ⟨δ, hδ, z, hz, h8⟩ := h₁.comp_swap.exists_zero h₄.comp_swap hk hS' hS'' h0' h0''
    (fun i z => (h5 i z).differentiableAt) hP h7 hT
  refine ⟨δ, hδ, fun i => (z i).swap, by simpa only [h6] using hz, h8.mono fun i hi => ⟨hi.1,
    fun y hy h0 => ?_⟩⟩
  exact Prod.swap_injective ((hi.2.2 y.swap ((max_comm _ _).trans_le hy) h0).trans
    (Prod.swap_swap _).symm)

/-- Maps with parameters and conditions are compared if the conditions agree. -/
theorem isCompared_prod {A B : ι → Type*} [∀ i, NormedAddCommGroup (A i)]
    [∀ i, NormedSpace ℝ (A i)] [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]
    {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
    [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ']
    [NormedSpace ℝ Φ'] {k : ∀ i, B i →L[ℝ] B'} {t : ι → B' →L[ℝ] B'} {ρ : ∀ i, A i →L[ℝ] A'}
    {f : Λ →L[ℝ] Λ'} {g : Φ →L[ℝ] Φ'} {S : ∀ i, Λ × A i → B i × Φ} {S' : Λ' × A' → B' × Φ'}
    (hf : ∀ m, ‖f m‖ ≤ ‖m‖) (hC : ∀ᶠ i in l, (∀ w, ‖t i w‖ ≤ C * ‖w‖) ∧ ∀ v, ‖ρ i v‖ ≤ C * ‖v‖)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∃ e : A', ‖e‖ ≤ ε ∧ ‖k i (S i 0).1 - t i (S' (0, e)).1‖ ≤ ε ∧
      (∀ m m' v v', ‖k i ((S i (m, v)).1 - (S i (m', v')).1) -
        t i ((S' (f m, ρ i v + e)).1 - (S' (f m', ρ i v' + e)).1)‖ ≤ ε * ‖v - v'‖) ∧
      ∀ m v, g (S i (m, v)).2 = (S' (f m, ρ i v + e)).2) :
    IsCompared l (fun i => (k i).prodMap g) (fun i => (t i).prodMap (.id ℝ Φ'))
      (fun i => f.prodMap (ρ i)) S S' where
  exists_norm_le := by
    have h1 : 1 ≤ max C 1 := le_max_right C 1
    have h2 {a b : ℝ} (hb : 0 ≤ b) (hab : a ≤ b) (ha : 0 ≤ a) : C * a ≤ max C 1 * b :=
      mul_le_mul (le_max_left C 1) hab ha (zero_le_one.trans h1)
    refine ⟨max C 1, hC.mono fun i hi => ⟨fun w => norm_prod_le_iff.2 ⟨?_, ?_⟩,
      fun v => norm_prod_le_iff.2 ⟨?_, ?_⟩⟩⟩
    · exact (hi.1 w.1).trans (h2 (norm_nonneg w) (norm_fst_le w) (norm_nonneg _))
    · exact (norm_snd_le w).trans (le_mul_of_one_le_left (norm_nonneg w) h1)
    · exact ((hf v.1).trans (norm_fst_le v)).trans (le_mul_of_one_le_left (norm_nonneg v) h1)
    · exact (hi.2 v.2).trans (h2 (norm_nonneg v) (norm_snd_le v) (norm_nonneg _))
  exists_norm_sub_le {ε} hε := by
    filter_upwards [h ε hε] with i ⟨e, h1, h2, h3, h4⟩
    have h5 (y : Λ × A i) : (0, e) + f.prodMap (ρ i) y = (f y.1, ρ i y.2 + e) :=
      Prod.ext (zero_add _) (add_comm _ _)
    refine ⟨(0, e), norm_prod_le_iff.2 ⟨norm_zero.trans_le hε.le, h1⟩,
      norm_prod_le_iff.2 ⟨h2, ?_⟩, fun y z => norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
    · have h6 := h4 0 0
      rw [map_zero, map_zero, zero_add] at h6
      exact (norm_eq_zero.2 (sub_eq_zero.2 h6)).trans_le hε.le
    · rw [h5, h5]
      exact (h3 y.1 z.1 y.2 z.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le (y - z)) hε.le)
    · rw [h5, h5]
      refine (norm_eq_zero.2 (sub_eq_zero.2 ?_)).trans_le (mul_nonneg hε.le (norm_nonneg _))
      exact (map_sub g _ _).trans (congrArg₂ (· - ·) (h4 y.1 y.2) (h4 z.1 z.2))

end Abstract

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {n : ℕ} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n}
  {s : L → ℝ} {s' : R → ℝ} {c : ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F' : MetricBundle T' V} {F'' : MetricBundle T'' V} {G' : MetricBundle T' W}
  {G'' : MetricBundle T'' W} {Λ Λ' Λ'' Φ Φ' Φ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) n} {F : ∀ i, MetricBundle (T i) V}
  {G : ∀ i, MetricBundle (T i) W} {r : ι → ℝ}

/-- On the left half of longer and longer necks the maps `S i` tend to the map `S'`. -/
def MapsTendToHalf (l : Filter ι) (X : ∀ i, LongNeck T' s T'' s' (T i) (r i))
    (hc : ∀ i, (T i).HasHessianBound (X i).time c) (hF' : ∀ i, F'.IsIdentification (F i) (X i).left)
    (hG' : ∀ i, G'.IsIdentification (G i) (X i).left) (π : Λ →L[ℝ] Λ') (ϖ : Φ →L[ℝ] Φ')
    (S : ∀ i, Λ × (F i).secondJets → (G i).jets × Φ) (S' : Λ' × F'.secondJets → G'.jets × Φ') :
    Prop :=
  ∀ (a : ℝ) (ha : a < 15 / 16) (ha' : a + 1 / 8 < 15 / 16), -1 ≤ a →
    IsCompared l (fun i => (X i).cutValues (hG' i) ϖ ha) (fun i => (X i).trimValues G' Φ' a)
      (fun i => (X i).cutSections (hc i) (hF' i) π ha') S S'

variable [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)]
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} {hc : ∀ i, (T i).HasHessianBound (X i).time c}
  {hF' : ∀ i, F'.IsIdentification (F i) (X i).left}
  {hF'' : ∀ i, F''.IsIdentification (F i) (X i).swap.left}
  {hG' : ∀ i, G'.IsIdentification (G i) (X i).left}
  {hG'' : ∀ i, G''.IsIdentification (G i) (X i).swap.left}
  {S : ∀ i, (Λ' × Λ'') × (F i).secondJets → (G i).jets × (Φ' × Φ'')}
  {S' : Λ' × F'.secondJets → G'.jets × Φ'} {S'' : Λ'' × F''.secondJets → G''.jets × Φ''}
  {D' : Λ' × F'.secondJets →L[ℝ] G'.jets × Φ'} {D'' : Λ'' × F''.secondJets →L[ℝ] G''.jets × Φ''}

/-- Operators which are close to invertible ones on the halves split. -/
private theorem eventually_isSplit (hr : Tendsto r l atTop)
    (hD' : ∀ ε > 0, ∀ᶠ i in l, (X i).CommutesWithCut (hc i) D' ε)
    (hD'' : ∀ ε > 0, ∀ᶠ i in l, (X i).swap.CommutesWithCut (hc i).neg D'' ε)
    (ha : (11 / 16 : ℝ) + 1 / 8 < 15 / 16) (hb : -(11 / 16 : ℝ) + 1 / 8 < 15 / 16) (ε : ℝ)
    (hε : 0 < ε) : ∀ᶠ i in l, ∀ D : (Λ' × Λ'') × (F i).secondJets →L[ℝ] (G i).jets × (Φ' × Φ''),
      (X i).IsNearAt (hc i) (hF' i) (hG' i) (.fst ℝ Λ' Λ'') (.fst ℝ Φ' Φ'') D D' ha ε →
      (X i).IsNearAt (hc i) (hF' i) (hG' i) (.fst ℝ Λ' Λ'') (.fst ℝ Φ' Φ'') D D' hb ε →
      (X i).swap.IsNearAt (hc i).neg (hF'' i) (hG'' i) (.snd ℝ Λ' Λ'') (.snd ℝ Φ' Φ'') D D'' ha ε →
      (X i).swap.IsNearAt (hc i).neg (hF'' i) (hG'' i) (.snd ℝ Λ' Λ'') (.snd ℝ Φ' Φ'') D D'' hb ε →
        (((X i).secondPieces (hc i) (hF' i) (hF'' i) (hG' i) (hG'' i)).extend (Λ' × Λ'')
          (Φ' × Φ'')).IsSplit
            (D ∘L (ContinuousLinearEquiv.prodComm ℝ (F i).secondJets (Λ' × Λ'') : _ →L[ℝ] _))
            (beside (D' ∘L (ContinuousLinearEquiv.prodComm ℝ F'.secondJets Λ' : _ →L[ℝ] _))
              (D'' ∘L (ContinuousLinearEquiv.prodComm ℝ F''.secondJets Λ'' : _ →L[ℝ] _)))
                (2 * (192 * ε)) := by
  filter_upwards [eventually_slope_le hr c, hD' ε hε, hD'' ε hε] with i h1 h2 h3 D h4 h5 h6 h7
  exact isSplit_secondPieces h1.1 h1.2 ha hb h4 h5 h6 h7 h2 h3 hε.le

set_option maxHeartbeats 800000 in
/-- **Zeros on long necks.** -/
theorem exists_second_zero [CompleteSpace Λ'] [CompleteSpace Λ''] [CompleteSpace Φ']
    [CompleteSpace Φ''] (hr : Tendsto r l atTop)
    (h : MapsTendToHalf l X hc hF' hG' (.fst ℝ Λ' Λ'') (.fst ℝ Φ' Φ'') S S')
    (h' : MapsTendToHalf l (fun i => (X i).swap) (fun i => (hc i).neg) hF'' hG'' (.snd ℝ Λ' Λ'')
      (.snd ℝ Φ' Φ'') S S'')
    (hS : ∀ i, Differentiable ℝ (S i)) (hS' : HasStrictFDerivAt S' D' 0)
    (hS'' : HasStrictFDerivAt S'' D'' 0) (h0' : S' 0 = 0) (h0'' : S'' 0 = 0)
    (hD' : ∀ ε > 0, ∀ᶠ i in l, (X i).CommutesWithCut (hc i) D' ε)
    (hD'' : ∀ ε > 0, ∀ᶠ i in l, (X i).swap.CommutesWithCut (hc i).neg D'' ε)
    (hi' : D'.IsInvertible) (hi'' : D''.IsInvertible) :
    ∃ δ > 0, ∃ z : ∀ i, (Λ' × Λ'') × (F i).secondJets, Tendsto (fun i => ‖z i‖) l (𝓝 0) ∧
      ∀ᶠ i in l, S i (z i) = 0 ∧ ∀ y, ‖y‖ ≤ δ → S i y = 0 → y = z i := by
  have ha : (11 / 16 : ℝ) < 15 / 16 := by norm_num
  have ha' : (11 / 16 : ℝ) + 1 / 8 < 15 / 16 := by norm_num
  have hb : -(11 / 16 : ℝ) < 15 / 16 := by norm_num
  have hb' : -(11 / 16 : ℝ) + 1 / 8 < 15 / 16 := by norm_num
  have h1 := eventually_slope_le hr c
  have h2 := isInvertible_beside
    (hi'.comp (ContinuousLinearMap.isInvertible_equiv (f := .prodComm ℝ F'.secondJets Λ')))
    (hi''.comp (ContinuousLinearMap.isInvertible_equiv (f := .prodComm ℝ F''.secondJets Λ'')))
  have ha₁ : -1 ≤ (11 / 16 : ℝ) := by norm_num
  have hb₁ : -1 ≤ -(11 / 16 : ℝ) := by norm_num
  exact IsCompared.exists_zero_of_isSplit (h _ ha ha' ha₁) (h _ hb hb' hb₁) (h' _ ha ha' ha₁)
    (h' _ hb hb' hb₁) (C := 8) (h1.mono fun i hi => (X i).norm_le_cutValues hi.1 fun y =>
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
    hS hS' hS'' h0' h0''
    ((isExhausting_secondPieces X hr hc hF' hF'' hG' hG'').extend (U := Λ' × Λ'')
      (W := Φ' × Φ'')) h2 (eventually_isSplit hr hD' hD'' ha' hb')

end LongNeck

end FurtherProofs.InstantonKnot
