/-
Operators with parameters and conditions on long necks split in the limit.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Halves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Beside

/-!
# Splitting with parameters and conditions

An operator on a manifold with a long neck, with parameters and conditions, almost splits into two
operators on the halves if it is close to them there and if they almost commute with the cut-offs.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.isSplit_beside`
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricFrame

private theorem norm_add_sub_le {N Φ' Φ'' : Type*} [NormedAddCommGroup N] [NormedAddCommGroup Φ']
    [NormedAddCommGroup Φ''] {a b : N × Φ' × Φ''} {f g : N} {φ : Φ'} {ψ : Φ''} {c : ℝ}
    (h1 : ‖a.1 - f‖ ≤ c) (h2 : ‖b.1 - g‖ ≤ c) (h3 : ‖a.2.1 - φ‖ ≤ c) (h4 : ‖b.2.1‖ ≤ c)
    (h5 : ‖a.2.2‖ ≤ c) (h6 : ‖b.2.2 - ψ‖ ≤ c) : ‖a + b - (f + g, φ, ψ)‖ ≤ 2 * c := by
  have h7 : a + b - (f + g, φ, ψ) = (a.1 - f, a.2.1 - φ, a.2.2) + (b.1 - g, b.2.1, b.2.2 - ψ) :=
    Prod.ext (add_sub_add_comm _ _ _ _)
      (Prod.ext (add_sub_right_comm _ _ _) (add_sub_assoc _ _ _))
  rw [h7, two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_prod_le_iff.2 ⟨h1, norm_prod_le_iff.2 ⟨h3, h5⟩⟩)
    (norm_prod_le_iff.2 ⟨h2, norm_prod_le_iff.2 ⟨h4, h6⟩⟩))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n}
  {T'' : MetricFrame I'' R n} {s : L → ℝ} {s' : R → ℝ} {r ε δ C : ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ'']

namespace LongNeck

variable {X : LongNeck T' s T'' s' T r} {hF' : F'.IsIdentification F X.left}
  {hF'' : F''.IsIdentification F X.right}
  {D : (Λ' × Λ'') × F.jets →L[ℝ] Lp W 2 T.volume × (Φ' × Φ'')}
  {D' : Λ' × F'.jets →L[ℝ] Lp W 2 T'.volume × Φ'}
  {D'' : Λ'' × F''.jets →L[ℝ] Lp W 2 T''.volume × Φ''}

section Split

variable (h' : X.IsHalf hF' (.fst ℝ Λ' Λ'') (.fst ℝ Φ' Φ'') D D' ε)
  (h'' : X.swap.IsHalf hF'' (.snd ℝ Λ' Λ'') (.snd ℝ Φ' Φ'') D D'' ε) (hD' : X.IsCuttable D' ε)
  (hD'' : X.swap.IsCuttable D'' ε) (hr : 8 * neckSlope ≤ r) (hε : 0 ≤ ε)
include h' h'' hD' hD'' hr hε

private theorem comm_cut (u : F.jets × (Λ' × Λ'')) :
    ‖beside (D' ∘L (ContinuousLinearEquiv.prodComm ℝ F'.jets Λ' : _ →L[ℝ] _))
        (D'' ∘L (ContinuousLinearEquiv.prodComm ℝ F''.jets Λ'' : _ →L[ℝ] _))
          ((X.pieces W hF' hF'').cut u.1, u.2) -
      ((X.pieces W hF' hF'').cutF (D (u.2, u.1)).1, (D (u.2, u.1)).2)‖ ≤ 20 * ε * ‖u‖ := by
  have h1 := h'.norm_fst_cut_sub_le hD' hr hε (fun l => norm_fst_le l) (u.2, u.1)
  have h2 := h'.norm_snd_cut_sub_le hD' hr hε (u.2, u.1)
  have h3 := h''.norm_fst_cut_sub_le hD'' hr hε (fun l => norm_snd_le l) (u.2, u.1)
  have h4 := h''.norm_snd_cut_sub_le hD'' hr hε (u.2, u.1)
  have hu : ‖(u.2, u.1)‖ = ‖u‖ := max_comm _ _
  have hb {a : ℝ} (ha : a ≤ 20) : a * ε * ‖(u.2, u.1)‖ ≤ 20 * ε * ‖u‖ := by
    rw [hu]
    gcongr
  rw [beside_apply]
  exact norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨h1.trans (hb (by norm_num)),
    h3.trans (hb (by norm_num))⟩, norm_prod_le_iff.2 ⟨h2.trans (hb (by norm_num)),
      h4.trans (hb (by norm_num))⟩⟩

private theorem comm_glue (v : (F'.jets × F''.jets) × (Λ' × Λ'')) :
    ‖D (v.2, (X.pieces W hF' hF'').glue v.1) - ((X.pieces W hF' hF'').glueF
      ((D' (v.2.1, v.1.1)).1, (D'' (v.2.2, v.1.2)).1), (D' (v.2.1, v.1.1)).2,
        (D'' (v.2.2, v.1.2)).2)‖ ≤ 20 * ε * ‖v‖ := by
  obtain ⟨⟨J, K⟩, l, m⟩ := v
  set c := ‖((J, K), (l, m))‖
  have hv : 0 ≤ c := norm_nonneg _
  have hv1 : ‖(J, K)‖ ≤ c := norm_fst_le ((J, K), (l, m))
  have hv2 : ‖(l, m)‖ ≤ c := norm_snd_le ((J, K), (l, m))
  have hy' : ‖((l, (0 : Λ'')), J)‖ ≤ c := norm_prod_le_iff.2 ⟨norm_prod_le_iff.2
    ⟨(norm_fst_le (l, m)).trans hv2, norm_zero.trans_le hv⟩, (norm_fst_le (J, K)).trans hv1⟩
  have hy'' : ‖(((0 : Λ'), m), K)‖ ≤ c := norm_prod_le_iff.2 ⟨norm_prod_le_iff.2
    ⟨norm_zero.trans_le hv, (norm_snd_le (l, m)).trans hv2⟩, (norm_snd_le (J, K)).trans hv1⟩
  have h1 := h'.norm_fst_glue_sub_le h'' hD' hD'' hr hε (fun l => norm_fst_le l)
    (l := (l, 0)) rfl J
  have h2 := h''.norm_fst_glue_sub_le h'.swap_swap hD'' hD'.swap_swap hr hε
    (fun l => norm_snd_le l) (l := (0, m)) rfl K
  have h3 := h'.norm_snd_glue_sub_le hD' hr hε (l, 0) J
  have h4 := h''.norm_snd_glue_sub_le hD'' hr hε (0, m) K
  have h5 := h''.norm_snd_glue_le (hF' := hF') hD'' hr hε (l := (l, 0)) rfl J
  have h6 := h'.swap_swap.norm_snd_glue_le (hF' := hF'') hD'.swap_swap hr hε (l := (0, m)) rfl K
  have hb {a b : ℝ} (ha : a ≤ 10) (hb' : 0 ≤ b) (hb : b ≤ c) : a * ε * b ≤ 10 * ε * c := by gcongr
  have h7 : ((l, m), (X.pieces W hF' hF'').glue (J, K)) =
      ((l, (0 : Λ'')), X.isSharedCutoff.symm.cutJets hF'.symm J) +
        (((0 : Λ'), m), X.swap.isSharedCutoff.symm.cutJets hF''.symm K) :=
    Prod.ext (Prod.ext (add_zero _).symm (zero_add _).symm) rfl
  rw [show D ((l, m), (X.pieces W hF' hF'').glue (J, K)) = _ from
    (congrArg D h7).trans (map_add D _ _)]
  exact (norm_add_sub_le (h1.trans (hb le_rfl (norm_nonneg _) hy'))
    (h2.trans (hb le_rfl (norm_nonneg _) hy'')) (h3.trans (hb (by norm_num) (norm_nonneg _) hy'))
    (h6.trans (hb (by norm_num) (norm_nonneg _) hy''))
    (h5.trans (hb (by norm_num) (norm_nonneg _) hy'))
    (h4.trans (hb (by norm_num) (norm_nonneg _) hy''))).trans_eq (by ring)

/-- **Operators with parameters and conditions split.** -/
theorem isSplit_beside : ((X.pieces W hF' hF'').extend (Λ' × Λ'') (Φ' × Φ'')).IsSplit
      (D ∘L (ContinuousLinearEquiv.prodComm ℝ F.jets (Λ' × Λ'') : _ →L[ℝ] _))
      (beside (D' ∘L (ContinuousLinearEquiv.prodComm ℝ F'.jets Λ' : _ →L[ℝ] _))
        (D'' ∘L (ContinuousLinearEquiv.prodComm ℝ F''.jets Λ'' : _ →L[ℝ] _))) (20 * ε) where
  comm_cut u := comm_cut h' h'' hD' hD'' hr hε u
  comm_glue v := by
    rw [beside_apply]
    exact comm_glue h' h'' hD' hD'' hr hε v

end Split

end LongNeck

end FurtherProofs.InstantonKnot
