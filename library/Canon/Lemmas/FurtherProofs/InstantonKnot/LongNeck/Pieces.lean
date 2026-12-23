/-
Operators of first order on a manifold with a long neck split into operators on its halves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Glued

/-!
# Operators on long necks

An operator of first order with a constant symbol commutes with a slowly varying cut-off up to a
small error.  So an operator on a manifold with a long neck almost splits into two operators on the
halves, and it is invertible if these are.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff.Intertwines`: two operators which agree
  where a cut-off lives.
* `FurtherProofs.InstantonKnot.LongNeck.pieces`: sections are cut in the neck and glued.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff.intertwines_symbol`,
  `FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff.intertwines_field`: the parts of order
  one and zero of an operator.
* `FurtherProofs.InstantonKnot.LongNeck.isSplit`: operators on a long neck almost split.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T' V}

namespace MetricFrame.IsSharedCutoff

variable {j : OpenPartialHomeomorph L M} {δ ε ε' : ℝ} {χ : L → ℝ} {χ' : M → ℝ}
  {D B : F.jets →L[ℝ] Lp W 2 T.volume} {D' B' : F'.jets →L[ℝ] Lp W 2 T'.volume}

/-- The operators `D` and `D'` agree where the cut-off lives: they commute with cutting off, up to
`ε`. -/
structure Intertwines (h : T'.IsSharedCutoff T j δ χ χ') (hF : F'.IsIdentification F j)
    (D : F.jets →L[ℝ] Lp W 2 T.volume) (D' : F'.jets →L[ℝ] Lp W 2 T'.volume) (ε : ℝ) : Prop where
  comm_cut (J : F.jets) : ‖D' (h.cutJets hF J) - h.cutLp W (D J)‖ ≤ ε * ‖J‖
  comm_glue (J : F'.jets) : ‖D (h.symm.cutJets hF.symm J) - h.symm.cutLp W (D' J)‖ ≤ ε * ‖J‖

variable {h : T'.IsSharedCutoff T j δ χ χ'} {hF : F'.IsIdentification F j}

theorem Intertwines.symm (hD : h.Intertwines hF D D' ε) : h.symm.Intertwines hF.symm D' D ε where
  comm_cut := hD.comm_glue
  comm_glue := hD.comm_cut

theorem Intertwines.add (hD : h.Intertwines hF D D' ε) (hB : h.Intertwines hF B B' ε') :
    h.Intertwines hF (D + B) (D' + B') (ε + ε') where
  comm_cut J := by
    rw [add_apply, add_apply, map_add, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hD.comm_cut J) (hB.comm_cut J))
  comm_glue J := by
    rw [add_apply, add_apply, map_add, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hD.comm_glue J) (hB.comm_glue J))

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [T2Space L] in
/-- Maps of the values commute with cutting off. -/
theorem cutLp_compLpL {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    (h : T'.IsSharedCutoff T j δ χ χ') (σ : W' →L[ℝ] W) (f : Lp W' 2 T.volume) :
    h.cutLp W (σ.compLpL 2 T.volume f) = σ.compLpL 2 T'.volume (h.cutLp W' f) := by
  refine Lp.ext ?_
  filter_upwards [h.coeFn_cutLp (σ.compLpL 2 T.volume f), h.coeFn_cutLp f,
    σ.coeFn_compLpL (p := 2) (h.cutLp W' f),
    h.toIsIdentification.ae_comp (σ.coeFn_compLpL (p := 2) f)] with x h1 h2 h3 h4
  by_cases hx : x ∈ j.source
  · rw [h1, h3, h2, h4 hx, map_smul]
  · rw [h1, h3, h2, h.eq_zero hx, zero_smul, zero_smul, map_zero]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
private theorem norm_symbol_cutJets_sub_le (h : T'.IsSharedCutoff T j δ χ χ')
    (hF : F'.IsIdentification F j) (σ : (PiLp 2 fun _ : Fin n => V) →L[ℝ] W) (J : F.jets) :
    ‖σ.compLpL 2 T'.volume (F'.jetGradient (h.cutJets hF J)) -
      h.cutLp W (σ.compLpL 2 T.volume (F.jetGradient J))‖ ≤ ‖σ‖ * δ * ‖J‖ := by
  rw [h.cutLp_compLpL, ← map_sub, mul_assoc]
  refine ((σ.compLpL 2 T'.volume).le_opNorm _).trans
    (mul_le_mul σ.norm_compLpL_le ?_ (norm_nonneg _) σ.opNorm_nonneg)
  exact (h.norm_jetGradient_cutJets_sub_le hF J).trans
    (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ J.1) h.nonneg)

/-- **Operators with one symbol** commute with cutting off up to the gradient of the cut-off. -/
theorem intertwines_symbol (h : T'.IsSharedCutoff T j δ χ χ') (hF : F'.IsIdentification F j)
    (σ : (PiLp 2 fun _ : Fin n => V) →L[ℝ] W) :
    h.Intertwines hF (σ.compLpL 2 T.volume ∘L F.jetGradient)
      (σ.compLpL 2 T'.volume ∘L F'.jetGradient) (‖σ‖ * δ) where
  comm_cut := h.norm_symbol_cutJets_sub_le hF σ
  comm_glue := h.symm.norm_symbol_cutJets_sub_le hF.symm σ

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
private theorem norm_field_cutJets_sub_le (h : T'.IsSharedCutoff T j δ χ χ')
    (hF : F'.IsIdentification F j) {Z : M → V →L[ℝ] W} {Z' : L → V →L[ℝ] W}
    (hZ : MemLp Z ∞ T.volume) (hZ' : MemLp Z' ∞ T'.volume) (hε : 0 ≤ ε)
    (hZZ' : ∀ x ∈ j.source, χ x ≠ 0 → ‖Z' x - Z (j x)‖ ≤ ε) (J : F.jets) :
    ‖fieldMulL T'.volume Z' hZ' (F'.jetValue (h.cutJets hF J)) -
      h.cutLp W (fieldMulL T.volume Z hZ (F.jetValue J))‖ ≤ ε * ‖J‖ := by
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := ε)
    (g := h.toIsIdentification.carryLp V (F.jetValue J)) ?_).trans
      (mul_le_mul_of_nonneg_left ((h.toIsIdentification.norm_carryLp_le _).trans
        (WithLp.norm_fst_le _ J.1)) hε)
  rw [h.jetValue_cutJets hF]
  filter_upwards [Lp.coeFn_sub (fieldMulL T'.volume Z' hZ' (h.cutLp V (F.jetValue J)))
      (h.cutLp W (fieldMulL T.volume Z hZ (F.jetValue J))),
    coeFn_fieldMulL hZ' (h.cutLp V (F.jetValue J)), h.coeFn_cutLp (F.jetValue J),
    h.coeFn_cutLp (fieldMulL T.volume Z hZ (F.jetValue J)),
    h.toIsIdentification.ae_comp (coeFn_fieldMulL hZ (F.jetValue J)),
    h.toIsIdentification.coeFn_carryLp (F.jetValue J)] with x h1 h2 h3 h4 h5 h6
  rw [h1, Pi.sub_apply, h2, h3, h4, h6]
  by_cases hx : x ∈ j.source
  · rw [h5 hx, map_smul, ← smul_sub, norm_smul, indicator_of_mem hx, ← sub_apply]
    rcases eq_or_ne (χ x) 0 with h0 | h0
    · rw [h0, norm_zero, zero_mul]
      positivity
    · refine (mul_le_of_le_one_left (norm_nonneg _) (h.abs_le_left x)).trans ?_
      exact ContinuousLinearMap.le_of_opNorm_le _ (hZZ' x hx h0) _
  · rw [h.eq_zero hx, zero_smul, zero_smul, map_zero, sub_zero, norm_zero]
    positivity

/-- **Parts of order zero** commute with cutting off if they agree where the cut-off lives. -/
theorem intertwines_field (h : T'.IsSharedCutoff T j δ χ χ') (hF : F'.IsIdentification F j)
    {Z : M → V →L[ℝ] W} {Z' : L → V →L[ℝ] W} (hZ : MemLp Z ∞ T.volume)
    (hZ' : MemLp Z' ∞ T'.volume) (hε : 0 ≤ ε)
    (hZZ' : ∀ x ∈ j.source, χ x ≠ 0 → ‖Z' x - Z (j x)‖ ≤ ε) :
    h.Intertwines hF (fieldMulL T.volume Z hZ ∘L F.jetValue)
      (fieldMulL T'.volume Z' hZ' ∘L F'.jetValue) ε where
  comm_cut := h.norm_field_cutJets_sub_le hF hZ hZ' hε hZZ'
  comm_glue := h.symm.norm_field_cutJets_sub_le hF.symm hZ' hZ hε fun y hy h0 => by
    have h1 := h.apply_eq _ (j.map_target hy)
    rw [j.right_inv hy] at h1
    simpa [norm_sub_rev, j.right_inv hy] using hZZ' _ (j.map_target hy) (h1 ▸ h0)

end MetricFrame.IsSharedCutoff

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {T'' : MetricFrame I'' R n} {s : L → ℝ} {s' : R → ℝ} {r ε : ℝ}
  {F'' : MetricBundle T'' V}

namespace LongNeck

variable (W) in
/-- **Sections are cut in the neck** into sections over the halves, and such sections are glued. -/
def pieces (X : LongNeck T' s T'' s' T r) (hF' : F'.IsIdentification F X.left)
    (hF'' : F''.IsIdentification F X.right) : Pieces F.jets (Lp W 2 T.volume)
      (F'.jets × F''.jets) (Lp W 2 T'.volume × Lp W 2 T''.volume) where
  cut := (X.isSharedCutoff.cutJets hF').prod (X.swap.isSharedCutoff.cutJets hF'')
  cutF := (X.isSharedCutoff.cutLp W).prod (X.swap.isSharedCutoff.cutLp W)
  glue := (X.isSharedCutoff.symm.cutJets hF'.symm).coprod
    (X.swap.isSharedCutoff.symm.cutJets hF''.symm)
  glueF := (X.isSharedCutoff.symm.cutLp W).coprod (X.swap.isSharedCutoff.symm.cutLp W)
  glue_cut := X.isSharedCutoff.cutJets_symm_cutJets_add hF' X.swap.isSharedCutoff hF''
    X.neckLeft_sq_add
  glueF_cutF := X.isSharedCutoff.cutLp_symm_cutLp_add X.swap.isSharedCutoff X.neckLeft_sq_add

variable {X : LongNeck T' s T'' s' T r} {hF' : F'.IsIdentification F X.left}
  {hF'' : F''.IsIdentification F X.right} {D : F.jets →L[ℝ] Lp W 2 T.volume}
  {D' : F'.jets →L[ℝ] Lp W 2 T'.volume} {D'' : F''.jets →L[ℝ] Lp W 2 T''.volume}

/-- Cutting and glueing are bounded for long necks. -/
theorem isBoundedBy_pieces (hr : neckSlope ≤ r) : (X.pieces W hF' hF'').IsBoundedBy 4 := by
  have hδ : 1 + neckSlope / r ≤ 2 := by
    have h1 := (div_le_one X.pos).2 hr
    linarith
  refine ⟨fun J => ?_, fun w => ?_, fun J => ?_, fun w => ?_⟩
  · refine (Prod.norm_def _).trans_le (max_le ?_ ?_)
    · exact (X.isSharedCutoff.norm_cutJets_le hF' J).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg J))
    · exact (X.swap.isSharedCutoff.norm_cutJets_le hF'' J).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg J))
  · have h1 : ‖w‖ ≤ 4 * ‖w‖ := by linarith [norm_nonneg w]
    exact (Prod.norm_def _).trans_le (max_le ((X.isSharedCutoff.norm_cutLp_le w).trans h1)
      ((X.swap.isSharedCutoff.norm_cutLp_le w).trans h1))
  · have h1 := (X.isSharedCutoff.symm.norm_cutJets_le hF'.symm J.1).trans
      (mul_le_mul hδ (norm_fst_le J) (norm_nonneg _) zero_le_two)
    have h2 := (X.swap.isSharedCutoff.symm.norm_cutJets_le hF''.symm J.2).trans
      (mul_le_mul hδ (norm_snd_le J) (norm_nonneg _) zero_le_two)
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  · have h1 := (X.isSharedCutoff.symm.norm_cutLp_le w.1).trans (norm_fst_le w)
    have h2 := (X.swap.isSharedCutoff.symm.norm_cutLp_le w.2).trans (norm_snd_le w)
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (by linarith [norm_nonneg w]))

/-- **An operator on a long neck almost splits** into two operators on the halves. -/
theorem isSplit (h' : X.isSharedCutoff.Intertwines hF' D D' ε)
    (h'' : X.swap.isSharedCutoff.Intertwines hF'' D D'' ε) (hε : 0 ≤ ε) :
    (X.pieces W hF' hF'').IsSplit D (D'.prodMap D'') (2 * ε) where
  comm_cut J := by
    refine (Prod.norm_def _).trans_le (max_le ?_ ?_)
    · exact (h'.comm_cut J).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg J))
    · exact (h''.comm_cut J).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg J))
  comm_glue J := by
    have h1 := (h'.comm_glue J.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le J) hε)
    have h2 := (h''.comm_glue J.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le J) hε)
    refine (congrArg norm ?_).trans_le ((norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq
      (by ring)))
    show D (_ + _) - (_ + _) = _
    rw [map_add, add_sub_add_comm]
    rfl

end LongNeck

end FurtherProofs.InstantonKnot
