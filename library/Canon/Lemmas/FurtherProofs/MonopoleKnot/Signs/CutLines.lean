/-
Operators over a long cylinder with further unknowns and equations are cut.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GluedBounds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineBorders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MovedTrajectories
import Canon.Lemmas.SeibergWitten.VortexSurface.SwitchedLine

/-!
# Long lines are cut

The linearised monopole equations over a cylinder are given by terms over the slice which depend on
the time.  If these terms follow one path and a long time later another one, then the equations are
near those which are glued from the equations of the two paths.  So the equations of both paths are
invertible if those over the long cylinder are, with the same bounds, and the signs multiply.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.isInvertible_and_sign_borderedLine`
-/

open Filter Manifold MeasureTheory Set Topology
open scoped BoundedContinuousFunction RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

/-- An operator is invertible with the same bound as the one which is moved. -/
private theorem isInvertible_of_movedBy {E F U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {a : E ≃ₗᵢ[ℝ] E} {b : F ≃ₗᵢ[ℝ] F}
    {S : E × U →L[ℝ] F × W} {K : ℝ} (h : (movedBy a b S).IsInvertible)
    (hK : ∀ x, ‖x‖ ≤ K * ‖movedBy a b S x‖) : S.IsInvertible ∧ ∀ x, ‖x‖ ≤ K * ‖S x‖ := by
  have h1 : movedBy a.symm b.symm (movedBy a b S) = S :=
    ContinuousLinearMap.ext fun x => by simp [movedBy_apply]
  refine ⟨h1 ▸ isInvertible_movedBy h, fun x => ?_⟩
  have h2 := hK (a.symm x.1, x.2)
  rw [norm_movedBy, a.apply_symm_apply] at h2
  rwa [Prod.norm_def, a.symm.norm_map] at h2

variable {D : SliceDatum}

/-- Operators with further unknowns and equations are moved in time. -/
private theorem movedBy_borderedLine (c : ℝ) (b : ℝ →ᵇ D.ZeroTerm) {p q : ℕ}
    (u : Fin p → Lp PairSpace 2 D.metric.cylinder.volume)
    (w : Fin q → Lp PairSpace 2 D.metric.cylinder.volume) (X : Matrix (Fin q) (Fin p) ℝ) :
    movedBy (D.moveJets c) (D.moveLp c).symm
      (D.borderedLine (b.compContinuous ⟨(· + c), by fun_prop⟩) (fun i => D.moveLp c (u i))
        (fun j => D.moveLp c (w j)) X) = D.borderedLine b u w X := by
  have h1 (J : D.spinc.pairs.jets) :
      D.line (b.compContinuous ⟨(· + c), by fun_prop⟩) (D.moveJets c J) =
        D.moveLp c (D.line b J) := by
    rw [line_moveJets]
    congr 3
    exact BoundedContinuousFunction.ext fun t => congrArg b (neg_add_cancel_right t c)
  have h2 (J : D.spinc.pairs.jets) :
      D.spinc.pairs.jetValue (D.moveJets c J) = D.moveLp c (D.spinc.pairs.jetValue J) :=
    (D.isIdentification_pairs c).jetValue_jetEquiv rfl rfl J
  refine ContinuousLinearMap.ext fun x => ?_
  rw [movedBy_apply]
  refine Prod.ext ?_ ?_
  · show (D.moveLp c).symm (D.line _ (D.moveJets c x.1) + ∑ i, x.2 i • D.moveLp c (u i)) =
      D.line b x.1 + ∑ i, x.2 i • u i
    rw [h1, map_add, LinearIsometryEquiv.symm_apply_apply, map_sum]
    simp only [map_smul, LinearIsometryEquiv.symm_apply_apply]
  · show (fun j => ⟪D.moveLp c (w j), D.spinc.pairs.jetValue (D.moveJets c x.1)⟫) + X.mulVec x.2 =
      (fun j => ⟪w j, D.spinc.pairs.jetValue x.1⟫) + X.mulVec x.2
    simp only [h2, LinearIsometryEquiv.inner_map_map]

/-- Moved operators are invertible with the same bound. -/
private theorem isInvertible_borderedLine {c : ℝ} {b : ℝ →ᵇ D.ZeroTerm} {p q : ℕ}
    {u : Fin p → Lp PairSpace 2 D.metric.cylinder.volume}
    {w : Fin q → Lp PairSpace 2 D.metric.cylinder.volume} {K : ℝ}
    (h : (D.borderedLine b u w 0).IsInvertible ∧ ∀ x, ‖x‖ ≤ K * ‖D.borderedLine b u w 0 x‖) :
    (D.borderedLine (b.compContinuous ⟨(· + c), by fun_prop⟩) (fun i => D.moveLp c (u i))
        (fun j => D.moveLp c (w j)) 0).IsInvertible ∧
      ∀ x, ‖x‖ ≤ K * ‖D.borderedLine (b.compContinuous ⟨(· + c), by fun_prop⟩)
        (fun i => D.moveLp c (u i)) (fun j => D.moveLp c (w j)) 0 x‖ := by
  have h1 := movedBy_borderedLine c b u w 0
  refine isInvertible_of_movedBy (a := D.moveJets c) (b := (D.moveLp c).symm) ?_ ?_
  · rw [h1]
    exact h.1
  · rw [h1]
    exact h.2

section Pieces

variable {a : ℝ} {b' b'' : ℝ →ᵇ D.ZeroTerm} {b : ℝ → ℝ →ᵇ D.ZeroTerm}

private theorem tendsto_length (a : ℝ) :
    Tendsto (fun i : Ioi (0 : ℝ) => 2 * (i : ℝ) - 2 * a) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop two_pos (map_val_Ioi_atTop 0).le)

/-- **An operator over a long cylinder splits** if its terms follow one path and then another. -/
private theorem isSplitting_line (ha : 0 < a)
    (hb : ∀ η > 0, ∀ᶠ c in atTop, (∀ x, -(4 / 5 * c) ≤ x → ‖b c x - b' x‖ ≤ η) ∧
      ∀ x, x ≤ 4 / 5 * c → ‖b c (x - c) - b'' x‖ ≤ η) :
    IsSplitting atTop (D.cuts (-1) (by norm_num) a)
      (fun i : Ioi (0 : ℝ) => D.line (b (2 * (i : ℝ) - 2 * a)))
        ((D.line b').prodMap (D.line b'')) := by
  have hc := tendsto_length a
  have h := MetricBundle.isSplitting_lineOperator (Ψ := D.metric.cylinderEnd (-1) (by norm_num))
    (F := D.pairs) (F' := D.spinc.pairs) (γ := pairSymbol)
    (L := slicePair.toContinuousLinearEquiv) (L' := slicePair.symm.toContinuousLinearEquiv)
    D.isIdentification_pairs (a := a) (b := fun i => b (2 * (i : ℝ) - 2 * a)) (b' := b')
    (b'' := b'')
  refine h (fun ε hε => ?_) fun ε hε => ?_
  · filter_upwards [hc.eventually (hb ε hε), hc.eventually_ge_atTop 0] with i hi hi0 t ht
    have h1 : -1 * t + 2 * a < 3 / 2 * i := ht
    exact (norm_sub_rev _ _).trans_le (hi.1 t (by linarith))
  · filter_upwards [hc.eventually (hb ε hε), hc.eventually_ge_atTop (30 * a)] with i hi hi0 t ht
    have h1 : - -1 * t < 3 / 2 * i := ht
    have h2 : t + -1 * (2 * (i : ℝ) - 2 * a) = t - (2 * i - 2 * a) := by ring
    refine (norm_sub_rev _ _).trans_le ((congrArg (fun s => ‖b _ s - b'' t‖) h2).trans_le
      (hi.2 t (by linarith)))

private theorem tendsto_glueF_fst (g : Lp PairSpace 2 D.metric.cylinder.volume) :
    Tendsto (fun i : Ioi (0 : ℝ) => (D.cuts (-1) (by norm_num) a i).glueF (g, 0) - g) atTop
      (𝓝 0) := by
  have h := MetricFrame.End.tendsto_glueF_fst_sub (Ψ := D.metric.cylinderEnd (-1) (by norm_num))
    (W := PairSpace) D.isIdentification_pairs a g
  exact h

private theorem tendsto_glueF_snd (g : Lp PairSpace 2 D.metric.cylinder.volume) :
    Tendsto (fun i : Ioi (0 : ℝ) => (D.cuts (-1) (by norm_num) a i).glueF (0, g) -
      (D.moveLp (-1 * (2 * (i : ℝ) - 2 * a))).symm g) atTop (𝓝 0) := by
  have h := MetricFrame.End.tendsto_glueF_snd_sub (Ψ := D.metric.cylinderEnd (-1) (by norm_num))
    (W := PairSpace) D.isIdentification_pairs a g
  exact h

private theorem tendsto_sub {ι F : Type*} [NormedAddCommGroup F] {l : Filter ι} {f g h : ι → F}
    (hf : Tendsto (fun i => f i - h i) l (𝓝 0)) (hg : Tendsto (fun i => g i - h i) l (𝓝 0)) :
    Tendsto (fun i => f i - g i) l (𝓝 0) := by
  simpa using hf.sub hg

/-- A function which is near one over the first piece. -/
private theorem tendsto_sub_glueF_fst {f : ℝ → Lp PairSpace 2 D.metric.cylinder.volume}
    {g : Lp PairSpace 2 D.metric.cylinder.volume} (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun i : Ioi (0 : ℝ) => f (2 * (i : ℝ) - 2 * a) -
      (D.cuts (-1) (by norm_num) a i).glueF (g, 0)) atTop (𝓝 0) := by
  have h1 := tendsto_glueF_fst (a := a) g
  have h2 := (hf.comp (tendsto_length a)).sub_const g
  rw [sub_self] at h2
  exact tendsto_sub h2 h1

/-- A function which is near one over the second piece, moved in time. -/
private theorem tendsto_sub_glueF_snd {f : ℝ → Lp PairSpace 2 D.metric.cylinder.volume}
    {g : Lp PairSpace 2 D.metric.cylinder.volume}
    (hf : Tendsto (fun c => D.moveLp (-c) (f c)) atTop (𝓝 g)) :
    Tendsto (fun i : Ioi (0 : ℝ) => f (2 * (i : ℝ) - 2 * a) -
      (D.cuts (-1) (by norm_num) a i).glueF (0, g)) atTop (𝓝 0) := by
  have h1 := tendsto_glueF_snd (a := a) g
  have h2 := ((hf.comp (tendsto_length a)).sub_const g).norm
  rw [sub_self, norm_zero] at h2
  refine tendsto_sub (tendsto_zero_iff_norm_tendsto_zero.2 (h2.congr fun i => ?_)) h1
  rw [Function.comp_apply, ← neg_one_mul, ← (D.moveLp _).symm.norm_map, map_sub,
    LinearIsometryEquiv.symm_apply_apply]

private theorem inner_cut_fst (i : Ioi (0 : ℝ)) (w : Lp PairSpace 2 D.metric.cylinder.volume)
    (G : D.spinc.pairs.jets) :
    ⟪w, D.spinc.pairs.jetValue ((D.cuts (-1) (by norm_num) a i).cut G).1⟫ =
      ⟪(D.cuts (-1) (by norm_num) a i).glueF (w, 0), D.spinc.pairs.jetValue G⟫ := by
  have h := MetricFrame.End.inner_jetValue_cut_fst
    (Ψ := D.metric.cylinderEnd (-1) (by norm_num)) D.isIdentification_pairs a i w G
  exact h

private theorem inner_cut_snd (i : Ioi (0 : ℝ)) (w : Lp PairSpace 2 D.metric.cylinder.volume)
    (G : D.spinc.pairs.jets) :
    ⟪w, D.spinc.pairs.jetValue ((D.cuts (-1) (by norm_num) a i).cut G).2⟫ =
      ⟪(D.cuts (-1) (by norm_num) a i).glueF (0, w), D.spinc.pairs.jetValue G⟫ := by
  have h := MetricFrame.End.inner_jetValue_cut_snd
    (Ψ := D.metric.cylinderEnd (-1) (by norm_num)) D.isIdentification_pairs a i w G
  exact h

variable {p q p' q' : ℕ} {u' : Fin p → Lp PairSpace 2 D.metric.cylinder.volume}
  {w' : Fin q → Lp PairSpace 2 D.metric.cylinder.volume}
  {u'' : Fin p' → Lp PairSpace 2 D.metric.cylinder.volume}
  {w'' : Fin q' → Lp PairSpace 2 D.metric.cylinder.volume}
  {U : ℝ → Fin (p + p') → Lp PairSpace 2 D.metric.cylinder.volume}
  {W : ℝ → Fin (q + q') → Lp PairSpace 2 D.metric.cylinder.volume}

/-- **The further unknowns and equations** are those of the two pieces in the limit. -/
private theorem tendsto_borderedLine_sub_glued
    (hU' : ∀ i, Tendsto (fun c => U c (.castAdd p' i)) atTop (𝓝 (u' i)))
    (hU'' : ∀ i, Tendsto (fun c => D.moveLp (-c) (U c (.natAdd p i))) atTop (𝓝 (u'' i)))
    (hW' : ∀ i, Tendsto (fun c => W c (.castAdd q' i)) atTop (𝓝 (w' i)))
    (hW'' : ∀ i, Tendsto (fun c => D.moveLp (-c) (W c (.natAdd q i))) atTop (𝓝 (w'' i))) :
    Tendsto (fun i : Ioi (0 : ℝ) => D.borderedLine (b (2 * (i : ℝ) - 2 * a))
      (U (2 * (i : ℝ) - 2 * a)) (W (2 * (i : ℝ) - 2 * a)) 0 -
        (D.cuts (-1) (by norm_num) a i).glued (D.line (b (2 * (i : ℝ) - 2 * a)))
          (together (D.borderedLine b' u' w' 0) (D.borderedLine b'' u'' w'' 0))) atTop (𝓝 0) := by
  have h1 (i) := tendsto_sub_glueF_fst (a := a) (hU' i)
  have h2 (i) := tendsto_sub_glueF_snd (a := a) (hU'' i)
  have h3 (j) := tendsto_sub_glueF_fst (a := a) (hW' j)
  have h4 (j) := tendsto_sub_glueF_snd (a := a) (hW'' j)
  exact tendsto_borderedBy_inner_sub_glued (P := D.cuts (-1) (by norm_num) a)
    (T := fun i : Ioi (0 : ℝ) => D.line (b (2 * (i : ℝ) - 2 * a))) (T₁ := D.line b')
    (T₂ := D.line b'') (v := D.spinc.pairs.jetValue) (v₁ := D.spinc.pairs.jetValue)
    (v₂ := D.spinc.pairs.jetValue) (ψ := fun i : Ioi (0 : ℝ) => U (2 * (i : ℝ) - 2 * a))
    (w := fun i : Ioi (0 : ℝ) => W (2 * (i : ℝ) - 2 * a)) inner_cut_fst inner_cut_snd h1 h2 h3 h4

variable (D a) in
private theorem eventually_isBoundedBy_cuts :
    ∀ᶠ i in atTop, (D.cuts (-1) (by norm_num) a i).IsBoundedBy 4 := by
  filter_upwards [(map_val_Ioi_atTop (0 : ℝ)).le (eventually_ge_atTop neckSlope)] with i hi
  have h := MetricFrame.End.isBoundedBy_laterPieces (Ψ := D.metric.cylinderEnd (-1) (by norm_num))
    PairSpace D.isIdentification_pairs a hi
  exact h

variable (a) in
private theorem isGlueing_cuts {𝓛 : Type*} {β : 𝓛 → D.ZeroTerm}
    (hβ : ∀ s, (D.line (.const ℝ (β s))).IsInvertible) (r s t : 𝓛) :
    IsGlueing atTop (D.cuts (-1) (by norm_num) a) (D.lines (-1) (by norm_num) (β r) (β t))
      (D.lines (-1) (by norm_num) (β r) (β s)) (D.lines (-1) (by norm_num) (β s) (β t)) := by
  have h := MetricBundle.isGlueing_lineOperators (Ψ := D.metric.cylinderEnd (-1) (by norm_num))
    (F := D.pairs) (F' := D.spinc.pairs) (γ := pairSymbol)
    (L := slicePair.toContinuousLinearEquiv) (L' := slicePair.symm.toContinuousLinearEquiv)
    D.isIdentification_pairs (β := β)
  exact h hβ a r s t

private theorem line_mem_lines {b : ℝ →ᵇ D.ZeroTerm} {β₀ β₁ : D.ZeroTerm}
    (hb : Tendsto b atTop (𝓝 β₀) ∧ Tendsto b atBot (𝓝 β₁)) :
    D.line b ∈ D.lines (-1) (by norm_num) β₀ β₁ := by
  have h1 : Tendsto (fun t : ℝ => (-1 : ℝ) * t) atBot atTop :=
    tendsto_neg_atBot_atTop.congr fun t => (neg_one_mul t).symm
  have h2 : Tendsto (fun t : ℝ => (-1 : ℝ) * t) atTop atBot :=
    tendsto_neg_atTop_atBot.congr fun t => (neg_one_mul t).symm
  exact ⟨b, hb.1.comp h1, hb.2.comp h2, rfl⟩

end Pieces

variable {𝓛 : Type*} [MulAction D.turns 𝓛] {β : 𝓛 → D.ZeroTerm} {C : Set 𝓛}
  {σ τ : 𝓛 → 𝓛 → BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  (hβ : ∀ s, (D.line (.const ℝ (β s))).IsInvertible)
  (hσ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
    (fun s t => D.lines (-1) (by norm_num) (β s) (β t)) D.jetTurns D.lpTurns C τ σ)
  {r s t : 𝓛} {b' b'' : ℝ →ᵇ D.ZeroTerm} {b : ℝ → ℝ →ᵇ D.ZeroTerm} {p q p' q' : ℕ}
  {u' : Fin p → Lp PairSpace 2 D.metric.cylinder.volume}
  {w' : Fin q → Lp PairSpace 2 D.metric.cylinder.volume}
  {u'' : Fin p' → Lp PairSpace 2 D.metric.cylinder.volume}
  {w'' : Fin q' → Lp PairSpace 2 D.metric.cylinder.volume}
  {U : ℝ → Fin (p + p') → Lp PairSpace 2 D.metric.cylinder.volume}
  {W : ℝ → Fin (q + q') → Lp PairSpace 2 D.metric.cylinder.volume} {K : ℝ}
include hβ hσ

/-- Long lines are cut if the later part stands at the time zero. -/
private theorem isInvertible_and_sign_of_tendsto
    (hb' : Tendsto b' atTop (𝓝 (β r)) ∧ Tendsto b' atBot (𝓝 (β s)))
    (hb'' : Tendsto b'' atTop (𝓝 (β s)) ∧ Tendsto b'' atBot (𝓝 (β t)))
    (hb : ∀ᶠ c in atTop, Tendsto (b c) atTop (𝓝 (β r)) ∧ Tendsto (b c) atBot (𝓝 (β t)))
    (hbb : ∀ η > 0, ∀ᶠ c in atTop, (∀ x, -(4 / 5 * c) ≤ x → ‖b c x - b' x‖ ≤ η) ∧
      ∀ x, x ≤ 4 / 5 * c → ‖b c (x - c) - b'' x‖ ≤ η)
    (hU' : ∀ i, Tendsto (fun c => U c (.castAdd p' i)) atTop (𝓝 (u' i)))
    (hU'' : ∀ i, Tendsto (fun c => D.moveLp (-c) (U c (.natAdd p i))) atTop (𝓝 (u'' i)))
    (hW' : ∀ i, Tendsto (fun c => W c (.castAdd q' i)) atTop (𝓝 (w' i)))
    (hW'' : ∀ i, Tendsto (fun c => D.moveLp (-c) (W c (.natAdd q i))) atTop (𝓝 (w'' i)))
    (hi : ∀ᶠ c in atTop, (D.borderedLine (b c) (U c) (W c) 0).IsInvertible ∧
      ∀ x, ‖x‖ ≤ K * ‖D.borderedLine (b c) (U c) (W c) 0 x‖) :
    ((D.borderedLine b' u' w' 0).IsInvertible ∧
        ∀ x, ‖x‖ ≤ 16 * K * ‖D.borderedLine b' u' w' 0 x‖) ∧
      ((D.borderedLine b'' u'' w'' 0).IsInvertible ∧
        ∀ x, ‖x‖ ≤ 16 * K * ‖D.borderedLine b'' u'' w'' 0 x‖) ∧
      ∀ᶠ c in atTop, σ r t (D.borderedLine (b c) (U c) (W c) 0) = (-1) ^ (p * (p' + q')) *
        (σ r s (D.borderedLine b' u' w' 0) * σ s t (D.borderedLine b'' u'' w'' 0)) := by
  obtain ⟨a, ha⟩ := (hσ.multiplies r s t).exists
  have h1 := isSplitting_line a.2 hbb
  have h2 := tendsto_borderedLine_sub_glued (a := a) (b := b) (b' := b') (b'' := b'') hU' hU'' hW'
    hW''
  have h3 := isGlueing_cuts a hβ r s t
  have h4 := eventually_isBoundedBy_cuts D a
  have h5 := (tendsto_length a).eventually (hi.and hb)
  have h0 {b : ℝ →ᵇ D.ZeroTerm} {p q : ℕ} {u : Fin p → Lp PairSpace 2 D.metric.cylinder.volume}
      {w : Fin q → Lp PairSpace 2 D.metric.cylinder.volume} :
      corner (D.borderedLine b u w 0) = D.line b := corner_borderedBy _ _ _ _
  have h6 := h3.isInvertible_and_sign_eq (S₁ := D.borderedLine b' u' w' 0)
    (S₂ := D.borderedLine b'' u'' w'' 0) (R := fun i : Ioi (0 : ℝ) => D.borderedLine
      (b (2 * (i : ℝ) - 2 * a)) (U (2 * (i : ℝ) - 2 * a)) (W (2 * (i : ℝ) - 2 * a)) 0)
    (K := K) (hσ.orients r t) ha (by norm_num : (1 : ℝ) ≤ 4) h4
    (by rw [h0]; exact line_mem_lines hb') (by rw [h0]; exact line_mem_lines hb'')
    (h5.mono fun i hi => ⟨by rw [h0]; exact line_mem_lines hi.2, hi.1⟩)
    (by simpa only [h0] using h1) (by simpa only [h0] using h2)
  rw [show (4 : ℝ) ^ 2 = 16 by norm_num, one_mul] at h6
  refine ⟨h6.1, h6.2.1, ?_⟩
  have h7 : Tendsto (fun c : ℝ => c / 2 + a) atTop (map ((↑) : Ioi (0 : ℝ) → ℝ) atTop) := by
    rw [map_val_Ioi_atTop]
    exact tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_div_const two_pos)
  have h8 : ∀ᶠ x in map ((↑) : Ioi (0 : ℝ) → ℝ) atTop, σ r t (D.borderedLine (b (2 * x - 2 * a))
      (U (2 * x - 2 * a)) (W (2 * x - 2 * a)) 0) = _ := h6.2.2
  filter_upwards [h7.eventually h8] with c hc
  rwa [show 2 * (c / 2 + (a : ℝ)) - 2 * a = c by ring] at hc

variable (D) in
omit hβ hσ in
private theorem moveLp_neg_moveLp (c d : ℝ) (f : Lp PairSpace 2 D.metric.cylinder.volume) :
    D.moveLp (-c) (D.moveLp d f) = D.moveLp (d - c) f := by
  have h := MetricFrame.End.moveLp_add (Ψ := D.metric.cylinderEnd (-1) (by norm_num))
    (W := PairSpace) (-c) d f
  exact h.trans (congrArg (fun e => D.moveLp e f) (neg_add_eq_sub c d))

omit hβ hσ in
private theorem tendsto_compContinuous {b : ℝ →ᵇ D.ZeroTerm} {β₀ β₁ : D.ZeroTerm} (c : ℝ)
    (hb : Tendsto b atTop (𝓝 β₀) ∧ Tendsto b atBot (𝓝 β₁)) :
    Tendsto (b.compContinuous ⟨(· + c), by fun_prop⟩) atTop (𝓝 β₀) ∧
      Tendsto (b.compContinuous ⟨(· + c), by fun_prop⟩) atBot (𝓝 β₁) :=
  ⟨hb.1.comp (tendsto_atTop_add_const_right atTop c tendsto_id),
    hb.2.comp (tendsto_atBot_add_const_right atBot c tendsto_id)⟩

/-- Moved operators have the same sign. -/
private theorem sign_borderedLine {c : ℝ} {b : ℝ →ᵇ D.ZeroTerm} {p q : ℕ}
    {u : Fin p → Lp PairSpace 2 D.metric.cylinder.volume}
    {w : Fin q → Lp PairSpace 2 D.metric.cylinder.volume}
    (hb : Tendsto b atTop (𝓝 (β r)) ∧ Tendsto b atBot (𝓝 (β t)))
    (hi : (D.borderedLine (b.compContinuous ⟨(· + c), by fun_prop⟩) (fun i => D.moveLp c (u i))
      (fun j => D.moveLp c (w j)) 0).IsInvertible) :
    σ r t (D.borderedLine b u w 0) = σ r t (D.borderedLine
      (b.compContinuous ⟨(· + c), by fun_prop⟩) (fun i => D.moveLp c (u i))
        (fun j => D.moveLp c (w j)) 0) := by
  have h1 := keepsSigns_lines (hβ r) (hβ t) (hσ.orients r t) c
  have h2 := line_mem_lines (tendsto_compContinuous c hb)
  refine (congrArg (fun S => σ r t S) (movedBy_borderedLine c b u w 0)).symm.trans
    (h1.sign_eq ?_ hi)
  rw [borderedLine, corner_borderedBy]
  exact h2

omit hβ hσ in
private theorem norm_compContinuous_sub_le {a : ℝ → ℝ}
    (hbb : ∀ η > 0, ∀ᶠ c in atTop, (∀ x, -(4 / 5 * c) ≤ x → ‖b c (x + a c) - b' x‖ ≤ η) ∧
      ∀ x, x ≤ 4 / 5 * c → ‖b c (x + (a c - c)) - b'' x‖ ≤ η) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ c in atTop, (∀ x, -(4 / 5 * c) ≤ x →
        ‖(b c).compContinuous ⟨(· + a c), by fun_prop⟩ x - b' x‖ ≤ η) ∧
      ∀ x, x ≤ 4 / 5 * c →
        ‖(b c).compContinuous ⟨(· + a c), by fun_prop⟩ (x - c) - b'' x‖ ≤ η := by
  filter_upwards [hbb η hη] with c hc
  refine ⟨hc.1, fun x hx => (congrArg (fun y => ‖b c y - b'' x‖) ?_).trans_le (hc.2 x hx)⟩
  show x - c + a c = x + (a c - c)
  ring

/-- **Long lines are cut** into two lines, the later one stands first. -/
theorem isInvertible_and_sign_borderedLine {a : ℝ → ℝ}
    (hb' : Tendsto b' atTop (𝓝 (β r)) ∧ Tendsto b' atBot (𝓝 (β s)))
    (hb'' : Tendsto b'' atTop (𝓝 (β s)) ∧ Tendsto b'' atBot (𝓝 (β t)))
    (hb : ∀ᶠ c in atTop, Tendsto (b c) atTop (𝓝 (β r)) ∧ Tendsto (b c) atBot (𝓝 (β t)))
    (hbb : ∀ η > 0, ∀ᶠ c in atTop, (∀ x, -(4 / 5 * c) ≤ x → ‖b c (x + a c) - b' x‖ ≤ η) ∧
      ∀ x, x ≤ 4 / 5 * c → ‖b c (x + (a c - c)) - b'' x‖ ≤ η)
    (hU' : ∀ i, Tendsto (fun c => D.moveLp (a c) (U c (.castAdd p' i))) atTop (𝓝 (u' i)))
    (hU'' : ∀ i, Tendsto (fun c => D.moveLp (a c - c) (U c (.natAdd p i))) atTop (𝓝 (u'' i)))
    (hW' : ∀ i, Tendsto (fun c => D.moveLp (a c) (W c (.castAdd q' i))) atTop (𝓝 (w' i)))
    (hW'' : ∀ i, Tendsto (fun c => D.moveLp (a c - c) (W c (.natAdd q i))) atTop (𝓝 (w'' i)))
    (hi : ∀ᶠ c in atTop, (D.borderedLine (b c) (U c) (W c) 0).IsInvertible ∧
      ∀ x, ‖x‖ ≤ K * ‖D.borderedLine (b c) (U c) (W c) 0 x‖) :
    let S' := D.borderedLine b' u' w' 0
    let S'' := D.borderedLine b'' u'' w'' 0
    (S'.IsInvertible ∧ ∀ x, ‖x‖ ≤ 16 * K * ‖S' x‖) ∧
      (S''.IsInvertible ∧ ∀ x, ‖x‖ ≤ 16 * K * ‖S'' x‖) ∧
      ∀ᶠ c in atTop, σ r t (D.borderedLine (b c) (U c) (W c) 0) =
        (-1) ^ (p * (p' + q')) * (σ r s S' * σ s t S'') := by
  have h1 := hi.mono fun c hc => isInvertible_borderedLine (c := a c) hc
  have h := isInvertible_and_sign_of_tendsto hβ hσ (K := K)
    (b := fun c => (b c).compContinuous ⟨(· + a c), by fun_prop⟩)
    (U := fun c i => D.moveLp (a c) (U c i)) (W := fun c i => D.moveLp (a c) (W c i)) hb' hb''
    (hb.mono fun c hc => tendsto_compContinuous (a c) hc)
    (fun η hη => norm_compContinuous_sub_le hbb hη) hU'
    (fun i => (hU'' i).congr fun c => (D.moveLp_neg_moveLp c (a c) _).symm) hW'
    (fun i => (hW'' i).congr fun c => (D.moveLp_neg_moveLp c (a c) _).symm) h1
  refine ⟨h.1, h.2.1, ?_⟩
  filter_upwards [h.2.2, h1, hb] with c hc hi hb
  exact (sign_borderedLine hβ hσ hb hi.1).trans hc

end FurtherProofs.MonopoleKnot.SliceDatum
