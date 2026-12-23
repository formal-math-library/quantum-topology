/-
Operators over a cylinder which are moved in time, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Neutral
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.WholeIdentification

/-!
# Operators which are moved in time over orbifolds

The sections over a cylinder are moved in time.  So an operator over the cylinder is moved, and its
slice terms are those at other times.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isNeutral_lineOperators`: an operator behind a
  constant one has the same signs.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.InstantonKnot
  (IsNeutral IsSplitting coeFn_tailLp corner eventually_forall_norm_sub_le_of_atBot
  isNeutral_of_tendsto neckLeft_nonneg neckSlope symbolMap tailLp tendsto_tailLp translate)
open FurtherProofs.PropertyP

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

private theorem symm_comp_comp_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a : E ≃ₗᵢ[ℝ] E} {b : F ≃ₗᵢ[ℝ] F} {S T : E →L[ℝ] F}
    (h : ∀ x, S (a x) = b (T x)) : (b.symm : F →L[ℝ] F) ∘L S ∘L (a : E →L[ℝ] E) = T :=
  ContinuousLinearMap.ext fun x => b.symm_apply_eq.2 (h x)

private theorem exists_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E →L[ℝ] ℝ) : ∃ x, ∀ y, φ y = ⟪x, y⟫ :=
  ⟨(InnerProductSpace.toDual ℝ E).symm φ, fun _ =>
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm⟩

private theorem comp_comp_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a : E →L[ℝ] E} {b : F →L[ℝ] F} {R S T : E →L[ℝ] F}
    (h : b ∘L R ∘L a = S) (h' : b ∘L S ∘L a = T) : b ∘L (b ∘L R ∘L a) ∘L a = T := by
  rw [h, h']

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I' N] [MeasurableSpace N] [BorelSpace N] [I'.Boundaryless] [SigmaCompactSpace N]
  [T2Space N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {F' : MetricBundle T' V} {j j₂ : OpenPartialHomeomorph N M} {δ δ₂ : ℝ} {χ χ₂ : N → ℝ}
  {χ' χ₂' : M → ℝ} {K : Set N}

omit [SigmaCompactSpace M] [T2Space M] [SigmaCompactSpace N] in
/-- Sections which are cut off in two ways agree where both cut-offs are one. -/
theorem MetricFrame.IsSharedCutoff.cutJets_sub_cutJets_mem (h : T'.IsSharedCutoff T j δ χ χ')
    (h₂ : T'.IsSharedCutoff T j₂ δ₂ χ₂ χ₂') (hF : F'.IsIdentification F j)
    (hF₂ : F'.IsIdentification F j₂) (hK : ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1)
    (hK₂ : ∀ x ∈ K, χ₂ =ᶠ[𝓝 x] fun _ => 1) (hj : ∀ x ∈ K, j x = j₂ x) (J : F.jets) :
    h.cutJets hF J - h₂.cutJets hF₂ J ∈ F'.supportedJets Kᶜ := by
  have h1 := h.coeFn_jetGradient_cutJets hF J
  have h2 := h₂.coeFn_jetGradient_cutJets hF₂ J
  have h3 := h.coeFn_cutLp (F.jetValue J)
  have h4 := h₂.coeFn_cutLp (F.jetValue J)
  rw [← h.jetValue_cutJets hF J] at h3
  rw [← h₂.jetValue_cutJets hF₂ J] at h4
  generalize h.cutJets hF J = G at h1 h3 ⊢
  generalize h₂.cutJets hF₂ J = G' at h2 h4 ⊢
  rw [MetricBundle.mem_supportedJets, map_sub, map_sub]
  filter_upwards [h1, h2, h3, h4, Lp.coeFn_sub (F'.jetValue G) (F'.jetValue G'),
    Lp.coeFn_sub (F'.jetGradient G) (F'.jetGradient G')] with x h1 h2 h3 h4 h5 h6 hx
  have hx := not_not.1 hx
  rw [h5, h6, Pi.sub_apply, Pi.sub_apply, h1, h2, h3, h4, T'.tensorDeriv_eq_zero (hK x hx),
    T'.tensorDeriv_eq_zero (hK₂ x hx), (hK x hx).self_of_nhds, (hK₂ x hx).self_of_nhds, hj x hx]
  exact ⟨sub_self _, sub_self _⟩

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {τ : OpenPartialHomeomorph N M}

omit [SigmaCompactSpace M] [T2Space M] [SigmaCompactSpace N] [T2Space N] in
/-- To carry functions over and to cut them off is the same up to the place `a`, where the cut-off
is one. -/
theorem MetricFrame.IsSharedCutoff.norm_cutLp_symm_sub_le (h : T'.IsSharedCutoff T j δ χ χ')
    (e : T'.IsIdentification T τ) (hs : τ.source = univ) (ht : τ.target = univ)
    (hj : ∀ x, j x = τ x) (hχ0 : ∀ x, 0 ≤ χ x) {s : N → ℝ} (hs' : Measurable s) {a : ℝ}
    (ha : ∀ x, s x < a → χ x = 1) (w : Lp W 2 T'.volume) :
    ‖h.symm.cutLp W w - (e.lpEquiv W hs ht).symm w‖ ≤ ‖tailLp hs' a w‖ := by
  rw [← (e.lpEquiv W hs ht).norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_sub (e.lpEquiv W hs ht (h.symm.cutLp W w)) w,
    e.coeFn_lpEquiv hs ht (h.symm.cutLp W w), e.ae_comp (h.symm.coeFn_cutLp w),
    coeFn_tailLp hs' a w] with x h1 h2 h3 h4
  have hx : x ∈ τ.source := hs ▸ mem_univ x
  have h5 : h.symm.cutLp W w (τ x) = χ x • w x := by
    rw [h3 hx]
    by_cases h6 : x ∈ j.source
    · rw [← hj, j.left_inv h6, h.apply_eq x h6]
    · rw [h.eq_zero h6, zero_smul, h.symm.eq_zero, zero_smul]
      intro h7
      refine h6 ?_
      have h8 := j.map_target h7
      have h9 : τ (j.symm (τ x)) = τ x := (hj _).symm.trans (j.right_inv h7)
      rwa [τ.injOn (hs ▸ mem_univ _) hx h9] at h8
  rw [h1, h4, Pi.sub_apply, h2, Function.comp_apply, h5]
  by_cases h6 : s x < a
  · rw [ha x h6, one_smul, sub_self, norm_zero]
    exact norm_nonneg _
  · rw [indicator_of_mem (by exact not_lt.1 h6)]
    have h7 : χ x • w x - w x = (χ x - 1) • w x := by rw [sub_smul, one_smul]
    rw [h7, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_sub_le_iff.2
      ⟨by linarith [le_of_abs_le (h.abs_le_left x)], by linarith [hχ0 x]⟩)

end Cutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {T : MetricFrame I M (n + 1)} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  [FiniteDimensional ℝ V'] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {Ψ : T.End J}
  {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}
  (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c)) {a : ℝ}

variable (W) in
/-- Functions on the cylinder are moved by the time `c`. -/
def MetricFrame.End.moveLp (Ψ : T.End J) (c : ℝ) :
    Lp W 2 Ψ.frame.cylinder.volume ≃ₗᵢ[ℝ] Lp W 2 Ψ.frame.cylinder.volume :=
  (Ψ.frame.isIdentification_translate c).lpEquiv W rfl rfl

/-- Sections over the cylinder are moved by the time `c`. -/
def MetricFrame.End.moveJets (c : ℝ) : F'.jets ≃ₗᵢ[ℝ] F'.jets := (hF' c).jetEquiv rfl rfl

open MetricFrame.End (laterPieces moveLp moveJets)

private theorem mul_zero_add (x y z t : ℝ) : (x * 0 + y * 0 * z) * t = 0 := by ring

omit [I.Boundaryless] in
/-- The slice terms of a moved operator are those at other times. -/
theorem MetricBundle.lineOperator_moveJets (c : ℝ)
    (b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) (G : F'.jets) :
    F.lineOperator F' γ L L' b (moveJets hF' c G) = Ψ.moveLp W c
      (F.lineOperator F' γ L L' (b.compContinuous ⟨(· + -c), by fun_prop⟩) G) := by
  have h := (Ψ.frame.isIdentification_translate c).isSharedCutoff rfl rfl
  have h1 : h.Intertwines (hF' c)
      (F.lineOperator F' γ L L' (b.compContinuous ⟨(· + -c), by fun_prop⟩))
      (F.lineOperator F' γ L L' b) (‖symbolMap γ‖ * 0 + ‖L'‖ * 0 * ‖L‖) := by
    refine (h.intertwines_symbol (hF' c) (symbolMap γ)).add (h.intertwines_sliceTerm (c := c)
      (θ := fun _ => 1) (F.isIdentification_translate c) (fun _ _ => rfl) continuous_const
        (fun _ => abs_one.le) (fun _ => rfl) le_rfl L L' (hF' c) fun t _ => ?_)
    show ‖b t - b (t + c + -c)‖ ≤ 0
    rw [add_neg_cancel_right, sub_self, norm_zero]
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 ((h1.comm_cut G).trans_eq (mul_zero_add _ _ _ _)))).trans
    ((Ψ.frame.isIdentification_translate c).cutLp_isSharedCutoff rfl rfl _)

omit [I.Boundaryless] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] in
private theorem tendsto_moved {X : Type*} [TopologicalSpace X] {b : ℝ → X} {β : X} {l : Filter ℝ}
    (hl : ∀ c, Tendsto (· + c) l l) (hb : Tendsto (fun t => b (Ψ.sign * t)) l (𝓝 β)) (c : ℝ) :
    Tendsto (fun t => b (Ψ.sign * t + -c)) l (𝓝 β) := by
  refine (hb.comp (hl (-(Ψ.sign * c)))).congr fun t => congrArg b ?_
  linear_combination -c * Ψ.sign_mul_self

omit [I.Boundaryless] in
theorem MetricBundle.moveLp_symm_comp_lineOperator (c : ℝ)
    (b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    ((Ψ.moveLp W c).symm : _ →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume) ∘L
      F.lineOperator F' γ L L' b ∘L (moveJets hF' c : _ →L[ℝ] F'.jets) =
        F.lineOperator F' γ L L' (b.compContinuous ⟨(· + -c), by fun_prop⟩) :=
  symm_comp_comp_eq (MetricBundle.lineOperator_moveJets hF' c b)

omit [I.Boundaryless] in
theorem MetricFrame.End.moveLp_moveLp (c : ℝ) (f : Lp W 2 Ψ.frame.cylinder.volume) :
    Ψ.moveLp W c (Ψ.moveLp W c f) = Ψ.moveLp W (c + c) f := Lp.ext <| by
  have h := Ψ.frame.isIdentification_translate c
  filter_upwards [h.coeFn_lpEquiv rfl rfl (Ψ.moveLp W c f), h.ae_comp (h.coeFn_lpEquiv rfl rfl f),
    (Ψ.frame.isIdentification_translate (c + c)).coeFn_lpEquiv rfl rfl f] with p h1 h2 h3
  refine h1.trans ((h2 (mem_univ p)).trans (Eq.trans ?_ h3.symm))
  exact congrArg (fun t => f (t, p.2)) (add_assoc p.1 c c)

omit [I.Boundaryless] in
private theorem moveLp_symm_eq {c d : ℝ} (hc : c + c = d) (f : Lp W 2 Ψ.frame.cylinder.volume) :
    (Ψ.moveLp W d).symm f = (Ψ.moveLp W c).symm ((Ψ.moveLp W c).symm f) := by
  rw [LinearIsometryEquiv.symm_apply_eq, ← hc, ← MetricFrame.End.moveLp_moveLp,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

omit [I.Boundaryless] in
private theorem jetValue_moveJets (c : ℝ) (G : F'.jets) :
    F'.jetValue (moveJets hF' c G) = Ψ.moveLp V' c (F'.jetValue G) :=
  (hF' c).jetValue_jetEquiv rfl rfl G

omit [I.Boundaryless] in
theorem MetricFrame.End.moveJets_moveJets (c : ℝ) (G : F'.jets) :
    moveJets hF' c (moveJets hF' c G) = moveJets hF' (c + c) G :=
  F'.injective_jetValue ((jetValue_moveJets hF' c _).trans
    ((congrArg _ (jetValue_moveJets hF' c G)).trans ((moveLp_moveLp c _).trans
      (jetValue_moveJets hF' (c + c) G).symm)))

/-- The second half of a section is the section, moved in time, up to the time `r / 2`. -/
private theorem cut_sub_moveJets_mem (a : ℝ) (r : Ioi (0 : ℝ)) (G : F'.jets) :
    ((laterPieces W hF' a r).cut G).2 - moveJets hF' (Ψ.sign * (2 * r - 2 * a)) G ∈
      F'.supportedJets {p | -Ψ.sign * p.1 < r / 2}ᶜ :=
  (Ψ.laterNeck a r.2).swap.isSharedCutoff.cutJets_sub_cutJets_mem
    ((Ψ.frame.isIdentification_translate _).isSharedCutoff rfl rfl) _ (hF' _)
      (fun _ => (Ψ.laterNeck a r.2).swap.eventuallyEq_one) (fun _ _ => .rfl) (fun _ _ => rfl) G

/-- Inner products do not see the difference of the second half of a section and the moved
section. -/
private theorem eventually_abs_inner_le (a : ℝ) (G₀ : F'.jets) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ G : F'.jets, |⟪G₀, ((laterPieces W hF' a r).cut G).2 -
      moveJets hF' (Ψ.sign * (2 * r - 2 * a)) G⟫| ≤ ε * ‖G‖ := by
  have hs : Measurable fun p : ℝ × Ψ.Slice => -Ψ.sign * p.1 := by fun_prop
  have h2 : Tendsto (fun r : Ioi (0 : ℝ) => (r : ℝ) / 2) atTop atTop :=
    Tendsto.atTop_div_const two_pos (map_val_Ioi_atTop 0).le
  have h3 := ((tendsto_tailLp hs (F'.jetValue G₀)).comp h2).add
    ((tendsto_tailLp hs (F'.jetGradient G₀)).comp h2)
  filter_upwards [Tendsto.eventually_ge_atTop (map_val_Ioi_atTop 0).le neckSlope,
    h3.eventually_le_const ((add_zero (0 : ℝ)).trans_lt (by positivity : 0 < ε / 5))] with r hr h4 G
  have h5 := LongNeck.abs_inner_le hs G₀ (cut_sub_moveJets_mem (W := W) hF' a r G)
  have h6 : ‖((laterPieces W hF' a r).cut G).2 - moveJets hF' (Ψ.sign * (2 * r - 2 * a)) G‖ ≤
      5 * ‖G‖ :=
    (norm_sub_le _ _).trans ((add_le_add ((norm_snd_le _).trans
      ((MetricFrame.End.isBoundedBy_laterPieces W hF' a hr).norm_cut G))
        ((moveJets hF' _).norm_map G).le).trans_eq (by ring))
  exact h5.trans ((mul_le_mul h4 h6 (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-- Linear forms do not see this difference. -/
private theorem eventually_abs_le (a : ℝ) (φ : F'.jets →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ G : F'.jets, |φ (((laterPieces W hF' a r).cut G).2 -
      moveJets hF' (Ψ.sign * (r - a)) (moveJets hF' (Ψ.sign * (r - a)) G))| ≤ ε * ‖G‖ := by
  refine (exists_inner φ).elim fun G₀ hφ =>
    (eventually_abs_inner_le (W := W) hF' a G₀ hε).mono fun r hr G => ?_
  have h1 : moveJets hF' (Ψ.sign * (r - a)) (moveJets hF' (Ψ.sign * (r - a)) G) =
      moveJets hF' (Ψ.sign * (2 * r - 2 * a)) G :=
    (MetricFrame.End.moveJets_moveJets hF' _ G).trans
      (congrArg (fun c => moveJets hF' c G) (by ring))
  exact (congrArg abs ((congrArg (fun K => φ (_ - K)) h1).trans (hφ _))).trans_le (hr G)

/-- A function over the second half which is glued with zero is the function, moved in time. -/
private theorem tendsto_glueF_sub (a : ℝ) (w : Lp W 2 Ψ.frame.cylinder.volume) :
    Tendsto (fun r : Ioi (0 : ℝ) => (laterPieces W hF' a r).glueF (0, w) -
      (Ψ.moveLp W (Ψ.sign * (2 * r - 2 * a))).symm w) atTop (𝓝 0) := by
  have hs : Measurable fun p : ℝ × Ψ.Slice => -Ψ.sign * p.1 := by fun_prop
  have h2 : Tendsto (fun r : Ioi (0 : ℝ) => (r : ℝ) / 2) atTop atTop :=
    Tendsto.atTop_div_const two_pos (map_val_Ioi_atTop 0).le
  refine squeeze_zero_norm (fun r => ?_) ((tendsto_tailLp hs w).comp h2)
  have h3 := (Ψ.laterNeck a r.2).swap.isSharedCutoff.norm_cutLp_symm_sub_le (a := r / 2)
    (Ψ.frame.isIdentification_translate (Ψ.sign * (2 * r - 2 * a))) rfl rfl (fun _ => rfl)
      (fun _ => neckLeft_nonneg _) hs
        (fun x hx => ((Ψ.laterNeck a r.2).swap.eventuallyEq_one hx).self_of_nhds) w
  have h4 : (laterPieces W hF' a r).glueF (0, w) =
      (Ψ.laterNeck a r.2).isSharedCutoff.symm.cutLp W 0 +
        (Ψ.laterNeck a r.2).swap.isSharedCutoff.symm.cutLp W w := rfl
  rwa [h4, map_zero, zero_add]

variable {β₀ β₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {K : F'.jets →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}

omit [I.Boundaryless] in
/-- Moved operators have the same limits. -/
theorem MetricBundle.moveLp_symm_comp_mem_lineOperators
    (hK : K ∈ F.lineOperators F' γ L L' β₀ β₁) (c : ℝ) :
    ((Ψ.moveLp W c).symm : _ →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume) ∘L
      K ∘L (moveJets hF' c : _ →L[ℝ] F'.jets) ∈ F.lineOperators F' γ L L' β₀ β₁ := by
  obtain ⟨b, h₀, h₁, rfl⟩ := hK
  exact ⟨_, tendsto_moved (fun c => tendsto_atBot_add_const_right _ c tendsto_id) h₀ c,
    tendsto_moved (fun c => tendsto_atTop_add_const_right _ c tendsto_id) h₁ c,
      MetricBundle.moveLp_symm_comp_lineOperator hF' c b⟩

/-- A moved operator splits into its first limit and the operator itself. -/
private theorem isSplitting_moved (a : ℝ)
    {b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hb : Tendsto (fun t => b (Ψ.sign * t)) atBot (𝓝 β₀)) :
    IsSplitting atTop (laterPieces W hF' a) (fun r => F.lineOperator F' γ L L'
      (b.compContinuous ⟨(· + -(Ψ.sign * (2 * r - 2 * a))), by fun_prop⟩))
        ((F.lineOperator F' γ L L' (.const ℝ β₀)).prodMap (F.lineOperator F' γ L L' b)) := by
  refine MetricBundle.isSplitting_lineOperator hF' (fun ε hε => ?_)
    fun ε hε => .of_forall fun r t _ => ?_
  · have h2 : Tendsto (fun r : Ioi (0 : ℝ) => (r : ℝ) / 2) atTop atTop :=
      Tendsto.atTop_div_const two_pos (map_val_Ioi_atTop 0).le
    filter_upwards [h2.eventually (eventually_forall_norm_sub_le_of_atBot Ψ.sign_mul_self hb hε)]
      with r hr t ht
    refine (norm_sub_rev _ _).trans_le (hr _ ?_)
    have h3 : Ψ.sign * (t + -(Ψ.sign * (2 * r - 2 * a))) = Ψ.sign * t + 2 * a - 2 * r := by
      linear_combination (2 * a - 2 * r) * Ψ.sign_mul_self
    exact h3.trans_le (by linarith)
  · show ‖b t - b (t + _ + -_)‖ ≤ ε
    rw [add_neg_cancel_right, sub_self, norm_zero]
    exact hε.le

omit [I.Boundaryless] in
private theorem comp_comp_lineOperator {c d : ℝ} (hc : c + c = d)
    (b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    ((Ψ.moveLp W c).symm : _ →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume) ∘L
      (((Ψ.moveLp W c).symm : _ →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume) ∘L
        F.lineOperator F' γ L L' b ∘L (moveJets hF' c : _ →L[ℝ] F'.jets)) ∘L
          (moveJets hF' c : _ →L[ℝ] F'.jets) =
            F.lineOperator F' γ L L' (b.compContinuous ⟨(· + -d), by fun_prop⟩) :=
  comp_comp_eq (MetricBundle.moveLp_symm_comp_lineOperator hF' c b)
    ((MetricBundle.moveLp_symm_comp_lineOperator hF' c _).trans (congrArg _
      (BoundedContinuousFunction.ext fun t => congrArg b (by
        show t + -c + -c = t + -d
        linarith))))

/-- **An operator behind a constant one** has the same signs. -/
theorem MetricBundle.isNeutral_lineOperators [FiniteDimensional ℝ W] (a : ℝ)
    {S : F'.jets × (Fin 0 → ℝ) →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume × (Fin 0 → ℝ)}
    (hS : corner S = F.lineOperator F' γ L L' (.const ℝ β₀)) (hi : S.IsInvertible) {p q : ℕ}
    {R : F'.jets × (Fin p → ℝ) →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume × (Fin q → ℝ)}
    (hR : corner R ∈ F.lineOperators F' γ L L' β₀ β₁) (hi' : R.IsInvertible) :
    IsNeutral atTop (laterPieces W hF' a) (F.lineOperators F' γ L L' β₀ β₁) S R := by
  refine hR.elim fun b hb => isNeutral_of_tendsto (P := laterPieces W hF' a)
    (𝒟 := F.lineOperators F' γ L L' β₀ β₁) (a := fun r => moveJets hF' (Ψ.sign * (r - a)))
    (b := fun r => (Ψ.moveLp W (Ψ.sign * (r - a))).symm)
    (MetricFrame.End.isExhausting_laterPieces W hF' a)
    (fun _ hK _ hK' => sub_mem_approximable_of_mem_lineOperators hK hK')
    (fun r K hK => MetricBundle.moveLp_symm_comp_mem_lineOperators hF' hK _)
    (fun φ ε hε => eventually_abs_le hF' a φ hε)
    (fun w => (tendsto_glueF_sub hF' a w).congr fun r => congrArg _ (moveLp_symm_eq ?_ w))
      (isSplitting_moved hF' a hb.1) (fun r => comp_comp_lineOperator hF' ?_ b) hS hi hb.2.2
        ⟨b, hb.1, hb.2.1, rfl⟩ hi' <;>
    ring

end FurtherProofs.Orbifold
