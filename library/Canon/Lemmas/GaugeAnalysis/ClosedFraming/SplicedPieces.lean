/-
Framings of spliced paths from those of the pieces.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.GluedFramings
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ModelFramings
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ComplexGlued
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndSign

/-!
# Pieces of spliced paths

Where the models of spliced paths come near those of two pieces on their sides, the framings of
the pieces put at their times and glued frame the spliced paths, and so do three of them when the
switch lies before, between or after the pieces.

## Main definitions

* `FarTopology.InstantonClosed.HasSplicedModels`: models of spliced paths.

## Main results

* `FarTopology.InstantonClosed.eventually_isContinuousFraming_spliced_left`,
  `FarTopology.InstantonClosed.eventually_isContinuousFraming_spliced_right`: one piece glued
  beside a framing of the other.
* `FarTopology.InstantonClosed.exists_spliced_of_models`: the glued framings.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- In every order from the second and every small weight the two pieces and, in the end, the
spliced paths have models, those of the spliced paths glued from those of the pieces. -/
def HasSplicedModels (e : OrientedFrame o) {X : Type*} (l : Filter X) (a₁ a₂ : X → ℝ)
    (L₁ L₂ : ℝ → Pair M → Pair M) (L : X → ℝ → Pair M → Pair M)
    (Dm Dp Dq : PairPath M → PairPath M) : Prop :=
  ∀ n, 2 ≤ n → ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ (F₁ : ℝ → OrientedFrame o) (r₁ : ℝ)
      (B₁ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Xm Xn : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (F₂ : ℝ → OrientedFrame o) (r₂ : ℝ)
      (B₂ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Xn' Xq : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (F : X → ℝ → OrientedFrame o) (r : X → ℝ)
      (B : X → Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Ym Yq : X → Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
    IsSwitchModel e n d L₁ Dm Dp F₁ r₁ B₁ Xm Xn ∧ IsSwitchModel e n d L₂ Dp Dq F₂ r₂ B₂ Xn' Xq ∧
    (∀ᶠ x in l, IsSwitchModel e n d (L x) Dm Dq (F x) (r x) (B x) (Ym x) (Yq x)) ∧
    IsSplicedModel e l a₁ a₂ F₁ F₂ F B₁ B₂ B

variable {e : OrientedFrame o} {X : Type*} {l : Filter X} {a₁ a₂ : X → ℝ}
  {L₁ L₂ : ℝ → Pair M → Pair M} {Lx : X → ℝ → Pair M → Pair M}
  {Dm Dp Dq : PairPath M → PairPath M} {x₁ x₂ c₁ c₂ fα fβ fγ : Border (PairPath M) (PairPath M)}

omit [ConnectedSpace M] in
/-- A frame bound enlarged. -/
theorem isFrameBound_mono {n : ℕ} {C C' : ℝ} {f : OrientedFrame o}
    (h : IsFrameBound e n C f) (hC : C ≤ C') : IsFrameBound e n C' f := fun u v hv =>
  ⟨(h u v hv).1.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _)),
    (h u v hv).2.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))⟩

section Terms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B B' : Fin 2 → ℝ →ᵇ (H →L[ℝ] H)} {r t : ℝ}

/-- Switched terms with the switches moved along are as near as their parts. -/
theorem norm_switchTerm_shift_sub_le {a ε : ℝ} (h : ∀ j, ‖B j t - B' j (t - a)‖ ≤ ε) :
    ‖switchTerm (B 0) (B 1) r t - switchTerm (B' 0) (B' 1) (r - a) (t - a)‖ ≤ ε := by
  rw [switchTerm_apply, switchTerm_apply, sub_sub_sub_cancel_right]
  set s := Real.smoothTransition (r - t)
  have hs : 0 ≤ s := Real.smoothTransition.nonneg _
  have hs' : s ≤ 1 := Real.smoothTransition.le_one _
  rw [show B 0 t + s • (B 1 t - B 0 t) - (B' 0 (t - a) + s • (B' 1 (t - a) - B' 0 (t - a))) =
    (1 - s) • (B 0 t - B' 0 (t - a)) + s • (B 1 t - B' 1 (t - a)) by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs]
  nlinarith [h 0, h 1]

/-- After the switch the switched term is the first one. -/
theorem switchTerm_apply_of_le (h : r ≤ t) : switchTerm (B 0) (B 1) r t = B 0 t := by
  rw [switchTerm_apply, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, add_zero]

/-- Long before the switch the switched term is the second one. -/
theorem switchTerm_apply_of_add_le (h : t + 1 ≤ r) : switchTerm (B 0) (B 1) r t = B 1 t := by
  rw [switchTerm_apply, Real.smoothTransition.one_of_one_le (by linarith), one_smul,
    add_sub_cancel]

end Terms

section Core

variable {n : ℕ} {d : ℝ} {F₁ F₂ : ℝ → OrientedFrame o} {r₁ r₂ : ℝ}
  {F : X → ℝ → OrientedFrame o} {r : X → ℝ}
  {B₁ B₂ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {B : X → Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}

/-- **Two pieces moved to their times.**  Pieces along the frames of the two sides, tight enough
and far enough from a middle near that of the splice, glue in both orders to framings of the
operators read there by terms near theirs. -/
theorem exists_isFraming_spliced {P Y P' Y' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup P'] [NormedSpace ℝ P']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace P] [CompleteSpace Y]
    [CompleteSpace P'] [CompleteSpace Y'] (hn : 2 ≤ n) (hF₁ : IsRestingPath e F₁ r₁)
    (hF₂ : IsRestingPath e F₂ r₂) (hF : ∀ᶠ x in l, IsRestingPath e (F x) (r x))
    (hs : IsSplicedModel e l a₁ a₂ F₁ F₂ F B₁ B₂ B) {k : ℝ} (hk : 0 ≤ k) :
    ∃ L ε η : ℝ, 0 < L ∧ 0 < ε ∧ 0 < η ∧ ∀ ρ : ℝ, ∀ᶠ x in l,
      ∀ {T T₁ T₂ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
        {β₁ β₂ : Border (PairPath M) (PairPath M)} (p₁ : GluingPiece e n d F₁ T₁ β₁ P Y)
        (p₂ : GluingPiece e n d F₂ T₂ β₂ P' Y') {D : PairPath M → PairPath M}
        {m η' lo₁ hi₁ lo₂ hi₂ : ℝ},
        p₁.IsTight k η' lo₁ hi₁ → p₂.IsTight k η' lo₂ hi₂ → 0 ≤ η' → η' ≤ η →
        |m - (a₁ x + a₂ x) / 2| ≤ ρ → hi₁ + a₁ x + L < m → m + L < lo₂ + a₂ x →
        (∀ t, t ≤ m + L → ‖T t - T₁ (t - a₁ x)‖ ≤ ε) →
        (∀ t, m - L ≤ t → ‖T t - T₂ (t - a₂ x)‖ ≤ ε) →
        IsReadOperator e (F x) n d D T →
        Border.IsFraming ((β₁.transport (shift (a₁ x)) (shift (-(a₁ x)))).append
            (β₂.transport (shift (a₂ x)) (shift (-(a₂ x))))) D (orientationSubmodule e)
            (orientationSubmodule e) (evalForms M) ∧
          Border.IsFraming ((β₂.transport (shift (a₂ x)) (shift (-(a₂ x)))).append
            (β₁.transport (shift (a₁ x)) (shift (-(a₁ x))))) D (orientationSubmodule e)
            (orientationSubmodule e) (evalForms M) := by
  obtain ⟨C₁, -, hC₁⟩ := exists_isFrameBound hF₁ hn
  obtain ⟨C₂, -, hC₂⟩ := exists_isFrameBound hF₂ hn
  obtain ⟨L, ε, η, hL, hε, hη, hglue⟩ := exists_glued_gluingPiece (e := e) (n := n) (d := d)
    (P := P) (P' := P') (Y := Y) (Y' := Y') (C := max C₁ C₂) hk one_pos
  refine ⟨L, ε, η, hL, hε, hη, fun ρ => ?_⟩
  filter_upwards [hF, hs.frame_left (ρ + L), hs.frame_right (ρ + L)] with x hFx hfl hfr
  intro T T₁ T₂ β₁ β₂ p₁ p₂ D m η' lo₁ hi₁ lo₂ hi₂ hp₁ hp₂ hη0 hη' hm hlo hhi hl hr hD
  obtain ⟨hm₁, hm₂⟩ := abs_le.1 hm
  obtain ⟨q₁, hq₁, -⟩ := p₁.exists_translate (a₁ x)
  obtain ⟨q₂, hq₂, -⟩ := p₂.exists_translate (a₂ x)
  obtain ⟨q, q', -, -, -⟩ := hglue q₁ q₂ (B := T) (m := m) hn hFx (hF₁.comp_sub (a₁ x))
    (hF₂.comp_sub (a₂ x))
    (fun t => by
      rcases le_total t ((a₁ x + a₂ x) / 2 + (ρ + L)) with ht | ht
      · rw [hfl t ht]
        exact isFrameBound_mono (hC₁ _) (le_max_left _ _)
      · rw [hfr t (by linarith [abs_nonneg (m - (a₁ x + a₂ x) / 2)])]
        exact isFrameBound_mono (hC₂ _) (le_max_right _ _))
    (fun t => isFrameBound_mono (hC₁ _) (le_max_left _ _))
    (fun t => isFrameBound_mono (hC₂ _) (le_max_right _ _))
    (hq₁ _ _ _ _ hp₁) (hq₂ _ _ _ _ hp₂) hη0 hη' hlo hhi
    (fun t ht => hfl t (by linarith)) (fun t ht => hfr t (by linarith))
    (fun t ht => by simpa [sub_eq_add_neg] using hl t ht)
    (fun t ht => by simpa [sub_eq_add_neg] using hr t ht)
  exact ⟨q.isFraming hD, q'.isFraming hD⟩

end Core

section Switched

variable {n : ℕ} {d : ℝ} {L : ℝ → Pair M → Pair M} {F : ℝ → OrientedFrame o} {a : ℝ}
  {B : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {Xm Xp : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  {y z : Border (PairPath M) (PairPath M)}

/-- **Switched long before the centre**, the framings of the path and of the early end are pieces
with one bound, tight at every bound on the vectors. -/
theorem exists_early_pieces (hn : 2 ≤ n) (h : IsSwitchModel e n d L Dm Dp F a B Xm Xp)
    {Ψ : (Fin y.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin y.n → ℝ)}
    (hr : IsBorderReading e F n d y Ψ Q)
    {Ψ' : (Fin z.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q' : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin z.n → ℝ)}
    (hr' : IsBorderReading e (fun _ => F (-a)) n d z Ψ' Q')
    (hy : y.IsFraming (pathOperator L fun _ => 0) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M))
    (hz : z.IsFraming Dm (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∃ k, 0 ≤ k ∧ ∀ η > 0, ∃ S, 0 ≤ S ∧ ∀ r, r + 2 * S ≤ 0 →
      ∃ q : GluingPiece e n d F (switchTerm (B 0) (B 1) r)
          (y.append (z.transport (shift r) (shift (-r))))
          ((Fin y.m → ℝ) × (Fin z.m → ℝ)) ((Fin y.n → ℝ) × (Fin z.n → ℝ)),
        q.IsTight k η (-S + r) S := by
  obtain ⟨p, -, -, hp⟩ := exists_gluingPiece h.linearised hr hy
  obtain ⟨p', -, -, hp'⟩ := exists_gluingPiece h.early hr' hz
  obtain ⟨C, -, hC⟩ := exists_isFrameBound h.rest hn
  have hk : (0 : ℝ) ≤ max ‖p.sol‖ ‖p'.sol‖ := le_max_of_le_left p.sol.opNorm_nonneg
  obtain ⟨l, ε, η₁, hl, hε, hη₁, hglue⟩ := exists_switchedPiece_early (e := e) (n := n) (d := d)
    (P := Fin y.m → ℝ) (P' := Fin z.m → ℝ) (Y := Fin y.n → ℝ) (Y' := Fin z.n → ℝ) (C := C) hn hk
  refine ⟨48 * max ‖p.sol‖ ‖p'.sol‖, by positivity, fun η hη => ?_⟩
  obtain ⟨η', hη', hη'₁, hη'₂⟩ : ∃ η', 0 < η' ∧ η' ≤ η₁ ∧ 2 * (C * C) * η' ≤ η := by
    refine ⟨min η₁ (η / (2 * (C * C) + 1)), lt_min hη₁
      (div_pos hη (by linarith [mul_self_nonneg C])), min_le_left _ _, ?_⟩
    have h0 : (0 : ℝ) ≤ 2 * (C * C) := by linarith [mul_self_nonneg C]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) h0).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨T, hT0, hT⟩ := hp η' hη'
  obtain ⟨T', hT'0, hT'⟩ := hp' η' hη'
  obtain ⟨t₀, ht₀⟩ := eventually_atBot.1 (eventually_all.2 fun j =>
    (tendsto_iff_norm_sub_tendsto_zero.1 (h.tendsto_atBot j)).eventually (ge_mem_nhds hε))
  obtain ⟨S, hST, hST', hSa, hSt⟩ : ∃ S, T ≤ S ∧ T' ≤ S ∧ |a| ≤ S ∧ -S ≤ t₀ :=
    ⟨T + T' + |a| + |t₀|, by linarith [abs_nonneg a, abs_nonneg t₀],
      by linarith [abs_nonneg a, abs_nonneg t₀], by linarith [abs_nonneg t₀],
      by linarith [abs_nonneg a, neg_abs_le t₀]⟩
  refine ⟨S + l + 1, by linarith [hT0.trans hST], fun r hr0 => ?_⟩
  obtain ⟨q, hq⟩ := hglue (B := B) p p' h.rest hC hη'.le hη'₁
    (hT.mono (le_max_left _ _) le_rfl (by linarith) hST)
    (hT'.mono (le_max_right _ _) le_rfl (by linarith) hST') hSa
    (fun t ht j => ht₀ t (ht.trans hSt) j)
    (fun t => by rw [sub_self, norm_zero]; exact hε.le) (r := r) hr0
  exact ⟨q, hq.mono le_rfl hη'₂ (by linarith) (by linarith)⟩

/-- **Switched long after the centre**, the framings of the complex linear operator and of the
late end are pieces with one bound, tight at every bound on the vectors. -/
theorem exists_late_pieces (hn : 2 ≤ n) (h : IsSwitchModel e n d L Dm Dp F a B Xm Xp)
    {Ψ : (Fin y.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin y.n → ℝ)}
    (hr : IsBorderReading e F n d y Ψ Q)
    {Ψ' : (Fin z.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q' : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin z.n → ℝ)}
    (hr' : IsBorderReading e (fun _ => F a) n d z Ψ' Q')
    (hy : y.IsFraming (pathOperator L fun _ => 1) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M))
    (hz : z.IsFraming Dp (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∃ k, 0 ≤ k ∧ ∀ η > 0, ∃ S, 0 ≤ S ∧ ∀ r, 2 * S ≤ r →
      ∃ q : GluingPiece e n d F (switchTerm (B 0) (B 1) r)
          (y.append (z.transport (shift r) (shift (-r))))
          ((Fin y.m → ℝ) × (Fin z.m → ℝ)) ((Fin y.n → ℝ) × (Fin z.n → ℝ)),
        q.IsTight k η (-S) (S + r) := by
  obtain ⟨p, -, -, hp⟩ := exists_gluingPiece h.complexLinear hr hy
  obtain ⟨p', -, -, hp'⟩ := exists_gluingPiece h.late hr' hz
  obtain ⟨C, -, hC⟩ := exists_isFrameBound h.rest hn
  have hk : (0 : ℝ) ≤ max ‖p.sol‖ ‖p'.sol‖ := le_max_of_le_left p.sol.opNorm_nonneg
  obtain ⟨l, ε, η₁, hl, hε, hη₁, hglue⟩ := exists_switchedPiece_late (e := e) (n := n) (d := d)
    (P := Fin y.m → ℝ) (P' := Fin z.m → ℝ) (Y := Fin y.n → ℝ) (Y' := Fin z.n → ℝ) (C := C) hn hk
  refine ⟨48 * max ‖p.sol‖ ‖p'.sol‖, by positivity, fun η hη => ?_⟩
  obtain ⟨η', hη', hη'₁, hη'₂⟩ : ∃ η', 0 < η' ∧ η' ≤ η₁ ∧ 2 * (C * C) * η' ≤ η := by
    refine ⟨min η₁ (η / (2 * (C * C) + 1)), lt_min hη₁
      (div_pos hη (by linarith [mul_self_nonneg C])), min_le_left _ _, ?_⟩
    have h0 : (0 : ℝ) ≤ 2 * (C * C) := by linarith [mul_self_nonneg C]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) h0).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨T, hT0, hT⟩ := hp η' hη'
  obtain ⟨T', hT'0, hT'⟩ := hp' η' hη'
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (eventually_all.2 fun j =>
    (tendsto_iff_norm_sub_tendsto_zero.1 (h.tendsto_atTop j)).eventually (ge_mem_nhds hε))
  obtain ⟨S, hST, hST', hSa, hSt⟩ : ∃ S, T ≤ S ∧ T' ≤ S ∧ |a| ≤ S ∧ t₀ ≤ S :=
    ⟨T + T' + |a| + |t₀|, by linarith [abs_nonneg a, abs_nonneg t₀],
      by linarith [abs_nonneg a, abs_nonneg t₀], by linarith [abs_nonneg t₀],
      by linarith [abs_nonneg a, le_abs_self t₀]⟩
  refine ⟨S + l + 1, by linarith [hT0.trans hST], fun r hr0 => ?_⟩
  obtain ⟨q, hq⟩ := hglue (B := B) p p' h.rest hC hη'.le hη'₁
    (hT.mono (le_max_left _ _) le_rfl (by linarith) hST)
    (hT'.mono (le_max_right _ _) le_rfl (by linarith) hST') hSa
    (fun t ht j => ht₀ t (hSt.trans ht) j)
    (fun t => by rw [sub_self, norm_zero]; exact hε.le) (r := r) hr0
  exact ⟨q, hq.mono le_rfl hη'₂ (by linarith) (by linarith)⟩

end Switched

section Triple

variable {d : ℝ} {F₁ F₂ : ℝ → OrientedFrame o} {r₁ r₂ : ℝ}
  {B₁ B₂ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {Xm Xn Xn' Xq : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  {F : X → ℝ → OrientedFrame o} {r : X → ℝ}
  {B : X → Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {Ym Yq : X → Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}

/-- **Two framings moved to their times** frame the operators of the spliced paths. -/
theorem eventually_isFraming_spliced_pair (hF₁ : IsRestingPath e F₁ r₁)
    (hF₂ : IsRestingPath e F₂ r₂) (hs : IsSplicedModel e l a₁ a₂ F₁ F₂ F B₁ B₂ B) (j : Fin 2)
    {D₁ D₂ : PairPath M → PairPath M} {D : X → PairPath M → PairPath M}
    (hD₁ : IsReadOperator e F₁ 2 d D₁ (B₁ j)) (hD₂ : IsReadOperator e F₂ 2 d D₂ (B₂ j))
    (hD : ∀ᶠ x in l, IsRestingPath e (F x) (r x) ∧ IsReadOperator e (F x) 2 d (D x) (B x j))
    {β₁ β₂ : Border (PairPath M) (PairPath M)}
    {Ψ : (Fin β₁.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin β₁.n → ℝ)}
    (hr : IsBorderReading e F₁ 2 d β₁ Ψ Q)
    {Ψ' : (Fin β₂.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q' : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin β₂.n → ℝ)}
    (hr' : IsBorderReading e F₂ 2 d β₂ Ψ' Q')
    (hβ₁ : β₁.IsFraming D₁ (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hβ₂ : β₂.IsFraming D₂ (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∀ᶠ x in l, (gluedBorder β₁ β₂ (a₁ x, a₂ x)).IsFraming (D x) (orientationSubmodule e)
        (orientationSubmodule e) (evalForms M) ∧
      (gluedBorder β₂ β₁ (a₂ x, a₁ x)).IsFraming (D x) (orientationSubmodule e)
        (orientationSubmodule e) (evalForms M) := by
  obtain ⟨p, -, -, hp⟩ := exists_gluingPiece hD₁ hr hβ₁
  obtain ⟨p', -, -, hp'⟩ := exists_gluingPiece hD₂ hr' hβ₂
  obtain ⟨L, ε, η, hL, hε, hη, hglue⟩ := exists_isFraming_spliced (P := Fin β₁.m → ℝ)
    (Y := Fin β₁.n → ℝ) (P' := Fin β₂.m → ℝ) (Y' := Fin β₂.n → ℝ) le_rfl hF₁ hF₂
    (hD.mono fun x hx => hx.1) hs (k := max ‖p.sol‖ ‖p'.sol‖)
    (le_max_of_le_left p.sol.opNorm_nonneg)
  obtain ⟨T₁, hT₁0, hT₁⟩ := hp η hη
  obtain ⟨T₂, hT₂0, hT₂⟩ := hp' η hη
  filter_upwards [hD, hglue 0, hs.near_left L ε hε, hs.near_right L ε hε,
    hs.gap.eventually_ge_atTop (2 * (T₁ + T₂ + L + 1))] with x hx hG hnl hnr hgap
  exact hG p p' (m := (a₁ x + a₂ x) / 2) (T := B x j)
    (hT₁.mono (le_max_left _ _) le_rfl le_rfl le_rfl)
    (hT₂.mono (le_max_right _ _) le_rfl le_rfl le_rfl) hη.le le_rfl (by simp)
    (by linarith) (by linarith) (fun t ht => hnl t ht j) (fun t ht => hnr t ht j) hx.2

/-- **The switch before both pieces.** -/
theorem exists_isFraming_spliced_early (h₁ : IsSwitchModel e 2 d L₁ Dm Dp F₁ r₁ B₁ Xm Xn)
    (h₂ : IsSwitchModel e 2 d L₂ Dp Dq F₂ r₂ B₂ Xn' Xq)
    (h : ∀ᶠ x in l, IsSwitchModel e 2 d (Lx x) Dm Dq (F x) (r x) (B x) (Ym x) (Yq x))
    (hlin : ∀ᶠ x in l, IsLocallyFramed e (Lx x))
    (hs : IsSplicedModel e l a₁ a₂ F₁ F₂ F B₁ B₂ B)
    (hr₁ : ∃ Ψ Q, IsBorderReading e F₁ 2 d x₁ Ψ Q) (hr₂ : ∃ Ψ Q, IsBorderReading e F₂ 2 d x₂ Ψ Q)
    (hrα : ∃ Ψ Q, IsBorderReading e (fun _ => F₁ (-r₁)) 2 d fα Ψ Q)
    (hα : fα.IsFraming Dm (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hx₁ : IsPathFraming e L₁ x₁) (hx₂ : IsPathFraming e L₂ x₂) :
    ∃ R, ∀ᶠ x in l, ∀ s, s + R ≤ a₁ x → ((gluedBorder x₂ x₁ (a₂ x, a₁ x)).append
      (fα.transport (shift s) (shift (-s)))).IsFraming (switchOperator (Lx x) (0, s))
        (orientationSubmodule e) (orientationSubmodule e) (evalForms M) := by
  obtain ⟨Ψ₁, Q₁, hr₁⟩ := hr₁
  obtain ⟨Ψ₂, Q₂, hr₂⟩ := hr₂
  obtain ⟨Ψα, Qα, hrα⟩ := hrα
  obtain ⟨k, hk, hq⟩ := exists_early_pieces le_rfl h₁ hr₁ hrα hx₁.2 hα
  obtain ⟨p, -, -, hp⟩ := exists_gluingPiece h₂.linearised hr₂ hx₂.2
  obtain ⟨L, ε, η, hL, hε, hη, hglue⟩ := exists_isFraming_spliced
    (P := (Fin x₁.m → ℝ) × (Fin fα.m → ℝ)) (Y := (Fin x₁.n → ℝ) × (Fin fα.n → ℝ))
    (P' := Fin x₂.m → ℝ) (Y' := Fin x₂.n → ℝ) le_rfl h₁.rest h₂.rest
    (h.mono fun x hx => hx.rest) hs (k := max k ‖p.sol‖) (le_max_of_le_left hk)
  obtain ⟨S, hS0, hS⟩ := hq η hη
  obtain ⟨T, hT0, hT⟩ := hp η hη
  refine ⟨2 * S, ?_⟩
  filter_upwards [h, hlin, hglue 0, hs.near_left L ε hε, hs.near_right L ε hε,
    hs.gap.eventually_ge_atTop (2 * (S + T + L + 1))] with x hxm hxl hG hnl hnr hgap
  intro s hsR
  obtain ⟨q, hqt⟩ := hS (s - a₁ x) (by linarith)
  have hf := (hG q p (m := (a₁ x + a₂ x) / 2) (T := switchTerm (B x 0) (B x 1) s)
    (hqt.mono (le_max_left _ _) le_rfl le_rfl le_rfl)
    (hT.mono (le_max_right _ _) le_rfl le_rfl le_rfl) hη.le le_rfl (by simp)
    (by linarith) (by linarith)
    (fun t ht => norm_switchTerm_shift_sub_le (B := B x) (B' := B₁) (hnl t ht))
    (fun t ht => by
      rw [switchTerm_apply_of_le (B := B x) (by linarith)]
      exact hnr t ht 0) (hxm.switched s)).2
  rw [FloerAnalysis.Orientation.transport_append, transport_shift_shift, add_sub_cancel] at hf
  exact (FloerAnalysis.Orientation.relSign_append_assoc (hxl (0, s)).1 hf).1

/-- **The switch between the pieces.** -/
theorem exists_isFraming_spliced_middle (h₁ : IsSwitchModel e 2 d L₁ Dm Dp F₁ r₁ B₁ Xm Xn)
    (h₂ : IsSwitchModel e 2 d L₂ Dp Dq F₂ r₂ B₂ Xn' Xq)
    (h : ∀ᶠ x in l, IsSwitchModel e 2 d (Lx x) Dm Dq (F x) (r x) (B x) (Ym x) (Yq x))
    (hlin : ∀ᶠ x in l, IsLocallyFramed e (Lx x))
    (hs : IsSplicedModel e l a₁ a₂ F₁ F₂ F B₁ B₂ B)
    (hr₁ : ∃ Ψ Q, IsBorderReading e F₁ 2 d c₁ Ψ Q) (hr₂ : ∃ Ψ Q, IsBorderReading e F₂ 2 d x₂ Ψ Q)
    (hrβ : ∃ Ψ Q, IsBorderReading e (fun _ => F₁ r₁) 2 d fβ Ψ Q)
    (hrβ' : ∃ Ψ Q, IsBorderReading e (fun _ => F₂ (-r₂)) 2 d fβ Ψ Q)
    (hβ : fβ.IsFraming Dp (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hc₁ : c₁.IsFraming (pathOperator L₁ fun _ => 1) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M)) (hx₂ : IsPathFraming e L₂ x₂) :
    ∃ R, ∀ᶠ x in l, ∀ s, a₁ x + R ≤ s → s + R ≤ a₂ x → ((gluedBorder x₂ c₁ (a₂ x, a₁ x)).append
      (fβ.transport (shift s) (shift (-s)))).IsFraming (switchOperator (Lx x) (0, s))
        (orientationSubmodule e) (orientationSubmodule e) (evalForms M) := by
  obtain ⟨Ψ₁, Q₁, hr₁⟩ := hr₁
  obtain ⟨Ψ₂, Q₂, hr₂⟩ := hr₂
  obtain ⟨Ψβ, Qβ, hrβ⟩ := hrβ
  obtain ⟨Ψβ', Qβ', hrβ'⟩ := hrβ'
  obtain ⟨k, hk, hq⟩ := exists_late_pieces le_rfl h₁ hr₁ hrβ hc₁ hβ
  obtain ⟨k', hk', hq'⟩ := exists_early_pieces le_rfl h₂ hr₂ hrβ' hx₂.2 hβ
  obtain ⟨p, -, -, hp⟩ := exists_gluingPiece h₂.linearised hr₂ hx₂.2
  obtain ⟨p', -, -, hp'⟩ := exists_gluingPiece h₁.complexLinear hr₁ hc₁
  obtain ⟨L, ε, η, hL, hε, hη, hglue⟩ := exists_isFraming_spliced
    (P := (Fin c₁.m → ℝ) × (Fin fβ.m → ℝ)) (Y := (Fin c₁.n → ℝ) × (Fin fβ.n → ℝ))
    (P' := Fin x₂.m → ℝ) (Y' := Fin x₂.n → ℝ) le_rfl h₁.rest h₂.rest
    (h.mono fun x hx => hx.rest) hs (k := max k ‖p.sol‖) (le_max_of_le_left hk)
  obtain ⟨L', ε', η', hL', hε', hη', hglue'⟩ := exists_isFraming_spliced
    (P := Fin c₁.m → ℝ) (Y := Fin c₁.n → ℝ)
    (P' := (Fin x₂.m → ℝ) × (Fin fβ.m → ℝ)) (Y' := (Fin x₂.n → ℝ) × (Fin fβ.n → ℝ))
    le_rfl h₁.rest h₂.rest
    (h.mono fun x hx => hx.rest) hs (k := max k' ‖p'.sol‖) (le_max_of_le_left hk')
  obtain ⟨S, hS0, hS⟩ := hq η hη
  obtain ⟨S', hS'0, hS'⟩ := hq' η' hη'
  obtain ⟨T, hT0, hT⟩ := hp η hη
  obtain ⟨T', hT'0, hT'⟩ := hp' η' hη'
  refine ⟨2 * (S + S'), ?_⟩
  filter_upwards [h, hlin, hglue (S + L + 1), hglue' (S' + L' + 1),
    hs.near_left (S + 2 * L + 1) ε hε, hs.near_right L ε hε,
    hs.near_left L' ε' hε', hs.near_right (S' + 2 * L' + 1) ε' hε',
    hs.gap.eventually_ge_atTop (4 * (S + S' + T + T' + L + L' + 1))]
    with x hxm hxl hG hG' hnl hnr hnl' hnr' hgap
  intro s hsl hsr
  rcases le_total s ((a₁ x + a₂ x) / 2) with hsm | hsm
  · obtain ⟨q, hqt⟩ := hS (s - a₁ x) (by linarith)
    have hf := (hG q p (m := (a₁ x + a₂ x) / 2 + (S + L + 1))
      (T := switchTerm (B x 0) (B x 1) s)
      (hqt.mono (le_max_left _ _) le_rfl le_rfl le_rfl)
      (hT.mono (le_max_right _ _) le_rfl le_rfl le_rfl) hη.le le_rfl
      (by rw [add_sub_cancel_left, abs_of_nonneg (by linarith)])
      (by linarith) (by linarith)
      (fun t ht => norm_switchTerm_shift_sub_le (B := B x) (B' := B₁) (hnl t (by linarith)))
      (fun t ht => by
        rw [switchTerm_apply_of_le (B := B x) (by linarith)]
        exact hnr t (by linarith) 0) (hxm.switched s)).2
    rw [FloerAnalysis.Orientation.transport_append, transport_shift_shift, add_sub_cancel] at hf
    exact (FloerAnalysis.Orientation.relSign_append_assoc (hxl (0, s)).1 hf).1
  · obtain ⟨q, hqt⟩ := hS' (s - a₂ x) (by linarith)
    have hf := (hG' p' q (m := (a₁ x + a₂ x) / 2 - (S' + L' + 1))
      (T := switchTerm (B x 0) (B x 1) s)
      (hT'.mono (le_max_right _ _) le_rfl le_rfl le_rfl)
      (hqt.mono (le_max_left _ _) le_rfl le_rfl le_rfl) hη'.le le_rfl
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by linarith)])
      (by linarith) (by linarith)
      (fun t ht => by
        rw [switchTerm_apply_of_add_le (B := B x) (by linarith)]
        exact hnl' t (by linarith) 1)
      (fun t ht => norm_switchTerm_shift_sub_le (B := B x) (B' := B₂) (hnr' t (by linarith)))
      (hxm.switched s)).1
    rw [FloerAnalysis.Orientation.transport_append, transport_shift_shift, add_sub_cancel] at hf
    exact (relSign_append_swap (hxl (0, s)).1
      (FloerAnalysis.Orientation.relSign_append_assoc (hxl (0, s)).1 hf).1).1

/-- **The switch after both pieces.** -/
theorem exists_isFraming_spliced_late (h₁ : IsSwitchModel e 2 d L₁ Dm Dp F₁ r₁ B₁ Xm Xn)
    (h₂ : IsSwitchModel e 2 d L₂ Dp Dq F₂ r₂ B₂ Xn' Xq)
    (h : ∀ᶠ x in l, IsSwitchModel e 2 d (Lx x) Dm Dq (F x) (r x) (B x) (Ym x) (Yq x))
    (hlin : ∀ᶠ x in l, IsLocallyFramed e (Lx x))
    (hs : IsSplicedModel e l a₁ a₂ F₁ F₂ F B₁ B₂ B)
    (hr₁ : ∃ Ψ Q, IsBorderReading e F₁ 2 d c₁ Ψ Q) (hr₂ : ∃ Ψ Q, IsBorderReading e F₂ 2 d c₂ Ψ Q)
    (hrγ : ∃ Ψ Q, IsBorderReading e (fun _ => F₂ r₂) 2 d fγ Ψ Q)
    (hγ : fγ.IsFraming Dq (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hc₁ : c₁.IsFraming (pathOperator L₁ fun _ => 1) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M))
    (hc₂ : c₂.IsFraming (pathOperator L₂ fun _ => 1) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M)) :
    ∃ R, ∀ᶠ x in l, ∀ s, a₂ x + R ≤ s → ((gluedBorder c₁ c₂ (a₁ x, a₂ x)).append
      (fγ.transport (shift s) (shift (-s)))).IsFraming (switchOperator (Lx x) (0, s))
        (orientationSubmodule e) (orientationSubmodule e) (evalForms M) := by
  obtain ⟨Ψ₁, Q₁, hr₁⟩ := hr₁
  obtain ⟨Ψ₂, Q₂, hr₂⟩ := hr₂
  obtain ⟨Ψγ, Qγ, hrγ⟩ := hrγ
  obtain ⟨k, hk, hq⟩ := exists_late_pieces le_rfl h₂ hr₂ hrγ hc₂ hγ
  obtain ⟨p, -, -, hp⟩ := exists_gluingPiece h₁.complexLinear hr₁ hc₁
  obtain ⟨L, ε, η, hL, hε, hη, hglue⟩ := exists_isFraming_spliced
    (P := Fin c₁.m → ℝ) (Y := Fin c₁.n → ℝ)
    (P' := (Fin c₂.m → ℝ) × (Fin fγ.m → ℝ)) (Y' := (Fin c₂.n → ℝ) × (Fin fγ.n → ℝ))
    le_rfl h₁.rest h₂.rest
    (h.mono fun x hx => hx.rest) hs (k := max k ‖p.sol‖) (le_max_of_le_left hk)
  obtain ⟨S, hS0, hS⟩ := hq η hη
  obtain ⟨T, hT0, hT⟩ := hp η hη
  refine ⟨2 * S, ?_⟩
  filter_upwards [h, hlin, hglue 0, hs.near_left L ε hε, hs.near_right L ε hε,
    hs.gap.eventually_ge_atTop (2 * (S + T + L + 1))] with x hxm hxl hG hnl hnr hgap
  intro s hsR
  obtain ⟨q, hqt⟩ := hS (s - a₂ x) (by linarith)
  have hf := (hG p q (m := (a₁ x + a₂ x) / 2) (T := switchTerm (B x 0) (B x 1) s)
    (hT.mono (le_max_right _ _) le_rfl le_rfl le_rfl)
    (hqt.mono (le_max_left _ _) le_rfl le_rfl le_rfl) hη.le le_rfl (by simp)
    (by linarith) (by linarith)
    (fun t ht => by
      rw [switchTerm_apply_of_add_le (B := B x) (by linarith)]
      exact hnl t ht 1)
    (fun t ht => norm_switchTerm_shift_sub_le (B := B x) (B' := B₂) (hnr t ht))
    (hxm.switched s)).1
  rw [FloerAnalysis.Orientation.transport_append, transport_shift_shift, add_sub_cancel] at hf
  exact (FloerAnalysis.Orientation.relSign_append_assoc (hxl (0, s)).1 hf).1

end Triple

/-- The switched operators of a compact interval of switches have pieces with one bound and one
window. -/
theorem exists_switched_pieces {n : ℕ} {d : ℝ} {L : ℝ → Pair M → Pair M}
    {F : ℝ → OrientedFrame o} {a : ℝ}
    {B : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {Xm Xp : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (h : IsSwitchModel e n d L Dm Dp F a B Xm Xp) {g : Border (PairPath M) (PairPath M)}
    {Ψ : (Fin g.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin g.n → ℝ)}
    (hr : IsBorderReading e F n d g Ψ Q) {u v : ℝ}
    (hg : ∀ σ ∈ Icc u v, g.IsFraming (switchOperator L (0, σ)) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M)) :
    ∃ k, 0 ≤ k ∧ ∀ η > 0, ∃ T, 0 ≤ T ∧ ∀ σ ∈ Icc u v,
      ∃ p : GluingPiece e n d F (switchTerm (B 0) (B 1) σ) g (Fin g.m → ℝ) (Fin g.n → ℝ),
        p.IsTight k η (-T) T := by
  have hex : ∀ σ, ∃ R, σ ∈ Icc u v → IsSolutionOperator toCompletion (movingOrderHessian e F n)
      (switchTerm (B 0) (B 1) σ) Ψ Q g.M.mulVecLin.toContinuousLinearMap R := fun σ => by
    by_cases hσ : σ ∈ Icc u v
    · exact ((h.switched σ).exists_solutionOperator hr (hg σ hσ)).imp fun _ h' _ => h'
    · exact ⟨0, fun h' => absurd h' hσ⟩
  choose R hR using hex
  have hc : ContinuousOn (fun σ => ‖R σ‖) (Icc u v) := fun σ hσ =>
    (continuousWithinAt_solutionOperator hσ
      (continuous_switchTerm (B 0) (B 1)).continuousWithinAt hR).norm
  obtain ⟨k, hk⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max k 0, le_max_right _ _, fun η hη => ?_⟩
  obtain ⟨T₀, hT₀⟩ := hr.tail_le hη
  obtain ⟨T₁, hT₁⟩ := hr.exists_local
  refine ⟨max (max T₀ T₁) 0, le_max_right _ _, fun σ hσ =>
    ⟨⟨Ψ, Q, g.M.mulVecLin.toContinuousLinearMap, R σ, ContinuousLinearEquiv.refl ℝ _,
      ContinuousLinearEquiv.refl ℝ _, hR σ hσ, hr, rfl⟩, ?_⟩⟩
  refine ⟨((le_abs_self _).trans (hk σ hσ)).trans (le_max_left _ _),
    by linarith [le_max_right (max T₀ T₁) 0], fun q t ht => hT₀ q t ?_,
    fun f f' hf => hT₁ f f' fun t ht => hf t ?_⟩
  · by_contra hlt
    push Not at hlt
    exact ht (abs_le.1 (hlt.le.trans ((le_max_left _ _).trans (le_max_left _ _))))
  · exact abs_le.1 (ht.trans ((le_max_right _ _).trans (le_max_left _ _)))

/-- **The first piece glued**: continuous framings of the piece stay continuous framings. -/
theorem eventually_isContinuousFraming_spliced_left
    (hmx : ∀ᶠ x in l, HasSwitchModels e (Lx x) Dm Dq)
    (hm : HasSplicedModels e l a₁ a₂ L₁ L₂ Lx Dm Dp Dq) (hx₂ : IsPathFraming e L₂ x₂)
    {g : Border (PairPath M) (PairPath M)} {u v : ℝ}
    (hg : IsContinuousFraming (fun σ => switchOperator L₁ (0, σ))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) (Icc u v)
      g) :
    ∀ᶠ x in l, IsContinuousFraming (fun σ => switchOperator (Lx x) (0, a₁ x + σ))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) (Icc u v)
      ((x₂.transport (shift (a₂ x)) (shift (-(a₂ x)))).append
        (g.transport (shift (a₁ x)) (shift (-(a₁ x))))) := by
  rcases lt_or_ge v u with huv | huv
  · refine hmx.mono fun x hx => ⟨fun σ hσ => absurd (hσ.1.trans hσ.2) huv.not_ge, fun f _ y => ?_⟩
    rw [Icc_eq_empty_of_lt huv]
    exact ⟨continuousOn_empty _, fun _ _ => continuousOn_empty _⟩
  have hgu := hg.1 u (left_mem_Icc.2 huv)
  obtain ⟨d, ⟨F₁, r₁, B₁, Xm, Xn, F₂, r₂, B₂, Xn', Xq, F, r, B, Ym, Yq, h₁, h₂, h, hs⟩, hrg,
    hrx⟩ := ((hm 2 le_rfl).and ((eventually_exists_isBorderReading le_rfl g hgu.1 hgu.2.1).and
      (eventually_exists_isBorderReading le_rfl x₂ hx₂.2.1 hx₂.2.2.1))).exists
  obtain ⟨Ψ, Q, hr⟩ := hrg F₁ r₁ h₁.rest
  obtain ⟨Ψ', Q', hr'⟩ := hrx F₂ r₂ h₂.rest
  obtain ⟨k, hk, hp⟩ := exists_switched_pieces h₁ hr hg.1
  obtain ⟨p', -, -, hp'⟩ := exists_gluingPiece h₂.linearised hr' hx₂.2
  obtain ⟨Lg, ε, η, hLg, hε, hη, hglue⟩ := exists_isFraming_spliced (P := Fin g.m → ℝ)
    (Y := Fin g.n → ℝ) (P' := Fin x₂.m → ℝ) (Y' := Fin x₂.n → ℝ) le_rfl h₁.rest h₂.rest
    (h.mono fun x hx => hx.rest) hs (le_max_of_le_left (c := ‖p'.sol‖) hk)
  obtain ⟨T₁, -, hT₁⟩ := hp η hη
  obtain ⟨T₂, -, hT₂⟩ := hp' η hη
  filter_upwards [hmx, h, hglue 0, hs.near_left Lg ε hε, hs.near_right Lg ε hε,
    hs.gap.eventually_ge_atTop (2 * (|T₁| + |T₂| + |v| + Lg + 1))] with x hx hxm hG hnl hnr hgap
  have hf : ∀ σ ∈ Icc u v, Border.IsFraming
      ((x₂.transport (shift (a₂ x)) (shift (-(a₂ x)))).append
        (g.transport (shift (a₁ x)) (shift (-(a₁ x))))) (switchOperator (Lx x) (0, a₁ x + σ))
      (orientationSubmodule e) (orientationSubmodule e) (evalForms M) := fun σ hσ => by
    obtain ⟨p, hpt⟩ := hT₁ σ hσ
    refine (hG p p' (m := (a₁ x + a₂ x) / 2) (T := switchTerm (B x 0) (B x 1) (a₁ x + σ))
      (hpt.mono (le_max_left _ _) le_rfl le_rfl le_rfl)
      (hT₂.mono (le_max_right _ _) le_rfl le_rfl le_rfl) hη.le le_rfl (by simp)
      (by linarith [le_abs_self T₁, abs_nonneg T₂, abs_nonneg v])
      (by linarith [le_abs_self T₂, abs_nonneg T₁, abs_nonneg v])
      (fun t ht => ?_) (fun t ht => ?_) (hxm.switched _)).2
    · have h' := norm_switchTerm_shift_sub_le (B := B x) (B' := B₁) (r := a₁ x + σ) (hnl t ht)
      rwa [add_sub_cancel_left] at h'
    · rw [switchTerm_apply_of_le (B := B x)
        (by linarith [hσ.2, le_abs_self v, abs_nonneg T₁, abs_nonneg T₂])]
      exact hnr t ht 0
  exact (isContinuousFraming_of_framings hx (S := (fun σ => a₁ x + σ) '' Icc u v)
    (by rintro _ ⟨σ, hσ, rfl⟩; exact hf σ hσ)).comp
      (continuous_const.add continuous_id).continuousOn (mapsTo_image _ _)

/-- **The second piece glued**: continuous framings of the piece stay continuous framings. -/
theorem eventually_isContinuousFraming_spliced_right
    (hmx : ∀ᶠ x in l, HasSwitchModels e (Lx x) Dm Dq)
    (hm : HasSplicedModels e l a₁ a₂ L₁ L₂ Lx Dm Dp Dq) (hc₁ : IsPathComplexFraming e L₁ c₁)
    {g : Border (PairPath M) (PairPath M)} {u v : ℝ}
    (hg : IsContinuousFraming (fun σ => switchOperator L₂ (0, σ))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) (Icc u v)
      g) :
    ∀ᶠ x in l, IsContinuousFraming (fun σ => switchOperator (Lx x) (0, a₂ x + σ))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) (Icc u v)
      ((c₁.transport (shift (a₁ x)) (shift (-(a₁ x)))).append
        (g.transport (shift (a₂ x)) (shift (-(a₂ x))))) := by
  rcases lt_or_ge v u with huv | huv
  · refine hmx.mono fun x hx => ⟨fun σ hσ => absurd (hσ.1.trans hσ.2) huv.not_ge, fun f _ y => ?_⟩
    rw [Icc_eq_empty_of_lt huv]
    exact ⟨continuousOn_empty _, fun _ _ => continuousOn_empty _⟩
  have hgu := hg.1 u (left_mem_Icc.2 huv)
  obtain ⟨-, -, -, -, -, -, -, hc⟩ := id hc₁
  obtain ⟨d, ⟨F₁, r₁, B₁, Xm, Xn, F₂, r₂, B₂, Xn', Xq, F, r, B, Ym, Yq, h₁, h₂, h, hs⟩, hrg,
    hrc⟩ := ((hm 2 le_rfl).and ((eventually_exists_isBorderReading le_rfl g hgu.1 hgu.2.1).and
      (eventually_exists_isBorderReading le_rfl c₁ hc.1 hc.2.1))).exists
  obtain ⟨Ψ, Q, hr⟩ := hrg F₂ r₂ h₂.rest
  obtain ⟨Ψ', Q', hr'⟩ := hrc F₁ r₁ h₁.rest
  obtain ⟨k, hk, hp⟩ := exists_switched_pieces h₂ hr hg.1
  obtain ⟨p', -, -, hp'⟩ := exists_gluingPiece h₁.complexLinear hr' hc
  obtain ⟨Lg, ε, η, hLg, hε, hη, hglue⟩ := exists_isFraming_spliced (P := Fin c₁.m → ℝ)
    (Y := Fin c₁.n → ℝ) (P' := Fin g.m → ℝ) (Y' := Fin g.n → ℝ) le_rfl h₁.rest h₂.rest
    (h.mono fun x hx => hx.rest) hs (le_max_of_le_left (c := ‖p'.sol‖) hk)
  obtain ⟨T₂, -, hT₂⟩ := hp η hη
  obtain ⟨T₁, -, hT₁⟩ := hp' η hη
  filter_upwards [hmx, h, hglue 0, hs.near_left Lg ε hε, hs.near_right Lg ε hε,
    hs.gap.eventually_ge_atTop (2 * (|T₁| + |T₂| + |u| + Lg + 1))] with x hx hxm hG hnl hnr hgap
  have hf : ∀ σ ∈ Icc u v, Border.IsFraming
      ((c₁.transport (shift (a₁ x)) (shift (-(a₁ x)))).append
        (g.transport (shift (a₂ x)) (shift (-(a₂ x))))) (switchOperator (Lx x) (0, a₂ x + σ))
      (orientationSubmodule e) (orientationSubmodule e) (evalForms M) := fun σ hσ => by
    obtain ⟨p, hpt⟩ := hT₂ σ hσ
    refine (hG p' p (m := (a₁ x + a₂ x) / 2) (T := switchTerm (B x 0) (B x 1) (a₂ x + σ))
      (hT₁.mono (le_max_right _ _) le_rfl le_rfl le_rfl)
      (hpt.mono (le_max_left _ _) le_rfl le_rfl le_rfl) hη.le le_rfl (by simp)
      (by linarith [le_abs_self T₁, abs_nonneg T₂, abs_nonneg u])
      (by linarith [le_abs_self T₂, abs_nonneg T₁, abs_nonneg u])
      (fun t ht => ?_) (fun t ht => ?_) (hxm.switched _)).1
    · rw [switchTerm_apply_of_add_le (B := B x)
        (by linarith [hσ.1, neg_abs_le u, abs_nonneg T₁, abs_nonneg T₂])]
      exact hnl t ht 1
    · have h' := norm_switchTerm_shift_sub_le (B := B x) (B' := B₂) (r := a₂ x + σ) (hnr t ht)
      rwa [add_sub_cancel_left] at h'
  exact (isContinuousFraming_of_framings hx (S := (fun σ => a₂ x + σ) '' Icc u v)
    (by rintro _ ⟨σ, hσ, rfl⟩; exact hf σ hσ)).comp
      (continuous_const.add continuous_id).continuousOn (mapsTo_image _ _)

/-- **The framings of the pieces glue** to framings of the spliced paths. -/
theorem exists_spliced_of_models (hL : ∀ᶠ x in l, IsLocallyFramed e (Lx x))
    (hmx : ∀ᶠ x in l, HasSwitchModels e (Lx x) Dm Dq)
    (hm : HasSplicedModels e l a₁ a₂ L₁ L₂ Lx Dm Dp Dq)
    (hα : fα.IsFraming Dm (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hβ : fβ.IsFraming Dp (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hγ : fγ.IsFraming Dq (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hx₁ : IsPathFraming e L₁ x₁) (hx₂ : IsPathFraming e L₂ x₂)
    (hc₁ : IsPathComplexFraming e L₁ c₁) (hc₂ : IsPathComplexFraming e L₂ c₂) :
    ∃ R, ∀ᶠ x in l,
      IsPathFraming e (Lx x) (gluedBorder x₂ x₁ (a₂ x, a₁ x)) ∧
        IsPathComplexFraming e (Lx x) (gluedBorder c₁ c₂ (a₁ x, a₂ x)) ∧
        IsGluedFraming e (Lx x) (gluedBorder x₂ x₁ (a₂ x, a₁ x)) fα (switchEarly (R - a₁ x)) ∧
        IsGluedFraming e (Lx x) (gluedBorder x₂ c₁ (a₂ x, a₁ x)) fβ
          (switchLate (a₁ x + R) ∩ switchEarly (R - a₂ x)) ∧
        IsGluedFraming e (Lx x) (gluedBorder c₁ c₂ (a₁ x, a₂ x)) fγ
          (switchLate (R + a₂ x)) := by
  obtain ⟨-, -, -, -, -, -, -, hf₁⟩ := id hc₁
  obtain ⟨-, -, -, -, -, -, -, hf₂⟩ := id hc₂
  obtain ⟨d, ⟨F₁, r₁, B₁, Xm, Xn, F₂, r₂, B₂, Xn', Xq, F, r, B, Ym, Yq, h₁, h₂, h, hs⟩, dx₁, dx₂,
    dc₁, dc₂, dα, dβ, dγ⟩ := ((hm 2 le_rfl).and
    ((eventually_exists_isBorderReading le_rfl x₁ hx₁.2.1 hx₁.2.2.1).and
    ((eventually_exists_isBorderReading le_rfl x₂ hx₂.2.1 hx₂.2.2.1).and
    ((eventually_exists_isBorderReading le_rfl c₁ hf₁.1 hf₁.2.1).and
    ((eventually_exists_isBorderReading le_rfl c₂ hf₂.1 hf₂.2.1).and
    ((eventually_exists_isBorderReading le_rfl fα hα.1 hα.2.1).and
    ((eventually_exists_isBorderReading le_rfl fβ hβ.1 hβ.2.1).and
      (eventually_exists_isBorderReading le_rfl fγ hγ.1 hγ.2.1)))))))).exists
  obtain ⟨Ψ₁, Q₁, hrx₁⟩ := dx₁ F₁ r₁ h₁.rest
  obtain ⟨Ψ₂, Q₂, hrx₂⟩ := dx₂ F₂ r₂ h₂.rest
  obtain ⟨Φ₁, K₁, hrc₁⟩ := dc₁ F₁ r₁ h₁.rest
  obtain ⟨Φ₂, K₂, hrc₂⟩ := dc₂ F₂ r₂ h₂.rest
  have hp₀ := eventually_isFraming_spliced_pair h₁.rest h₂.rest hs 0 h₁.linearised h₂.linearised
    (h.mono fun x hx => ⟨hx.rest, hx.linearised⟩) hrx₁ hrx₂ hx₁.2 hx₂.2
  have hp₁ := eventually_isFraming_spliced_pair h₁.rest h₂.rest hs 1 h₁.complexLinear
    h₂.complexLinear (h.mono fun x hx => ⟨hx.rest, hx.complexLinear⟩) hrc₁ hrc₂ hf₁ hf₂
  have hrest := fun f : OrientedFrame o => isRestingPath_const e f
  obtain ⟨R₁, hα'⟩ := exists_isFraming_spliced_early h₁ h₂ h hL hs ⟨Ψ₁, Q₁, hrx₁⟩
    ⟨Ψ₂, Q₂, hrx₂⟩ (dα _ _ (hrest _)) hα hx₁ hx₂
  obtain ⟨R₂, hβ'⟩ := exists_isFraming_spliced_middle h₁ h₂ h hL hs ⟨Φ₁, K₁, hrc₁⟩
    ⟨Ψ₂, Q₂, hrx₂⟩ (dβ _ _ (hrest _)) (dβ _ _ (hrest _)) hβ hf₁ hx₂
  obtain ⟨R₃, hγ'⟩ := exists_isFraming_spliced_late h₁ h₂ h hL hs ⟨Φ₁, K₁, hrc₁⟩
    ⟨Φ₂, K₂, hrc₂⟩ (dγ _ _ (hrest _)) hγ hf₁ hf₂
  refine ⟨max R₁ (max R₂ R₃), ?_⟩
  filter_upwards [hL, hmx, hp₀, hp₁, hα', hβ', hγ'] with x hxl hxm hx₀ hxc hxα hxβ hxγ
  have hR₁ := le_max_left R₁ (max R₂ R₃)
  have hR₂ := (le_max_left R₂ R₃).trans (le_max_right R₁ _)
  have hR₃ := (le_max_right R₂ R₃).trans (le_max_right R₁ _)
  refine ⟨⟨?_, hx₀.2⟩, isPathComplexFraming_gluedBorder hc₁ hc₂ hxc.1, ?_, ?_, ?_⟩
  · exact hx₂.1.add hx₁.1
  · exact isGluedFraming_of_framings hxl hxm fun q (hq : q.2 + _ ≤ q.1) =>
      isFraming_gluedBorder_of_centred (hxα _ (by linarith))
  · exact isGluedFraming_of_framings hxl hxm fun q ⟨(hq : q.1 + _ ≤ q.2), (hq' : q.2 + _ ≤ q.1)⟩ =>
      isFraming_gluedBorder_of_centred (hxβ _ (by linarith) (by linarith))
  · exact isGluedFraming_of_framings hxl hxm fun q (hq : q.1 + _ ≤ q.2) =>
      isFraming_gluedBorder_of_centred (hxγ _ (by linarith))

end FarTopology.InstantonClosed

end
