/-
Short necks over a curve of marked surfaces are joined.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.JoinedPlainNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MovingPlainNecks

/-!
# Short necks over curves of surfaces

Along a curve of marked surfaces whose discs have positive index, sufficiently short necks over the
surfaces at any two times are joined. They are joined through plain necks, which move with the
surface.

## Main results

* `FurtherProofs.FloerNaturality.eventually_isPositivePath_plainPath`: the discs on plain necks
  over nearby surfaces have positive index.
* `FurtherProofs.FloerNaturality.exists_isJoined_plainPath`: plain necks over the surfaces at two
  times are joined.
* `FurtherProofs.FloerNaturality.exists_isJoined_of_isNeckOver`: short necks over the surfaces at
  two times are joined.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab SymmetricProductSpace
open FloerAnalysis.SymFamily FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {N : NeckPlace D} {A : AnalyticData D} {S : Set D.Generator}
  {c : BoundaryCoordinates D.Surface 1} (hc : IsShrunkCoordinate c N.coord (1 / 2))
  {U : Set AngleTorus} {χ : AngleTorus → ℝ}

/-- Discs of all lengths exist. -/
theorem NeckPlace.IsKeptBy.exists_placeOver {Z : MarkedSurface D.Surface} (h : N.IsKeptBy Z) {r : ℝ}
    (hr : 0 ≤ r) : ∃ M : PlaceOver N Z, M.length = r := by
  obtain ⟨N', hN'⟩ := h.exists_isMatched
  obtain ⟨c', hc', -⟩ := exists_isShrunkCoordinate N'.coord N'.target
    (half_pos (Real.exp_pos (-r))) (by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hr)])
  exact ⟨⟨N', hN', r, hr, c', hc'⟩, rfl⟩

variable (hχ : IsCrossingCutoff U χ) (hA : N.IsQuiet A) {K : ℝ → MarkedSurface D.Surface}
  {J : ∀ t, EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (K t).Carrier D.d)}
  (hJ : ∀ t₀, IsContinuousCurve A.nearDiagonal (fun t => K (t₀ + t)) fun t => J (t₀ + t))
  (hJA : ∀ t, (markedData (K t) A).IsPath (J t)) (hK : ∀ t, N.IsKeptBy (K t))
  (hpos : ∀ t, IsPositivePath (D := markedDiagram D (K t)) (markedGenerator D (K t) '' S) (J t))
  (hk : D.k = 1) {b : ℕ} (hb : HasLowDomainBound D S b)

include hχ hA hJ hJA hK hpos hk hb in
/-- **Plain paths over nearby surfaces** have discs of positive index, for all small sizes. -/
theorem eventually_isPositivePath_plainPath (t₀ : ℝ) :
    ∃ δ > 0, ∀ᶠ t in 𝓝 t₀, ∀ M : PlaceOver N (K t), Real.exp (-M.length) / 2 < δ →
      IsPositivePath (D := markedDiagram (N.model hc) (M.surface hc))
        (markedGenerator (N.model hc) _ '' N.generators hc S) (M.plainPath χ (J t)) := by
  obtain ⟨N₀, hN₀⟩ := (hK (t₀ + 0)).exists_isMatched
  obtain ⟨C, hC⟩ := hA.exists_isNeckData_marked
  obtain ⟨δ, hδ, H⟩ := eventually_isPositivePath_of_isShortNeck C
    (P := fun _ : Unit => torusComplexStructure) continuous_const
    (fun _ => isTorusStructure_torusComplexStructure) (hJ t₀) (fun t => hJA _) (hpos _) hA hN₀ hk hb
    hχ.eventually_eq_one
  refine ⟨min δ (1 / 64), by positivity, ?_⟩
  rw [← map_add_left_nhds_zero t₀, eventually_map]
  refine H.mono fun t ht M hM => ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hM
  obtain ⟨B', hB', hB''⟩ := hC _ M.place M.isMatched _ M.coord M.isShrunkCoordinate (by linarith)
  exact M.isPositivePath hc (mem_of_isPositivePath_marked (hpos 0)) (ht M.place M.isMatched _
    ⟨M.isShrunkCoordinate.pos, h1⟩ _ le_rfl M.coord M.isShrunkCoordinate () _ B' _
      (((hA.marked M.isMatched).isPlainBase hB' hχ (hJA _)).isShortNeck_plainPath
        (isNeckMarking_refl (D := markedDiagram D (K (t₀ + t))) M.coord) hB'' le_rfl (by linarith)
          hχ fun _ _ _ _ => rfl))

variable {B : AnalyticData (N.model hc)} {δ : ℝ} (hδ : δ ≤ 1 / 16)
  (hB : ∀ t, ∀ M : PlaceOver N (K t), Real.exp (-M.length) / 2 < δ →
    (markedData (D := N.model hc) (M.surface hc) B).IsPath (M.plainPath χ (J t)))

include hδ hχ hA hJA hJ hK in
/-- **Plain paths at two times** are joined, with any sizes. -/
theorem isJoined_plainPath_of_ne {s₁ s₂ : ℝ} (hne : s₁ ≠ s₂)
    (hpos : ∀ t ∈ uIcc s₁ s₂, ∀ M : PlaceOver N (K t), Real.exp (-M.length) / 2 < δ →
      IsPositivePath (D := markedDiagram (N.model hc) (M.surface hc))
        (markedGenerator (N.model hc) _ '' N.generators hc S) (M.plainPath χ (J t)))
    (M₁ : PlaceOver N (K s₁)) (h₁ : Real.exp (-M₁.length) / 2 < δ) (M₂ : PlaceOver N (K s₂))
    (h₂ : Real.exp (-M₂.length) / 2 < δ) :
    PositiveDatum.IsJoined (D := N.model hc) (S := N.generators hc S)
      ⟨M₁.surface hc, B, M₁.plainPath χ (J s₁), hB s₁ M₁ h₁, hpos s₁ left_mem_uIcc M₁ h₁⟩
      ⟨M₂.surface hc, B, M₂.plainPath χ (J s₂), hB s₂ M₂ h₂, hpos s₂ right_mem_uIcc M₂ h₂⟩ := by
  set r : ℝ → ℝ := fun s => M₁.length +
    Real.smoothTransition ((s - s₁) / (s₂ - s₁)) * (M₂.length - M₁.length) with hr
  have hmin : ∀ s, min M₁.length M₂.length ≤ r s := fun s => by
    have h0 := Real.smoothTransition.nonneg ((s - s₁) / (s₂ - s₁))
    have h1 := Real.smoothTransition.le_one ((s - s₁) / (s₂ - s₁))
    rcases le_total M₁.length M₂.length with h | h
    · rw [min_eq_left h]
      nlinarith
    · rw [min_eq_right h]
      nlinarith
  have hrδ : ∀ s, Real.exp (-r s) / 2 < δ := fun s => by
    refine (div_le_div_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg (hmin s)))
      zero_le_two).trans_lt ?_
    rcases min_choice M₁.length M₂.length with h | h <;> rwa [h]
  obtain ⟨F, hF, rfl, rfl⟩ : ∃ F : ∀ s, PlaceOver N (K s), (∀ s, (F s).length = r s) ∧
      F s₁ = M₁ ∧ F s₂ = M₂ := by
    classical
    choose F hF using fun s => (hK s).exists_placeOver
      ((le_min M₁.length_nonneg M₂.length_nonneg).trans (hmin s))
    let p (s : ℝ) (M : PlaceOver N (K s)) : Prop := M.length = r s
    refine ⟨update (update F s₁ M₁) s₂ M₂, (forall_update_iff _ p).2 ⟨?_, fun s _ =>
      (forall_update_iff F p).2 ⟨?_, fun s _ => hF s⟩ s⟩, ?_, update_self ..⟩
    · simp [p, hr, div_self (sub_ne_zero.2 hne.symm)]
    · simp [p, hr]
    · rw [update_of_ne hne, update_self]
  refine .single (.curve (fun s => (F s).surface hc) B (fun s => (F s).plainPath χ (J s))
    (fun t₀ => ?_) (fun s => hB s (F s) (by rw [hF]; exact hrδ s)) s₁ s₂ fun s hs =>
      hpos s hs (F s) (by rw [hF]; exact hrδ s))
  refine isContinuousCurve_stretchedPlainPath hA (hJ t₀) (fun t => hJA _)
    (fun t => (F (t₀ + t)).isMatched) hc ?_ (fun t => (F (t₀ + t)).length_nonneg) (fun t => ?_)
      (fun t => (F (t₀ + t)).isShrunkCoordinate) hχ B.isOpen_nearDiagonal B.diagonal_subset
        fun t s hs y hy v => ?_
  · simp_rw [hF, hr]
    exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
      (((contDiff_const.add contDiff_id).sub contDiff_const).div_const _)).mul contDiff_const)
  · rw [hF]
    linarith [hrδ (t₀ + t)]
  · exact (hB (t₀ + t) (F _) (by rw [hF]; exact hrδ _)).2.1 s hs _
      ((nearDiagonal_markedData (D := N.model hc) _ B).ge (mem_image_of_mem _ hy)) v

omit hδ hB in
include hχ hA hJ hJA hK hpos hk hb in
/-- **Plain paths at any two times** are joined, for all small sizes. -/
theorem exists_isJoined_plainPath (hB : ∀ t, ∀ M : PlaceOver N (K t), 8 * Real.exp (-M.length) ≤ 1 →
      (markedData (D := N.model hc) (M.surface hc) B).IsPath (M.plainPath χ (J t))) (s t : ℝ) :
    ∃ δ > 0, ∀ (M : PlaceOver N (K s)) (M' : PlaceOver N (K t)), Real.exp (-M.length) / 2 < δ →
      Real.exp (-M'.length) / 2 < δ → ∃ h h' hp hp',
        PositiveDatum.IsJoined (D := N.model hc) (S := N.generators hc S)
          ⟨M.surface hc, B, M.plainPath χ (J s), h, hp⟩
          ⟨M'.surface hc, B, M'.plainPath χ (J t), h', hp'⟩ := by
  let R (s t : ℝ) : Prop := ∃ δ > 0, ∀ (M : PlaceOver N (K s)) (M' : PlaceOver N (K t)),
    Real.exp (-M.length) / 2 < δ → Real.exp (-M'.length) / 2 < δ → ∃ h h' hp hp',
      PositiveDatum.IsJoined (D := N.model hc) (S := N.generators hc S)
        ⟨M.surface hc, B, M.plainPath χ (J s), h, hp⟩
        ⟨M'.surface hc, B, M'.plainPath χ (J t), h', hp'⟩
  have hsymm : Std.Symm R := ⟨fun s t ⟨δ, hδ, h⟩ => ⟨δ, hδ, fun M M' hM hM' => by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h M' M hM' hM
    exact ⟨h₂, h₁, h₄, h₃, h₅.symm⟩⟩⟩
  refine PreconnectedSpace.induction₂ R (fun s => ?_) ⟨fun s t u ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩ => ?_⟩ s t
  · obtain ⟨δ, hδ, H⟩ := eventually_isPositivePath_plainPath hc hχ hA hJ hJA hK hpos hk hb s
    obtain ⟨ε, hε, hball⟩ := eventually_nhds_iff_ball.1 H
    filter_upwards [ball_mem_nhds s hε] with t ht
    refine ⟨min δ (1 / 16), by positivity, fun M M' hM hM' => ?_⟩
    have key {s₁ s₂ : ℝ} (h₁ : s₁ ∈ ball s ε) (h₂ : s₂ ∈ ball s ε) (hne : s₁ ≠ s₂) :=
      isJoined_plainPath_of_ne hc hχ hA hJ hJA hK (δ := min δ (1 / 16)) (min_le_right _ _)
        (fun t M hM => hB t M (by linarith [hM.trans_le (min_le_right _ _)])) hne fun t ht M hM =>
          hball t ((convex_ball s ε).ordConnected.uIcc_subset h₁ h₂ ht) M
            (hM.trans_le (min_le_left _ _))
    obtain ⟨s', hs', hne⟩ := ((infinite_of_mem_nhds s (ball_mem_nhds s hε)).sdiff
      (toFinite {s, t})).nonempty
    obtain ⟨h3, h4⟩ := not_or.1 hne
    obtain ⟨M'', hM''⟩ := (hK s').exists_placeOver M.length_nonneg
    exact ⟨_, _, _, _, (key (mem_ball_self hε) hs' (Ne.symm h3) M hM M'' (hM'' ▸ hM)).trans
      (key hs' ht h4 M'' (hM'' ▸ hM) M' hM')⟩
  · obtain ⟨r, hr, hr0⟩ := ((Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const
      (lt_min hδ hδ')).and (eventually_ge_atTop 0)).exists
    obtain ⟨M', rfl⟩ := (hK t).exists_placeOver hr0
    have h0 := Real.exp_pos (-M'.length)
    obtain ⟨h1, h2⟩ := lt_min_iff.1 hr
    refine ⟨min δ δ', lt_min hδ hδ', fun M M'' hM hM'' => ?_⟩
    obtain ⟨h₁, _, h₃, _, h₅⟩ := h M M' (hM.trans_le (min_le_left _ _)) (by linarith)
    obtain ⟨_, h₂, _, h₄, h₆⟩ := h' M' M'' (by linarith) (hM''.trans_le (min_le_right _ _))
    exact ⟨h₁, h₂, h₃, h₄, h₅.trans h₆⟩

omit hχ hδ hB in
include hA hJ hJA hK hpos hk hb in
/-- **Short necks over a curve are joined**: for necks over the surfaces at any two times. -/
theorem exists_isJoined_of_isNeckOver {hc : IsShrunkCoordinate c N.coord (1 / 2)} (s t : ℝ)
    {U' : Set AngleTorus} (hU : U ∈ 𝓝 (AngleTorus.mk 1 1)) (hU' : U' ∈ 𝓝 (AngleTorus.mk 1 1))
    (C C' : ℝ≥0) {l l' : ℝ} (hl : l ∈ Ioc (0 : ℝ) 1) (hl' : l' ∈ Ioc (0 : ℝ) 1)
    {P P' : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} (hP : IsTorusStructure P)
    (hP' : IsTorusStructure P') :
    ∃ δ > 0, ∀ b ∈ Ioo 0 δ, ∀ (X X' : MarkedSurface (N.model hc).Surface) Q Q',
      IsNeckOver N hc A (J s) U C l P b X Q → IsNeckOver N hc A (J t) U' C' l' P' b X' Q' →
        ∀ (A₁ A₁' : AnalyticData (N.model hc)) (h₁ : (markedData X A₁).IsPath Q)
          (h₁' : (markedData X' A₁').IsPath Q'), ∃ hp hp', PositiveDatum.IsJoined
            (⟨X, A₁, Q, h₁, hp⟩ : PositiveDatum (N.generators hc S)) ⟨X', A₁', Q', h₁', hp'⟩ := by
  obtain ⟨χ, hχ⟩ := exists_isCrossingCutoff (U := univ) univ_mem
  obtain ⟨B, hB⟩ := hA.exists_plainData hc
  obtain ⟨δ, hδ, H⟩ := exists_forall_isJoined_plainPath hc hA (hK s) (hJA s) (hpos s) hk hb hχ hU C
    hl hP
  obtain ⟨δ', hδ', H'⟩ := exists_forall_isJoined_plainPath hc hA (hK t) (hJA t) (hpos t) hk hb hχ
    hU' C' hl' hP'
  obtain ⟨ε, hε, h⟩ := exists_isJoined_plainPath hc hχ hA hJ hJA hK hpos hk hb (B := B)
    (fun t M hM => hB (K t) M (J t) (hJA t) hM _ χ hχ) s t
  refine ⟨min ε (min δ δ'), by positivity, fun b hb X X' Q Q' hX hX' A₁ A₁' h₁ h₁' => ?_⟩
  obtain ⟨hb₁, hb₂, hb₃⟩ := by simpa only [lt_min_iff] using hb.2
  obtain ⟨M, hM, hj⟩ := H b ⟨hb.1, hb₂⟩ X Q hX
  obtain ⟨M', hM', hj'⟩ := H' b ⟨hb.1, hb₃⟩ X' Q' hX'
  obtain ⟨h₂, h₂', _, _, h₃⟩ := h M M' (hM.trans_lt hb₁) (hM'.trans_lt hb₁)
  obtain ⟨hp, _, hj⟩ := hj h₁ h₂
  obtain ⟨hp', _, hj'⟩ := hj' h₁' h₂'
  exact ⟨hp, hp', (hj.trans h₃).trans hj'.symm⟩

end FurtherProofs.FloerNaturality

end
