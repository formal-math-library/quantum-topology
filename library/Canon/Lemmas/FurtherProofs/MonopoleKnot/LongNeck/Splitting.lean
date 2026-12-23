/-
The linearised monopole equations on longer and longer necks split in the limit.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.LimitCentre
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.OfDimension
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.NeckEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.GluedDifference
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Linearized
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Slicewise

/-!
# Linearised problems on long necks

Let the equations on four-manifolds with longer and longer necks be those of two families on the
halves.  Near the pairs which are glued from two monopoles the linearised problems split in the
limit into those at the monopoles.

## Main result

* `FurtherProofs.MonopoleKnot.IsStretching.isSplitting`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section One

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L] {T' : MetricFrame I' L 4} {S' : SpincBundle T'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R 4} {s : L → ℝ} {s' : R → ℝ} {r c d d' : ℝ}

/-- A field near a glued pair as a field over the left half. -/
private theorem exists_isField_left (X : LongNeck T' s T'' s' T r)
    (hF : S'.pairs.IsIdentification S.pairs X.left) (hc : T.HasHessianBound X.time c)
    (hr : 8 * neckSlope / r ≤ 1) (hr' : 64 * neckBend / r ^ 2 + 8 * neckSlope * c / r ≤ 1)
    {u g : M → PairSpace} {a : L → PairSpace} (hu : S.theory.IsField u) (ha : S'.theory.IsField a)
    (hug : S.IsWithin d u g) {e : S'.pairs.secondJets} (he : S'.pairs.IsSecondJet e.1 fun x =>
      edge (13 / 16) (s x / r - 1) • (g (X.left x) - a x)) (hed : ‖e‖ ≤ d') :
    ∃ v, S'.theory.IsField v ∧ (∀ x, s x < 7 / 4 * r → v x = u (X.left x)) ∧
      S'.IsWithin (8 * d + d') v a := by
  obtain ⟨J, hJ, hJd⟩ := hug
  have h1 := X.isSharedCutoff_edge (a := 13 / 16) (by norm_num)
  have h2 := X.hasHessianBound_edge hc (13 / 16)
  have h3 := h1.norm_cutSecondJets_le h2 hF J
  set K := h1.cutSecondJets h2 hF J + e
  have hK : S'.pairs.IsSecondJet K.1 fun x => edge (13 / 16) (s x / r - 1) •
      (u (X.left x) - a x) := by
    refine (congrArg (S'.pairs.IsSecondJet K.1) (funext fun x => ?_)).mp
      ((h1.isSecondJet_cutSecondJets h2 hF hJ).add he)
    rw [← smul_add, sub_add_sub_cancel]
  have hKd : ‖K‖ ≤ 8 * d + d' := by
    refine (norm_add_le _ _).trans (add_le_add (h3.trans ?_) hed)
    exact mul_le_mul (by linarith) hJd (norm_nonneg J) (by norm_num)
  obtain ⟨B, hB⟩ := hu.2
  obtain ⟨B', hB'⟩ := ha.2
  refine ⟨fun x => a x + edge (13 / 16) (s x / r - 1) • (u (X.left x) - a x),
    ⟨ha.1.add hK.fst.isSmooth, B' + (B + B'), fun x => ?_⟩, fun x hx => ?_, K, ?_, hKd⟩
  · refine (norm_add_le _ _).trans (add_le_add (hB' x) ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_edge_le _ _)).trans
      ((norm_sub_le _ _).trans (add_le_add (hB _) (hB' x)))
  · have h4 : edge (13 / 16) (s x / r - 1) = 1 := edge_eq_one (by
      rw [sub_le_iff_le_add, div_le_iff₀ X.pos]
      linarith)
    simp only [h4, one_smul, add_sub_cancel]
  · simpa only [add_sub_cancel_left] using hK

end One

section Half

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {S' : SpincBundle T'} {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*}
  {N : K → SliceDatum} {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ}
  {ε₂ : κ' → ℝ} {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {x : ∀ k, MonopoleFloer.Field (N k).Slice} {a : L → PairSpace} {b : R → PairSpace} {c R₀ : ℝ}
  {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ'] {P : ∀ i, (S i).Family Λ} {P' : S'.Family Λ'} {f : Λ →L[ℝ] Λ'}
  {ϖ : Φ →L[ℝ] Φ'} {C : ∀ i, Λ → (M i → PairSpace) → Φ} {C' : Λ' → (L → PairSpace) → Φ'} {m : Λ'}
  {y : ∀ i, Λ × (M i → PairSpace)}

/-- **The linearised problems tend to that on the left half** near glued pairs. -/
private theorem eventually_isHalf [Finite K] [Finite κ] [FiniteDimensional ℝ Λ']
    (hX : ∀ i, IsNeckOf (X i) (S i) W' W'') (hr : Tendsto r l atTop)
    (hc : ∀ i, (T i).HasHessianBound (X i).time c)
    (hP : ∀ i, (P i).IsHalf P' (X i).left s (r i) R₀ f) (hf : ∀ l, ‖f l‖ ≤ ‖l‖)
    (hC : ∀ i m v u, (S i).theory.IsField v → S'.theory.IsField u →
      (∀ x, s x < R₀ → v ((X i).left x) = u x) → ϖ (C i m v) = C' (f m) u)
    (hC' : S'.theory.IsCondition C') (ha : P'.IsCentre a) (h0 : (P'.problem C').IsSolution (m, a))
    (hxa : TendsToConstants (fun k => W'.toEnd (.inl k)) x a)
    (hxb : TendsToConstants (fun k => W''.toEnd (.inl k)) x b)
    (hy : ∀ᶠ i in l, (S i).theory.IsField (y i).2) (hym : Tendsto (fun i => f (y i).1) l (𝓝 m))
    (hyd : ∀ d > 0, ∀ᶠ i in l, (S i).IsWithin d (y i).2 ((X i).glue a b))
    {D : ∀ i, Λ × (S i).pairs.jets →L[ℝ] Lp PairSpace 2 (T i).volume × Φ}
    {D' : Λ' × S'.pairs.jets →L[ℝ] Lp PairSpace 2 T'.volume × Φ'}
    (hD : ∀ᶠ i in l, ((P i).problem (C i)).IsLinearization (y i) (D i))
    (hD' : (P'.problem C').IsLinearization (m, a) D') {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, (X i).IsHalf (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_left)
      f ϖ (D i) D' δ := by
  obtain ⟨B, hB⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨d, hd, h1⟩ := ha.exists_isTestLinearization hB hC' h0 hD' (half_pos hδ)
  filter_upwards [hyd (d / 16) (by positivity), hy, hD, LongNeck.eventually_slope_le hr c,
    hxa.eventually_exists_glue_sub hxb hX hr hc (p := 13 / 16) (by norm_num) (half_pos hd),
    (tendsto_sub_nhds_zero_iff.2 hym).norm.eventually_le_const (norm_zero.trans_lt hd),
    hr.eventually_ge_atTop (8 * neckSlope), (hr.const_mul_atTop (by norm_num :
      (0 : ℝ) < 7 / 4)).eventually_ge_atTop R₀] with i h2 h3 h4 h5 ⟨e, he, h6⟩ h7 h8 h9
  have hF := SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_left
  obtain ⟨v, hv, hvu, hva⟩ := exists_isField_left (X i) hF (hc i) h5.1 h5.2 h3 h0.isField h2 h6 he
  obtain ⟨D₀, hD₀, h10⟩ := h1 (f (y i).1) v h7 (hva.mono (by linarith))
  have h11 := (hP i).isHalf (hX i).isIdentification_plus_left hF h3 hv h9 hvu (hC i) h4 hD₀
  intro p
  have h12 := LongNeck.norm_toHalf_le (X := X i) (hF' := hF) h8 hf p
  have h13 := ((X i).norm_trim_le ((D₀ - D') ((X i).toHalf hF f p))).trans
    ((D₀ - D').le_of_opNorm_le_of_le h10 h12)
  rw [sub_apply, map_sub] at h13
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (h11 p) h13).trans_eq ?_)
  ring

end Half

section Stretching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {S' : SpincBundle T'} {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*}
  [Finite K] [Finite κ] [Finite κ']
  {N : K → SliceDatum} {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ}
  {ε₂ : κ' → ℝ} {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W : ∀ i, (S i).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} {Λ Λ' Φ Φ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [FiniteDimensional ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [FiniteDimensional ℝ Φ']
  {P : ∀ i, (S i).Family (Λ × Λ')} {P' : S'.Family Λ} {P'' : S''.Family Λ'}
  {C : ∀ i, Λ × Λ' → (M i → PairSpace) → Φ × Φ'} {C' : Λ → (L → PairSpace) → Φ}
  {C'' : Λ' → (R → PairSpace) → Φ'} {c : ∀ k, (N₁ k).CriticalClass}
  {c' : ∀ k, (N₂ k).CriticalClass} {z : Λ × (L → PairSpace)} {z' : Λ' × (R → PairSpace)}
  {y : ∀ i, (Λ × Λ') × (M i → PairSpace)}

omit [Finite κ'] [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] in
/-- A solution with limits is a centre, and it tends to constant fields on the neck. -/
private theorem isCentre_left (h : P'.HasRegularEnds W' C') {u : L → PairSpace}
    {x : ∀ k, MonopoleFloer.Field (N k).Slice} {y : ∀ k, MonopoleFloer.Field (N₁ k).Slice}
    (hx : ∀ k, (N k).IsGenerator (x k)) (hy : ∀ k, (c k).IsRepresentedBy (y k))
    (hu : SpincBundle.IsAsymptotic W'.toEnd u (fun | .inl k => x k | .inr k => y k)) :
    P'.IsCentre u ∧ TendsToConstants (fun k => W'.toEnd (.inl k)) x u := by
  have h1 : ∀ k, (Sum.elim N N₁ k).IsGenerator (match k with | .inl k => x k | .inr k => y k) :=
    Sum.rec hx fun k => (hy k).isGenerator
  obtain ⟨v, J, t₀, hv, hJ, h2⟩ := hu.tendsToConstants W'.isEndSystem fun k => (h1 k).smooth
  exact ⟨hu.isCentre W'.isEndSystem h.hasEnds h1, v, J, t₀, hv, hJ, fun k => h2 (.inl k)⟩

/-- **The linearised problems on longer and longer necks split in the limit** near pairs which are
glued from two monopoles. -/
theorem IsStretching.isSplitting (h : IsStretching l X W' W'' W P P' P'' C C' C'')
    (hz : IsMatched W' W'' (P'.problem C') (P''.problem C'') c c' z z')
    (hy : ∀ᶠ i in l, (S i).theory.IsField (y i).2)
    (hym : Tendsto (fun i => (y i).1) l (𝓝 (z.1, z'.1)))
    (hyd : ∀ d > 0, ∀ᶠ i in l, (S i).IsWithin d (y i).2 ((X i).glue z.2 z'.2))
    {D : ∀ i, (Λ × Λ') × (S i).pairs.jets →L[ℝ] Lp PairSpace 2 (T i).volume × (Φ × Φ')}
    {D' : Λ × S'.pairs.jets →L[ℝ] Lp PairSpace 2 T'.volume × Φ}
    {D'' : Λ' × S''.pairs.jets →L[ℝ] Lp PairSpace 2 T''.volume × Φ'}
    (hD : ∀ᶠ i in l, ((P i).problem (C i)).IsLinearization (y i) (D i))
    (hD' : (P'.problem C').IsLinearization z D') (hD'' : (P''.problem C'').IsLinearization z' D'') :
    IsSplitting l (fun i => ((X i).pieces PairSpace
        (SpincBundle.isIdentification_pairs (h.isNeckOf i).isIdentification_plus_left)
        (SpincBundle.isIdentification_pairs (h.isNeckOf i).isIdentification_plus_right)).extend
          (Λ × Λ') (Φ × Φ'))
      (fun i => D i ∘L (ContinuousLinearEquiv.prodComm ℝ (S i).pairs.jets (Λ × Λ') : _ →L[ℝ] _))
      (beside (D' ∘L (ContinuousLinearEquiv.prodComm ℝ S'.pairs.jets Λ : _ →L[ℝ] _))
        (D'' ∘L (ContinuousLinearEquiv.prodComm ℝ S''.pairs.jets Λ' : _ →L[ℝ] _))) := by
  by_cases hι : Nonempty ι
  swap
  · exact fun _ _ => .of_forall fun i => (hι ⟨i⟩).elim
  have i₀ := hι.some
  have hR := h.exists_isHalf
  have hx := hz.exists_limits
  have hs := (h.isNeckOf i₀).isEndTime_left
  have hs' := (h.isNeckOf i₀).isEndTime_right
  have hc := IsEndTime.exists_hasHessianBound (i := Sum.inl) W'.isEndSystem hs
  have hc' := IsEndTime.exists_hasHessianBound (i := Sum.inl) W''.isEndSystem hs'
  obtain ⟨R₀, hR⟩ := hR
  obtain ⟨x, y₁, y₂, hx, hy₁, hy₂, h1, h2⟩ := hx
  obtain ⟨C₁, hc⟩ := hc
  obtain ⟨C₂, hc'⟩ := hc'
  have ha := isCentre_left h.hasRegularEnds_left hx hy₁ h1
  have hb := isCentre_left h.hasRegularEnds_right hx hy₂ h2
  have hC (i : ι) := (X i).hasHessianBound_time hc hc'
  have h3 : CommutesWithTime s D' 1 :=
    h.hasRegularEnds_left.hasEnds.isAdapted.commutesWithTime (i := Sum.inl) W'.isEndSystem hs
      h1.1 hD'
  have h4 : CommutesWithTime s' D'' 1 :=
    h.hasRegularEnds_right.hasEnds.isAdapted.commutesWithTime (i := Sum.inl) W''.isEndSystem hs'
      h2.1 hD''
  refine LongNeck.isSplitting_of_isHalf h.tendsto hs.contMDiff.continuous.measurable
    hs'.contMDiff.continuous.measurable h3 h4 (fun _ hε => ?_) fun _ hε => ?_
  · exact eventually_isHalf h.isNeckOf h.tendsto hC (fun i => (hR i).1) (fun l => norm_fst_le l)
      (fun i => (hR i).2.2.1) h.hasRegularEnds_left.isCondition ha.1 hz.left ha.2 hb.2 hy
      ((continuous_fst.tendsto _).comp hym) hyd hD hD' hε
  · exact eventually_isHalf (X := fun i => (X i).swap) (fun i => (h.isNeckOf i).swap) h.tendsto
      (fun i => (hC i).neg) (fun i => (hR i).2.1) (fun l => norm_snd_le l)
      (fun i => (hR i).2.2.2) h.hasRegularEnds_right.isCondition hb.1 hz.right hb.2 ha.2 hy
      ((continuous_snd.tendsto _).comp hym) (by simpa only [LongNeck.swap_glue] using hyd) hD hD''
      hε

end Stretching

end FurtherProofs.MonopoleKnot
