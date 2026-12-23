/-
The linearised Seiberg-Witten equations on manifolds with common ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.CutDirac
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.TermDeriv

/-!
# Manifolds with common ends

A part of a four-manifold with cylindrical ends is identified with a part of another one, such that
some of the ends lie in both.  Far out on them the perturbed Seiberg-Witten equations are the same.
Then the linearised equations on both manifolds commute with a cut-off on the common part, up to a
compact operator.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.ShareEnds`: manifolds with common ends.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.ShareEnds.isCompactOperator_sub`: the linearised
  equations.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {u : M → PairSpace}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ} {l : Λ}

/-- The perturbations on a compact set depend only on the field on some compact set. -/
theorem Family.exists_isCompact_term_eq (P : S.Family Λ) (l : Λ) {Q : Set M} (hQ : IsCompact Q) :
    ∃ Q', IsCompact Q' ∧ ∀ x ∈ Q, ∀ v w, (∀ z ∈ Q', v z = w z) → P.term l v x = P.term l w x := by
  choose J hJ hJt hJw using fun m => (P.neckTerm m).exists_isCompact_times hQ
  refine ⟨⋃ m, (P.neckTerm m).map '' (J m ×ˢ univ), isCompact_iUnion fun m =>
    ((hJ m).prod isCompact_univ).image_of_continuousOn ((P.neckTerm m).map.continuousOn.mono
      ((P.neckTerm m).source_map ▸ prod_mono_left (hJt m))), fun x hx v w hvw => ?_⟩
  refine congrArg (P.form l x + ·) (Finset.sum_congr rfl fun m _ => congrArg _ ?_)
  exact (P.neckTerm m).term_congr fun hx' h0 y =>
    hvw _ (mem_iUnion.2 ⟨m, (_, y), ⟨hJw m x ⟨hx, hx'⟩ h0, trivial⟩, rfl⟩)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {T' : MetricFrame I' N 4} {S' : SpincBundle T'} {u' : N → PairSpace}
  {Λ' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {P' : S'.Family Λ'} {l' : Λ'}
  {j : OpenPartialHomeomorph N M} {χ : N → ℝ} {κ : Type*} {Φ : κ → S'.End} {τ : N → ℝ} {G : Set κ}

/-- The ends `Φ k` for `k` in `G`, after the time `R`. -/
def farEnds (Φ : κ → S'.End) (G : Set κ) (R : ℝ) : Set N :=
  {x | ∃ k ∈ G, ∃ t y, R < (Φ k).sign * t ∧ (Φ k).map (t, y) = x}

/-- The identification `j` contains the far parts of the ends `Φ k` for `k` in `G`.  Where the
cut-off `χ` does not vanish the other parts are compact.  Far out the fields `u` and `u'` agree, and
the perturbations `P` are those of the slices. -/
structure ShareEnds (j : OpenPartialHomeomorph N M) (χ : N → ℝ) (Φ : κ → S'.End) (G : Set κ)
    (P : S.Family Λ) (l : Λ) (u : M → PairSpace) (u' : N → PairSpace) : Prop where
  exists_isCompact (R : ℝ) : ∃ Q, IsCompact Q ∧ ∀ x, χ x ≠ 0 → j x ∉ Q → x ∈ farEnds Φ G R
  exists_eq : ∃ R, ∀ k ∈ G, ∀ t y, R < (Φ k).sign * t → χ ((Φ k).map (t, y)) = 1 ∧
    u' ((Φ k).map (t, y)) = u (j ((Φ k).map (t, y))) ∧
    ∀ v, P.term l v (j ((Φ k).map (t, y))) = (Φ k).term 1 (v ∘ j) ((Φ k).map (t, y))

/-- **The perturbed equations agree far out**, also on fields which are cut off. -/
theorem ShareEnds.exists_isCompact_eq (e : ShareEnds j χ Φ G P l u u')
    (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) (hP' : P'.IsAdapted Φ) :
    ∃ Q, IsCompact Q ∧ ∀ w : M → PairSpace, (∀ z ∈ Q, w z = 0) → ∀ x p p',
      (χ x ≠ 0 → HasDerivAt (fun s : ℝ => P.term l (u + s • w) (j x)) p 0) →
      HasDerivAt (fun s : ℝ => P'.term l' (u' + s • fun z => χ z • w (j z)) x) p' 0 →
        p' = χ x • p ∧
          pairProduct (u' x) (χ x • w (j x)) = χ x • pairProduct (u (j x)) (w (j x)) := by
  obtain ⟨R₀, hR₀⟩ := e.exists_eq
  obtain ⟨R₁, hR₁⟩ := hP'
  set R := max (max R₀ R₁) 0
  obtain ⟨Q₁, hQ₁, h1⟩ := e.exists_isCompact R
  obtain ⟨Q₂, hQ₂, h2⟩ := P.exists_isCompact_term_eq l hQ₁
  obtain ⟨Q₃, hQ₃, h3⟩ := P'.exists_isCompact_term_eq l' (h.isCompact_le R)
  obtain ⟨R', hR'⟩ := hQ₃.bddAbove_image h.contMDiff.continuous.continuousOn
  obtain ⟨Q₄, hQ₄, h4⟩ := e.exists_isCompact (max R R')
  refine ⟨Q₂ ∪ Q₄, hQ₂.union hQ₄, fun w hw x p p' hp hp' => ?_⟩
  -- where the field does not vanish
  have h5 (z : N) (hz : χ z • w (j z) ≠ 0) : z ∈ farEnds Φ G (max R R') := by
    obtain ⟨hz1, hz2⟩ := smul_ne_zero_iff.1 hz
    exact h4 z hz1 fun h' => hz2 (hw _ (.inr h'))
  by_cases hx : x ∈ farEnds Φ G R
  · obtain ⟨k, hk, t, y, ht, rfl⟩ := hx
    obtain ⟨⟨ht0, ht1⟩, ht2⟩ : (R₀ < (Φ k).sign * t ∧ R₁ < (Φ k).sign * t) ∧
      0 < (Φ k).sign * t := by simpa only [R, max_lt_iff] using ht
    have hs : (t, y) ∈ (Φ k).map.source := ((Φ k).toMetricEnd.mem_source_map _).2 ht2
    obtain ⟨h6, h7, h8⟩ := hR₀ k hk t y ht0
    have h9 (s : ℝ) : P'.term l' (u' + s • fun z => χ z • w (j z)) ((Φ k).map (t, y)) =
        P.term l (u + s • w) (j ((Φ k).map (t, y))) := by
      rw [hR₁ k l' _ t y ht1, h8]
      refine (Φ k).term_congr fun _ _ y' => ?_
      rw [(Φ k).map.left_inv hs]
      obtain ⟨h6', h7', -⟩ := hR₀ k hk t y' ht0
      simp [h6', h7']
    simp only [h9] at hp'
    rw [h6, h7, one_smul, one_smul, one_smul]
    exact ⟨hp'.unique (hp (h6 ▸ one_ne_zero)), rfl⟩
  · have h6 : χ x • w (j x) = 0 := by
      by_contra h6
      obtain ⟨k, hk, t, y, ht, rfl⟩ := h5 x h6
      exact hx ⟨k, hk, t, y, (le_max_left _ _).trans_lt ht, rfl⟩
    have h7 (s : ℝ) : P'.term l' (u' + s • fun z => χ z • w (j z)) x = P'.term l' u' x := by
      rcases le_or_gt (τ x) R with hτ | hτ
      · refine h3 x hτ _ _ fun z hz => ?_
        have h7 : χ z • w (j z) = 0 := by
          by_contra h7
          obtain ⟨k, -, t, y, ht, rfl⟩ := h5 z h7
          have h8 := h.apply_map k (t, y) (((Φ k).toMetricEnd.mem_source_map _).2
            (((le_max_right _ _).trans (le_max_left _ _)).trans_lt ht))
          exact ((le_max_right _ _).trans_lt ht).not_ge (h8 ▸ hR' (mem_image_of_mem τ hz))
        simp [h7]
      · obtain ⟨k, t, y, hs, rfl⟩ : ∃ k t y, (t, y) ∈ (Φ k).map.source ∧ (Φ k).map (t, y) = x :=
          have ⟨k, p, hs, hp⟩ := h.exists_map_eq ((le_max_right _ _).trans_lt hτ)
          ⟨k, p.1, p.2, hs, hp⟩
        have h8 : τ ((Φ k).map (t, y)) = (Φ k).sign * t := h.apply_map k (t, y) hs
        have ht : R₁ < (Φ k).sign * t :=
          ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (h8 ▸ hτ)
        rw [hR₁ k l' _ t y ht, hR₁ k l' _ t y ht]
        refine (Φ k).term_congr fun _ _ y' => ?_
        rw [(Φ k).map.left_inv hs]
        have h7 : χ ((Φ k).map (t, y')) • w (j ((Φ k).map (t, y'))) = 0 := by
          by_contra h7
          obtain ⟨k', hk', t', y'', ht', h9⟩ := h5 _ h7
          rcases eq_or_ne k' k with rfl | hk
          · exact hx ⟨k', hk', t, y, h8 ▸ hτ, rfl⟩
          · refine disjoint_left.1 (h.disjoint hk) ((Φ k').map.map_source
              (((Φ k').toMetricEnd.mem_source_map (t', y'')).2
                (((le_max_right _ _).trans (le_max_left _ _)).trans_lt ht'))) ?_
            show (Φ k').map (t', y'') ∈ (Φ k).map.target
            rw [h9]
            exact (Φ k).map.map_source (((Φ k).toMetricEnd.mem_source_map (t, y')).2
              (((Φ k).toMetricEnd.mem_source_map (t, y)).1 hs))
        simp [h7]
    have h8 : χ x • p = 0 := by
      by_cases hχ : χ x = 0
      · rw [hχ, zero_smul]
      have h8 : j x ∈ Q₁ := by_contra fun h8 => hx (h1 x hχ h8)
      have h9 (s : ℝ) : P.term l (u + s • w) (j x) = P.term l u (j x) :=
        h2 _ h8 _ _ fun z hz => by simp [hw z (.inl hz)]
      have h10 := hp hχ
      simp only [h9] at h10
      rw [h10.unique (hasDerivAt_const _ _), smul_zero]
    simp only [h7] at hp'
    rw [h8, h6, ← map_smul, h6, map_zero, map_zero]
    exact ⟨hp'.unique (hasDerivAt_const _ _), rfl⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I' N] [SigmaCompactSpace N] [T2Space N]
  {B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume}
  {B' : Lp PairSpace 2 T'.volume →L[ℝ] Lp PairSpace 2 T'.volume} {K : Set M} {δ : ℝ} {χ' : M → ℝ}

/-- **The linearised equations** on manifolds with common ends commute with cut-offs, up to compact
operators. -/
theorem ShareEnds.isCompactOperator_sub (e : ShareEnds j χ Φ G P l u u')
    (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) (hP' : P'.IsAdapted Φ)
    (s : T'.IsSharedCutoff T j δ χ χ') (hj : S'.pairs.IsIdentification S.pairs j)
    (hK : IsCompact K) (hχ : ∀ y ∉ K, ∀ i, frameDeriv T.frame i χ' y = 0)
    (hB : P.IsTermDeriv l u B) (hB' : P'.IsTermDeriv l' u' B')
    (hm : MemLp (fun y => (pairProduct (u y)).toContinuousLinearMap) ∞ T.volume)
    (hm' : MemLp (fun y => (pairProduct (u' y)).toContinuousLinearMap) ∞ T'.volume) :
    IsCompactOperator (S'.pairs.diracOperator pairSymbol (fieldMulL T'.volume _ hm' + B') ∘L
      s.cutJets hj - s.cutLp PairSpace ∘L
        S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm + B)) := by
  obtain ⟨Q, hQ, h1⟩ := e.exists_isCompact_eq h hP' (l' := l')
  refine s.isCompactOperator_diracOperator_sub hj hK hχ hQ fun J w hJ hw => Lp.ext ?_
  set f := S.pairs.jetValue J
  have h2 := hB' _ _ (s.isJet_cutJets hj hJ)
  rw [s.jetValue_cutJets hj J] at h2
  filter_upwards [h2, s.toIsIdentification.ae_comp (hB J w hJ), s.coeFn_cutLp f,
    s.toIsIdentification.ae_comp hJ.fst_ae_eq, coeFn_fieldMulL hm' (s.cutLp PairSpace f),
    s.toIsIdentification.ae_comp (coeFn_fieldMulL hm f),
    Lp.coeFn_add (fieldMulL T'.volume _ hm' (s.cutLp PairSpace f)) (B' (s.cutLp PairSpace f)),
    s.toIsIdentification.ae_comp (Lp.coeFn_add (fieldMulL T.volume _ hm f) (B f)),
    s.coeFn_cutLp ((fieldMulL T.volume _ hm + B) f)] with x h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hx (h : χ x ≠ 0) : x ∈ j.source := not_not.1 fun h' => h (s.eq_zero h')
  obtain ⟨h11, h12⟩ := h1 w hw x _ _ (fun h => h3 (hx h)) h2
  refine h8.trans (Eq.trans ?_ h10.symm)
  rw [Pi.add_apply, h6, h4, h11]
  by_cases h0 : χ x = 0
  · simp [h0]
  · have h13 : f (j x) = w (j x) := h5 (hx h0)
    have h14 := h9 (hx h0)
    have h15 := h7 (hx h0)
    refine Eq.trans ?_ (congrArg (χ x • ·) h14).symm
    rw [Pi.add_apply, h15, h13, smul_add]
    exact congrArg (· + _) h12

end FurtherProofs.MonopoleKnot.SpincBundle
