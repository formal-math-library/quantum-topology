/-
The strips of the short chords of thin knots in different steps.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CommonParts
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FamilyCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FamilyDifferentials
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ListedWords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.SlidingWaves

/-!
# The strips of the steps

In each step of a thin knot along a braid word a short chord at the wide slice bounds strips with
its two neighbours.  Up to sign their number depends on the two strands alone, not on the step.  So
it is a unit in the steps through letters if it is one where the strands are at rest.

## Main results

* `KnotContact.Thin.KnotFamily.exists_step_associated`: the strips in two steps.
* `KnotContact.Thin.KnotFamily.eventually_exists_wordTotal_eq`: the flat parts of the differentials
  count the discs of the short chords.
* `KnotContact.Thin.KnotFamily.exists_isUnit_wordTotal`,
  `KnotContact.Thin.KnotFamily.exists_isUnit_letter`: the strips have unit numbers, if those at rest
  do.
-/

open Filter Set Topology

noncomputable section

namespace KnotContact

namespace Thin.KnotFamily

open NgDGA

/-- **The strips of the steps**: their numbers depend on the strands alone, up to sign. -/
theorem exists_step_associated (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) : ∃ b₀ : ℝ, ∀ b ≥ b₀, ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ T : KnotFamily n M q, T.IsThin δ b ε → ∀ β : Blocks n, β.IsClosed M →
        ∀ {R : ℝ} {J J' : ℕ → Phase → Phase →L[ℝ] Phase}
          {d d' : ℕ → ReebChord (T.knot β) → FreeAlgebra Coefficient (ReebChord (T.knot β))},
        StructureTendsto R J modelStructure → StructureTendsto R J' modelStructure →
        (∀ k, IsFramedDifferential (T.knot β) (J k) (d k)) →
        (∀ k, IsFramedDifferential (T.knot β) (J' k) (d' k)) →
        ∀ {s s' : ZMod (2 * (M * q))} {p p' : OffDiag (Fin n)} (v : Bool),
        pairMap (β.strandAt q s) p = pairMap (β.strandAt q s') p' → ∀ᶠ k in atTop,
          Associated (wordTotal [T.name β (β.short q s (p, v))] (d k (T.name β (.b s p))))
            (wordTotal [T.name β (β.short q s' (p', v))] (d' k (T.name β (.b s' p')))) := by
  have hfin : {β : Blocks n | β.length = M}.Finite := List.finite_length_eq _ M
  choose a₀ ha₀ using fun β : Blocks n => exists_wave_associated (β.isConfLoop hδ)
  obtain ⟨b₀, hb₀⟩ := (hfin.image a₀).bddAbove
  refine ⟨b₀, fun b hb => ?_⟩
  have h1 := (eventually_all_finite hfin).2 fun β hβ =>
    (tendsto_id.const_mul_atTop' hM).eventually (ha₀ β b ((hb₀ ⟨β, hβ, rfl⟩).trans hb))
  filter_upwards [h1, eventually_gt_atTop 0] with q h1 hq
  have hm : 0 < M * q := Nat.mul_pos hM hq
  filter_upwards [(eventually_all_finite hfin).2 h1] with ε h1 T hT β hβ R J J' d d' hJ hJ' hd hd'
    s s' p p' v h
  wlog hs : s.val ≤ s'.val generalizing J J' d d' s s' p p'
  · exact (this hJ' hJ hd' hd h.symm (le_of_not_ge hs)).mono fun _ h => h.symm
  have : NeZero (2 * (M * q)) := ⟨by omega⟩
  let g : ℝ := if v then Real.pi / (2 * (M * q : ℕ)) else -(Real.pi / (2 * (M * q : ℕ)))
  have hg (s : ZMod (2 * (M * q))) (p : OffDiag (Fin n)) :
      T.Joins δ b ε β (β.short q s (p, v)) g s p.1.2 s p.1.1 := by
    cases v
    exacts [joins_a hT hβ s p, joins_next_a hT hβ s hm p]
  obtain ⟨h2 : β.strandAt q s p.1.1 = β.strandAt q s' p'.1.1,
    h3 : β.strandAt q s p.1.2 = β.strandAt q s' p'.1.2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
  have h4 (g : ℝ) : wideAngle s' + g =
      wideAngle s + g + (s'.val - s.val : ℕ) * (Real.pi / (M * q : ℕ)) := by
    have hm' : ((M * q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    rw [wideAngle, wideAngle, Nat.cast_sub hs]
    field_simp
    ring
  have h5 := joins_b hT hβ s' p'
  have h6 := hg s' p'
  simp only [Joins, place, h4, ← h2, ← h3] at h5 h6
  exact h1 β hβ.length_eq (T.knot β) ⟨_, hT.knot_eq β hβ⟩ hJ hJ' hd hd' (s'.val - s.val)
    ((Nat.sub_le _ _).trans (ZMod.val_lt s').le) (joins_b hT hβ s p) (hg s p) h5 h6

/-- **The flat parts count the discs of the short chords.** -/
theorem eventually_exists_wordTotal_eq (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (b : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ T : KnotFamily n M q, T.IsThin δ b ε →
      (∀ β : Blocks n, β.IsClosed M → ∀ s, ‖T.knot β 0 s‖ ≤ 3) →
      ∀ {cap : ∀ β, ReebChord (T.knot β) → EndOperator} {J : ℕ → Phase → Phase →L[ℝ] Phase}
        {flat : ℕ → Blocks n → SlicedChord n (M * q) →
          FreeAlgebra Coefficient (SlicedChord n (M * q))}
        {half : ℕ → Blocks n → ℤˣ → SlicedChord n (M * q) →
          FreeAlgebra Coefficient (SlicedChord n (M * q))},
      T.IsApproximation cap J flat half → ∀ β : Blocks n, β.IsClosed M →
      ∃ d : ℕ → ReebChord (T.knot β) → FreeAlgebra Coefficient (ReebChord (T.knot β)),
        (∀ j, IsFramedDifferential (T.knot β) (J j) (d j)) ∧ ∀ᶠ j in atTop, ∀ x w, ¬ x.IsLong →
          wordTotal (w.map (T.name β)) (d j (T.name β x)) =
            wordCount w (β.flatClass x w) (flat j β x) := by
  filter_upwards [eventually_hasFamilyWords n hM hδ b] with q h1
  filter_upwards [h1] with ε h1 T hT hR cap J flat half h β hβ
  let P (j : ℕ) : Prop := ∀ (D : ConeDisc (T.knot β) (J j)) (x : SlicedChord n (M * q))
    (y : Fin D.arity → SlicedChord n (M * q)), D.positive = T.name β x →
    (∀ i, D.negative i = T.name β (y i)) → T.IsListed β D x y
  have key (j : ℕ) : ∃ d, IsFramedDifferential (T.knot β) (J j) d ∧ (P j → ∀ x, d (T.name β x) =
      rename Coefficient (T.name β) (flat j β x + half j β 1 x + half j β (-1) x)) := by
    have h3 := h.isDifferential j
    by_cases hl : P j
    · obtain ⟨d, hd, hd'⟩ := h3.exists_eq_rename hT hβ fun D x y hx hy _ => hl D x y hx hy
      exact ⟨d, hd, fun _ => hd'⟩
    · obtain ⟨d, hd⟩ := (h3.isRegular β hβ).exists_isFramedDifferential
      exact ⟨d, hd, fun h => absurd h hl⟩
  choose d hd hd' using key
  refine ⟨d, hd, (h1 T hT hR h).mono fun j hj x w hx => ?_⟩
  obtain ⟨length, hlen⟩ := hj.2.flat_word β hβ
  have h5 (σ : ℤˣ) : half j β σ x = 0 := ext_wordCount fun w a => by
    rw [map_zero]
    by_contra h5
    exact hx (hj.2.half_word β hβ σ x w a h5).1
  rw [hd' j (hj.1 β hβ), h5, h5, add_zero, add_zero, wordTotal_eq_total,
    wordCoeff_rename (hT.isNaming β hβ).bijective.1, ← wordTotal_eq_total]
  exact wordTotal_eq_wordCount fun a ha => (hlen x w a ha).2.1

/-- **The strips of all steps have unit numbers** for structures near the model, if those where the
strands are at rest have them for some structures. -/
theorem exists_isUnit_wordTotal (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) : ∃ b₀ : ℝ, ∀ b ≥ b₀, ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ T : KnotFamily n M q, T.IsThin δ b ε →
      (∀ β : Blocks n, β.IsClosed M → ∀ s, ‖T.knot β 0 s‖ ≤ 3) →
      ∀ {cap : ∀ β, ReebChord (T.knot β) → EndOperator} {J : ℕ → Phase → Phase →L[ℝ] Phase}
        {flat : ℕ → Blocks n → SlicedChord n (M * q) →
          FreeAlgebra Coefficient (SlicedChord n (M * q))}
        {half : ℕ → Blocks n → ℤˣ → SlicedChord n (M * q) →
          FreeAlgebra Coefficient (SlicedChord n (M * q))},
      T.IsApproximation cap J flat half → ∀ β : Blocks n, β.IsClosed M →
      (∀ᶠ j in atTop, ∀ s p v, β.letter q s = none →
        IsUnit (wordCount [β.short q s (p, v)] (β.flatClass (.b s p) [β.short q s (p, v)])
          (flat j β (.b s p)))) →
      ∀ {J' : ℕ → Phase → Phase →L[ℝ] Phase}
        {d : ℕ → ReebChord (T.knot β) → FreeAlgebra Coefficient (ReebChord (T.knot β))},
      StructureTendsto 3 J' modelStructure → (∀ k, IsFramedDifferential (T.knot β) (J' k) (d k)) →
      ∀ᶠ k in atTop, ∀ s p v,
        IsUnit (wordTotal [T.name β (β.short q s (p, v))] (d k (T.name β (.b s p)))) := by
  obtain ⟨b₀, h0⟩ := exists_step_associated n hM hδ
  refine ⟨b₀, fun b hb => ?_⟩
  filter_upwards [h0 b hb, eventually_exists_wordTotal_eq n hM hδ b, eventually_gt_atTop 0]
    with q h1 h2 hq
  filter_upwards [h1, h2] with ε h1 h2 T hT hR cap J flat half h β hβ hrest J' d hJ' hd
  have hm : 0 < M * q := Nat.mul_pos hM hq
  have : NeZero (2 * (M * q)) := ⟨by omega⟩
  obtain ⟨d', hd', h3⟩ := h2 T hT hR h β hβ
  -- a step where the strands are at rest
  let s' : ZMod (2 * (M * q)) := (M * q : ℕ)
  have hs' : β.letter q s' = none := by
    have h4 : s'.val = M * q := ZMod.val_natCast_of_lt (by omega)
    rw [Blocks.letter, h4]
    exact Blocks.getD_eq_none (hβ.length_eq ▸ rfl) hm le_rfl
  refine eventually_all.2 fun s => eventually_all.2 fun p => eventually_all.2 fun v => ?_
  let p' := pairMap (β.strandAt q s').symm (pairMap (β.strandAt q s) p)
  have hp' : pairMap (β.strandAt q s) p = pairMap (β.strandAt q s') p' :=
    Subtype.ext (by simp [p', pairMap])
  filter_upwards [h1 T hT β hβ hJ' h.tendsto hd hd' v hp', h3, hrest] with k h4 h5 h6
  refine h4.symm.isUnit ?_
  have h7 := h5 (.b s' p') [β.short q s' (p', v)] (by simp [SlicedChord.IsLong])
  rw [List.map_singleton] at h7
  exact h7 ▸ h6 s' p' v hs'

/-- **The strips of the steps through letters** have unit numbers, if those where the strands are at
rest do. -/
theorem exists_isUnit_letter (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) : ∃ b₀ : ℝ, ∀ b ≥ b₀, ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ T : KnotFamily n M q, T.IsThin δ b ε →
      (∀ β : Blocks n, β.IsClosed M → ∀ s, ‖T.knot β 0 s‖ ≤ 3) →
      ∀ {cap : ∀ β, ReebChord (T.knot β) → EndOperator} {J : ℕ → Phase → Phase →L[ℝ] Phase}
        {flat : ℕ → Blocks n → SlicedChord n (M * q) →
          FreeAlgebra Coefficient (SlicedChord n (M * q))}
        {half : ℕ → Blocks n → ℤˣ → SlicedChord n (M * q) →
          FreeAlgebra Coefficient (SlicedChord n (M * q))},
      T.IsApproximation cap J flat half →
      (∀ᶠ j in atTop, ∀ β, β.IsClosed M → ∀ s p v, β.letter q s = none →
        IsUnit (wordCount [β.short q s (p, v)] (β.flatClass (.b s p) [β.short q s (p, v)])
          (flat j β (.b s p)))) →
      ∀ᶠ j in atTop, ∀ β, β.IsClosed M → ∀ s g p v, β.letter q s = some g →
        IsUnit (wordCount [β.short q s (p, v)] 0 (flat j β (.b s p))) := by
  obtain ⟨b₀, h0⟩ := exists_isUnit_wordTotal n hM hδ
  refine ⟨b₀, fun b hb => ?_⟩
  filter_upwards [h0 b hb, eventually_exists_wordTotal_eq n hM hδ b, eventually_gt_atTop 1]
    with q h1 h2 hq
  filter_upwards [h1, h2] with ε h1 h2 T hT hR cap J flat half h hrest
  have hfin : {β : Blocks n | β.length = M}.Finite := List.finite_length_eq _ M
  have key (β : Blocks n) (hβ : β.IsClosed M) : ∀ᶠ j in atTop, ∀ s g p v, β.letter q s = some g →
      IsUnit (wordCount [β.short q s (p, v)] 0 (flat j β (.b s p))) := by
    obtain ⟨d, hd, h3⟩ := h2 T hT hR h β hβ
    filter_upwards [h1 T hT hR h β hβ (hrest.mono fun _ h => h β hβ) h.tendsto hd, h3]
      with j h4 h5 s g p v hs
    have h6 := h5 (.b s p) [β.short q s (p, v)] (by simp [SlicedChord.IsLong])
    rw [hβ.flatClass_b hq hM hs, List.map_singleton] at h6
    exact h6 ▸ h4 s p v
  filter_upwards [(eventually_all_finite hfin).2 fun β _ => eventually_imp_distrib_left.2 (key β)]
    with j hj β hβ
  exact hj β hβ.length_eq hβ

end Thin.KnotFamily

end KnotContact

end
