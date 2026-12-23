/-
The elementary cobordisms of saddles have maps of movies.
-/
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Lemmas.FloerLinks.MorseFlat.DiscDrawing
import Canon.Lemmas.FloerLinks.MorseFlat.DiscFixed
import Canon.Lemmas.FloerLinks.MorseFlat.MovedSteps
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.SaddleLevel
import Canon.Lemmas.FloerLinks.MorseFlat.Retime
import Canon.Lemmas.FloerLinks.MorseFlat.SaddleEnds
import Canon.Lemmas.FloerLinks.MorseFlat.SaddleMove
import Canon.Lemmas.FloerLinks.MorseFlat.SaddleStep
import Canon.Lemmas.FloerLinks.MorseFlat.SaddleSurgery
import Canon.Lemmas.FloerLinks.MovieExist.Proofs.Assembly
import Canon.Lemmas.FloerLinks.Picture.Proofs.DrawnSlices
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.SaddleEvent

/-!
# Saddles are flat events

With the saddle moved to the height of the critical point of the piece of foam, the levels of the
piece are carried by the moves of the disc onto the graphs of the normal form, and by the chart of
a drawing that keeps disc and rim onto the levels of the slab.

## Main definitions

* `FloerLinks.MorseFlat.IsFlatSurgery`: a flat event and the drawings of its ends.

## Main results

* `FloerLinks.MorseFlat.IsSaddleSlab.exists_flatSaddle`: a saddle window is a flat saddle.
* `FloerLinks.MorseFlat.holdsOnSteps_saddle`: properties of saddles from saddle windows.
* `FloerLinks.MorseFlat.hasStepMaps_saddle`: saddles have maps.
-/

open Set FoamCat Knot
open FloerLinks.MovieExist
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.MorseFlat

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {n₀ n₁ : ℕ} {K₀ : Link 𝓘(ℝ, R3) R3 n₀} {K₁ : Link 𝓘(ℝ, R3) R3 n₁}
  {P : LinkCobordism K₀ K₁} {t ε r : ℝ} {w θ : ℝ → ℝ}

theorem mem_roundDisc_zero_iff {p : ℝ × ℝ} :
    (p ∈ roundDisc 0 r ↔ p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2) ∧
      (r ≠ 0 → (p ∈ interior (roundDisc 0 r) ↔ p.1 ^ 2 + p.2 ^ 2 < r ^ 2) ∧
        (p ∈ frontier (roundDisc 0 r) ↔ p.1 ^ 2 + p.2 ^ 2 = r ^ 2)) := by
  refine ⟨?_, fun hr => ⟨?_, ?_⟩⟩
  · simp [mem_roundDisc_iff_discFun, discFun]
  · simp [mem_interior_iff_discFun hr, discFun, sub_neg]
  · simp [mem_frontier_iff_discFun hr, discFun, sub_eq_zero]

/-- In the slab the points of a cobordism are those of its surface. -/
theorem mem_carrier_toSlab_iff {m₀ m₁ : ℕ} {L₀ : Link 𝓘(ℝ, R3) R3 m₀} {L₁ : Link 𝓘(ℝ, R3) R3 m₁}
    (E : LinkCobordism L₀ L₁) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (x : R3) :
    (x, z) ∈ E.toSlab.carrier ↔ (x, z) ∈ E.carrier :=
  ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩

/-- Where nothing moves, slices at two times run the same way. -/
theorem IsSaddleSlab.exists_pos_smul_deriv (h : IsSaddleSlab P.toSlab t ε r w θ) {m : ℕ}
    {M : Link 𝓘(ℝ, R3) R3 m} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hM : P.toSlab.IsSliceAt τ M.toPeriodOne) {i : Fin n₀} {u : ℝ} {j : Fin m} {v : ℝ}
    (hout : r ^ 2 ≤ K₀ i u 0 ^ 2 + K₀ i u 1 ^ 2) (he : M j v = K₀ i u) :
    ∃ a : ℝ, 0 < a ∧ deriv (M j) v = a • deriv (K₀ i) u := by
  have hc : 2 * Real.pi ≠ 0 := by positivity
  obtain ⟨a, ha, hd⟩ := Canon.LinkCobordism.IsSliceAt.exists_pos_smul_of_resting hM
    P.toSlab.slice_zero zero_lt_one (O := {z : ℝ × ℝ | r ^ 2 / 2 < z.1 ^ 2 + z.2 ^ 2})
    (isOpen_lt continuous_const (by fun_prop))
    (fun σ hσ y hy => h.rest σ hσ y (le_of_lt (by simpa using hy))) hτ
    (left_mem_Icc.2 zero_le_one) (i := j) (u := v / (2 * Real.pi)) (k := i)
    (v := u / (2 * Real.pi)) (by
      show r ^ 2 / 2 < (M j (2 * Real.pi * (v / (2 * Real.pi)))) 0 ^ 2 +
        (M j (2 * Real.pi * (v / (2 * Real.pi)))) 1 ^ 2
      rw [mul_div_cancel₀ _ hc, he]
      linarith [pow_pos h.radius_pos 2])
    (by
      show K₀ i (2 * Real.pi * (u / (2 * Real.pi))) = M j (2 * Real.pi * (v / (2 * Real.pi)))
      rw [mul_div_cancel₀ _ hc, mul_div_cancel₀ _ hc, he])
  refine ⟨a, ha, ?_⟩
  rw [show deriv (M.toPeriodOne.curve j) (v / (2 * Real.pi)) = (2 * Real.pi) • deriv (M j) v by
      rw [show M.toPeriodOne.curve j = fun s => M j (2 * Real.pi * s) from rfl,
        Link.deriv_curve_comp_const_mul, mul_div_cancel₀ _ hc],
    show deriv (K₀.toPeriodOne.curve i) (u / (2 * Real.pi)) = (2 * Real.pi) • deriv (K₀ i) u by
      rw [show K₀.toPeriodOne.curve i = fun s => K₀ i (2 * Real.pi * s) from rfl,
        Link.deriv_curve_comp_const_mul, mul_div_cancel₀ _ hc],
    smul_comm a] at hd
  exact smul_right_injective _ hc hd

/-- A drawing of the first end, split by the rim. -/
theorem IsSaddleSlab.exists_isRimDrawing (h : IsSaddleSlab P.toSlab t ε r w θ) :
    ∃ D hc, IsRimDrawing D K₀ hc r := by
  obtain ⟨Q, hQ⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne
    (L := K₀) (Canon.LinkCobordism.IsSliceAt.isGeneric P.toSlab.slice_zero h.generic.1)
  have hr := h.radius_pos
  obtain ⟨D, hc, hD, hA, hdraw, hfix, himg, himgi, hfit, hquad⟩ :=
    exists_draws_fitsRim hQ (c := 0) hr
      (fun i u e => by simpa using h.transversal i u (by simpa using e))
      fun i j u v e hd => by
        have hd' := mem_roundDisc_zero_iff.1.1 hd
        have hd'' := mem_roundDisc_zero_iff.1.1 (e ▸ hd)
        obtain ⟨z₁, -⟩ := (h.mem_first_iff hd').1 (mem_iUnion.2 ⟨i, u, rfl⟩)
        obtain ⟨z₂, -⟩ := (h.mem_first_iff hd'').1 (mem_iUnion.2 ⟨j, v, rfl⟩)
        simp only [planeProj, Prod.mk.injEq] at e
        ext k
        fin_cases k
        exacts [e.1, e.2, z₁.trans z₂.symm]
  refine ⟨D, hc, hdraw, hD, hA, hfit, hquad, fun p => ⟨?_, ?_⟩, hfix, fun i u e => ?_⟩
  · conv_lhs => rw [← himg]
    exact hc.injective.mem_set_image
  · conv_lhs => rw [← himgi]
    exact hc.injective.mem_set_image
  · exact h.transversal i u ((mem_roundDisc_zero_iff.2 hr.ne').2.1 e)

variable {E' : LinkCobordism K₀ K₁} {ρ : ℝ → ℝ} {D : GlFoam.DrawnDiagram}
  {hc : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {S : SquareInDisc}

/-- **The charts.**  For each small slope `s` homeomorphisms of the plane, the chart of the
drawing outside the disc, carry the levels of the piece onto those of the slab. -/
theorem IsSaddleSlab.exists_charts (h : IsSaddleSlab P.toSlab t ε S.r w θ)
    (hu : S.u ^ 2 = (S.r ^ 2 - ε) / 2) (hR : IsRimDrawing D K₀ hc S.r) (hρc : Continuous ρ)
    (hρm : StrictMono ρ) (hρ₀ : ρ 0 = 0) (hρ₁ : ρ 1 = 1) (hρt : ρ (5 / 8) = t)
    (hE' : ∀ z x, (x, z) ∈ E'.carrier ↔ (x, ρ z) ∈ P.carrier) {s : ℝ} (hs : 0 < s)
    (hs8 : s * S.lam < 1 / 8) :
    ∃ G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ), Continuous (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2) ∧
      (∀ z, EqOn (G z) hc (interior (roundDisc 0 S.r))ᶜ) ∧
      S.IsEndLink K₀ K₀ hc (G 0) false ∧ S.IsEndLink K₀ K₁ hc (G 1) true ∧
      ∀ z ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ roundDisc 0 S.r → ((x, z) ∈ E'.carrier ↔
        x 2 = 0 ∧ ∃ q ∈ roundDisc 0 S.r, G z q = planeProj x ∧
          q ∈ S.level (max (-S.lam) (min S.lam ((5 / 8 - z) / s)))) := by
  have hr := S.r_pos
  have hl := S.lam_pos
  have hε := h.eps_pos
  have hεr := h.eps_le
  have hv2 : S.v ^ 2 = (S.r ^ 2 + ε) / 2 := by linarith [S.sq_add_sq]
  obtain ⟨hθc, hθt⟩ := h.continuousOn_level
  -- the turning parameter at the time `z`
  set cl : ℝ → ℝ := fun z => max 0 (min 1 z) with hcl
  have hmem : ∀ z, ρ (cl z) ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨hρ₀ ▸ hρm.monotone (le_max_left _ _),
      hρ₁ ▸ hρm.monotone (max_le zero_le_one (min_le_left _ _))⟩
  have hcl' : ∀ z ∈ Icc (0 : ℝ) 1, cl z = z := fun z hz => by
    simp only [hcl, min_eq_right hz.2, max_eq_right hz.1]
  set a : ℝ → ℝ := fun z => θ (ρ (cl z)) with ha
  have hac : Continuous a := hθc.comp_continuous (hρc.comp (by fun_prop)) hmem
  have ha2 : ∀ z, a z ∈ Icc (0 : ℝ) (2 * ε) := fun z => (h.level_mem _ (hmem z)).1
  have hside : ∀ z, (z ≤ 5 / 8 → a z ≤ ε) ∧ (5 / 8 ≤ z → ε ≤ a z) ∧ (5 / 8 < z → ε < a z) := by
    refine fun z => ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
    · have : ρ (cl z) ≤ t := hρt ▸ hρm.monotone (max_le (by norm_num) ((min_le_right _ _).trans hz))
      rcases this.eq_or_lt with e | e
      · exact (by simp only [ha, e, hθt]; rfl : a z ≤ ε)
      · exact ((h.level_mem _ (hmem z)).2.1 e).le
    · have : t ≤ ρ (cl z) := hρt ▸ hρm.monotone (le_max_of_le_right (le_min (by norm_num) hz))
      rcases this.eq_or_lt with e | e
      · exact (by simp only [ha, ← e, hθt]; rfl : ε ≤ a z)
      · exact ((h.level_mem _ (hmem z)).2.2 e).le
    · exact (h.level_mem _ (hmem z)).2.2
        (hρt ▸ hρm (lt_max_of_lt_right (lt_min (by norm_num) hz)))
  -- the levels of the piece and the profiles
  set c : ℝ → ℝ := fun z => max (-S.lam) (min S.lam ((5 / 8 - z) / s)) with hcdef
  have hc0 : ∀ z, (c z ≤ 0 ↔ 5 / 8 ≤ z) ∧ (0 ≤ c z ↔ z ≤ 5 / 8) := fun z => by
    constructor
    · simp only [hcdef, max_le_iff, min_le_iff, neg_nonpos, hl.le, true_and, hl.not_ge, false_or,
        div_le_iff₀ hs, zero_mul, sub_nonpos]
    · simp only [hcdef, le_max_iff, le_min_iff, neg_nonneg, hl.not_ge, false_or, hl.le, true_and,
        le_div_iff₀ hs, zero_mul, sub_nonneg]
  obtain ⟨v, hvc, hviff, hvend, hvb⟩ := exists_profile hε hεr h.weight_mem h.weight_lipschitz
    h.weight_one h.weight_zero
  set g : ℝ → ℝ := fun z => √(max (ε - a z) 0) with hgdef
  have habs : ∀ {x : ℝ}, |x| ≤ S.v → x ^ 2 ≤ (S.r ^ 2 + ε) / 2 := fun hx => by
    rw [← hv2, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  obtain ⟨H, hHc, hHfix, hHlev⟩ := S.exists_saddleMoves (c := c) (g := g)
    (v := fun p => v (a p.1, p.2)) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun z => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
    (fun z => ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' S.bounds.2.1).2 (by
      rw [hv2]
      exact max_lt (by linarith [(ha2 z).1]) (by linarith))⟩)
    (fun z => by
      rw [(hc0 z).1, hgdef, Real.sqrt_eq_zero (le_max_right _ _), max_eq_right_iff, sub_nonpos]
      exact ⟨fun e => not_lt.1 fun hz => by
        rcases ((hside z).1 hz.le).eq_or_lt with e' | e'
        · have := (h.level_mem _ (hmem z)).2.1 (hρt ▸ hρm
            (max_lt (by norm_num) ((min_le_right _ _).trans_lt hz)))
          exact this.ne e'
        · linarith, (hside z).2.1⟩)
    (fun z => ⟨(hvend _ _ hv2.symm).trans hu.symm,
      (hvend _ _ (by rw [neg_sq, hv2])).trans hu.symm⟩)
    (fun z x hx => (hvb _ (ha2 z) x).1 (by
      rw [← hv2, ← sq_abs]
      exact pow_lt_pow_left₀ hx (abs_nonneg _) two_ne_zero))
    (fun z x _ => by
      rw [(hvb _ (ha2 z) x).2.2.1, (hc0 z).2, hgdef, Real.le_sqrt (abs_nonneg _) (le_max_right _ _), sq_abs,
        le_max_iff]
      constructor
      · intro e
        exact ⟨not_lt.1 fun hz => by nlinarith [(hside z).2.2 hz, sq_nonneg x], .inl e⟩
      · rintro ⟨hz, e | e⟩
        exacts [e, by linarith [(hside z).1 hz]])
    (fun z x _ => by
      rw [(hvb _ (ha2 z) x).2.2.2, hgdef, Real.lt_sqrt (abs_nonneg _), sq_abs, lt_max_iff]
      exact ⟨.inl, fun e => e.resolve_right (sq_nonneg x).not_gt⟩)
  -- the moves keep disc and interior
  have hkeep : ∀ z p, (H z p ∈ roundDisc 0 S.r ↔ p ∈ roundDisc 0 S.r) := fun z p => by
    have hfix : ∀ q ∉ roundDisc 0 S.r, H z q = q := fun q hq =>
      hHfix z q (not_le.1 fun hle => hq (mem_roundDisc_zero_iff.1.2 hle)).le
    refine ⟨fun hp => by_contra fun hp' => hp' (hfix p hp' ▸ hp), fun hp => by_contra fun hp' => ?_⟩
    have e : H z p = p := (H z).injective (hfix _ hp')
    exact hp' (by rwa [e])
  -- the outer chart
  obtain ⟨g₀, hg₀, hg₀out, hg₀iso⟩ := exists_outerChart hR.fix
    (Set.ext fun p => ⟨fun ⟨q, hq, e⟩ => e ▸ (hR.keeps q).1.2 hq, fun hp =>
      ⟨hc.symm p, (hR.keeps _).1.1 (by simpa using hp), hc.apply_symm_apply p⟩⟩) hR.draws.1
  set G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := fun z => (H z).trans g₀ with hG
  have hGout : ∀ z, EqOn (G z) hc (interior (roundDisc 0 S.r))ᶜ := fun z p hp => by
    show g₀ (H z p) = _
    rw [hHfix z p (not_lt.1 fun hlt => hp ((mem_roundDisc_zero_iff.2 hr.ne').1.2 hlt))]
    exact hg₀out hp
  have hGiso : ∀ z, ∃ ψ : PlaneIsotopy, ∀ p, ψ.toFun 1 p = G z p := fun z => by
    obtain ⟨ψ, hψ⟩ := exists_planeIsotopy_of_fixed (H z) (r := S.r) fun q hq =>
      hHfix z q (not_le.1 fun hle => hq (mem_roundDisc_zero_iff.1.2 hle)).le
    obtain ⟨χ, hχ⟩ := hg₀iso
    refine ⟨⟨fun τ => (ψ.toFun τ).trans (χ.toFun τ),
      χ.2.1.comp (continuous_fst.prodMk ψ.2.1), fun p => ?_⟩, fun p => ?_⟩
    · show χ.toFun 0 (ψ.toFun 0 p) = p
      rw [show ψ.toFun 0 p = p from ψ.2.2 p]
      exact χ.2.2 p
    · show χ.toFun 1 (ψ.toFun 1 p) = g₀ (H z p)
      rw [hψ, hχ]
  have hin : ∀ z ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ roundDisc 0 S.r → ((x, z) ∈ E'.carrier ↔
      x 2 = 0 ∧ ∃ q ∈ roundDisc 0 S.r, G z q = planeProj x ∧ q ∈ S.level (c z)) := by
    intro z hz x hx
    have hx' := mem_roundDisc_zero_iff.1.1 hx
    have e : ρ (cl z) = ρ z := by rw [hcl' z hz]
    rw [hE', ← e, ← mem_carrier_toSlab_iff P (hmem z), h.shape _ (hmem z) x hx']
    refine and_congr_right fun _ => ?_
    rw [show θ (ρ (cl z)) = a z from rfl, hviff _ (ha2 z)]
    constructor
    · intro e
      have hq : (H z).symm (planeProj x) ∈ roundDisc 0 S.r :=
        (hkeep z _).1 (by simpa using hx)
      refine ⟨_, hq, ?_, (hHlev z _).2 ⟨?_, ?_⟩⟩
      · show g₀ (H z ((H z).symm (planeProj x))) = _
        rw [Homeomorph.apply_symm_apply, hg₀ hx, id]
      · rw [Homeomorph.apply_symm_apply]
        refine abs_le_of_sq_le_sq ?_ S.bounds.2.1.le
        rw [hv2]
        exact (hvb _ (ha2 z) _).2.1 (e ▸ hx')
      · rw [Homeomorph.apply_symm_apply]
        exact e
    · rintro ⟨q, hq, hqx, hql⟩
      have e : H z q = planeProj x := by
        rw [← hqx]
        exact (hg₀ ((hkeep z q).2 hq)).symm
      have := ((hHlev z q).1 hql).2
      rwa [e] at this
  -- the first and the last level
  have hlev : S.level S.lam = S.chords ∪ S.levelSides ∧
      S.level (-S.lam) = S.chords ∪ S.uprightSides := by
    have hsq : ∀ q, (q ∈ S.levelSides → q ∈ S.square) ∧ (q ∈ S.uprightSides → q ∈ S.square) :=
      fun q => ⟨fun h => ⟨h.1, h.2.le⟩, fun h => ⟨h.2.le, h.1⟩⟩
    have hb := fun q hq => S.abs_fanHeight_le (q := q) hq
    constructor <;> ext q <;> simp only [SquareInDisc.level, mem_union, mem_ofPred_eq]
    · refine ⟨?_, fun hq => ?_⟩
      · rintro (((hq | ⟨hq, -⟩) | ⟨hq, hle⟩) | ⟨hq, he⟩)
        exacts [.inl hq, .inr hq, .inl ((hb q ((hsq q).2 hq)).2 (le_antisymm (hb q ((hsq q).2 hq)).1
          (hle.trans (le_abs_self _)))), .inl ((hb q hq).2 (by rw [he, abs_of_pos hl]))]
      · rcases hq with hq | hq
        exacts [.inl (.inl (.inl hq)),
          .inl (.inl (.inr ⟨hq, (abs_le.1 (hb q ((hsq q).1 hq)).1).2⟩))]
    · refine ⟨?_, fun hq => ?_⟩
      · rintro (((hq | ⟨hq, hle⟩) | ⟨hq, -⟩) | ⟨hq, he⟩)
        exacts [.inl hq, .inl ((hb q ((hsq q).1 hq)).2 (le_antisymm (hb q ((hsq q).1 hq)).1
          ((le_neg.2 hle).trans (neg_le_abs _)))), .inr hq,
          .inl ((hb q hq).2 (by rw [he, abs_neg, abs_of_pos hl]))]
      · rcases hq with hq | hq
        exacts [.inl (.inl (.inl hq)), .inl (.inr ⟨hq, (abs_le.1 (hb q ((hsq q).2 hq)).1).1⟩)]
  have hcend : c 0 = S.lam ∧ c 1 = -S.lam := by
    constructor
    · simp only [hcdef]
      rw [min_eq_left (by rw [le_div_iff₀ hs]; linarith), max_eq_right (by linarith)]
    · simp only [hcdef]
      refine max_eq_left ((min_le_right _ _).trans ?_)
      rw [div_le_iff₀ hs]
      linarith
  -- the two ends
  have hend : ∀ {m : ℕ} {M : Link 𝓘(ℝ, R3) R3 m} {z : ℝ} {u : Bool}, z ∈ Icc (0 : ℝ) 1 →
      E'.toSlab.IsSliceAt z M.toPeriodOne → P.toSlab.IsSliceAt (ρ z) M.toPeriodOne →
      P.toSlab.IsGenericOver (ρ z) univ →
      S.level (c z) = S.chords ∪ (if u then S.uprightSides else S.levelSides) →
      S.IsEndLink K₀ M hc (G z) u := fun {m M z u} hz hsl hsl' hgen hlevel => by
    have hρz : ρ z ∈ Icc (0 : ℝ) 1 := ⟨hρ₀ ▸ hρm.monotone hz.1, hρ₁ ▸ hρm.monotone hz.2⟩
    have hcar : ∀ x, x ∈ M.carrier ↔ (x, z) ∈ E'.carrier := fun x => by
      rw [← Link.image_toPeriodOne, ← hsl.1]
      exact mem_carrier_toSlab_iff E' hz x
    refine ⟨hGout z, hGiso z, Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne
      (hsl'.isGeneric hgen), fun x hx => ?_, fun x hx => ?_, fun i u' j v' hout he =>
      h.exists_pos_smul_deriv hρz hsl' (not_lt.1 fun hlt => hout
        ((mem_roundDisc_zero_iff.2 hr.ne').1.2 hlt)) he⟩
    · rw [hcar, hin z hz x hx, ← hlevel]
      refine and_congr_right fun _ => ⟨fun ⟨q, _, e, hq⟩ => ⟨q, hq, e⟩, fun ⟨q, hq, e⟩ =>
        ⟨q, ?_, e, hq⟩⟩
      by_contra hqd
      have hqi : q ∈ (interior (roundDisc 0 S.r))ᶜ := fun hi => hqd (interior_subset hi)
      rw [← e, hGout z hqi] at hx
      exact hqd ((hR.keeps q).1.1 hx)
    · have hx' : S.r ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 :=
        not_lt.1 fun hlt => hx ((mem_roundDisc_zero_iff.2 hr.ne').1.2 hlt)
      rw [hcar, hE', ← mem_carrier_toSlab_iff P hρz,
        h.rest _ hρz x (by linarith [pow_pos hr 2]), ← Link.image_toPeriodOne,
        ← P.toSlab.slice_zero.1]
      rfl
  refine ⟨G, g₀.continuous.comp hHc, hGout, ?_, ?_, hin⟩
  · exact hend (left_mem_Icc.2 zero_le_one) E'.toSlab.slice_zero
      (by rw [hρ₀]; exact P.toSlab.slice_zero) (by rw [hρ₀]; exact h.generic.1)
      (by rw [hcend.1, hlev.1]; rfl)
  · exact hend (right_mem_Icc.2 zero_le_one) E'.toSlab.slice_one
      (by rw [hρ₁]; exact P.toSlab.slice_one) (by rw [hρ₁]; exact h.generic.2)
      (by rw [hcend.2, hlev.2]; rfl)

/-- A flat event over the disc `U`, which the placement `hc` of the drawing `D` takes onto `V`:
two drawings of the ends that are `D` outside, and a piece over `U` whose levels a family of
placements carries onto those of the cobordism at the height `z₀`. -/
structure IsFlatSurgery {N : ℕ} (E : LinkCobordism K₀ K₁) (D D₀ D₁ : GlFoam.DrawnDiagram)
    (hc : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (U V : Set (ℝ × ℝ)) (z₀ : ℝ) (T : LocalTerm N)
    {d : ℤ} (F : GradedChainMap N D₀ D₁ d) (G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Prop where
  /-- The first drawing has one colour. -/
  uncoloured₀ : D₀.IsUncoloured
  /-- So has the second. -/
  uncoloured₁ : D₁.IsUncoloured
  /-- Crossings of the first are apart. -/
  apart₀ : CrossingsApart D₀
  /-- Those of the second are. -/
  apart₁ : CrossingsApart D₁
  /-- The first drawing. -/
  draws₀ : Draws D₀ K₀ (G 0)
  /-- The second drawing. -/
  draws₁ : Draws D₁ K₁ (G 1)
  /-- The first is the given one outside. -/
  agree₀ : AgreeOutside D D₀ U D.numCrossings
  /-- So is the second. -/
  agree₁ : AgreeOutside D D₁ U D.numCrossings
  /-- The first meets the rim at ends. -/
  touches₀ : TouchesRimAtEnds D₀ U
  /-- So does the second. -/
  touches₁ : TouchesRimAtEnds D₁ U
  /-- The map of the piece. -/
  isMap : IsFlatMap U T F
  /-- The placements are continuous. -/
  continuous : Continuous fun p : ℝ × (ℝ × ℝ) => G p.1 p.2
  /-- They are the given one outside. -/
  eqOn : ∀ z, EqOn (G z) hc (interior U)ᶜ
  /-- The disc goes onto `V`. -/
  image : G 0 '' U = V
  /-- Outside nothing moves. -/
  rest : ∀ z ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ V → ((x, z) ∈ E.carrier ↔ x ∈ K₀.carrier)
  /-- The levels inside. -/
  levels : ∀ z ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ V → ((x, z) ∈ E.carrier ↔
    x 2 = z₀ ∧ ∃ q ∈ U, G z q = planeProj x ∧ (q, z) ∈ T.support)

/-- **A flat saddle.**  From a drawing of the first end that the rim splits, a saddle window with
the critical time moved to five eighths is a flat saddle over the disc. -/
theorem IsSaddleSlab.exists_flatSaddle_of_retimed {N : ℕ} (h : IsSaddleSlab P.toSlab t ε r w θ)
    (hR : IsRimDrawing D K₀ hc r) (hρc : Continuous ρ) (hρm : StrictMono ρ) (hρ₀ : ρ 0 = 0)
    (hρ₁ : ρ 1 = 1) (hρt : ρ (5 / 8) = t)
    (hE' : ∀ z x, (x, z) ∈ E'.carrier ↔ (x, ρ z) ∈ P.carrier) :
    ∃ (D₀ D₁ : GlFoam.DrawnDiagram) (T : LocalTerm N)
      (F : GradedChainMap N D₀ D₁ ((N : ℤ) - 1)) (G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      HasLevelStep 4 (roundDisc 0 r) T F ∧
        IsFlatSurgery E' D D₀ D₁ hc (roundDisc 0 r) (roundDisc 0 r) 0 T F G := by
  have hr := h.radius_pos
  have hu : 0 < (r ^ 2 - ε) / 2 := by linarith [h.eps_le, h.eps_pos]
  -- the square
  let S : SquareInDisc :=
    { lam := √((r ^ 2 - ε) / 2) / 2
      u := √((r ^ 2 - ε) / 2)
      v := √((r ^ 2 + ε) / 2)
      r := r
      lam_pos := by positivity
      two_lam_le := by linarith
      u_le := Real.sqrt_le_sqrt (by linarith [h.eps_pos])
      r_pos := hr
      sq_add_sq := by
        rw [Real.sq_sqrt hu.le, Real.sq_sqrt (by linarith [h.eps_pos])]
        ring }
  have hS : S.u ^ 2 = (S.r ^ 2 - ε) / 2 := Real.sq_sqrt hu.le
  have h' : IsSaddleSlab P.toSlab t ε S.r w θ := h
  have hR' : IsRimDrawing D K₀ hc S.r := hR
  -- the sense of the chords
  have hs₀ : 1 / (16 * S.lam) * S.lam < 1 / 8 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by linarith [S.lam_pos])]
    linarith [S.lam_pos]
  obtain ⟨G₀, -, -, hE₀, hE₁, -⟩ := h'.exists_charts hS hR' hρc hρm hρ₀ hρ₁ hρt hE'
    (div_pos one_pos (by linarith [S.lam_pos])) hs₀
  obtain ⟨b, hF⟩ := SquareInDisc.exists_fitsInside hR' hE₀ hE₁
  obtain ⟨s, T, Φ, hs, hs8, hΦ, hT, hlev⟩ := S.exists_isFlatMap_saddle (N := N)
    (SquareInDisc.agreeOutside_surgered hR' hF)
    ((SquareInDisc.numCrossings_surgered hR' hF true).trans
      (SquareInDisc.numCrossings_surgered hR' hF false).symm)
    (SquareInDisc.discSegments_surgered hR' hF false)
    (SquareInDisc.discSegments_surgered hR' hF true)
  obtain ⟨G, hGc, hGout, hE₀, hE₁, hin⟩ := h'.exists_charts hS hR' hρc hρm hρ₀ hρ₁ hρt hE' hs hs8
  have himg : G 0 '' roundDisc 0 S.r = roundDisc 0 S.r := Set.ext fun p =>
    ⟨fun ⟨q, hq, e⟩ => e ▸ (hE₀.keeps hR' q).1.2 hq, fun hp =>
      ⟨(G 0).symm p, (hE₀.keeps hR' _).1.1 (by simpa using hp), (G 0).apply_symm_apply p⟩⟩
  have hA := SquareInDisc.agreeOutside_surgered hR' hF
  have hflow := S.edgeFlow_turnPolygon hA (SquareInDisc.discSegments_surgered hR' hF false)
  refine ⟨_, _, T, Φ, G, ⟨_, _, _, degree_saddle (by simpa using hflow 0) (by simpa using hflow 1)
    (by simpa using hflow 2) (by simpa using hflow 3), hlev⟩,
    SquareInDisc.isUncoloured_surgered hR' hF false,
    SquareInDisc.isUncoloured_surgered hR' hF true,
    SquareInDisc.crossingsApart_surgered hR' hF false,
    SquareInDisc.crossingsApart_surgered hR' hF true,
    SquareInDisc.draws_surgered hR' hF hE₀, SquareInDisc.draws_surgered hR' hF hE₁,
    SquareInDisc.agreeOutside_left hR' hF false, SquareInDisc.agreeOutside_left hR' hF true,
    SquareInDisc.touchesRimAtEnds_surgered hR' hF false,
    SquareInDisc.touchesRimAtEnds_surgered hR' hF true, hΦ, hGc, hGout, himg,
    fun z hz x hx => ?_, fun z hz x hx => ?_⟩
  · have hx' : r ^ 2 / 2 ≤ x 0 ^ 2 + x 1 ^ 2 := le_of_lt (lt_of_le_of_lt (by linarith [sq_nonneg r])
      (not_le.1 fun hle => hx (mem_roundDisc_zero_iff.1.2 hle) : r ^ 2 < _))
    have hρz : ρ z ∈ Icc (0 : ℝ) 1 := ⟨hρ₀ ▸ hρm.monotone hz.1, hρ₁ ▸ hρm.monotone hz.2⟩
    rw [hE', ← mem_carrier_toSlab_iff P hρz, h.rest _ hρz x hx',
      ← Link.image_toPeriodOne, ← P.toSlab.slice_zero.1]
    rfl
  · rw [hin z hz x hx]
    simp only [hT _ z hz]
    rfl

/-- A saddle window is isotopic to a flat saddle over the disc from any drawing of its first end
that the rim splits. -/
theorem IsSaddleSlab.exists_flatSaddle {N : ℕ} (h : IsSaddleSlab P.toSlab t ε r w θ)
    (hR : IsRimDrawing D K₀ hc r) :
    ∃ (E : LinkCobordism K₀ K₁) (D₀ D₁ : GlFoam.DrawnDiagram) (T : LocalTerm N)
      (F : GradedChainMap N D₀ D₁ ((N : ℤ) - 1)) (G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      P.IsotopicB E ∧
        IsFlatSurgery E D D₀ D₁ hc (roundDisc 0 r) (roundDisc 0 r) 0 T F G := by
  obtain ⟨E', ρ, hiso, hρc, hρm, hρ₀, hρ₁, hρt, hE'⟩ :=
    exists_retimed P (a := 5 / 8) (by norm_num) h.time_mem
  obtain ⟨D₀, D₁, T, F, G, -, hf⟩ := h.exists_flatSaddle_of_retimed hR hρc hρm hρ₀ hρ₁ hρt hE'
  exact ⟨E', D₀, D₁, T, F, G, hiso, hf⟩

/-- **Saddle steps from saddle windows.**  A property that passes along isotopies and stacks holds of
saddle steps if it does of isotopy steps and along saddle windows. -/
theorem holdsOnSteps_saddle {Q : ∀ ⦃X Y : DrawnLink⦄, LinkCobordism X.link Y.link → Prop}
    (hQ : IsStackClosed Q) (hcyl : HoldsOnProducts Q) (hiso : HoldsOnSteps Q .isotopy)
    (hwin : ∀ {n₀ n₁ : ℕ} {K₀ : Link 𝓘(ℝ, R3) R3 n₀} {K₁ : Link 𝓘(ℝ, R3) R3 n₁}
      {P : LinkCobordism K₀ K₁} {t ε r : ℝ} {w θ : ℝ → ℝ}, IsSaddleSlab P.toSlab t ε r w θ →
      HoldsAlong Q P) : HoldsOnSteps Q .saddle := by
  intro X Y F G E s hk hs _
  have hs' : IsSaddleStep F G E s := by simpa [MovieStep.IsRealizedBy, hk] using hs
  obtain ⟨S, c₁, c₂, L₁, L₂, hES, h₁, h₁₂, h₂, hA, hB, hgen, hslab⟩ := exists_saddleSlab hs'
  obtain ⟨A, hA'⟩ := Picture.hasDrawnSlices F.n F.link F.diagram F.isProjectionOf
  obtain ⟨B, hB'⟩ := Picture.hasDrawnSlices G.n G.link G.diagram G.isProjectionOf
  obtain ⟨T, hT⟩ := E.exists_sameFrames_of_isSliceAt (M₀ := A.link) (M₁ := B.link)
    (Canon.LinkCobordism.IsSliceAt.transfer (LinkCobordism.cylinder F.link).toSlab.slice_zero hA'
      E.toSlab.slice_zero)
    (Canon.LinkCobordism.IsSliceAt.transfer (LinkCobordism.cylinder G.link).toSlab.slice_zero hB'
      E.toSlab.slice_one)
  exact ⟨A, B, T, hT, hQ.holdsAlong_isotopicB hES (holdsAlong_of_middle hQ hcyl hiso h₁ h₁₂ h₂ hA hB
    hgen fun P hP => let ⟨_, _, _, _, _, h⟩ := hslab P hP; hwin h) A B T hT⟩

variable {N : ℕ} {k : Type} [CommRing k]

/-- **Saddles have maps of movies.** -/
theorem hasStepMaps_saddle (hcyl : HasSameLinkMaps N k) : HasStepMaps N k .saddle := by
  refine holdsOnSteps_saddle isStackClosed_hasMovieMap hcyl
    (PlanarStep.hasStepMaps_isotopy N k fun _ _ _ hP =>
      Picture.exists_drawnLink_of_isProjectionOf hP)
    fun {n₀ n₁ K₀ K₁ P t ε r w θ} h => ?_
  obtain ⟨D, hc, hR⟩ := h.exists_isRimDrawing
  obtain ⟨E, D₀, D₁, T, Φ, G, hiso, hf⟩ := h.exists_flatSaddle (N := N) hR
  let A : DrawnLink := ⟨D₀, hf.uncoloured₀, hf.apart₀, n₀, K₀, G 0, hf.draws₀⟩
  let B : DrawnLink := ⟨D₁, hf.uncoloured₁, hf.apart₁, n₁, K₁, G 1, hf.draws₁⟩
  suffices he : ∃ f, IsFlatEvent N k A B E f from he.elim fun f he =>
    isStackClosed_hasMovieMap.holdsAlong_of_drawings hcyl (A := A) (B := B)
      (LinkCobordism.SameFrames.refl P) ⟨f, .event (.inr (.inr he)) hiso⟩
  refine ⟨_, roundDisc 0 r, T, _, Φ, 0, G, hf.isMap, rfl,
    fun q hq => (hf.eqOn 0 hq).trans (hf.eqOn 1 hq).symm, hf.continuous,
    fun z _ q hq => (hf.eqOn z hq).trans (hf.eqOn 0 hq).symm, eqOn_refl _ _, eqOn_refl _ _,
    fun z hz x hx => hf.rest z hz x ?_, fun z hz x hx => hf.levels z hz x ?_⟩ <;>
  rwa [show A.chart = G 0 from rfl, hf.image] at hx

end FloerLinks.MorseFlat

end
