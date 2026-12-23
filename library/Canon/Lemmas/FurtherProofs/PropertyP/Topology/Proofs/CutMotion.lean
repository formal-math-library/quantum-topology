/-
Cuts of a piece along homotopic sheets, for any height and sign of the piece.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Edge
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Ratio
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.Cuts
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.LocalFields

/-!
# Motions of cuts

A piece has many heights and signs with the same side and the same signs on its edge.  For small
widths its cuts along a sheet are carried to those for another height and sign.  So the cut of any
admissible width along a sheet is carried to the cuts of small width along a sheet in a family that
begins there, for another height and sign.

## Main results

* `FurtherProofs.PropertyP.exists_carriesSide_cut_congr`
* `FurtherProofs.PropertyP.exists_cutMotion`
-/

noncomputable section

open Set Filter Function Topology Canon Canon.Sutured Complex FloerLinks.Detection
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The function `h` is a height of the piece, and `s` has the signs of its sign on the edge. -/
structure IsModel (P : Piece N) (h s : N → ℝ) : Prop where
  isCompactSide : Chartwise.IsCompactSide h
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s
  nonneg_iff : ∀ x, 0 ≤ h x ↔ 0 ≤ P.height x
  sign_iff : ∀ x, P.height x = 0 → (0 < s x ↔ 0 < P.sign x) ∧ (s x = 0 ↔ P.sign x = 0)
  transverse : ∀ x, h x = 0 → s x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, s y)) x)

/-- Convex combinations of two numbers with the same sign. -/
theorem sign_mix {a b r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hp : 0 < b ↔ 0 < a) (h0 : b = 0 ↔ a = 0) :
    (0 < (1 - r) * a + r * b ↔ 0 < a) ∧ ((1 - r) * a + r * b = 0 ↔ a = 0) ∧
      min |a| |b| ≤ |(1 - r) * a + r * b| := by
  have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hb : b < 0 := lt_of_le_of_ne (not_lt.1 (mt hp.1 ha.not_gt)) (mt h0.1 ha.ne)
    have h : (1 - r) * a + r * b ≤ max a b := by
      nlinarith [le_max_left a b, le_max_right a b, hr.1]
    have h1 := h.trans_lt (max_lt ha hb)
    refine ⟨iff_of_false h1.not_gt ha.not_gt, iff_of_false h1.ne ha.ne, ?_⟩
    rw [abs_of_neg ha, abs_of_neg hb, abs_of_neg h1, min_neg_neg]
    exact neg_le_neg h
  · simp [h0.2 rfl]
  · have hb : 0 < b := hp.2 ha
    have h : min a b ≤ (1 - r) * a + r * b := by
      nlinarith [min_le_left a b, min_le_right a b, hr.1]
    have h1 := (lt_min ha hb).trans_le h
    refine ⟨iff_of_true h1 ha, iff_of_false h1.ne' ha.ne', ?_⟩
    rwa [abs_of_pos ha, abs_of_pos hb, abs_of_pos h1]

/-- The differential of a combination. -/
theorem mvfderiv_mix {f g : N → ℝ} {x : N} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x) (M r : ℝ) (w : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => M * ((1 - r) * f y + r * g y)) x w =
      M * ((1 - r) * mvfderiv (𝓡 3) f x w + r * mvfderiv (𝓡 3) g x w) := by
  have h := ((hf.hasMFDerivAt.const_smul (1 - r)).add (hg.hasMFDerivAt.const_smul r)).const_smul M
  exact DFunLike.congr_fun h.mfderiv w

namespace IsModel

variable [IsManifold (𝓡 3) ∞ N] {P : Piece N} {h s : N → ℝ}

/-- On the edge the differentials of the heights are positive multiples of one another, and at the
sutures those of the signs along the edge. -/
theorem exists_factors (H : IsModel P h s) :
    ∃ q : N → ℝ, (∀ x, 0 < q x) ∧
      (∀ x, P.height x = 0 → ∀ w, mvfderiv (𝓡 3) h x w = q x * mvfderiv (𝓡 3) P.height x w) ∧
      ∀ x, P.height x = 0 → P.sign x = 0 → ∃ v > 0, ∀ w, mvfderiv (𝓡 3) P.height x w = 0 →
        mvfderiv (𝓡 3) s x w = v * mvfderiv (𝓡 3) P.sign x w := by
  have hsig := signs_of_side P.isCompactSide H.isCompactSide
    (Set.ext fun x => (H.nonneg_iff x).symm)
  obtain ⟨q, -, hq, -, hd⟩ := exists_pos_ratio P.isCompactSide.contMDiff H.isCompactSide.contMDiff
    P.isCompactSide.regular H.isCompactSide.regular (fun x => (hsig x).1) fun x => (hsig x).2.1
  obtain ⟨v, hv, -, hvd⟩ := exists_edge_ratio P.isCompactSide H.contMDiff P.contMDiff_sign
    H.sign_iff (fun x hx hs => by
      have h1 := (surjective_mfderiv_pair_iff
        ((H.isCompactSide.contMDiff x).mdifferentiableAt (by simp))
        ((H.contMDiff x).mdifferentiableAt (by simp))).1 (H.transverse x ((hsig x).2.1.1 hx) hs)
      refine (surjective_mfderiv_pair_iff
        ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp))
        ((H.contMDiff x).mdifferentiableAt (by simp))).2 fun a b => ?_
      obtain ⟨w, hwa, hwb⟩ := h1 (q x * a) b
      exact ⟨w, mul_left_cancel₀ (hq x).ne' ((hd x hx w).symm.trans hwa), hwb⟩)
    fun x hx hs => P.transverse x hx (by simp [hs])
  exact ⟨q, hq, hd, fun x hx hs => ⟨v ⟨x, hx⟩, hv _, hvd ⟨x, hx⟩ ((H.sign_iff x hx).2.2 hs)⟩⟩

/-- **Pieces between two heights and signs.** A multiple of the convex combinations of the heights
and signs belongs to pieces with the same sheets. -/
theorem exists_piece [T2Space N] [CompactSpace N] (H : IsModel P h s) :
    ∃ M > 0, ∀ r ∈ Icc (0 : ℝ) 1, ∃ Q : Piece N,
      (Q.height = fun x => M * ((1 - r) * P.height x + r * h x)) ∧
      (Q.sign = fun x => M * ((1 - r) * P.sign x + r * s x)) ∧
      ∀ φ, P.IsSheet φ → Q.IsSheet φ := by
  obtain ⟨q, hq, hd, hv⟩ := H.exists_factors
  have hmd : ∀ {g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x := fun hg x => (hg x).mdifferentiableAt (by simp)
  have hP := P.isCompactSide.contMDiff
  have hh := H.isCompactSide.contMDiff
  have hsig := signs_of_side P.isCompactSide H.isCompactSide
    (Set.ext fun x => (H.nonneg_iff x).symm)
  -- a field along the edge that crosses the sutures
  obtain ⟨Z, hZs, hZr⟩ : ∃ Z : (x : N) → TangentSpace (𝓡 3) x,
      Continuous (fun x => mvfderiv (𝓡 3) s x (Z x)) ∧ ∀ x, P.height x = 0 → |P.sign x| ≤ 1 →
        mvfderiv (𝓡 3) P.height x (Z x) = 0 ∧ mvfderiv (𝓡 3) P.sign x (Z x) = 1 := by
    obtain ⟨Z, hZ, hZr⟩ := exists_field_of_rates (f := ![P.height, P.sign]) (c := ![0, 1])
      (A := fun _ => {x | P.height x = 0 ∧ |P.sign x| ≤ 1})
      (fun i => by fin_cases i <;> [exact hP; exact P.contMDiff_sign])
      (fun i => by fin_cases i <;> exact contMDiff_const)
      (fun _ => (isClosed_eq hP.continuous continuous_const).inter
        (isClosed_le P.contMDiff_sign.continuous.abs continuous_const)) fun x w => by
        by_cases hx : P.height x = 0 ∧ |P.sign x| ≤ 1
        · obtain ⟨v, h0, h1⟩ := (surjective_mfderiv_pair_iff (hmd hP x)
            (hmd P.contMDiff_sign x)).1 (P.transverse x hx.1 hx.2) (w 0) (w 1)
          exact ⟨v, fun i _ => by fin_cases i <;> [exact h0; exact h1]⟩
        · exact ⟨0, fun _ h => absurd h hx⟩
    exact ⟨Z, (contMDiff_rateAlong H.contMDiff hZ).continuous,
      fun x hx hx' => ⟨hZr 0 x ⟨hx, hx'⟩, hZr 1 x ⟨hx, hx'⟩⟩⟩
  set R : Set N := {x | |P.sign x| < 1} ∩ {x | 0 < mvfderiv (𝓡 3) s x (Z x)}
  have hR : IsOpen R := (isOpen_lt P.contMDiff_sign.continuous.abs continuous_const).inter
    (isOpen_lt continuous_const hZs)
  obtain ⟨d, hd0, hdR⟩ := ((isClosed_eq hP.continuous continuous_const).inter
    hR.isClosed_compl).isCompact.exists_forall_le' (f := fun x => min |P.sign x| |s x|) (a := 0)
      (P.contMDiff_sign.continuous.abs.min H.contMDiff.continuous.abs).continuousOn
      fun x ⟨(hx : P.height x = 0), hxR⟩ => by
        have h0 : P.sign x ≠ 0 := fun h0 => hxR ⟨by simp [h0], by
          obtain ⟨v, hv0, hv1⟩ := hv x hx h0
          obtain ⟨h2, h3⟩ := hZr x hx (by simp [h0])
          show 0 < mvfderiv (𝓡 3) s x (Z x)
          rwa [hv1 _ h2, h3, mul_one]⟩
        exact lt_min (abs_pos.2 h0) (abs_pos.2 fun h1 => h0 ((H.sign_iff x hx).2.1 h1))
  have hM : (0 : ℝ) < 2 / d := div_pos two_pos hd0
  refine ⟨2 / d, hM, fun r hr => ?_⟩
  set u : N → ℝ := fun x => 2 / d * ((1 - r) * P.height x + r * h x)
  set t : N → ℝ := fun x => 2 / d * ((1 - r) * P.sign x + r * s x)
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u :=
    contMDiff_const.mul ((contMDiff_const.mul hP).add (contMDiff_const.mul hh))
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ t :=
    contMDiff_const.mul ((contMDiff_const.mul P.contMDiff_sign).add
      (contMDiff_const.mul H.contMDiff))
  have hu0 : ∀ x, u x = 0 ↔ P.height x = 0 := fun x =>
    (mul_eq_zero_iff_left hM.ne').trans (sign_mix hr (hsig x).2.2.symm (hsig x).2.1.symm).2.1
  have hu1 : ∀ x, 0 ≤ u x ↔ 0 ≤ P.height x := fun x => by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, hu0, eq_comm]
    exact or_congr_left ((mul_pos_iff_of_pos_left hM).trans
      (sign_mix hr (hsig x).2.2.symm (hsig x).2.1.symm).1)
  have ht0 : ∀ x, P.height x = 0 → (t x = 0 ↔ P.sign x = 0) := fun x hx =>
    (mul_eq_zero_iff_left hM.ne').trans (sign_mix hr (H.sign_iff x hx).1 (H.sign_iff x hx).2).2.1
  have hpos : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < (1 - r) * a + r * b := fun {a b} ha hb => by
    rcases hr.1.eq_or_lt with h0 | h0
    · simpa [← h0] using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hr.2) ha.le) (mul_pos h0 hb)
  have hdu : ∀ x, P.height x = 0 → ∃ c > 0, ∀ w,
      mvfderiv (𝓡 3) u x w = c * mvfderiv (𝓡 3) P.height x w := fun x hx =>
    ⟨2 / d * ((1 - r) * 1 + r * q x), mul_pos hM (hpos one_pos (hq x)), fun w =>
      (mvfderiv_mix (hmd hP x) (hmd hh x) _ r w).trans (by rw [hd x hx]; ring)⟩
  have hdt : ∀ x w, mvfderiv (𝓡 3) t x w =
      2 / d * ((1 - r) * mvfderiv (𝓡 3) P.sign x w + r * mvfderiv (𝓡 3) s x w) := fun x w =>
    mvfderiv_mix (hmd P.contMDiff_sign x) (hmd H.contMDiff x) _ r w
  have hureg : ∀ x, u x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0 := fun x hx h0 => by
    obtain ⟨c, hc, hcu⟩ := hdu x ((hu0 x).1 hx)
    exact P.isCompactSide.regular x ((hu0 x).1 hx) (ContinuousLinearMap.ext fun w =>
      (mul_eq_zero.1 ((hcu w).symm.trans (DFunLike.congr_fun h0 w))).resolve_left hc.ne')
  have hset : {x | 0 ≤ u x} = {x | 0 ≤ P.height x} := Set.ext hu1
  let Q : Piece N :=
    { height := u
      sign := t
      filled := ∅
      isCompactSide := ⟨hu, hureg, hset ▸ P.isCompactSide.isCompact⟩
      contMDiff_sign := ht
      transverse := fun x hx htx => by
        have hx0 := (hu0 x).1 hx
        have hxR : x ∈ R := not_not.1 fun hxR => by
          have h1 := (hdR x ⟨hx0, hxR⟩).trans (sign_mix hr (H.sign_iff x hx0).1
            (H.sign_iff x hx0).2).2.2
          have h2 : |2 / d * ((1 - r) * P.sign x + r * s x)| ≤ 1 := htx
          rw [abs_mul, abs_of_pos hM, div_mul_eq_mul_div, div_le_one hd0] at h2
          linarith
        obtain ⟨c, hc, hcu⟩ := hdu x hx0
        obtain ⟨hZ0, hZ1⟩ := hZr x hx0 (le_of_lt hxR.1)
        have h1 : 0 < mvfderiv (𝓡 3) t x (Z x) := by
          rw [hdt, hZ1]
          exact mul_pos hM (hpos one_pos hxR.2)
        refine (surjective_mfderiv_pair_iff (hmd hu x) (hmd ht x)).2 fun a b => ?_
        obtain ⟨w, hw, -⟩ := (surjective_mfderiv_pair_iff (hmd hP x)
          (hmd P.contMDiff_sign x)).1 (P.transverse x hx0 (le_of_lt hxR.1)) (a / c) 0
        refine ⟨w + ((b - mvfderiv (𝓡 3) t x w) / mvfderiv (𝓡 3) t x (Z x)) • Z x, ?_, ?_⟩
        · rw [hcu, map_add, map_smul, hw, hZ0, smul_zero, add_zero,
            mul_div_cancel₀ _ hc.ne']
        · rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h1.ne', add_sub_cancel]
      isConnected := hset ▸ P.isConnected
      filled_subset := empty_subset _
      filled_components := fun x hx => absurd hx (notMem_empty x) }
  have him : ∀ {φ : N → ℂ}, P.IsSheet φ → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    fun hφ => Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  refine ⟨Q, rfl, rfl, fun φ hφ => ⟨hφ.contMDiff, fun x hx => hφ.norm_eq_one x ((hu1 x).1 hx),
    fun x hx => hφ.regular x ((hu1 x).1 hx), fun x hx h1 => ?_, fun x hx hs h1 => ?_,
    fun x hx => absurd hx (notMem_empty x)⟩⟩
  · obtain ⟨c, hc, hcu⟩ := hdu x ((hu0 x).1 hx)
    refine (surjective_mfderiv_pair_iff (hmd hu x) (hmd (him hφ) x)).2 fun a b => ?_
    obtain ⟨w, hwa, hwb⟩ := (surjective_mfderiv_pair_iff (hmd hP x) (hmd (him hφ) x)).1
      (hφ.transverse x ((hu0 x).1 hx) h1) (a / c) b
    exact ⟨w, by rw [hcu, hwa, mul_div_cancel₀ _ hc.ne'], hwb⟩
  · have hx0 := (hu0 x).1 hx
    have hs0 := (ht0 x hx0).1 hs
    obtain ⟨c, hc, hcu⟩ := hdu x hx0
    obtain ⟨v, hv0, hvs⟩ := hv x hx0 hs0
    have hall : ∀ a b e : ℝ, ∃ w, mvfderiv (𝓡 3) P.height x w = a ∧
        mvfderiv (𝓡 3) P.sign x w = b ∧
        mvfderiv (𝓡 3) (fun y => (φ y).im) x w = e := fun a b e => by
      obtain ⟨w, hw⟩ := hφ.transverse_sutures x hx0 hs0 h1 (a, b, e)
      have h2 := (mfderiv_pair_apply (hmd hP x)
        ((hmd P.contMDiff_sign x).prodMk_space (hmd (him hφ) x)) w).symm.trans hw
      have h3 := (mfderiv_pair_apply (hmd P.contMDiff_sign x) (hmd (him hφ) x) w).symm.trans
        (congrArg Prod.snd h2)
      exact ⟨w, congrArg Prod.fst h2, congrArg Prod.fst h3, congrArg Prod.snd h3⟩
    intro z
    obtain ⟨a, b, e⟩ := (z : ℝ × ℝ × ℝ)
    obtain ⟨w, hwa, -, hwe⟩ := hall (a / c) 0 e
    obtain ⟨w', hw0, hw1, hw2⟩ := hall 0
      ((b - mvfderiv (𝓡 3) t x w) / (2 / d * ((1 - r) * 1 + r * v))) 0
    have h2 : mvfderiv (𝓡 3) t x w' = b - mvfderiv (𝓡 3) t x w := by
      rw [hdt x w', hvs w' hw0, hw1]
      refine Eq.trans ?_ (mul_div_cancel₀ (b - mvfderiv (𝓡 3) t x w)
        (mul_pos hM (hpos one_pos hv0)).ne')
      ring
    refine ⟨w + w', (mfderiv_pair_apply (hmd hu x)
      ((hmd ht x).prodMk_space (hmd (him hφ) x)) (w + w')).trans (Prod.ext ?_
        ((mfderiv_pair_apply (hmd ht x) (hmd (him hφ) x) (w + w')).trans (Prod.ext ?_ ?_)))⟩
    · show mvfderiv (𝓡 3) u x (w + w') = a
      rw [hcu, map_add, hwa, hw0, add_zero, mul_div_cancel₀ _ hc.ne']
    · show mvfderiv (𝓡 3) t x (w + w') = b
      rw [map_add, h2, add_sub_cancel]
    · show mvfderiv (𝓡 3) (fun y => (φ y).im) x (w + w') = e
      rw [map_add, hwe, hw2, add_zero]

end IsModel

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {h s : N → ℝ}

/-- **Cuts for another height and sign.** For small widths the cut along a sheet is carried to the
one for another height and sign of the piece. -/
theorem exists_carriesSide_cut_congr (H : IsModel P h s) {ψ : N → ℂ} (hψ : P.IsSheet ψ) :
    ∃ w > 0, ∀ ε ∈ Ioc 0 w, ∃ e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
      CarriesSide e (P.cutHeight ψ ε) (P.cutSign ψ) (fun x => normSq (ψ x - 1) * h x - ε)
        fun x => normSq (ψ x - 1) * s x - h x * (ψ x).im := by
  obtain ⟨M, hM, hQ⟩ := H.exists_piece
  choose Q hQh hQs hQψ using fun t : ℝ => hQ (Real.smoothTransition t)
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hσ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  have hfam : ∀ {f g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g →
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N =>
        M * ((1 - Real.smoothTransition p.1) * f p.2 + Real.smoothTransition p.1 * g p.2) :=
    fun hf hg => contMDiff_const.mul (((contMDiff_const.sub hσ).mul (hf.comp contMDiff_snd)).add
      (hσ.mul (hg.comp contMDiff_snd)))
  obtain ⟨δ, hδ, -, hE⟩ := exists_carriesSide_cut_family (P := Q) (Φ := fun _ => ψ)
    (by simpa only [hQh] using hfam P.isCompactSide.contMDiff H.isCompactSide.contMDiff)
    (by simpa only [hQs] using hfam P.contMDiff_sign H.contMDiff)
    (hψ.contMDiff.comp contMDiff_snd) fun t _ => hQψ t ψ hψ
  refine ⟨δ / M, div_pos hδ hM, fun ε hε => ?_⟩
  obtain ⟨e, he, -⟩ := hE (M * ε) ⟨mul_pos hM hε.1, by
    rw [mul_comm]; exact (le_div_iff₀ hM).1 hε.2⟩
  refine ⟨e, fun x => ?_⟩
  have h0 : ∀ y, (Q 0).cutHeight ψ (M * ε) y = M * P.cutHeight ψ ε y ∧
      (Q 0).cutSign ψ y = M * P.cutSign ψ y := fun y => by
    simp only [Piece.cutHeight, Piece.cutSign, hQh, hQs, Real.smoothTransition.zero]
    constructor <;> ring
  have h1 : ∀ y, (Q 1).cutHeight ψ (M * ε) y = M * (normSq (ψ y - 1) * h y - ε) ∧
      (Q 1).cutSign ψ y = M * (normSq (ψ y - 1) * s y - h y * (ψ y).im) := fun y => by
    simp only [Piece.cutHeight, Piece.cutSign, Piece.cutGauge, hQh, hQs, Real.smoothTransition.one]
    constructor <;> ring
  have h2 := he x
  simpa only [h0, h1, mul_pos_iff_of_pos_left hM, mul_eq_zero_iff_left hM.ne'] using h2

/-- **Motions of cuts.** The cut of an admissible width along the first sheet of a family is
carried to the cuts of small width along the last, for any height and sign with the same side and
the same signs on its edge. -/
theorem exists_cutMotion {φ : N → ℂ} {α : N → ℝ} (hα : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ α)
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, P.IsSheet fun x => exp (t * α x * I) * φ x) {w : ℝ}
    (hw : P.IsAdmissibleWidth φ w) (H : IsModel P h s)
    {ψ : N → ℂ} (hψ : ψ = fun x => exp (α x * I) * φ x) :
    ∃ w₁ > 0, ∀ ε ∈ Ioc 0 w₁, ∃ e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
      CarriesSide e (P.cutHeight φ w) (P.cutSign φ) (fun x => normSq (ψ x - 1) * h x - ε)
        fun x => normSq (ψ x - 1) * s x - h x * (ψ x).im := by
  have h0 : P.IsSheet φ := by simpa using hφ 0 (left_mem_Icc.2 zero_le_one)
  have h1 : P.IsSheet ψ := by simpa [hψ] using hφ 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨δ₁, hδ₁, hE₁⟩ := exists_carriesSide_cut_congr H h1
  have hsmooth : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × N => exp (p.1 * α p.2 * I) * φ p.2 := by
    have ho : ContDiff ℝ ∞ fun r : ℝ => (r : ℂ) := ofRealCLM.contDiff
    have h2 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℂ => exp (q.1.1 * q.1.2 * I) * q.2 :=
      ((((ho.comp (contDiff_fst.comp contDiff_fst)).mul
        (ho.comp (contDiff_snd.comp contDiff_fst))).mul contDiff_const).cexp).mul contDiff_snd
    have h3 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, (ℝ × ℝ) × ℂ) ∞
        fun p : ℝ × N => ((p.1, α p.2), φ p.2) :=
      (contMDiff_fst.prodMk_space (hα.comp contMDiff_snd)).prodMk_space
        (h0.contMDiff.comp contMDiff_snd)
    exact (h2.contMDiff.comp h3 :)
  obtain ⟨δ₂, hδ₂, -, hE₂⟩ := exists_carriesSide_cut_family (P := fun _ => P)
    (Φ := fun t x => exp (t * α x * I) * φ x) (P.isCompactSide.contMDiff.comp contMDiff_snd)
    (P.contMDiff_sign.comp contMDiff_snd) hsmooth hφ
  refine ⟨min w (min δ₁ δ₂), lt_min hw.1 (lt_min hδ₁ hδ₂), fun ε hε => ?_⟩
  obtain ⟨hε1, hε2, hε3⟩ := le_min_iff.1 hε.2 |>.imp_right le_min_iff.1
  obtain ⟨e₁, he₁, -⟩ := exists_carriesSide_cut_width h0 hw ⟨hε.1, hε1⟩
  obtain ⟨e₂, he₂, -⟩ := hE₂ ε ⟨hε.1, hε3⟩
  obtain ⟨e₃, he₃⟩ := hE₁ ε ⟨hε.1, hε2⟩
  exact ⟨(e₁.trans e₂).trans e₃, (he₁.trans (by simpa [hψ] using he₂)).trans he₃⟩

end FurtherProofs.PropertyP

end
