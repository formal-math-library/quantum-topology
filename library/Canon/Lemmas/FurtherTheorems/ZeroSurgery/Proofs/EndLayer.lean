/-
Sheets of necks in the end layers of a tight pair.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.EndLevel
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.EndSheet
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FewerCrossings
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.InnerLayer

/-!
# Necks in the end layers

The sheet of an end layer of a tight pair is a copy of the part of the first sheet beyond the levels
of the crossings, so its components are necks.  The upper end is the lower end of the conjugates.
With the inner layers this gives a sheet of necks in each layer.

## Main results

* `FurtherTheorems.ZeroSurgery.IsTightPair.exists_isLayerSheet`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- Copies of necks are necks. -/
theorem isNeck_of_homeomorph {X : Type} [TopologicalSpace X] {L A E E' S S' : Set X} (F : L ≃ₜ A)
    (hE : ∀ x : L, (F x : X) ∈ E' ↔ x.1 ∈ E) (hS : ∀ x : L, (F x : X) ∈ S' ↔ x.1 ∈ S) (x : L)
    (h : let C := connectedComponentIn A (F x)
      (∃ y ∈ C, y ∈ E') ∧ (HasEulerChar C 0 ∧ Disjoint C S' ∨
        HasEulerChar C 1 ∧ (C ∩ S').ncard = 2)) :
    let C := connectedComponentIn L x
    (∃ y ∈ C, y ∈ E) ∧ (HasEulerChar C 0 ∧ Disjoint C S ∨
      HasEulerChar C 1 ∧ (C ∩ S).ncard = 2) := by
  obtain ⟨G, hG⟩ := Canon.exists_homeomorph_connectedComponentIn F x.2
  have hGE (y) : (G y : X) ∈ E' ↔ y.1 ∈ E := by
    obtain ⟨h, hy⟩ := hG y
    rw [hy, hE]
  have hGS (y) : (G y : X) ∈ S' ↔ y.1 ∈ S := by
    obtain ⟨h, hy⟩ := hG y
    rw [hy, hS]
  obtain ⟨⟨y, hy, hyE⟩, h⟩ := h
  refine ⟨⟨G.symm ⟨y, hy⟩, (G.symm ⟨y, hy⟩).2, (hGE _).1 (by rwa [G.apply_symm_apply])⟩,
    h.imp (fun h => ⟨h.1.of_homeomorph G.symm, disjoint_left.2 fun z hz hzS => ?_⟩)
      fun h => ⟨h.1.of_homeomorph G.symm, ?_⟩⟩
  · exact disjoint_left.1 h.2 (G ⟨z, hz⟩).2 ((hGS ⟨z, hz⟩).2 hzS)
  · rw [← h.2]
    exact ncard_congr (fun z hz => (G ⟨z, hz.1⟩ : X)) (fun z hz => ⟨(G _).2, (hGS _).2 hz.2⟩)
      (fun z z' hz hz' hzz => Subtype.mk.inj (G.injective (Subtype.ext hzz)))
      fun z hz => ⟨G.symm ⟨z, hz.1⟩, ⟨(G.symm ⟨z, hz.1⟩).2,
        (hGS _).1 (by rw [G.apply_symm_apply]; exact hz.2)⟩, by simp⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ : N → ℂ} {v U : N → ℝ} {V : Set N} {w : ℝ} {c : ℝ → ℝ} {x : N}

/-- The conjugates of two sheets have the opposite lift, moved by a whole number. -/
theorem isLiftedPair_conj (hd : P.IsLiftedPair φ ψ v V) (n : ℕ) :
    P.IsLiftedPair (starRingEnd ℂ ∘ φ) (starRingEnd ℂ ∘ ψ) (fun x => n - v x) V where
  isSheet_left := hd.isSheet_left.conj
  isSheet_right := hd.isSheet_right.conj
  contMDiff := contMDiff_const.sub hd.contMDiff
  isOpen := hd.isOpen
  side_subset := hd.side_subset
  normSq_left x hx := by simpa using hd.normSq_left x hx
  normSq_right x hx := by simpa using hd.normSq_right x hx
  eq x hx := by
    have h := congrArg (starRingEnd ℂ) (hd.eq x hx)
    have h1 : Circle.exp (2 * π * (n - v x)) = (Circle.exp (2 * π * v x))⁻¹ := by
      rw [mul_sub, Circle.exp_sub, Circle.exp_eq_one.2 ⟨n, by push_cast; ring⟩, one_div]
    simp only [comp_apply, Complex.norm_conj, h1, Circle.coe_inv_eq_conj]
    simpa using h

theorem abs_turn_conj (z : ℂ) : |Canon.turn (starRingEnd ℂ z)| = |Canon.turn z| := by
  rw [Canon.turn, Canon.turn, abs_div, abs_div, Complex.arg_conj]
  split_ifs with h
  exacts [by rw [h], by rw [abs_neg]]

theorem periodicTurn_conj (hw : 0 < w) (hw4 : w ≤ 1 / 4) {z : ℂ} (hz : ‖z‖ = 1) :
    periodicTurn (stairOff w) (starRingEnd ℂ z) = 1 - periodicTurn (stairOff w) z := by
  rw [periodicTurn_stairOff hw hw4 hz, periodicTurn_stairOff hw hw4 (by rwa [Complex.norm_conj])]
  by_cases h : z.arg = π
  · have h1 : Canon.turn z = 1 / 2 := by rw [Canon.turn, h]; field_simp
    have h2 : Canon.turn (starRingEnd ℂ z) = 1 / 2 := by
      rw [Canon.turn, Complex.arg_conj, if_pos h]; field_simp
    rw [h1, h2, riseWindow_of_ge hw (by linarith)]
    norm_num
  · have h1 : Canon.turn (starRingEnd ℂ z) = -Canon.turn z := by
      rw [Canon.turn, Complex.arg_conj, if_neg h, neg_div, Canon.turn]
    rw [h1, riseWindow_neg]
    ring

/-- The level function of the conjugates is the opposite one. -/
theorem levelFun_conj (hd : P.IsLiftedPair φ ψ v V) (hw : 0 < w) (hw4 : w ≤ 1 / 4) (n : ℕ)
    (hx : x ∈ P.side) : levelFun w (fun x => n - v x) (starRingEnd ℂ ∘ φ) (starRingEnd ℂ ∘ ψ) x =
      n - levelFun w v φ ψ x := by
  simp only [levelFun, comp_apply, periodicTurn_conj hw hw4 (hd.isSheet_left.norm_eq_one x hx),
    periodicTurn_conj hw hw4 (hd.isSheet_right.norm_eq_one x hx)]
  ring

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem layerMap_conj {U' : N → ℝ} {n : ℝ} (hw : 0 < w) (hw4 : w ≤ 1 / 4) (hx : ‖φ x‖ = 1)
    (hU : U' x = n - U x) :
    layerMap w c (starRingEnd ℂ ∘ φ) U' x =
      starRingEnd ℂ (layerMap w (fun t => 1 - c (n - t)) φ U x) := by
  rw [layerMap, layerMap, map_mul (starRingEnd ℂ), comp_apply, periodicTurn_conj hw hw4 hx, hU,
    ← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
  congr 3
  ring

variable [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]
  {δ : ℝ} {o : N → ℝ} {e : N × ℝ → N} {k l : ℕ} {ζ η : ℝ} {φ₀ ψ₀ : N → ℂ}

/-- **Necks of the lower end.** -/
theorem IsTightPair.exists_isLayerSheet_zero (oN : ManifoldOrientation (𝓡 3) N)
    (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V) (hP : P.IsTaut) (hs : P.sutures.Nonempty) :
    ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀, ∀ W : N → ℝ,
      W = (fun x => levelClip (k + l) (levelFun w v φ ψ x)) →
      (∀ x, P.IsParallelToFilled (levelMap W) x → x ∈ P.filledBand δ) →
      ∃ (σ : N → ℂ) (θ : N → ℝ), ContinuousOn θ P.side ∧
        (∀ x ∈ P.side, σ x = φ x * (Circle.exp (θ x) : ℂ)) ∧ IsLayerSheet P W (0 : ℤ) σ := by
  obtain ⟨w₁, hw₁, hw₁4, hof⟩ := h.exists_isLayerSheet_of
  obtain ⟨w₂, hw₂, -, hF⟩ := exists_homeomorph_endSheet h.isLiftedPair h.isTransversePair
    P.contMDiff_sign.continuous fun x hx => h.sign_ne_zero hx
  refine ⟨min w₁ w₂, lt_min hw₁ hw₂, fun w ⟨hw, hlt⟩ W hW hpar => ?_⟩
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hlt
  have hw4 : w ≤ 1 / 4 := h1.le.trans hw₁4
  replace hF := hF w ⟨hw, h2⟩
  have hend {x : N} (hx : 0 ≤ P.height x) (hxb : x ∉ P.crossBox φ ψ w) :=
    mem_endSheet_iff_of_notMem h.isLiftedPair hw le_rfl hw4 hx fun h' => hxb h'.1
  obtain ⟨U, hU⟩ : ∃ U, U = levelFun w v φ ψ := ⟨_, rfl⟩
  rw [← hU] at hW hF hend
  obtain ⟨F, hF⟩ := hF
  have hn : (1 : ℝ) ≤ (k + l : ℕ) := by exact_mod_cast Nat.add_pos_left h.isCountPair.left_pos l
  have hlayer : {y ∈ layer P W (0 : ℤ) | layerMap w endBend φ U y = 1} = endSheet P w φ U := by
    ext y
    have hW0 := (levelClip_mem_Icc (k + l) (U y)).1
    simp only [layer, endSheet, hW, Int.cast_zero, sub_zero, abs_of_nonneg hW0, mem_ofPred_eq,
      levelClip_le_iff (n := k + l) (t := U y) (s := 1 / 2) ⟨by norm_num, by linarith⟩, and_assoc]
  refine hof w ⟨hw, h1⟩ U W hU hW hpar 0 endBend contDiff_endBend (fun x hx hx1 hxb => ?_)
    fun x hx hx1 => ?_
  · have hmem : x ∈ endSheet P w φ U := hlayer ▸ ⟨hx, hx1⟩
    obtain ⟨h3, h4⟩ := (hend hx.1 hxb).1.1 hmem
    obtain ⟨h5, h6⟩ := (hend hx.1 hxb).2 h3 h4
    refine ⟨h3, deriv_endBend_of_le h5, ?_, .inl (lt_of_le_of_ne h4 h6)⟩
    simp only [hW, levelClip_of_nonpos _ (h5.trans (by norm_num))]
    norm_num
  · have hmem : x ∈ endSheet P w φ U := hlayer ▸ ⟨hx, hx1⟩
    rw [hlayer]
    have hWU (y : N) : W y = 1 / 2 ↔ U y = 1 / 2 := by
      have := levelClip_eq_half_iff (n := k + l) (t := U y) (i := 0)
      rw [Int.cast_zero, zero_add] at this
      rw [hW, this, and_iff_right]
      exact ⟨le_rfl, by exact_mod_cast hn⟩
    have hW0 (y : N) : 0 ≤ W y := hW ▸ (levelClip_mem_Icc (k + l) (U y)).1
    refine isNeck_of_homeomorph F (E := {y | P.height y = 0 ∨ |W y - (0 : ℤ)| = 1 / 2})
      (E' := {y | P.height y = 0 ∨ v y = 0}) (S := layerSutures P W 0)
      (S' := {y | P.height y = 0 ∧ (P.sign y = 0 ∨ v y = 0 ∧ P.sign y < 0)}) (fun y => ?_)
      (fun y => ?_) ⟨x, hmem⟩ (h.isNeck_below oN hP hs (F ⟨x, hmem⟩).2)
    · simp only [mem_ofPred_eq, Int.cast_zero, sub_zero, abs_of_nonneg (hW0 y), hWU, (hF y).1,
        (hF y).2.1]
    · obtain ⟨h3, h4, h5⟩ := hF y
      simp only [layerSutures, mem_ofPred_eq, h3, h4, Int.cast_zero, zero_add, hWU]
      refine and_congr_right fun h0 => ?_
      have h6 : ¬ W y.1 = 0 - 1 / 2 := fun h7 => by linarith [hW0 y.1]
      rw [← sign_eq_zero_iff, ← sign_eq_neg_one_iff, h5 h0, sign_eq_zero_iff, sign_eq_neg_one_iff]
      simp only [h6, false_and, false_or]

/-- **Necks of the upper end.** -/
theorem IsTightPair.exists_isLayerSheet_top (oN : ManifoldOrientation (𝓡 3) N)
    (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V) (hP : P.IsTaut) (hs : P.sutures.Nonempty) :
    ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀, ∀ W : N → ℝ,
      W = (fun x => levelClip (k + l) (levelFun w v φ ψ x)) →
      (∀ x, P.IsParallelToFilled (levelMap W) x → x ∈ P.filledBand δ) →
      ∃ (σ : N → ℂ) (θ : N → ℝ), ContinuousOn θ P.side ∧
        (∀ x ∈ P.side, σ x = φ x * (Circle.exp (θ x) : ℂ)) ∧ IsLayerSheet P W (k + l : ℤ) σ := by
  obtain ⟨n, hkl⟩ : ∃ n, n = k + l := ⟨_, rfl⟩
  have hd' := isLiftedPair_conj h.isLiftedPair n
  have hp' := (isTransversePair_conj (isTransversePair_conj h.isTransversePair).symm).symm
  obtain ⟨w₁, hw₁, hw₁4, hof⟩ := h.exists_isLayerSheet_of
  obtain ⟨w₂, hw₂, -, hF⟩ := exists_homeomorph_endSheet hd' hp' P.contMDiff_sign.continuous
    fun x hx => by
      rw [rim_conj_comp, rim_conj_comp] at hx
      exact h.sign_ne_zero hx
  refine ⟨min w₁ w₂, lt_min hw₁ hw₂, fun w ⟨hw, hlt⟩ W hW hpar => ?_⟩
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hlt
  have hw4 : w ≤ 1 / 4 := h1.le.trans hw₁4
  replace hF := hF w ⟨hw, h2⟩
  have hbox {x : N} (hxb : x ∈ P.crossBox (starRingEnd ℂ ∘ φ) (starRingEnd ℂ ∘ ψ) w) :
      x ∈ P.crossBox φ ψ w := by
    simpa only [crossBox, comp_apply, abs_turn_conj, mem_ofPred_eq] using hxb
  have hend {x : N} (hx : 0 ≤ P.height x) (hxb : x ∉ P.crossBox φ ψ w) :=
    mem_endSheet_iff_of_notMem hd' hw le_rfl hw4 hx fun h' => hxb (hbox h'.1)
  have hU' {x : N} (hx : x ∈ P.side) := levelFun_conj h.isLiftedPair hw hw4 n hx
  obtain ⟨U', hU'eq⟩ : ∃ U', U' = levelFun w (fun x => n - v x) (starRingEnd ℂ ∘ φ)
    (starRingEnd ℂ ∘ ψ) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = levelFun w v φ ψ := ⟨_, rfl⟩
  rw [← hU'eq] at hF hend hU'
  rw [← hU] at hW hU'
  replace hof := hof w ⟨hw, h1⟩ U W hU hW hpar (k + l)
  rw [← hkl] at hW
  obtain ⟨F, hF⟩ := hF
  have hn : (1 : ℝ) ≤ n := by
    exact_mod_cast hkl ▸ Nat.add_pos_left h.isCountPair.left_pos l
  have hni : ((k + l : ℤ) : ℝ) = n := by rw [hkl]; push_cast; rfl
  have hWn (y : N) : W y ≤ n := hW ▸ (levelClip_mem_Icc n (U y)).2
  have hWU (y : N) : n - 1 / 2 ≤ W y ↔ n - 1 / 2 ≤ U y := by
    rw [hW, le_levelClip_iff ⟨by linarith, by linarith⟩]
  have hlayer : {y ∈ layer P W (k + l : ℤ) | layerMap w (fun t => 1 - endBend (n - t)) φ U y = 1} =
      endSheet P w (starRingEnd ℂ ∘ φ) U' := by
    ext y
    refine ⟨fun ⟨⟨hy, h3⟩, h4⟩ => ?_, fun ⟨hy, h3, h4⟩ => ?_⟩
    · rw [hni, abs_le] at h3
      have h5 := (hWU y).1 (by linarith)
      refine ⟨hy, by rw [hU' hy]; linarith, ?_⟩
      rw [layerMap_conj hw hw4 (h.isLiftedPair.isSheet_left.norm_eq_one y hy) (hU' hy), h4, map_one]
    · rw [hU' hy] at h3
      have h5 := (hWU y).2 (by linarith)
      rw [layerMap_conj hw hw4 (h.isLiftedPair.isSheet_left.norm_eq_one y hy) (hU' hy)] at h4
      refine ⟨⟨hy, ?_⟩, by simpa using congrArg (starRingEnd ℂ) h4⟩
      rw [hni, abs_le]
      constructor <;> linarith [hWn y]
  refine hof (fun t => 1 - endBend (n - t))
    (contDiff_const.sub (contDiff_endBend.comp (contDiff_const.sub contDiff_id)))
    (fun x hx hx1 hxb => ?_) fun x hx hx1 => ?_
  · have hmem : x ∈ endSheet P w (starRingEnd ℂ ∘ φ) U' := hlayer ▸ ⟨hx, hx1⟩
    obtain ⟨h3, h4⟩ := (hend hx.1 hxb).1.1 hmem
    obtain ⟨h5, h6⟩ := (hend hx.1 hxb).2 h3 h4
    have hv0 : (n : ℝ) < v x := by
      have := lt_of_le_of_ne h4 h6
      linarith
    rw [hU' hx.1] at h5
    refine ⟨by simpa using congrArg (starRingEnd ℂ) h3, ?_, ?_,
      .inr (by rwa [hkl, Nat.cast_add] at hv0)⟩
    · have h7 := (hasDerivAt_endBend (n - U x)).differentiableAt.hasDerivAt
      rw [deriv_endBend_of_le h5] at h7
      simpa using ((h7.comp_const_sub (n : ℝ) (U x)).const_sub 1).deriv
    · simp only [hW, levelClip_of_le (show (n : ℝ) ≤ U x by linarith)]
      simp [hkl]
  · have hmem : x ∈ endSheet P w (starRingEnd ℂ ∘ φ) U' := hlayer ▸ ⟨hx, hx1⟩
    rw [hlayer]
    have hA : {x ∈ P.sheet (starRingEnd ℂ ∘ φ) | n - v x ≤ 0} = {x ∈ P.sheet φ | k + l ≤ v x} := by
      ext y
      rw [sheet_conj_comp, hkl]
      simp
    have hWeq (y : endSheet P w (starRingEnd ℂ ∘ φ) U') : v (F y) = k + l ↔ W y = n - 1 / 2 := by
      have h3 := (hF y).2.1
      rw [hU' y.2.1, sub_eq_zero] at h3
      rw [← Nat.cast_add, ← hkl, eq_comm, h3, hW, le_antisymm_iff (a := levelClip n _),
        levelClip_le_iff ⟨by linarith, by linarith⟩, le_levelClip_iff ⟨by linarith, by linarith⟩,
        ← le_antisymm_iff]
      constructor <;> intro h4 <;> linarith
    refine isNeck_of_homeomorph (F.trans (Homeomorph.setCongr hA))
      (E := {y | P.height y = 0 ∨ |W y - (k + l : ℤ)| = 1 / 2})
      (E' := {y | P.height y = 0 ∨ v y = k + l}) (S := layerSutures P W (k + l))
      (S' := {y | P.height y = 0 ∧ (P.sign y = 0 ∨ v y = k + l ∧ 0 < P.sign y)}) (fun y => ?_)
      (fun y => ?_) ⟨x, hmem⟩ (h.isNeck_above oN hP hs (Subtype.coe_prop _))
    · show P.height (F y) = 0 ∨ v (F y) = k + l ↔ _
      rw [(hF y).1, hWeq, mem_ofPred_eq, hni, abs_eq (by norm_num)]
      refine or_congr_right ⟨fun h3 => .inr (by linarith), fun h3 => ?_⟩
      rcases h3 with h3 | h3 <;> linarith [hWn y]
    · show P.height (F y) = 0 ∧ (P.sign (F y) = 0 ∨ v (F y) = k + l ∧ 0 < P.sign (F y)) ↔ _
      rw [(hF y).1, hWeq, layerSutures, mem_ofPred_eq, hni]
      refine and_congr_right fun h0 => ?_
      have h6 : ¬ W y.1 = n + 1 / 2 := fun h7 => by linarith [hWn y]
      rw [← sign_eq_zero_iff, ← sign_eq_one_iff, (hF y).2.2 h0, sign_eq_zero_iff, sign_eq_one_iff]
      simp only [h6, false_and, or_false]

/-- **Sheets of necks in all layers of a tight pair.** -/
theorem IsTightPair.exists_isLayerSheet (oN : ManifoldOrientation (𝓡 3) N)
    (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V) (hP : P.IsTaut) (hs : P.sutures.Nonempty) :
    ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀, ∀ W : N → ℝ,
      W = (fun x => levelClip (k + l) (levelFun w v φ ψ x)) →
      (∀ x, P.IsParallelToFilled (levelMap W) x → x ∈ P.filledBand δ) →
      ∀ i ∈ Icc (0 : ℤ) (k + l), ∃ (σ : N → ℂ) (θ : N → ℝ), ContinuousOn θ P.side ∧
        (∀ x ∈ P.side, σ x = φ x * (Circle.exp (θ x) : ℂ)) ∧ IsLayerSheet P W i σ := by
  obtain ⟨w₁, hw₁, h₁⟩ := h.exists_isLayerSheet_zero oN hP hs
  obtain ⟨w₂, hw₂, h₂⟩ := h.exists_isLayerSheet_top oN hP hs
  obtain ⟨w₃, hw₃, h₃⟩ := h.exists_isLayerSheet_inner
  refine ⟨min w₁ (min w₂ w₃), lt_min hw₁ (lt_min hw₂ hw₃), fun w ⟨hw, hlt⟩ W hW hpar i hi => ?_⟩
  simp only [lt_min_iff] at hlt
  rcases hi.1.eq_or_lt with rfl | h0
  · exact h₁ w ⟨hw, hlt.1⟩ W hW hpar
  rcases hi.2.eq_or_lt with rfl | h1
  exacts [h₂ w ⟨hw, hlt.2.1⟩ W hW hpar, h₃ w ⟨hw, hlt.2.2⟩ W hW hpar i ⟨h0, h1⟩]

end FurtherTheorems.ZeroSurgery

end
