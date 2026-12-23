/-
Where the side balls lie on the tube of the model, and the homotopy of its field.
-/
import Canon.Lemmas.Lasagna.SupportedIsotopy
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.ModelTube
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.SideBall

/-!
# The regions of the model

Outside the ball around the waist the tube lies in the interiors of the side balls, but for its
flat part `‖w‖² ≥ 3/10`, which is that of the two discs.  Along the family of fields the value of
the tube is constant.

## Main results

* `Lasagna.TwistModel.mem_sideBall_interior`: the curved part is inside the side balls.
* `Lasagna.TwistModel.mem_tubeWindow_iff_flat`: the flat part of the tube is that of the discs.
* `Lasagna.TwistModel.of_evaluate_tubeDiagram_eq`: the value does not depend on the field.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna.TwistModel

universe v w

open LevelSheet

/-- A point over the disc of the side, close enough to it, is inside the ball of the side. -/
theorem mem_image_sideBall {β : Bool} {c : ℂ} (hc : c ≠ 0) {w δ : ℂ}
    (h : 10 / 3 * ‖w‖ ^ 2 + 400 / 49 * ‖δ‖ ^ 2 < 1) (h' : δ = 0 ∨ ‖w‖ ^ 2 ≤ 27 / 100) :
    modelCoord (w, (sideHeight β : ℂ) + δ) ∈ (sideBall β c hc).toFun '' Metric.ball 0 1 := by
  set z := spin (sideSign β) (sideRadius⁻¹ • w) with hz
  set ν := spin (sideSign β) ((sideDirection c)⁻¹ * ((20 / 7 : ℝ) • δ)) with hν
  have hd : sideDirection c ≠ 0 := fun e => by simpa [e] using norm_sideDirection hc
  have hzn : ‖z‖ ^ 2 = 10 / 3 * ‖w‖ ^ 2 := by
    rw [hz, norm_spin (sideSign_cases β), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
      sideRadius_sq]
    norm_num
  have hνn : ‖ν‖ ^ 2 = 400 / 49 * ‖δ‖ ^ 2 := by
    rw [hν, norm_spin (sideSign_cases β), norm_mul, norm_inv, norm_sideDirection hc, inv_one,
      one_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    norm_num
  refine ⟨flatJoin (z, ν), mem_ball_zero_iff.2 ?_, ?_⟩
  · have := norm_sq_flatSplit (flatJoin (z, ν))
    rw [flatSplit_flatJoin] at this
    nlinarith [norm_nonneg (flatJoin (z, ν))]
  have hk : normalStretch (sideGrowth (sideExponent c) (‖z‖ ^ 2)) ν = ν := by
    rcases h' with e | e
    · simp [hν, e, normalStretch]
    · rw [sideGrowth, rise_eq_zero (by norm_num) (by rw [hzn]; linarith), mul_zero, Real.exp_zero]
      simp [normalStretch]
  show sideMap β _ _ _ = _
  rw [sideMap, flatSplit_flatJoin, hk, hz, hν, spin_spin (sideSign_cases β),
    spin_spin (sideSign_cases β), mul_inv_cancel_left₀ hd, smul_smul, smul_smul,
    mul_inv_cancel₀ sideRadius_pos.ne', show (7 / 20 : ℝ) * (20 / 7) = 1 by norm_num, one_smul,
    one_smul]

/-- **The curved part of the tube outside the ball around the waist is inside the side balls.** -/
theorem mem_sideBall_interior {c : Bool → ℂ} (hc : ∀ b, c b ≠ 0) {q : Slice}
    (h : modelFn tubeProfile 1 q = 0)
    (hn : FoldModel.waistRadius / 4 ≤ ‖modelCoord (lift q)‖) (hu : ‖q.1‖ ^ 2 < 3 / 10) :
    q.2 ≠ 0 ∧ modelCoord (lift q) ∈
      (sideBall (decide (0 < q.2)) (c (decide (0 < q.2))) (hc (decide (0 < q.2)))).toFun '' Metric.ball 0 1 := by
  obtain ⟨w1, w2⟩ := FoldModel.waistRadius_bounds
  set t := 1 - 4 * ‖q.1‖ ^ 2 with ht
  set X := |4 * q.2| with hX
  have hX0 : 0 ≤ X := abs_nonneg _
  have hf : capFun t = 1 - tubeProfile (4 * q.2) := by
    rw [modelFn, ← ht] at h
    linarith
  have hcap : capFun t ≤ max t 0 := by
    rcases le_or_gt t 0 with e | e
    · rw [capFun, rise_eq_zero (by norm_num) e, mul_zero]; exact le_max_right _ _
    · exact (mul_le_of_le_one_right e.le rise_mem_Icc.2).trans (le_max_left _ _)
  -- beyond the waist the profile is straight
  have hX1 : 29 / 50 < X := by
    by_contra hle
    rw [not_lt] at hle
    have hr := FoldProfile.radius_le (x := 4 * q.2) (by linarith)
    have hr0 := FoldProfile.radius_pos (4 * q.2)
    have hR : tubeProfile (4 * q.2) ≤ 1 / 100 := by unfold tubeProfile; nlinarith
    have ht1 : 99 / 100 ≤ t := by
      rcases max_cases t 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith
    have ht2 : capFun t = t := by rw [capFun, rise_eq_one (by norm_num) (by linarith), mul_one]
    have hn2 : ‖modelCoord (lift q)‖ ^ 2 = ‖q.1‖ ^ 2 + q.2 ^ 2 := by
      rw [norm_sq_modelCoord, lift_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsq : (FoldModel.waistRadius / 4) ^ 2 ≤ ‖modelCoord (lift q)‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith) hn 2
    have hX2 : X ^ 2 = 16 * q.2 ^ 2 := by rw [hX, sq_abs]; ring
    have hw : (63 / 100) ^ 2 ≤ FoldModel.waistRadius ^ 2 := pow_le_pow_left₀ (by norm_num) w1.le 2
    nlinarith [mul_le_mul hle hle hX0 (by norm_num : (0 : ℝ) ≤ 29 / 50)]
  have hq0 : q.2 ≠ 0 := fun e => by simp [hX, e] at hX1; linarith
  refine ⟨hq0, ?_⟩
  have hX2 : X ≤ 3 / 2 := by
    have := sq_height_le h
    nlinarith [sq_abs (4 * q.2)]
  set β := decide (0 < q.2) with hβ
  -- the height over the disc
  set s := (3 / 2 - X) / 4 with hs
  have hδ : ‖((q.2 : ℂ) - (sideHeight β : ℂ))‖ = s := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hq0 with e | e
    · have hb : β = false := by simp [hβ, e.not_gt]
      rw [hb, hs, hX, abs_of_nonpos (by linarith : 4 * q.2 ≤ 0)]
      simp only [sideHeight, Bool.false_eq_true, if_false]
      have hX' : X = -(4 * q.2) := abs_of_nonpos (by linarith)
      rw [abs_of_nonneg (by linarith)]
      ring
    · have hb : β = true := by simp [hβ, e]
      rw [hb, hs, hX, abs_of_pos (by linarith : 0 < 4 * q.2)]
      simp only [sideHeight, if_true]
      have hX' : X = 4 * q.2 := abs_of_pos (by linarith)
      rw [abs_of_nonpos (by linarith)]
      ring
  have e : modelCoord (lift q) =
      modelCoord (q.1, (sideHeight β : ℂ) + ((q.2 : ℂ) - (sideHeight β : ℂ))) := by
    rw [add_sub_cancel, lift_apply]
  rw [e]
  have hR : tubeProfile (4 * q.2) = (1 - 4 * s) ^ 2 := by
    rw [isNeckProfile_tubeProfile.straight _ hX1.le, ← hX, hs]
    ring
  rcases le_or_gt (27 / 100) (‖q.1‖ ^ 2) with hu' | hu'
  · -- flat
    have hs0 : s = 0 := by
      have h0 : capFun t = 0 := by rw [capFun, rise_eq_zero (by norm_num) (by linarith), mul_zero]
      have h1 : (1 - 4 * s) ^ 2 = 1 := by rw [← hR]; linarith
      have : 4 * s * (2 - 4 * s) = 0 := by linear_combination -h1
      rcases mul_eq_zero.1 this with e | e
      · linarith
      · linarith
    have h0 : ((q.2 : ℂ) - (sideHeight β : ℂ)) = 0 := norm_eq_zero.1 (hδ.trans hs0)
    exact mem_image_sideBall _ (by rw [h0, norm_zero]; linarith) (Or.inl h0)
  refine mem_image_sideBall _ ?_ (Or.inr hu'.le)
  rw [hδ]
  rcases eq_or_lt_of_le (show 0 ≤ s by linarith) with e0 | e0
  · rw [← e0]; linarith
  have hpos : 0 < capFun t := by rw [hf, hR]; nlinarith
  have htp : 0 < t := by
    by_contra hle
    rw [capFun, rise_eq_zero (by norm_num) (not_lt.1 hle), mul_zero] at hpos
    linarith
  have h4 : 4 * ‖q.1‖ ^ 2 ≤ (1 - 4 * s) ^ 2 := by
    rw [max_eq_left htp.le, hf, hR, ht] at hcap
    linarith
  nlinarith [mul_nonneg e0.le (show (0 : ℝ) ≤ 23 / 100 - s by linarith)]

/-- The flat part of the tube is that of the discs. -/
theorem mem_tubeWindow_iff_flat {q : Slice} (hu : 3 / 10 ≤ ‖q.1‖ ^ 2) :
    q ∈ modelWindow tubeProfile 1 ↔ q ∈ modelWindow capProfile 0 := by
  simp only [modelWindow, mem_ofPred_eq, modelFn_of_quarter_le _ _ (show 1 / 4 ≤ ‖q.1‖ ^ 2 by linarith)]
  refine and_congr_left fun _ => ?_
  rw [sub_eq_zero, sub_eq_zero, eq_comm, eq_comm (a := (1 : ℝ))]
  constructor <;> intro h
  · refine isNeckProfile_capProfile.eq_one ?_
    rcases isNeckProfile_tubeProfile.height_cases h with e | e <;> rw [e] <;> norm_num
  · refine isNeckProfile_tubeProfile.eq_one ?_
    rcases isNeckProfile_capProfile.height_cases h with e | e <;> rw [e] <;> norm_num

/-- The points of the discs of the model. -/
theorem mem_capWindow_iff {q : Slice} :
    q ∈ modelWindow capProfile 0 ↔
      (q.2 = 3 / 8 ∨ q.2 = -(3 / 8)) ∧ ‖q.1‖ ^ 2 ≤ 55 / 64 := by
  rw [modelWindow_eq]
  simp only [mem_ofPred_eq, modelFn, modelBound, zero_mul, sub_zero, sub_eq_zero, sub_nonneg]
  constructor
  · rintro ⟨h, hb⟩
    have hx := isNeckProfile_capProfile.height_cases h.symm
    refine ⟨hx, ?_⟩
    rcases hx with e | e <;> rw [e] at hb <;> linarith
  · rintro ⟨hx, hu⟩
    refine ⟨(isNeckProfile_capProfile.eq_one ?_).symm, ?_⟩
    · rcases hx with e | e <;> rw [e] <;> norm_num
    · rcases hx with e | e <;> rw [e] <;> linarith

/-- **The value of the tube does not depend on the field of the family.** -/
theorem of_evaluate_tubeDiagram_eq {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    {θ : Bool → ℝ} {c : Bool → ℂ} (hθ : HasSideAngles θ c) (hc : ∀ b, c b ≠ 0)
    {W W' : Diagram (fun e : Empty => (e.elim : SphereLink)) (outerLink c hc)}
    (hWc : W.surface.carrier = modelSheet tubeProfile 1)
    (hWf : W.surface.frames = modelFrames tubeProfile 1)
    (hWn : W.surface.normal = (fun q => (⟨modelCoord (lift q),
      modelCoord (waistField θ c 0 0 q)⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) '' modelWindow tubeProfile 1)
    (hW'c : W'.surface.carrier = modelSheet tubeProfile 1)
    (hW'f : W'.surface.frames = modelFrames tubeProfile 1)
    (hW'n : W'.surface.normal = (fun q => (⟨modelCoord (lift q),
      modelCoord (waistField θ c 1 1 q)⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) '' modelWindow tubeProfile 1) :
    DirectSum.of (fun p => A.space (outerLink c hc) p) (W.surface.degree N fun e : Empty => e.elim)
        (A.evaluate W (fun e : Empty => e.elim) fun e => e.elim) =
      DirectSum.of (fun p => A.space (outerLink c hc) p)
        (W'.surface.degree N fun e : Empty => e.elim)
        (A.evaluate W' (fun e : Empty => e.elim) fun e => e.elim) := by
  -- one step along a segment of parameters
  have step : ∀ (σ : ℝ → ℝ × ℝ), Continuous σ → (∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ waistRange) →
      ∀ D D' : Diagram (fun e : Empty => (e.elim : SphereLink)) (outerLink c hc),
      D.surface.carrier = modelSheet tubeProfile 1 → D.surface.frames = modelFrames tubeProfile 1 →
      D.surface.normal = (fun q => (⟨modelCoord (lift q),
        modelCoord (waistField θ c (σ 0).1 (σ 0).2 q)⟩ :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) '' modelWindow tubeProfile 1 →
      D'.surface.carrier = modelSheet tubeProfile 1 →
      D'.surface.frames = modelFrames tubeProfile 1 →
      D'.surface.normal = (fun q => (⟨modelCoord (lift q),
        modelCoord (waistField θ c (σ 1).1 (σ 1).2 q)⟩ :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) '' modelWindow tubeProfile 1 →
      DirectSum.of (fun p => A.space (outerLink c hc) p)
          (D'.surface.degree N fun e : Empty => e.elim)
          (A.evaluate D' (fun e : Empty => e.elim) fun e => e.elim) =
        DirectSum.of (fun p => A.space (outerLink c hc) p)
          (D.surface.degree N fun e : Empty => e.elim)
          (A.evaluate D (fun e : Empty => e.elim) fun e => e.elim) := by
    intro σ hσ hmem D D' hDc hDf hDn hD'c hD'f hD'n
    refine A.evaluate_isotopic' D D' ?_ _ _
    let V : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun t x =>
      modelCoord (waistField θ c (σ t).1 (σ t).2 (proj (modelInv x)))
    have hV : ∀ t q, V t (modelCoord (lift q)) = modelCoord (waistField θ c (σ t).1 (σ t).2 q) :=
      fun t q => by simp only [V, modelInv_modelCoord, proj_lift]
    have hn : ∀ t, (fun q => (⟨modelCoord (lift q), modelCoord (waistField θ c (σ t).1 (σ t).2 q)⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) '' modelWindow tubeProfile 1 =
        (fun x => (⟨x, V t x⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) ''
          modelSheet tubeProfile 1 := fun t => by
      rw [modelSheet, image_image, image_image]
      exact image_congr fun q _ => by rw [hV]
    refine Diagram.isIsotopicRel_of_fields D D' (fun e => e.elim) (hDc.trans hD'c.symm)
      (hDf.trans hD'f.symm) V ?_ (by rw [hDn, hn, hDc]) (by rw [hD'n, hn, hD'c]) ?_ ?_
    · exact (modelCoord.continuous.comp ((contDiff_waistField θ c).continuous.comp
        (f := fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
          ((σ p.1).1, (σ p.1).2, proj (modelInv p.2)))
        ((hσ.comp continuous_fst).fst.prodMk ((hσ.comp continuous_fst).snd.prodMk
          (proj.continuous.comp (modelInv.continuous.comp continuous_snd)))))).continuousOn
    · intro t ht p hp hspan
      rw [hDf] at hp
      obtain ⟨_, ⟨q, a, b, hq, hq0, ha, hb, -, rfl⟩, rfl⟩ := hp
      simp only [Prod.map_apply, liftVec, tangentMap_modelCoord] at hspan
      obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 hspan
      simp only [tangentMap] at hxy
      have hxy' : x • modelCoord (lift a) + y • modelCoord (lift b) =
          V t (modelCoord (lift q)) := by
        rw [← hxy, mfderiv_eq_fderiv, modelCoord.fderiv]
        rfl
      clear hxy
      rename' hxy' => hxy
      rw [hV] at hxy
      simp only [← map_smul, ← map_add] at hxy
      have he := LeftInverse.injective modelInv_modelCoord hxy
      refine code_waistField hθ (hmem t ht) hq0 ?_
      rw [← he, code_apply, proj_lift, height_lift, map_add,
        map_smul, map_smul, ha, hb]
      simp
      rfl
    · intro t _ x hx
      rw [D.boundary_eq', iUnion_of_empty, union_empty, ← D.crosses_standard'.1, hDc] at hx
      obtain ⟨⟨_, ⟨q, hq, rfl⟩, rfl⟩, hx⟩ := hx
      rw [show range Ball.standard.sphereMap = sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 from
        Subtype.range_coe, mem_sphere_zero_iff_norm] at hx
      have hb : modelBound q = 0 := by
        rw [modelBound, sub_eq_zero, ← one_pow 2, ← hx, norm_sq_modelCoord, lift_apply,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
      obtain ⟨hu, -⟩ := edge_flat hq.1 hb
      simp only [V, modelInv_modelCoord, proj_lift]
      rw [waistField_of_ge _ _ (by linarith), waistField_of_ge _ _ (by linarith)]
  obtain ⟨M, hMc, -, hMf, hMn⟩ :=
    exists_tubeDiagram hθ hc (s := (1, 0)) ⟨by norm_num, by norm_num, Or.inl rfl⟩
  rw [← step (fun t => (t, 0)) (continuous_id.prodMk continuous_const)
      (fun t ht => ⟨ht, by norm_num, Or.inl rfl⟩) W M hWc hWf hWn hMc hMf hMn,
    ← step (fun t => (1, t)) (continuous_const.prodMk continuous_id)
      (fun t ht => ⟨by norm_num, ht, Or.inr rfl⟩) M W' hMc hMf hMn hW'c hW'f hW'n]

end Lasagna.TwistModel

end
