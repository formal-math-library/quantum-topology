/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PluggedClass
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionRays
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsContext
import Canon.Lemmas.FurtherTheorems.SLnInjective.ReversalBraids
import Canon.Lemmas.FurtherTheorems.SLnInjective.ReversalShear
import Canon.Lemmas.FurtherTheorems.SLnInjective.TanglePictures

/-!
# Braids of two strands with one strand closed

The two positive braids of two upward strands are put beside a downward strand and are closed by
any framed tangles below and above, so that the ends are those of one upward strand. The results
are framed tangles which agree outside a ball, and at some level there is nothing outside this ball
but a downward strand.

## Main results

* `FurtherTheorems.SLnInjective.exists_closed_braids`: the framed tangles.
-/

open scoped ContDiff Topology
open Set Skein TangleB CategoryTheory MonoidalCategory Real Filter

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- Near the middle level, the points of the braid of disjoint strands are in the ball. -/
theorem IsStrandFamily.mem_middleBall {m : ℕ} {y h θ : Fin m → ℝ → ℝ} (H : IsStrandFamily y h θ)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ H.braid.carrier) (hz : |8 * q.2.2 - 4| ≤ 3) :
    boxCoord q ∈ middleBall '' standardBall := by
  have ho : H.braid.orientedCarrier = _ := H.isGraphBraid.orientedCarrier_tangle fun _ => false
  rw [← TangleB.image_fst_orientedCarrier, ho] at hq
  obtain ⟨q, hq, rfl⟩ := hq
  obtain ⟨l, z, -, κ, -, rfl⟩ := mem_iUnion.1 hq
  refine ⟨_, fun r => ?_, (boxCoord_strandCurve (y l) (h l) z).symm⟩
  have h1 := H.bound l (8 * z - 4)
  fin_cases r
  · exact hz
  · exact h1.1.trans (by norm_num)
  · exact h1.2.trans (by norm_num)

/-- **Braids of two upward strands beside a downward strand, closed below and above.**  They can be
drawn in the box of one upward strand, so that they agree outside a ball, in which they are the
braids, and have nothing outside it but the downward strand near the level `c`. -/
theorem exists_closed_braids
    {t : Equiv.Perm (Fin 2) → (FT.of [false, false] ⟶ FT.of [false, false])}
    (ht : ∀ σ, FT.IsMember (t σ) (isStrandFamily_permBraid σ).braid)
    (f : FT.of [false] ⟶ FT.of [true] ⊗ FT.of [false, false])
    (g : FT.of [true] ⊗ FT.of [false, false] ⟶ FT.of [false]) :
    ∃ (N M : Equiv.Perm (Fin 2) → ℕ) (T : ∀ σ, FramedTangleB (N σ) (M σ)) (ψ : Space → Space)
      (c η : ℝ), 0 < η ∧ η < c ∧ c + η < 1 ∧ ShowsPictures ψ T WebPicture.braid ∧
      (∀ σ, IsPlain (T σ)) ∧ (∀ σ, SameEnds (FramedTangleB.strands [false]) (T σ)) ∧
      (∀ σ, FT.IsMember (f ≫ FT.of [true] ◁ t σ ≫ g) (T σ)) ∧
      (∀ p ∈ standardBall, |ψ p 0 - c| < η → |p 0| < 1 / 2 ∧ ψ p 1 < -1 / 2) ∧
      ∀ σ x, |x.1 0 - c| < η → x.1 ∉ ψ '' standardBall →
        (x ∈ tanglePicture (T σ) ↔
          x ∈ upRay !₂[x.1 0, -1 / 2, 0] (-EuclideanSpace.single 0 1)) := by
  -- the braids
  have hS0 : smoothTransition ((-1 + 1) / 2) = 0 :=
    smoothTransition.zero_of_nonpos (by norm_num)
  have hS1 : smoothTransition ((1 + 1) / 2) = 1 := smoothTransition.one_of_one_le (by norm_num)
  have hC : ShowsPictures middleBall (fun σ => (isStrandFamily_permBraid (n := 2) σ).braid)
      WebPicture.braid := by
    have h' := showsPictures_strands (fun σ => isStrandFamily_permBraid (n := 2) σ) ?_ ?_
    · convert h' using 1
      exact funext fun σ => braid_eq_iUnion σ
    · rintro σ τ _ ⟨k, rfl⟩
      exact ⟨k, by simp only [hS0, mul_zero]⟩
    · rintro σ τ _ ⟨k, rfl⟩
      refine ⟨Fin.rev (τ.symm (σ (Fin.rev k))), ?_⟩
      simp only [hS1, mul_one, add_sub_cancel, Fin.rev_rev, Equiv.apply_symm_apply]
  have hCp (σ : Equiv.Perm (Fin 2)) : IsPlain (isStrandFamily_permBraid σ).braid :=
    (isStrandFamily_permBraid σ).isPlain
  obtain ⟨N, M, U, u, A, B, hU, hpU, hsU, hA, hB, hb, hu1, hu2, hu3, hUw, hslab⟩ :=
    exists_placed_slab (C := fun σ => (isStrandFamily_permBraid σ).braid) (p := [true]) ht
      (fun _ => rfl) hCp (hC.sameEnds (fun _ => rfl) fun _ => rfl) f g
  -- the box
  obtain ⟨H, hH⟩ : ∃ H, ∀ σ, (U σ).height = H := ⟨(U 1).height, fun σ => (hsU σ 1).height⟩
  have hH0 : 0 < H := hH 1 ▸ (U 1).height_pos
  have hw1 (b : Bool) : (FramedTangleB.strands [b]).width = 1 := by
    simp [FramedTangleB.strands, TangleB.strands]
  have hu1' : u.1 = 1 := hu1.trans (hw1 true)
  have hUw' (σ : Equiv.Perm (Fin 2)) : (U σ).width = 2 := by
    rw [(hUw σ).1, hu1']
    show (1 : ℝ) + 1 = 2
    norm_num
  have huH : u.2.2 + 1 < H := hH 1 ▸ (hUw 1).2
  obtain ⟨k, hk, hk0, hkm⟩ := exists_isIncrDiffeo_map_eq [1 / 2, 2] [1 / 2, 1] 0 rfl
    (by norm_num) (by norm_num)
  replace hk0 : k 0 = 0 := hk0 0 le_rfl
  obtain ⟨hk1, hk2⟩ : k (1 / 2) = 1 / 2 ∧ k 2 = 1 := by simpa using hkm
  have hg : IsIncrDiffeo fun z => 1 / H * z :=
    FramedTangleB.isIncrDiffeo_const_mul (one_div_pos.2 hH0)
  have hg0 : 1 / H * 0 = 0 := mul_zero _
  let V (σ : Equiv.Perm (Fin 2)) := (U σ).rescale k _ hk hg hk0 hg0
  have hVm (σ : Equiv.Perm (Fin 2)) : FT.IsMember (f ≫ FT.of [true] ◁ t σ ≫ g) (V σ) :=
    FramedHom.IsClassOf.of_freeEndIsotopic (hU σ)
      (FramedTangleB.isRescaling_rescale _ hk hg hk0 hg0).isotopic.freeEndIsotopic
  have hVv (σ : Equiv.Perm (Fin 2)) : (V σ).toTangleB.HasVerticalEnds :=
    (hpU σ).vertical.rescale hk hg hk0 hg0
  have hVw (σ : Equiv.Perm (Fin 2)) : (V σ).width = 1 := (congrArg k (hUw' σ)).trans hk2
  have hVh (σ : Equiv.Perm (Fin 2)) : (V σ).height = 1 :=
    (congrArg (1 / H * ·) (hH σ)).trans (one_div_mul_cancel hH0.ne')
  -- the shear
  obtain ⟨χ, hχ, hmid, hχT⟩ := exists_xShear_sameEnds (lo := u.2.2 / H) (hi := (u.2.2 + 1) / H)
    hVv (fun σ τ => (hsU σ τ).rescale hk hg hk0 hg0) (fun σ => (hVm σ).1)
    (TangleB.strands_hasVerticalEnds [false]) (FramedTangleB.strands_hasEnds [false])
    (fun σ => (hVw σ).trans (hw1 false).symm) hVh (div_pos hu3 hH0)
    (div_le_div_of_nonneg_right (by linarith) hH0.le) ((div_lt_one hH0).2 huH)
  have hχ' (σ : Equiv.Perm (Fin 2)) : IsXShear χ (V σ).width := by
    rw [hVw, ← hw1 false]
    exact hχ
  have hVb (σ : Equiv.Perm (Fin 2)) : ((V σ).xShear χ (hχ' σ)).HasBlackboardEnds :=
    ((hpU σ).blackboard.rescale hk hg hk0 hg0).xShear _
  choose T hT hTs hTv hTb _ using fun σ =>
    FramedTangleB.exists_isReparam_hasStraightEnds _ (hχT σ (hχ' σ)).1 (hVb σ)
  have hTc (σ : Equiv.Perm (Fin 2)) :
      (T σ).orientedCarrier = ((V σ).xShear χ (hχ' σ)).orientedCarrier :=
    (hT σ).toTangleB.orientedCarrier_eq
  have hTf (σ : Equiv.Perm (Fin 2)) : (T σ).framing = ((V σ).xShear χ (hχ' σ)).framing :=
    (hT σ).framing_eq.symm
  have hTw (σ : Equiv.Perm (Fin 2)) : (T σ).width = ((V σ).xShear χ (hχ' σ)).width :=
    (hT σ).toTangleB.width_eq.symm
  have hTh (σ : Equiv.Perm (Fin 2)) : (T σ).height = ((V σ).xShear χ (hχ' σ)).height :=
    (hT σ).toTangleB.height_eq.symm
  -- the pictures
  have hd (z v : ℝ × ℝ × ℝ) : fderiv ℝ (fun z : ℝ × ℝ × ℝ => z + u) z v = v := by
    rw [fderiv_add_const, fderiv_fun_id]
    rfl
  have h₁ := hC.push (X := fun z => z + u) (A := A) (B := B)
    (contDiff_id.add contDiff_const) (add_left_injective u)
    (preserves_boxMap (differentiable_id.add_const u) fun z =>
      ⟨1, 0, 1, one_pos, one_pos, fun v => by rw [hd]; simp⟩)
    (fun i => (hA i).trans (congrArg (A ∪ ·) (image_congr fun q _ => by rw [pushed, hd])))
    (fun i => (hB i).trans (congrArg (B ∪ ·) (image_congr fun q _ => by rw [pushed, hd]))) hb
  have h₂ := ((h₁.rescale hk hg hk0 hg0).xShear hχ' hχ).congr hTw hTh hTc hTf
  -- the levels
  have hψ (p : Space) : (boxMap (xShearMap χ) ∘ boxMap (fun q => (k q.1, q.2.1, 1 / H * q.2.2)) ∘
      boxMap (fun z => z + u) ∘ middleBall) p = boxCoord (xShearMap χ (k (1 / 2 - p 1 / 8 + u.1),
        -p 2 / 8 + u.2.1, 1 / H * (1 / 2 + p 0 / 8 + u.2.2))) := by
    simp only [Function.comp_apply, ← boxCoord_eq_middleBall, boxMap_boxCoord]
    rfl
  have hc (z : ℝ) (hz : |z - (u.2.2 + 1 / 2) / H| < 1 / (16 * H)) :
      |H * z - (u.2.2 + 1 / 2)| < 1 / 16 := by
    have e : H * z - (u.2.2 + 1 / 2) = H * (z - (u.2.2 + 1 / 2) / H) := by
      field_simp
    rw [e, abs_mul, abs_of_pos hH0]
    have := mul_lt_mul_of_pos_left hz hH0
    rwa [show H * (1 / (16 * H)) = 1 / 16 by field_simp] at this
  have hlo (p : ℝ × ℝ × ℝ) (hp : |p.2.2 - (u.2.2 + 1 / 2) / H| < 1 / (16 * H)) :
      p.2.2 ∈ Ioo (u.2.2 / H) ((u.2.2 + 1) / H) ∧ u.2.2 < H * p.2.2 ∧ H * p.2.2 < u.2.2 + 1 := by
    have h3 := abs_lt.1 (hc _ hp)
    refine ⟨⟨(div_lt_iff₀ hH0).2 ?_, (lt_div_iff₀ hH0).2 ?_⟩, ?_, ?_⟩ <;> linarith
  refine ⟨N, M, T, _, (u.2.2 + 1 / 2) / H, 1 / (16 * H), by positivity, ?_, ?_, h₂,
    fun σ => ⟨hTs σ, hTv σ, hTb σ⟩, fun σ => ?_, fun σ => ?_, fun p hp hp' => ?_,
    fun σ x hx hx' => ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) hH0]
    nlinarith
  · rw [div_add_div _ _ hH0.ne' (by positivity), div_lt_one (by positivity)]
    nlinarith
  · have h3 := (hχT σ (hχ' σ)).2
    exact ⟨h3.width.trans (hTw σ).symm, h3.height.trans (hTh σ).symm,
      fun x v => by rw [hTc]; exact h3.bot x v, fun x v => by rw [hTc, hTh]; exact h3.top x v⟩
  · exact FramedHom.IsClassOf.of_freeEndIsotopic (hVm σ)
      ((FramedTangleB.freeEndIsotopic_xShear _ (hχ' σ)).trans
        (hT σ).fixedEndIsotopic.isotopic.freeEndIsotopic)
  · rw [hψ] at hp' ⊢
    have h3 := hc _ hp'
    rw [boxCoord_apply] at h3
    simp only [xShearMap, Matrix.cons_val_zero] at h3
    rw [← mul_assoc, mul_one_div_cancel hH0.ne', one_mul, abs_lt] at h3
    refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
    obtain ⟨h4, -⟩ := hlo (k (1 / 2 - p 1 / 8 + u.1), -p 2 / 8 + u.2.1,
      1 / H * (1 / 2 + p 0 / 8 + u.2.2)) hp'
    have h5 : k (1 / 2) < k (1 / 2 - p 1 / 8 + u.1) :=
      hk.strictMono (by linarith [(abs_le.1 (hp 1)).2])
    show -χ (_, _) < -1 / 2
    rw [hmid _ _ ⟨h4.1.le, h4.2.le⟩]
    linarith
  -- the closing strand
  have hcar (p v : ℝ × ℝ × ℝ) (hp : |p.2.2 - (u.2.2 + 1 / 2) / H| < 1 / (16 * H))
      (hp' : boxCoord p ∉ (boxMap (xShearMap χ) ∘ boxMap (fun q => (k q.1, q.2.1, 1 / H * q.2.2)) ∘
        boxMap (fun z => z + u) ∘ middleBall) '' standardBall) :
      ((p, v) ∈ (T σ).orientedCarrier ↔
        p.1 = 1 / 2 ∧ p.2.1 = 0 ∧ v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 < 0) ∧
      ((p, v) ∈ (T σ).framing ↔ p.1 = 1 / 2 ∧ p.2.1 = 0 ∧ v = (0, -1, 0)) := by
    obtain ⟨h3, h4, h5⟩ := hlo p hp
    have h6 := mem_xShear_iff (hχ' σ) hmid (q := (p, v)) h3
    have h7 : (V σ).orientedCarrier = _ := orientedCarrier_rescale (U σ).toTangleB hk hg hk0 hg0
    have h8 : (V σ).framing = _ := FramedTangleB.framing_rescale (U σ) hk hg hk0 hg0
    rw [hTc, hTf, h6.1, h6.2, h7, h8, hA, hB]
    -- the points of the braid are in the ball
    have hout (q : ℝ × ℝ × ℝ) (hq : q ∈ (isStrandFamily_permBraid σ).braid.carrier)
        (e : (k (q + u).1, (q + u).2.1, 1 / H * (q + u).2.2) = p) : False := by
      have e3 : 1 / H * (q.2.2 + u.2.2) = p.2.2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e
      have e4 : H * p.2.2 = q.2.2 + u.2.2 := by
        rw [← e3, ← mul_assoc, mul_one_div_cancel hH0.ne', one_mul]
      have h9 := abs_lt.1 (hc _ hp)
      rw [e4] at h9
      obtain ⟨s, hsB, hs⟩ := (isStrandFamily_permBraid σ).mem_middleBall hq
        (abs_le.2 ⟨by linarith, by linarith⟩)
      refine hp' ⟨s, hsB, ?_⟩
      simp only [Function.comp_apply, hs, boxMap_boxCoord]
      rw [e]
      exact congrArg boxCoord (Prod.ext (hmid _ _ ⟨h3.1.le, h3.2.le⟩) rfl)
    have hA' (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) (hq : 1 / H * q.1.2.2 = p.2.2) :=
      hslab q (by rwa [← hq, ← mul_assoc, mul_one_div_cancel hH0.ne', one_mul] at h4)
        (by rwa [← hq, ← mul_assoc, mul_one_div_cancel hH0.ne', one_mul] at h5)
    have hgd (z : ℝ) : 0 < deriv (fun z => 1 / H * z) z := hg.deriv_pos z
    constructor
    · constructor
      · rintro ⟨q, hq | ⟨q, hq, rfl⟩, e⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          obtain ⟨h9, h10, -, h12, h13, h14⟩ :=
            (mem_orientedCarrier_strands_singleton true _).1 ((hA' q rfl).1.1 hq)
          simp only [Prod.fst_sub, Prod.snd_sub, sub_zero] at h9 h10
          refine ⟨?_, h10, ?_, h13, ?_⟩
          · rw [h9, hk1]
          · rw [h12, mul_zero]
          · exact mul_neg_of_pos_of_neg (hgd _) h14
        · exact absurd (congrArg Prod.fst e) (hout _ (mem_carrier_of_mem_orientedCarrier hq))
      · rintro ⟨h9, h10, h11, h12, h13⟩
        have e1 : 1 / H * (H * p.2.2) = p.2.2 := by
          rw [← mul_assoc, one_div_mul_cancel hH0.ne', one_mul]
        refine ⟨((1 / 2, 0, H * p.2.2), (0, 0, v.2.2 / deriv (fun z => 1 / H * z) (H * p.2.2))),
          Or.inl ((hA' _ e1).1.2 ((mem_orientedCarrier_strands_singleton true _).2
            ⟨sub_zero _, sub_zero _, ⟨sub_nonneg.2 h4.le, ?_⟩, rfl, rfl,
              div_neg_of_neg_of_pos h13 (hgd _)⟩)), ?_⟩
        · show H * p.2.2 - u.2.2 ≤ 1
          linarith
        · refine Prod.ext (Prod.ext ?_ (Prod.ext h10.symm e1)) (Prod.ext ?_ (Prod.ext h12.symm ?_))
          · exact hk1.trans h9.symm
          · exact (mul_zero _).trans h11.symm
          · exact mul_div_cancel₀ _ (hgd _).ne'
    · have hs : (FramedTangleB.strands [true]).framing = _ :=
        FramedTangleB.framing_eq_of_isBlackboard _ ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
      constructor
      · rintro ⟨q, hq | ⟨q, hq, rfl⟩, e⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          have h9 := (hA' q rfl).2.1 hq
          rw [hs] at h9
          obtain ⟨r, hr, e⟩ := h9
          obtain ⟨rfl, h10⟩ := Prod.mk.inj e
          rw [← TangleB.image_fst_orientedCarrier] at hr
          obtain ⟨r, hr, hr'⟩ := hr
          obtain ⟨h11, h12, -⟩ := (mem_orientedCarrier_strands_singleton true _).1 hr
          rw [hr'] at h11 h12
          simp only [Prod.fst_sub, Prod.snd_sub, sub_zero] at h11 h12
          refine ⟨?_, h12, ?_⟩
          · rw [h11, hk1]
          · simp [← h10]
        · exact absurd (congrArg Prod.fst e)
            (hout _ (FramedTangleB.fst_mem_carrier_of_mem_framing _ hq))
      · rintro ⟨h9, h10, rfl⟩
        have e1 : 1 / H * (H * p.2.2) = p.2.2 := by
          rw [← mul_assoc, one_div_mul_cancel hH0.ne', one_mul]
        refine ⟨((1 / 2, 0, H * p.2.2), (0, -1, 0)), Or.inl ((hA' _ e1).2.2 ?_), ?_⟩
        · rw [hs]
          refine ⟨_, mem_carrier_of_mem_orientedCarrier (v := (0, 0, -1))
            ((mem_orientedCarrier_strands_singleton true _).2 ⟨sub_zero _, sub_zero _,
              ⟨sub_nonneg.2 h4.le, ?_⟩, rfl, rfl, ?_⟩), rfl⟩
          · show H * p.2.2 - u.2.2 ≤ 1
            linarith
          · norm_num
        · refine Prod.ext (Prod.ext ?_ (Prod.ext h10.symm e1)) (by simp)
          exact hk1.trans h9.symm
  have hdir (r : ℝ) : boxCoord (0, 0, r) = (-r) • -EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [boxCoord_apply]
  have hup : boxCoord (0, -1, 0) = upVector := by
    ext i
    fin_cases i <;> simp [boxCoord_apply]
  have hpt (z : ℝ) : boxCoord (1 / 2, 0, z) = !₂[z, -1 / 2, 0] := by
    rw [boxCoord_apply]
    norm_num
  constructor
  · rintro ⟨⟨p1, p2, z⟩, ⟨v1, v2, v3⟩, f, hv, hf, b, r, hb, rfl⟩
    obtain ⟨h3, h4⟩ := hcar _ _ hx hx'
    obtain ⟨rfl, rfl, rfl, rfl, h5⟩ := h3.1 hv
    obtain ⟨-, -, rfl⟩ := (hcar _ _ hx hx').2.1 hf
    refine ⟨-v3, b, r * -v3, neg_pos.2 h5, hb, tangentPair_ext (hpt z) (hdir v3) ?_⟩
    show b • boxCoord (0, -1, 0) + r • boxCoord (0, 0, v3) = _
    rw [hdir, hup, smul_smul]
  · intro h3
    obtain ⟨z, hz⟩ : ∃ z, z = x.1 0 := ⟨_, rfl⟩
    rw [← hz] at h3 hx
    obtain ⟨a, b, r, ha, hb, rfl⟩ := h3
    obtain ⟨h3, h4⟩ := hcar (1 / 2, 0, z) (0, 0, -a) hx (hpt z ▸ hx')
    have h5 := (hcar (1 / 2, 0, z) (0, -1, 0) hx (hpt z ▸ hx')).2
    refine ⟨(1 / 2, 0, z), (0, 0, -a), (0, -1, 0), h3.2 ⟨rfl, rfl, rfl, rfl, neg_neg_of_pos ha⟩,
      h5.2 ⟨rfl, rfl, rfl⟩, b, r / a, hb, tangentPair_ext (hpt z).symm ?_ ?_⟩
    · rw [hdir, neg_neg]
    · rw [hdir, hup, smul_smul, neg_neg, div_mul_cancel₀ _ ha.ne']

end FurtherTheorems.SLnInjective
