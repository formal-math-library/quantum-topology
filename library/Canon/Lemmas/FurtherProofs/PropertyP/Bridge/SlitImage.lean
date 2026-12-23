/-
The domain and the image of the map from the sum along the slits.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SlitMap

/-!
# The part which is exchanged

The sum along the slits is the covering off the other hole, but for a part of a box.

## Main definitions

* `FurtherProofs.PropertyP.RingHole.cutPart`: the part of the box which is left out.
* `FurtherProofs.PropertyP.RingHole.IsTurned F F₀ c₀ R₀ q p`: the point `q` is turned to `p`.

## Main results

* `FurtherProofs.PropertyP.RingHole.IsHalfBraid.exists_cutMap`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.RingHole

variable {F F₀ : RingHole}

/-- The points of the box which are not near the hole. -/
def cutPart (F : RingHole) (c₀ R₀ r : ℝ) : Set (ℂ × ℂ) :=
  {q | |ringLog q| ≤ c₀ ∧ ‖q.2‖ ≤ R₀ ∧ r / 2 ≤ ‖F q‖}

/-- In a box the point `p` is `q` with the second coordinate turned, so that it lies in the same way
to the other hole.  Off the box nothing is turned. -/
structure IsTurned (F F₀ : RingHole) (c₀ R₀ : ℝ) (q p : ℂ × ℂ) : Prop where
  fst_eq : p.1 = q.1
  norm_snd : ‖p.2‖ = ‖q.2‖
  norm_eq : |ringLog q| ≤ c₀ → ‖q.2‖ ≤ R₀ → ‖F₀ p‖ = ‖F q‖
  eq_of_not : ¬(|ringLog q| ≤ c₀ ∧ ‖q.2‖ ≤ R₀) → p = q

theorem IsTurned.ringLog_eq {c₀ R₀ : ℝ} {q p : ℂ × ℂ} (h : F.IsTurned F₀ c₀ R₀ q p) :
    ringLog p = ringLog q := by rw [ringLog, h.fst_eq, ringLog]

variable {m : ℕ} {a : ℝ → ℂ} {φ : ℝ → ℝ} {ε c₀ c R₀ R r : ℝ}
  (h : F.IsHalfBraid F₀ a φ ε c₀ c R₀ R)
include h

omit h in
theorem norm_innerPhase (q : ℂ × ℂ) : ‖innerPhase φ ε q‖ = 1 := Complex.norm_exp_ofReal_mul_I _

omit h in
theorem norm_outerPhase (q : ℂ × ℂ) : ‖outerPhase φ ε c₀ R₀ q‖ = 1 := by
  rw [outerPhase]
  split_ifs <;> simp [norm_innerPhase]

theorem IsHalfBraid.outerPhase_pow {q : ℂ × ℂ} (hq : ‖q.2‖ ≤ R₀) :
    (outerPhase φ ε c₀ R₀ q ^ 2)⁻¹ ^ 2 = Complex.exp (φ (ringLog q) * Complex.I) ^ 2 := by
  rw [h.outerPhase_eq hq, ← h.innerPhase_pow]
  split_ifs
  · rfl
  · simp [mul_pow]

theorem IsHalfBraid.norm_phaseTurn {b : ℂ × ℂ → ℂ} {q : ℂ × ℂ} (hq : q.1 ≠ 0)
    (hy : |ringLog q| ≤ c₀) (hR : ‖q.2‖ ≤ R₀) (hb : ‖b q‖ = 1)
    (hbq : (b q ^ 2)⁻¹ ^ 2 = Complex.exp (φ (ringLog q) * Complex.I) ^ 2) :
    ‖F₀ (phaseTurn b q)‖ = ‖F q‖ := by
  rw [h.old_phaseTurn hq (hy.trans_lt h.length_lt) (hR.trans_lt h.radius_lt) hb hbq]
  simp [hb]

theorem IsHalfBraid.isTurned_outer {q : ℂ × ℂ} (hq : q.1 ≠ 0) :
    F.IsTurned F₀ c₀ R₀ q (phaseTurn (outerPhase φ ε c₀ R₀) q) where
  fst_eq := rfl
  norm_snd := by simp [phaseTurn, norm_outerPhase]
  norm_eq hy hR := h.norm_phaseTurn hq hy hR (norm_outerPhase q) (h.outerPhase_pow hR)
  eq_of_not hq := by simp [phaseTurn, outerPhase, if_neg hq]

theorem IsHalfBraid.isTurned_inner {q : ℂ × ℂ} (hq : q.1 ≠ 0) (hy : |ringLog q| ≤ c₀)
    (hR : ‖q.2‖ ≤ R₀) : F.IsTurned F₀ c₀ R₀ q (phaseTurn (innerPhase φ ε) q) where
  fst_eq := rfl
  norm_snd := by simp [phaseTurn, norm_innerPhase]
  norm_eq hy hR := h.norm_phaseTurn hq hy hR (norm_innerPhase q) (h.innerPhase_pow q)
  eq_of_not hq := (hq ⟨hy, hR⟩).elim

variable (hr : IsSlitRadius a c₀ R₀ r) {T : F.piece m → F.piece m} {χ : F.piece m → ℝ}
  {W : Piece (Fin 2 → ℤˣ) pairTwist} {l k : F.piece m → W}
include hr

omit hr in
/-- The half turn does not change the distance to the hole. -/
theorem IsHalfBraid.norm_turn (hr : IsSlitRadius a c₀ R₀ r)
    (hT : F.IsTurnOn m T (F.slitPart m r R₀)) {x : F.piece m} (hx : x ∈ F.slitPart m r R₀) :
    ‖F (F.base m (T x))‖ = ‖F (F.base m x)‖ := by
  rw [(hT x hx).1, h.new_neg (base_mem x).1.1 ((hx.1.trans hr.lt).trans h.length_lt)
    (hx.2.1.trans h.radius_lt)]

/-- The common points of the two copies. -/
theorem IsHalfBraid.eq_or_turn_eq (hT : F.IsTurnOn m T (F.slitPart m r R₀))
    (hW : Piece.IsSlitSum unitI T (F.slit m r ε R₀ R) χ (F.slitPart m r R₀) l k) {x y : F.piece m}
    (hx : -F.slit m r ε R₀ R x ∈ Complex.slitPlane) (hy : y ∈ F.slitPart m r R₀)
    (hy' : F.slit m r ε R₀ R y ∈ Complex.slitPlane) (hxy : l x = k y) :
    x ∈ F.slitPart m r R₀ ∧ (y = x ∨ y = T x) := by
  obtain ⟨hxV, h1⟩ := hW.of_eq hx hy hy' hxy
  refine ⟨hxV, ?_⟩
  have h2 := Complex.mem_slitPlane_iff.2 (.inr h1)
  rcases h1.lt_or_gt with h3 | h3
  · obtain ⟨h4, -, -⟩ := hT x hxV
    have h5 := h.norm_turn hr hT hxV
    refine .inr (hW.isPartOn_right.injOn ⟨hy, hy'⟩ ⟨⟨?_, ?_, h5.trans_lt hxV.2.2⟩, ?_⟩
      (hxy.symm.trans (hW.eq_of_im_neg hxV h3)))
    · rw [h4]
      exact hxV.1
    · rw [h4]
      exact (norm_neg _).trans_lt hxV.2.1
    · have h6 : F.slit m r ε R₀ R (T x) = F.slit m r ε R₀ R x := by
        rw [slit, slit, h5, h4, discCut, discCut, norm_neg]
        rfl
      rwa [h6]
  · exact .inl (hW.isPartOn_right.injOn ⟨hy, hy'⟩ ⟨hxV, h2⟩
      (hxy.symm.trans (hW.eq_of_im_pos hxV h3)))

/-- **The sum along the slits** is the covering off the other hole, but for a part of the box. -/
theorem IsHalfBraid.exists_cutMap [Nonempty (F.piece m)] [Nonempty (F₀.piece m)]
    (hT : F.IsTurnOn m T (F.slitPart m r R₀)) (hχ : ∀ x ∈ F.slitPart m r R₀, χ x = 1)
    (hχ0 : ∀ x, 4 < ringHeight (F.base m x) → χ x = 0)
    (hW : Piece.IsSlitSum unitI T (F.slit m r ε R₀ R) χ (F.slitPart m r R₀) l k) :
    ∃ (O : Opens W) (hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O) (μ : W → F₀.piece m),
      Piece.IsPartOn μ O ∧ (∃ S : SpinTurn (W.restrict O hO),
        S.IsTurn (Y := F₀.piece m) (fun x : O => μ x) ∧
        (∀ x, unitI = star (S.left x) * unitI * S.left x) ∧
          ∀ x : O, 4 < ringHeight (F₀.base m (μ x)) → S.IsReflAt x) ∧
      (∀ x, -F.slit m r ε R₀ R x ∈ Complex.slitPlane →
        (l x ∈ O ↔ F.base m x ∉ F.cutPart c₀ R₀ r) ∧
        (l x ∈ O → F.IsTurned F₀ c₀ R₀ (F.base m x) (F₀.base m (μ (l x))))) ∧
      (∀ x ∈ F.slitPart m r R₀, F.slit m r ε R₀ R x ∈ Complex.slitPlane →
        (k x ∈ O ↔ F.base m x ∉ F.cutPart c₀ R₀ r) ∧
        (k x ∈ O → F.IsTurned F₀ c₀ R₀ (F.base m x) (F₀.base m (μ (k x))))) ∧
      ∀ p, F₀.base m p ∉ F₀.cutPart c₀ R₀ r → p ∈ μ '' O := by
  obtain ⟨O, hO, μ, hOe, hμ, hμl, hμk, hS⟩ := h.exists_slitTurn hr hT hχ hχ0 hW
  have hr0 := hr.pos
  have hr1 := hr.lt
  have hA {x : F.piece m} (hx : F.base m x ∈ F.outerPart c₀ R₀ r) :
      F.base m x ∉ F.cutPart c₀ R₀ r := fun h1 => (hx.2 h1.1 h1.2.1).2.not_ge h1.2.2
  have hA' {x : F.piece m} (hx : -F.slit m r ε R₀ R x ∈ Complex.slitPlane)
      (hx' : F.base m x ∉ F.cutPart c₀ R₀ r) : F.base m x ∈ F.outerPart c₀ R₀ r := by
    refine ⟨base_mem x, fun h1 h2 => ?_⟩
    have h3 : ‖F (F.base m x)‖ < r / 2 := not_le.1 fun h3 => hx' ⟨h1, h2, h3⟩
    refine ⟨fun h4 => (h.neg_slit_mem_iff hr).1 hx ⟨h4, ?_, by linarith⟩, h3⟩
    exact h.norm_snd_lt hr (base_mem x).1.1 h1 (h2.trans_lt h.radius_lt) (by linarith)
  have hB {x : F.piece m} (hx : x ∈ F.slitPart m r R₀) (hx' : F.base m x ∉ F.cutPart c₀ R₀ r) :
      F.base m x ∈ F.innerPart R₀ r := ⟨base_mem x, hx.1, hx.2.1, not_le.1 fun h1 =>
    hx' ⟨(hx.1.trans hr1).le, hx.2.1.le, h1⟩⟩
  have hB' {x : F.piece m} (hx : F.base m x ∈ F.innerPart R₀ r) : x ∈ F.slitPart m r R₀ ∧
      F.slit m r ε R₀ R x ∈ Complex.slitPlane := by
    refine ⟨⟨hx.2.1, hx.2.2.1, hx.2.2.2.trans (by linarith)⟩, ?_⟩
    rw [h.slit_eq hx.2.2.1.le, Complex.mem_slitPlane_iff]
    exact .inl (sub_pos.2 (hx.2.2.2.trans (by linarith)))
  have hA'' {x : F.piece m} (hx : F.base m x ∈ F.outerPart c₀ R₀ r) :
      -F.slit m r ε R₀ R x ∈ Complex.slitPlane := (h.neg_slit_mem_iff hr).2 fun h1 =>
    (hx.2 (by simpa [h1.1] using h.length_pos.le) h1.2.1.le).1 h1.1
  have hl {x : F.piece m} (hx : -F.slit m r ε R₀ R x ∈ Complex.slitPlane) :
      l x ∈ O ↔ F.base m x ∉ F.cutPart c₀ R₀ r := by
    refine ⟨fun h1 h2 => ?_, fun h1 => hOe.superset (.inl ⟨x, hA' hx h1, rfl⟩)⟩
    rcases hOe.subset h1 with ⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩
    · exact hA hy (hW.isPartOn_left.injOn (hA'' hy) hx hyx ▸ h2)
    · obtain ⟨h3, rfl | rfl⟩ := h.eq_or_turn_eq hr hT hW hx (hB' hy).1 (hB' hy).2 hyx.symm
      · exact hy.2.2.2.not_ge h2.2.2
      · exact hy.2.2.2.not_ge (h2.2.2.trans_eq (h.norm_turn hr hT h3).symm)
  have hk {x : F.piece m} (hx : x ∈ F.slitPart m r R₀)
      (hx' : F.slit m r ε R₀ R x ∈ Complex.slitPlane) :
      k x ∈ O ↔ F.base m x ∉ F.cutPart c₀ R₀ r := by
    refine ⟨fun h1 h2 => ?_, fun h1 => hOe.superset (.inr ⟨x, hB hx h1, rfl⟩)⟩
    rcases hOe.subset h1 with ⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩
    · obtain ⟨h3, h4⟩ := h.eq_or_turn_eq hr hT hW (hA'' hy) hx hx' hyx
      have h5 := (hy.2 (h3.1.trans hr1).le h3.2.1.le).2
      rcases h4 with rfl | rfl
      · exact h5.not_ge h2.2.2
      · exact h5.not_ge (h2.2.2.trans_eq (h.norm_turn hr hT h3))
    · obtain rfl := hW.isPartOn_right.injOn (hB' hy) ⟨hx, hx'⟩ hyx
      exact hy.2.2.2.not_ge h2.2.2
  refine ⟨O, hO, μ, hμ, hS, fun x hx => ⟨hl hx, fun h1 => ?_⟩, fun x hx hx' => ⟨hk hx hx', fun h1 =>
    ?_⟩, fun p hp => ?_⟩
  · rw [hμl x (hA' hx ((hl hx).1 h1))]
    exact h.isTurned_outer (base_mem x).1.1
  · rw [hμk x (hB hx ((hk hx hx').1 h1))]
    exact h.isTurned_inner (base_mem x).1.1 (hx.1.trans hr1).le hx.2.1.le
  · have hp0 : F₀.base m p ∈ F₀.part := base_mem p
    have hz {z : W} (hz : z ∈ O) (hzp : F₀.base m (μ z) = F₀.base m p) : p ∈ μ '' O := by
      obtain ⟨g, hg⟩ := base_eq_iff.1 hzp
      exact ⟨g • z, hO g z hz, (hμ.map_smul g hz).trans hg⟩
    by_cases hbox : |ringLog (F₀.base m p)| ≤ c₀ ∧ ‖(F₀.base m p).2‖ ≤ R₀
    · have key {b : ℂ × ℂ → ℂ} (hb : ∀ q, ‖b q‖ = 1)
          (hbc : ∀ {p q : ℂ × ℂ}, p.1 = q.1 → ‖p.2‖ = ‖q.2‖ → b p = b q)
          (hbp : (b (F₀.base m p) ^ 2)⁻¹ ^ 2 =
            Complex.exp (φ (ringLog (F₀.base m p)) * Complex.I) ^ 2) :
          ∃ x, phaseTurn b (F.base m x) = F₀.base m p ∧ ringLog (F.base m x) =
            ringLog (F₀.base m p) ∧ ‖(F.base m x).2‖ = ‖(F₀.base m p).2‖ ∧
              ‖F (F.base m x)‖ < r / 2 := by
        have hp2 : ‖F₀ (F₀.base m p)‖ < r / 2 := not_le.1 fun h1 => hp ⟨hbox.1, hbox.2, h1⟩
        generalize F₀.base m p = q at *
        have h1 : ‖b q ^ 2 * q.2‖ = ‖q.2‖ := by simp [hb]
        have h2 : b (q.1, b q ^ 2 * q.2) = b q := hbc rfl h1
        have h3 : b q ≠ 0 := norm_ne_zero_iff.1 ((hb q).trans_ne one_ne_zero)
        have h4 : phaseTurn b (q.1, b q ^ 2 * q.2) = q := by
          rw [phaseTurn, h2]
          exact Prod.ext rfl (inv_mul_cancel_left₀ (pow_ne_zero 2 h3) _)
        have h5 : ‖F₀ q‖ = ‖F (q.1, b q ^ 2 * q.2)‖ := by
          rw [← h.norm_phaseTurn (b := b) (q := (q.1, b q ^ 2 * q.2)) hp0.1.1 hbox.1
            (h1.trans_le hbox.2) (hb _) (by rw [h2]; exact hbp), h4]
        obtain ⟨x, hx⟩ := (range_base (F := F) (m := m)).superset
          (show (q.1, b q ^ 2 * q.2) ∈ F.part from ⟨mem_ring.2 ⟨hp0.1.1, by
            rw [ringHeight, h1]
            exact (mem_ring.1 hp0.1).2⟩, norm_ne_zero_iff.1 (h5 ▸ norm_ne_zero_iff.2 hp0.2)⟩)
        exact ⟨x, by rw [hx, h4], by rw [hx]; rfl, by rw [hx, h1], by rwa [hx, ← h5]⟩
      by_cases h0 : ringLog (F₀.base m p) = 0
      · obtain ⟨x, h1, h2, h3, h4⟩ := key norm_innerPhase (fun h1 _ => innerPhase_congr h1)
          (h.innerPhase_pow _)
        have h5 : F.base m x ∈ F.innerPart R₀ r := ⟨base_mem x, by simpa [h2, h0] using hr0,
          h.norm_snd_lt hr (base_mem x).1.1 (h2 ▸ hbox.1) (h3 ▸ hbox.2.trans_lt h.radius_lt)
            (by linarith), h4⟩
        exact hz (hOe.superset (.inr ⟨x, h5, rfl⟩)) ((hμk x h5).trans h1)
      · obtain ⟨x, h1, h2, h3, h4⟩ := key norm_outerPhase outerPhase_congr (h.outerPhase_pow hbox.2)
        have h5 : F.base m x ∈ F.outerPart c₀ R₀ r := ⟨base_mem x, fun _ _ => ⟨h2 ▸ h0, h4⟩⟩
        exact hz (hOe.superset (.inl ⟨x, h5, rfl⟩)) ((hμl x h5).trans h1)
    · obtain ⟨k', -, hk', -⟩ := h.exists_root
      have h1 : F₀.base m p ∈ F.part := ⟨hp0.1, fun h1 => hp0.2 (by
        rw [(hk' _ hp0.1 hbox).2, h1, mul_zero])⟩
      obtain ⟨x, hx⟩ := (range_base (F := F) (m := m)).superset h1
      have h2 : F.base m x ∈ F.outerPart c₀ R₀ r := ⟨base_mem x, fun h2 h3 => (hbox
        (hx ▸ ⟨h2, h3⟩)).elim⟩
      refine hz (hOe.superset (.inl ⟨x, h2, rfl⟩)) ?_
      rw [hμl x h2, hx]
      simp [phaseTurn, outerPhase, if_neg hbox]

end FurtherProofs.PropertyP.RingHole
