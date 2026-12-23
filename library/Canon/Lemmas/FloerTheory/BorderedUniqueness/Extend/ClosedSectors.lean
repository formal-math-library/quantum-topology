/-
The corners of a code at the puncture on either side of a ray.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Pieces

/-!
# The regions beside a ray

Counterclockwise after the ray of the end that the half axis `j` of the extra point follows comes
the region of the corner `j` there, clockwise after it that of the corner `j - 1`.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.mem_cornerComponent_beside_ray`: the two regions.
-/

open scoped Real
open Set Metric HeegaardFloer Manifold3 BorderedFloer BorderedFloer.Gluing
  BorderedFloer.CodeGluing FloerTheory.BorderedPairing

noncomputable section

namespace FloerTheory.BorderedUniqueness.Extend

variable {Z : PointedMatchedCircle 1} {H : AnalyticBorderedDiagram Z}
  {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPairAt H γ)
  (hZ : ∀ s, Z.matching (frontEnd s) = Z.matching (backEnd s)) {m : ℕ} {p₀ : Fin m}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin H.alphaCount ⊕ Fin 2}
  {up : Fin m → Fin (H.alphaCount + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → H.Surface}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {w : H.Surface}
  (h : IsBorderedCodeAt univ H.alpha (fun j => H.beta (j.cast (add_comm _ _))) γ p₀ edge low up P
    pt c w)
include hγ hZ h

/-- The sector `i` is in the region of the corner `-i`. -/
theorem mem_cornerComponent_of_inSector {i : Fin (4 * 1 + 1)} {r φ : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hφ : InSector H.angle i φ) :
    chartPolar H r φ ∈ cornerComponent c (p₀, -((i.val : ℕ) : ZMod 4)) := by
  classical
  obtain ⟨hbase, hsec⟩ := sectors_subset_cornerComponent hγ hZ h
  set C := cornerComponent c (p₀, -((i.val : ℕ) : ZMod 4))
  set n : H.Surface → ℤ := fun y => if y ∈ C then 1 else 0
  have hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a := fun a ha b hb => by
    have : b ∈ C ↔ a ∈ C :=
      ⟨fun hd => by rw [show C = _ from (cornerComponent_eq hd).symm, ← connectedComponentIn_eq hb]
                    exact mem_connectedComponentIn ha,
        fun hd => by rw [show C = _ from (cornerComponent_eq hd).symm]; exact hb⟩
    simp only [n, this]
  have hone : ∀ {x}, n x = 1 ↔ x ∈ C := fun {x} => by
    simp only [n]; split_ifs with hx <;> simp [hx]
  refine hone.1 ((apply_inSector H hn hr hφ).2.trans ?_)
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  by_cases hi : i = 0 ∨ i = Fin.last _
  · rw [show n (H.sectorPoint i) = n (H.sectorPoint 0) by
      rcases hi with rfl | rfl
      exacts [rfl, apply_sectorPoint_last H hn],
      ← apply_baseRay H hn (show H.endChart.symm ((1 / 2 : ℝ) : ℂ) ∈ H.baseRay from ⟨_, hh, rfl⟩)]
    refine hone.2 ?_
    rw [show C = cornerComponent c (p₀, 0) by
      rcases hi with rfl | rfl <;> rfl]
    exact hbase ⟨_, hh, rfl⟩
  · obtain ⟨j, hj, q', hq', hji, hval⟩ := (by decide : ∀ i : Fin (4 * 1 + 1),
      ¬(i = 0 ∨ i = Fin.last _) → ∃ j : ZMod 4, j ≠ 0 ∧ ∃ q' : Fin (4 * 1),
        q'.val = (cornerEnd j).val + 1 ∧ j = -((i.val : ℕ) : ZMod 4) ∧ i.val = q'.val) i hi
    obtain ⟨hanti, hI⟩ := H.angle_spec
    have hθ : InSector H.angle i
        ((1 - 1 / 2) * H.angle (cornerEnd j) + 1 / 2 * H.angle q') := by
      refine ⟨⟨?_, ?_⟩, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
      · linarith [(hI q').1, (hI (cornerEnd j)).1]
      · linarith [(hI q').2, (hI (cornerEnd j)).2]
      · have : H.angle (cornerEnd j) ≤ H.angle q :=
          hanti.antitone (Fin.le_def.2 (by omega))
        linarith [hanti (Fin.lt_def.2 (show (cornerEnd j).val < q'.val by omega))]
      · have : H.angle q ≤ H.angle q' :=
          hanti.antitone (Fin.le_def.2 (by omega))
        linarith [hanti (Fin.lt_def.2 (show (cornerEnd j).val < q'.val by omega))]
    rw [← (apply_inSector H hn hh hθ).2]
    refine hone.2 ?_
    rw [show C = cornerComponent c (p₀, j) by rw [hji]]
    exact hsec j hj q' hq' _ hh _ hh

/-- **The regions beside a ray**, up to the next direction of an end. -/
theorem mem_cornerComponent_beside_ray {j : ZMod 4} {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ t ∈ Ioo (-δ) δ, ∀ q', Complex.exp (((H.angle (endRay j) + t : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((H.angle q' : ℂ) * Complex.I) → q' = endRay j ∧ t = 0)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) δ) :
    chartPolar H r (H.angle (endRay j) + t) ∈ cornerComponent c (p₀, j) ∧
      chartPolar H r (H.angle (endRay j) - t) ∈ cornerComponent c (p₀, j - 1) := by
  obtain ⟨hanti, hI⟩ := H.angle_spec
  set q := endRay j
  -- the two open sides up to the gap are off the curves
  have hoff : ∀ u ∈ Ioo (-δ) δ, u ≠ 0 →
      chartPolar H r (H.angle q + u) ∈ (H.alphaSet ∪ H.betaSet)ᶜ := fun u hu hu0 hm => by
    have hb := norm_polar (θ := H.angle q + u) hr.1.le
    obtain ⟨q', hq'⟩ := (DomainFiniteness.symm_mem_curves_iff H
      (mem_ball_zero_iff.2 (hb.trans_lt hr.2))
      (fun e => hr.1.ne' (by rw [← hb, e, norm_zero]))).1 hm
    rw [hb] at hq'
    exact hu0 (hgap u hu q' (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.1.ne') hq')).2
  have hside : ∀ a b, Ioo a b ⊆ Ioo (-δ) δ → (0 : ℝ) ∉ Ioo a b → ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b,
      ∀ C, chartPolar H r (H.angle q + u) ∈ cornerComponent c C →
        chartPolar H r (H.angle q + v) ∈ cornerComponent c C := fun a b hab h0 u hu v hv C hC => by
    have hsub : (fun s => chartPolar H r (H.angle q + s)) '' Ioo a b ⊆
        (H.alphaSet ∪ H.betaSet)ᶜ :=
      image_subset_iff.2 fun s hs => hoff s (hab hs) fun e => h0 (e ▸ hs)
    have hcont : ContinuousOn (fun s => chartPolar H r (H.angle q + s)) (Ioo a b) :=
      H.endChart.continuousOn_symm.comp (by fun_prop) fun s _ => mem_endChart_target H (by
        rw [norm_polar hr.1.le]; exact hr.2)
    rw [← cornerComponent_eq hC]
    exact (isPreconnected_Ioo.image _ hcont).subset_connectedComponentIn ⟨u, hu, rfl⟩ hsub
      ⟨v, hv, rfl⟩
  -- no other end has its direction within the gap
  have hfar : ∀ q', q' ≠ q → H.angle q' ∉ Ioo (H.angle q - δ) (H.angle q + δ) := fun q' hne hm =>
    hne (hgap (H.angle q' - H.angle q) ⟨by linarith [hm.1], by linarith [hm.2]⟩ q'
      (by rw [add_sub_cancel])).1
  set a := min t (-H.angle q) / 2
  have ha : 0 < a := half_pos (lt_min ht.1 (neg_pos.2 (hI q).2))
  have ha' : a < δ := by
    have := min_le_left t (-H.angle q); simp only [a]; linarith [ht.2, ht.1]
  have ha'' : a < -H.angle q := by
    have := min_le_right t (-H.angle q); simp only [a]; linarith [(hI q).2]
  set b := min t (H.angle q + 2 * π) / 2
  have hb0 : 0 < b := half_pos (lt_min ht.1 (by linarith [(hI q).1]))
  have hb' : b < δ := by
    have := min_le_left t (H.angle q + 2 * π); simp only [b]; linarith [ht.2, ht.1]
  have hb'' : b < H.angle q + 2 * π := by
    have := min_le_right t (H.angle q + 2 * π); simp only [b]; linarith [(hI q).1]
  constructor
  · have hin : InSector H.angle q.castSucc (H.angle q + a) := by
      refine ⟨⟨by linarith [(hI q).1], by linarith⟩, fun q' => ⟨fun hq => ?_, fun hq => ?_⟩⟩
      · have hlt : H.angle q < H.angle q' := hanti (Fin.lt_def.2 (by simpa using hq))
        by_contra hle
        exact hfar q' (fun e => by simp [e] at hq)
          ⟨by linarith, by linarith [not_lt.1 hle]⟩
      · linarith [hanti.antitone (show q ≤ q' from Fin.le_def.2 (by simpa using hq))]
    have hC := mem_cornerComponent_of_inSector hγ hZ h hr hin
    rw [(by decide : ∀ j, -((((endRay j).castSucc : Fin (4 * 1 + 1)).val : ℕ) : ZMod 4) = j) j]
      at hC
    exact hside 0 δ (Ioo_subset_Ioo_left (by linarith)) (fun e => e.1.false) a ⟨ha, ha'⟩ t ht _ hC
  · have hin : InSector H.angle q.succ (H.angle q - b) := by
      refine ⟨⟨by linarith, by linarith [(hI q).2]⟩, fun q' => ⟨fun hq => ?_, fun hq => ?_⟩⟩
      · linarith [hanti.antitone (show q' ≤ q from Fin.le_def.2 (by
          simp only [Fin.val_succ] at hq; omega))]
      · have hlt : H.angle q' < H.angle q := hanti (Fin.lt_def.2 (by
          simp only [Fin.val_succ] at hq; omega))
        by_contra hle
        exact hfar q' (fun e => by simp [e] at hq)
          ⟨by linarith [not_lt.1 hle], by linarith⟩
    have hC := mem_cornerComponent_of_inSector hγ hZ h hr hin
    rw [(by decide : ∀ j, -((((endRay j).succ : Fin (4 * 1 + 1)).val : ℕ) : ZMod 4) = j - 1) j,
      sub_eq_add_neg (H.angle q)] at hC
    rw [sub_eq_add_neg (H.angle q)]
    exact hside (-δ) 0 (Ioo_subset_Ioo_right hδ.le) (fun e => e.2.false) (-b)
      ⟨by linarith, by linarith⟩ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ _ hC

end FloerTheory.BorderedUniqueness.Extend

end
