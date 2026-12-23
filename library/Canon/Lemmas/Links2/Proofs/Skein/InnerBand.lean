import Canon.Lemmas.Skein.RogerYang.Quantum.Twist.Stages
import Canon.Skein.Relative

/-!
# Inner bands and relative framed links

The proofs on the skein algebra of a punctured surface move a band inside the standard ball and off
its vertical axis, the line over a puncture; the band leaves the ball on two opposite sides.  In the
official sense such a band is a relative framed link with one rectangle, in a cube without its axis
and with two framed points on opposite faces.

## Main results

* `Published2.Links.Skein.isInnerBand_iff`: the inner bands are the official parametrised relative
  framed links with one rectangle which keep to the ball and are straight outside it.
* `Published2.Links.Skein.bandsIsotopic_iff`: their isotopies are the smooth families of such links.
* `Published2.Links.Skein.relIsotopic_of_bandsIsotopic`: an isotopy of inner bands is an isotopy of
  relative framed links.
-/

open Set Function
open scoped ContDiff Manifold Topology

noncomputable section

namespace Published2.Links.Skein

open _root_.Skein _root_.Skein.RogerYang.Merge _root_.Skein.RogerYang.Quantum

/-- The cube `[-4, 4]³` without the vertical axis. -/
def axisFreeCube : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | (∀ k, |p k| ≤ 4) ∧ ¬(p 0 = 0 ∧ p 1 = 0)}

/-- Two framed points on opposite faces of the cube. -/
def strandEnds : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![fun t => !₂[-4, 0, 1 - t / 4], fun t => !₂[4, 0, -1 + t / 4]]

/-- A band, prolonged to the two faces of the cube, as a rectangle over `[0, 1] × [-1, 1]`. -/
def rectangle (W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (_ : Fin 1) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  W (8 * p.1 - 4, p.2)

variable {W W' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A band is immersed where it is straight. -/
theorem injective_fderiv_of_eventuallyEq {p : ℝ × ℝ} {c : ℝ}
    (h : W =ᶠ[𝓝 p] fun q => !₂[q.1, 0, c + q.2 / 4]) : Injective (fderiv ℝ W p) := by
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight !₂[1, 0, 0] +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight !₂[0, 0, 1 / 4]
  have hL : (fun q : ℝ × ℝ => (!₂[q.1, 0, c + q.2 / 4] : EuclideanSpace ℝ (Fin 3))) =
      fun q => L q + !₂[0, 0, c] := by
    funext q
    ext k
    fin_cases k <;> simp [L]
    ring
  rw [h.fderiv_eq, hL, (L.hasFDerivAt.add_const _).fderiv]
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have h0 := congrArg (fun v => v 0) hw
  have h2 := congrArg (fun v => v 2) hw
  simp [L] at h0 h2
  exact Prod.ext h0 h2

/-- The differential of the rectangle is injective exactly where that of the band is. -/
theorem injective_mfderivWithin_rectangle_iff (hW : ContDiff ℝ ∞ W) (j : Fin 1) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (rectangle W j) (Icc 0 1 ×ˢ Icc (-1) 1) p) ↔
      Injective (fderiv ℝ W (8 * p.1 - 4, p.2)) := by
  let A : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((8 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hA : HasFDerivAt (fun p : ℝ × ℝ => (8 * p.1 - 4, p.2)) A p :=
    ((hasFDerivAt_fst.const_mul 8).sub_const 4).prodMk hasFDerivAt_snd
  have h : HasFDerivAt (rectangle W j) ((fderiv ℝ W (8 * p.1 - 4, p.2)).comp A) p :=
    ((hW.differentiable (by simp) _).hasFDerivAt).comp p hA
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) p hp
  rw [mfderivWithin_eq_fderivWithin, h.hasFDerivWithinAt.fderivWithin hu]
  have hb : Bijective A := ⟨fun v w h => by simpa [A, Prod.ext_iff] using h,
    fun v => ⟨(v.1 / 8, v.2), by simp [A, mul_div_cancel₀]⟩⟩
  exact Injective.of_comp_iff' (fderiv ℝ W (8 * p.1 - 4, p.2)) hb

/-- The boundary of the cube without its axis. -/
theorem mem_regionBoundary_iff {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ axisFreeCube) :
    q ∈ regionBoundary (𝓡 3) axisFreeCube ↔ ∃ k, |q k| = 4 := by
  have hc (k : Fin 3) : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p k :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  rw [regionBoundary, ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty, union_empty,
    frontier, mem_sdiff, and_iff_right (subset_closure hq), iff_comm, ← not_iff_not, not_not]
  push Not
  constructor
  · intro h
    have ho : IsOpen ((⋂ k, {p : EuclideanSpace ℝ (Fin 3) | |p k| < 4}) ∩
        {p | ¬(p 0 = 0 ∧ p 1 = 0)}) :=
      (isOpen_iInter_of_finite fun k => isOpen_lt (hc k).abs continuous_const).inter
        ((isClosed_eq (hc 0) continuous_const).inter
          (isClosed_eq (hc 1) continuous_const)).isOpen_compl
    refine interior_maximal (fun p hp => ?_) ho ?_
    · exact ⟨fun k => (mem_iInter.1 hp.1 k).le, hp.2⟩
    · exact ⟨mem_iInter.2 fun k => (hq.1 k).lt_of_ne (h k), hq.2⟩
  · intro h k
    have ho : IsOpenMap fun p : EuclideanSpace ℝ (Fin 3) => p k :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).isOpenMap fun t => ⟨EuclideanSpace.single k t, by simp⟩
    have h' : q ∈ interior ((fun p : EuclideanSpace ℝ (Fin 3) => p k) ⁻¹' Icc (-4 : ℝ) 4) :=
      interior_mono (fun p hp => abs_le.1 (hp.1 k)) h
    rw [← ho.preimage_interior_eq_interior_preimage (hc k), interior_Icc] at h'
    exact (abs_lt.2 h').ne

/-- A band that keeps to the standard ball and is straight outside its middle part is an inner band
exactly when its rectangle parametrises a relative framed link. -/
theorem isInnerBand_iff_of_straight (hW : ContDiff ℝ ∞ W)
    (hl : ∀ x s, x ≤ -1 → W (x, s) = !₂[x, 0, 1 + s / 4])
    (hr : ∀ x s, 1 ≤ x → W (x, s) = !₂[x, 0, -1 + s / 4])
    (hm : ∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, W p ∈ standardBall) :
    IsInnerBand standardBall W ↔ IsRelLinkParam (𝓡 3) axisFreeCube strandEnds
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (rectangle W) := by
  constructor
  · intro h
    have hA : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        ((8 * p.1 - 4, p.2) : ℝ × ℝ) ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-1 : ℝ) 1 := fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
    have h3 : ∀ p ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-1 : ℝ) 1, p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 ∨
        3 < |p.1| ∧ W =ᶠ[𝓝 p] fun q => !₂[q.1, 0, -(p.1 / |p.1|) + q.2 / 4] := by
      intro p hp
      refine (le_or_gt |p.1| 3).imp (fun h => ⟨abs_le.1 h, hp.2⟩) fun h => ⟨h, ?_⟩
      rcases lt_abs.1 h with h | h
      · have h1 : 1 < p.1 := by linarith
        rw [abs_of_pos (by linarith), div_self (by linarith)]
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h1] with q hq using
          hr q.1 q.2 (le_of_lt hq)
      · have h1 : p.1 < -1 := by linarith
        rw [abs_of_neg (by linarith), div_neg, div_self (by linarith), neg_neg]
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h1] with q hq using
          hl q.1 q.2 (le_of_lt hq)
    have hmem : ∀ p ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-1 : ℝ) 1, W p ∈ axisFreeCube ∧
        ((∃ k, |W p k| = 4) ↔ p.1 = -4 ∨ p.1 = 4) := by
      intro p hp
      rcases h3 p hp with h' | ⟨hx, hWp⟩
      · have h4 k := h.mem p h' |>.2 k
        refine ⟨⟨fun k => (h4 k).trans (by norm_num), h.ne_axis p h'⟩, iff_of_false ?_ ?_⟩
        · rintro ⟨k, hk⟩
          linarith [h4 k]
        · rintro (h0 | h0) <;> linarith [h'.1.1, h'.1.2]
      · have hne : p.1 ≠ 0 := fun h => by norm_num [h] at hx
        have h1 : |(p.1 / |p.1|)| = 1 := by rw [abs_div, abs_abs, div_self (abs_ne_zero.2 hne)]
        have h2 : |-(p.1 / |p.1|) + p.2 / 4| < 4 := by
          have := abs_le.1 h1.le
          exact abs_lt.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
        rw [hWp.eq_of_nhds]
        simp only [axisFreeCube, mem_ofPred_eq, Fin.forall_fin_succ, Fin.exists_fin_succ]
        simp [abs_le.2 hp.1, h2.le, h2.ne, hne, abs_eq, or_comm]
    have hinj : InjOn W (Icc (-4 : ℝ) 4 ×ˢ Icc (-1 : ℝ) 1) := by
      intro p hp q hq e
      rcases h3 p hp with hp' | ⟨hx, hWp⟩ <;> rcases h3 q hq with hq' | ⟨hy, hWq⟩
      · exact h.injOn hp' hq' e
      · have := hm p hp' 0
        rw [e, hWq.eq_of_nhds] at this
        exact absurd this (not_le.2 (by simpa using hy))
      · have := hm q hq' 0
        rw [← e, hWp.eq_of_nhds] at this
        exact absurd this (not_le.2 (by simpa using hx))
      · rw [hWp.eq_of_nhds, hWq.eq_of_nhds] at e
        have e0 : p.1 = q.1 := by simpa using congrArg (fun v => v 0) e
        have e2 := congrArg (fun v => v 2) e
        simp [e0] at e2
        exact Prod.ext e0 e2
    refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, fun i => i.elim0, fun j => ?_, fun j p hp => ?_,
      fun j j' p hp p' hp' e => ?_, fun i => i.elim0, fun j p hp => ?_,
      fun j => ⟨0, 1, fun t ht => ⟨?_, ?_⟩⟩, fun i => ⟨0, ?_⟩⟩
    · have hd : ContDiff ℝ ∞ (rectangle W j) := hW.comp (by fun_prop)
      exact hd.contMDiff.contMDiffOn
    · rw [injective_mfderivWithin_rectangle_iff hW j hp]
      rcases h3 _ (hA p hp) with h' | ⟨-, hWp⟩
      · exact h.injective_fderiv _ h'
      · exact injective_fderiv_of_eventuallyEq hWp
    · refine ⟨Subsingleton.elim _ _, ?_⟩
      have := hinj (hA p hp) (hA p' hp') e
      simpa [Prod.ext_iff] using this
    · obtain ⟨h1, h2⟩ := hmem _ (hA p hp)
      refine ⟨h1, (mem_regionBoundary_iff h1).trans (h2.trans ?_)⟩
      constructor <;> rintro (h | h) <;> [left; right; left; right] <;> dsimp only at * <;> linarith
    · exact (hl _ _ (by norm_num)).trans (by norm_num [strandEnds, neg_div])
    · exact (hr _ _ (by norm_num)).trans (by norm_num [strandEnds])
    · fin_cases i
      · exact .inl ((hl _ _ (by norm_num)).trans (by norm_num [strandEnds]))
      · exact .inr ((hr _ _ (by norm_num)).trans (by norm_num [strandEnds]))
  · rintro ⟨-, -, -, hd, hi, -, hN, -⟩
    have hA : ∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, ∃ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        ((8 * q.1 - 4, q.2) : ℝ × ℝ) = p := fun p hp => ⟨((p.1 + 4) / 8, p.2),
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩, Prod.ext (by ring) rfl⟩
    refine ⟨hW, hl, hr, fun p hp => ⟨hm p hp, hm p hp⟩, fun p hp p' hp' e => ?_, fun p hp => ?_,
      fun p hp => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := hA p hp
      obtain ⟨q', hq', rfl⟩ := hA p' hp'
      rw [(hi 0 0 q hq q' hq' e).2]
    · obtain ⟨q, hq, rfl⟩ := hA p hp
      exact (injective_mfderivWithin_rectangle_iff hW 0 hq).1 (hd 0 q hq)
    · obtain ⟨q, hq, rfl⟩ := hA p hp
      exact (hN 0 q hq).1.2

/-- **Inner bands.**  A band is an inner band of the set `K` in the sense of the proofs exactly when
it is smooth, straight outside its middle part, keeps to `K` and to the standard ball, and its
rectangle parametrises a relative framed link in the official sense, in the cube without its axis
and with the two framed points. -/
theorem isInnerBand_iff {K : Set (EuclideanSpace ℝ (Fin 3))} :
    IsInnerBand K W ↔ (ContDiff ℝ ∞ W ∧ (∀ x s, x ≤ -1 → W (x, s) = !₂[x, 0, 1 + s / 4]) ∧
      (∀ x s, 1 ≤ x → W (x, s) = !₂[x, 0, -1 + s / 4]) ∧
      ∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, W p ∈ K ∩ standardBall) ∧
      IsRelLinkParam (𝓡 3) axisFreeCube strandEnds
        (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (rectangle W) := by
  constructor
  · intro h
    have hm p hp := (h.mem p hp).2
    exact ⟨⟨h.contDiff, h.apply_of_le, h.apply_of_ge, h.mem⟩,
      (isInnerBand_iff_of_straight h.contDiff h.apply_of_le h.apply_of_ge hm).1
        { h with mem := fun p hp => ⟨hm p hp, hm p hp⟩ }⟩
  · rintro ⟨⟨hW, hl, hr, hm⟩, h⟩
    exact { (isInnerBand_iff_of_straight hW hl hr fun p hp => (hm p hp).2).2 h with mem := hm }

/-- **Isotopies of inner bands.**  Two bands are isotopic in the sense of the proofs exactly when
they are joined by a smooth family of bands that are straight outside their middle parts, keep to
the standard ball and parametrise relative framed links in the official sense. -/
theorem bandsIsotopic_iff : BandsIsotopic W W' ↔
    ∃ F : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => F q.1 q.2) ∧
      (∀ u, (∀ x s, x ≤ -1 → F u (x, s) = !₂[x, 0, 1 + s / 4]) ∧
        (∀ x s, 1 ≤ x → F u (x, s) = !₂[x, 0, -1 + s / 4]) ∧
        (∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, F u p ∈ standardBall) ∧
        IsRelLinkParam (𝓡 3) axisFreeCube strandEnds
          (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (rectangle (F u))) ∧
      F 0 = W ∧ F 1 = W' := by
  refine exists_congr fun F => and_congr_right fun hF => and_congr_left fun _ =>
    forall_congr' fun u => ?_
  have hu : ContDiff ℝ ∞ (F u) := hF.comp (contDiff_const.prodMk contDiff_id)
  rw [isInnerBand_iff, inter_self]
  exact ⟨fun ⟨⟨_, h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨⟨hu, h1, h2, h3⟩, h4⟩⟩

/-- The rectangle of an inner band parametrises a relative framed link. -/
theorem isRelLinkParam_rectangle (h : IsInnerBand standardBall W) :
    IsRelLinkParam (𝓡 3) axisFreeCube strandEnds
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (rectangle W) :=
  (isInnerBand_iff.1 h).2

/-- The boundary of the cube without its axis lies in the cube. -/
theorem abs_apply_le_of_mem_regionBoundary {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ regionBoundary (𝓡 3) axisFreeCube) (k : Fin 3) : |x k| ≤ 4 := by
  rw [regionBoundary, ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty,
    union_empty] at hx
  have hc : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p k :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  have hcl : IsClosed {p : EuclideanSpace ℝ (Fin 3) | |p k| ≤ 4} :=
    isClosed_le hc.abs continuous_const
  have hs : axisFreeCube ⊆ {p : EuclideanSpace ℝ (Fin 3) | |p k| ≤ 4} := fun p hp => hp.1 k
  have h := closure_minimal hs hcl (frontier_subset_closure hx)
  exact h

/-- The first coordinate of a derivative is the derivative of the first coordinate. -/
theorem fderivWithin_apply_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → EuclideanSpace ℝ (Fin 3)} {g : F → ℝ} {g' : F →L[ℝ] ℝ} {s : Set F} {x : F}
    (hs : UniqueDiffWithinAt ℝ s x) (hx : x ∈ s) (hf : DifferentiableWithinAt ℝ f s x)
    (hg : HasFDerivWithinAt g g' s x) (h : (fun y => f y 0) =ᶠ[𝓝[s] x] g) (v : F) :
    (fderivWithin ℝ f s x v) 0 = g' v := by
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasFDerivWithinAt x
    hf.hasFDerivWithinAt
  have h2 := hg.congr_of_eventuallyEq h (h.eq_of_nhdsWithin hx)
  have h3 := DFunLike.congr_fun (hs.eq h1 h2) v
  exact h3

/-- The rectangle of an inner band meets the boundary of the cube transversally. -/
theorem isTransverseToBoundary_rectangle (h : IsInnerBand standardBall W) :
    IsTransverseToBoundary (𝓡 3) axisFreeCube (rectangle W) := by
  intro j q hq hq1 q' _ hne p hp hpN hp0 e
  -- the rectangle is straight near its ends
  obtain ⟨c, hc, hW⟩ : ∃ c : ℝ, |c| = 1 ∧
      ∀ᶠ r in 𝓝 q, rectangle W j r = !₂[8 * r.1 - 4, 0, c + r.2 / 4] := by
    rcases hq1 with h1 | h1
    · have h2 : q.1 < 1 / 8 := by linarith
      refine ⟨1, abs_one, ?_⟩
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h2] with r hr
      have hr' : r.1 < 1 / 8 := hr
      exact h.apply_of_le _ _ (by linarith)
    · have h2 : 7 / 8 < q.1 := by linarith
      refine ⟨-1, by simp, ?_⟩
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h2] with r hr
      have hr' : 7 / 8 < r.1 := hr
      exact h.apply_of_ge _ _ (by linarith)
  have hq0 : rectangle W j q = !₂[8 * q.1 - 4, 0, c + q.2 / 4] := hW.self_of_nhds
  have e0 : p 0 0 = 8 * q.1 - 4 := by simp [hp0, hq0]
  have e1 : p 0 1 = 0 := by simp [hp0, hq0]
  have e2 : p 0 2 = c + q.2 / 4 := by simp [hp0, hq0]
  have b0 : |p 0 0| = 4 := by
    rcases hq1 with h1 | h1 <;> rw [e0, h1] <;> norm_num
  have b1 : |p 0 1| < 4 := by
    rw [e1]
    norm_num
  have b2 : |p 0 2| < 4 := by
    obtain ⟨c1, c2⟩ := abs_le.1 hc.le
    rw [e2, abs_lt]
    constructor <;> linarith [hq.2.1, hq.2.2]
  -- the path stays on one face of the cube for a while
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hpd : DifferentiableWithinAt ℝ p (Icc (0 : ℝ) 1) 0 :=
    (contMDiffOn_iff_contDiffOn.1 hp).differentiableOn (by simp) 0 hz
  have hk (k : Fin 3) :
      Filter.Tendsto (fun u => p u k) (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 (p 0 k)) := by
    have hck : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x k :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    exact (hck.tendsto (p 0)).comp hpd.continuousWithinAt
  have hpos : 0 < p 0 0 * p 0 0 := by
    rw [← abs_mul_abs_self, b0]
    norm_num
  have hpe : (fun u => p u 0) =ᶠ[𝓝[Icc (0 : ℝ) 1] 0] fun _ => p 0 0 := by
    filter_upwards [self_mem_nhdsWithin, ((hk 0).mul_const (p 0 0)).eventually_const_lt hpos,
      (hk 1).abs.eventually_lt_const b1, (hk 2).abs.eventually_lt_const b2] with u hu g0 g1 g2
    have g0' : 0 < p u 0 * p 0 0 := g0
    have g1' : |p u 1| < 4 := g1
    have g2' : |p u 2| < 4 := g2
    have hN := hpN u hu
    have hmem : p u ∈ axisFreeCube := by
      refine ⟨abs_apply_le_of_mem_regionBoundary hN, fun h0 => ?_⟩
      rw [h0.1, zero_mul] at g0'
      exact lt_irrefl _ g0'
    obtain ⟨k, hk4⟩ := (mem_regionBoundary_iff hmem).1 hN
    have hu4 : |p u 0| = 4 := by
      fin_cases k
      · exact hk4
      · exact absurd hk4 g1'.ne
      · exact absurd hk4 g2'.ne
    rcases abs_eq_abs.1 (hu4.trans b0.symm) with h3 | h3
    · exact h3
    · rw [h3] at g0'
      nlinarith [mul_self_nonneg (p 0 0)]
  -- compare the first coordinates of the two velocities
  have hs : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) q hq
  have hs0 : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 := uniqueDiffOn_Icc zero_lt_one 0 hz
  have hrd : ContDiff ℝ ∞ (rectangle W j) := h.contDiff.comp (by fun_prop)
  have hg : HasFDerivAt (fun r : ℝ × ℝ => 8 * r.1 - 4)
      ((8 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hasFDerivAt_fst.const_mul 8).sub_const 4
  have hre : (fun r => rectangle W j r 0) =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1] q]
      fun r => 8 * r.1 - 4 := by
    filter_upwards [hW.filter_mono nhdsWithin_le_nhds] with r hr
    simp [hr]
  have v1 := fderivWithin_apply_zero hs0 hz hpd
    (hasFDerivWithinAt_const (p 0 0) (0 : ℝ) (Icc (0 : ℝ) 1)) hpe 1
  have v2 := fderivWithin_apply_zero hs hq (hrd.differentiable (by simp) q).differentiableWithinAt
    hg.hasFDerivWithinAt hre (q' - q)
  have e' : fderivWithin ℝ p (Icc (0 : ℝ) 1) 0 1 =
      fderivWithin ℝ (rectangle W j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q (q' - q) := by
    rw [mfderivWithin_eq_fderivWithin, mfderivWithin_eq_fderivWithin] at e
    exact e
  have h8 := v2.symm.trans
    ((congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e'.symm).trans v1)
  simp at h8
  exact hne (by linarith)

/-- The rectangle of an inner band is the band of a relative framed link. -/
theorem isRelBandSystem_rectangle (h : IsInnerBand standardBall W) :
    IsRelBandSystem (𝓡 3) axisFreeCube strandEnds
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (rectangle W) :=
  ⟨⟨fun _ => 1, fun _ => abs_one, by simpa only [one_mul] using isRelLinkParam_rectangle h⟩,
    isTransverseToBoundary_rectangle h⟩

/-- The relative framed link that consists of one inner band. -/
def innerLink (h : IsInnerBand standardBall W) : RelLink (𝓡 3) axisFreeCube strandEnds :=
  ⟨bandSet (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) ∪ arcSet (rectangle W),
    0, 1, _, _, isRelBandSystem_rectangle h, rfl⟩

/-- Inner bands that are isotopic in the sense of the proofs are isotopic in the official sense, as
relative framed links in the cube without its axis. -/
theorem relIsotopic_of_bandsIsotopic (h : IsInnerBand standardBall W)
    (h' : IsInnerBand standardBall W') (hb : BandsIsotopic W W') :
    RelIsotopic (𝓡 3) axisFreeCube strandEnds (innerLink h) (innerLink h') := by
  obtain ⟨F, hF, hFu, rfl, rfl⟩ := hb
  refine .rel _ _ ⟨0, 1, fun _ => Fin.elim0, fun u => rectangle (F u), fun i => i.elim0,
    fun j => ?_, fun u _ => isRelBandSystem_rectangle (hFu u), rfl, rfl⟩
  have hd : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => rectangle (F q.1) j q.2 :=
    hF.comp (f := fun q : ℝ × ℝ × ℝ => (q.1, 8 * q.2.1 - 4, q.2.2)) (by fun_prop)
  exact hd.contMDiff.contMDiffOn

end Published2.Links.Skein
