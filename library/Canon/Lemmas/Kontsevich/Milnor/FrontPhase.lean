/-
The potential of the connection of a Morse string link on the vertical line through the midpoint
of the front edge of its box.
-/
import Canon.Lemmas.Kontsevich.Milnor.FrontPotential
import Canon.Lemmas.Kontsevich.Milnor.SideCharts
import Canon.Lemmas.Kontsevich.Milnor.BridgeArcs

/-!
# The potential on the front edge of the box of a string link

For the picture `M` of a Morse string link `T`, the limit positions `StringPicture.endPos` of the
edges extend the positions continuously to the closed intervals of heights, and they are points
of the strings of `T`; so they lie behind the front wall `y = -1` of the box.  The potential
`StringPicture.frontPotential` seen from the midpoint `width / 2 - i` of the front edge is
therefore a continuous function of the height with the same value at the bottom and at the top
of the box, whose derivative at a height that is not an end of the interval of any edge is the
`dt`-part of `(2πi)⁻¹ ∑_f ε_f dlog (z - z_f(t))` on the vertical line through that point.

## Main results

* `StringPicture.IsMorseLike.continuousOn_endPos`: the limit positions of an edge are continuous
  on its closed interval of heights.
* `StringPicture.IsMorseLike.exists_frontPhase_of_im_lt`: the potential seen from a point in
  front of all the limit positions.
* `StringPicture.PresentsBy.exists_endPos_eq_planar`: the limit positions are points of the
  strings.
* `exists_frontPhase`: the potential on the front edge of the box of a Morse string link.
-/

open Set Filter
open scoped Real Topology

noncomputable section

namespace Kontsevich

namespace Milnor

namespace StringPicture

variable {m : ℕ} {M : StringPicture m} {h : ℝ} {p : Fin m → ℂ}

namespace IsMorseLike

/-- The limit positions of an edge are continuous from above at the heights of its interval
other than the upper end. -/
theorem tendsto_endPos_Ioi (hM : M.IsMorseLike h p) (e : Fin M.c) {E : ℝ}
    (hE : M.lo e ≤ E ∧ E < M.hi e) : Tendsto (M.endPos e) (𝓝[>] E) (𝓝 (M.endPos e E)) := by
  obtain ⟨ψ, δ, hδ, hψ, hch, h0⟩ := hM.exists_side_chart e (E := E) (s := 1) (Or.inl ⟨rfl, hE⟩)
  have hψc : ContinuousAt ψ 0 :=
    hψ.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, hδ⟩)
  have hsq : ContinuousAt (fun t : ℝ => √(t - E)) E := by fun_prop
  have hcomp : ContinuousAt (fun t : ℝ => ψ √(t - E)) E := by
    refine ContinuousAt.comp (f := fun t : ℝ => √(t - E)) (g := ψ) ?_ hsq
    simpa using hψc
  have hval : ψ √(E - E) = M.endPos e E := by simpa using h0
  rw [← hval]
  refine (hcomp.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have hmem : Ioo E (E + δ ^ 2) ∈ 𝓝[>] E := Ioo_mem_nhdsGT (by linarith [pow_pos hδ 2])
  filter_upwards [hmem] with t ht
  have h1 : 0 < t - E := sub_pos.2 ht.1
  have hv : √(t - E) ∈ Ioo (0 : ℝ) δ := by
    refine ⟨Real.sqrt_pos.2 h1, ?_⟩
    rw [Real.sqrt_lt' hδ]
    linarith [ht.2]
  obtain ⟨ha, hp⟩ := hch _ hv
  have ht' : E + 1 * √(t - E) ^ 2 = t := by
    rw [Real.sq_sqrt h1.le]
    ring
  rw [ht'] at ha hp
  rw [hM.endPos_of_alive ha, hp]

/-- The limit positions of an edge are continuous from below at the heights of its interval
other than the lower end. -/
theorem tendsto_endPos_Iio (hM : M.IsMorseLike h p) (e : Fin M.c) {E : ℝ}
    (hE : M.lo e < E ∧ E ≤ M.hi e) : Tendsto (M.endPos e) (𝓝[<] E) (𝓝 (M.endPos e E)) := by
  obtain ⟨ψ, δ, hδ, hψ, hch, h0⟩ := hM.exists_side_chart e (E := E) (s := -1) (Or.inr ⟨rfl, hE⟩)
  have hψc : ContinuousAt ψ 0 :=
    hψ.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, hδ⟩)
  have hsq : ContinuousAt (fun t : ℝ => √(E - t)) E := by fun_prop
  have hcomp : ContinuousAt (fun t : ℝ => ψ √(E - t)) E := by
    refine ContinuousAt.comp (f := fun t : ℝ => √(E - t)) (g := ψ) ?_ hsq
    simpa using hψc
  have hval : ψ √(E - E) = M.endPos e E := by simpa using h0
  rw [← hval]
  refine (hcomp.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have hmem : Ioo (E - δ ^ 2) E ∈ 𝓝[<] E := Ioo_mem_nhdsLT (by linarith [pow_pos hδ 2])
  filter_upwards [hmem] with t ht
  have h1 : 0 < E - t := sub_pos.2 ht.2
  have hv : √(E - t) ∈ Ioo (0 : ℝ) δ := by
    refine ⟨Real.sqrt_pos.2 h1, ?_⟩
    rw [Real.sqrt_lt' hδ]
    linarith [ht.1]
  obtain ⟨ha, hp⟩ := hch _ hv
  have ht' : E + -1 * √(E - t) ^ 2 = t := by
    rw [Real.sq_sqrt h1.le]
    ring
  rw [ht'] at ha hp
  rw [hM.endPos_of_alive ha, hp]

/-- The limit positions of an edge of the picture of a Morse string link are continuous on the
closed interval of heights of the edge. -/
theorem continuousOn_endPos (hM : M.IsMorseLike h p) (e : Fin M.c) :
    ContinuousOn (M.endPos e) (Icc (M.lo e) (M.hi e)) := by
  intro E hE
  have hlt := hM.lo_lt_hi e
  rcases eq_or_lt_of_le hE.1 with h1 | h1
  · have hr : ContinuousWithinAt (M.endPos e) (Ioi E) E :=
      hM.tendsto_endPos_Ioi e ⟨hE.1, by rw [← h1]; exact hlt⟩
    exact (continuousWithinAt_Ioi_iff_Ici.1 hr).mono fun t ht => h1.symm.le.trans ht.1
  · have hl : ContinuousWithinAt (M.endPos e) (Iio E) E := hM.tendsto_endPos_Iio e ⟨h1, hE.2⟩
    rcases eq_or_lt_of_le hE.2 with h2 | h2
    · exact (continuousWithinAt_Iio_iff_Iic.1 hl).mono fun t ht => ht.2.trans_eq h2.symm
    · have hr : ContinuousWithinAt (M.endPos e) (Ioi E) E :=
        hM.tendsto_endPos_Ioi e ⟨hE.1, h2⟩
      exact (continuousAt_iff_continuous_left_right.2
        ⟨continuousWithinAt_Iio_iff_Iic.1 hl, continuousWithinAt_Ioi_iff_Ici.1 hr⟩
        ).continuousWithinAt

/-- The limit position of an edge at a height of its closed interval is the limit of its
positions at the heights of the edge. -/
theorem tendsto_pos_endPos (hM : M.IsMorseLike h p) (e : Fin M.c) {E : ℝ}
    (hE : E ∈ Icc (M.lo e) (M.hi e)) :
    Tendsto (M.pos e) (𝓝[{t | M.Alive e t}] E) (𝓝 (M.endPos e E)) := by
  have h1 : Tendsto (M.endPos e) (𝓝[{t | M.Alive e t}] E) (𝓝 (M.endPos e E)) :=
    (hM.continuousOn_endPos e E hE).mono_left
      (nhdsWithin_mono _ fun t ht => ⟨ht.1.le, ht.2.le⟩)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hM.endPos_of_alive ht

open Classical in
/-- **The potential seen from a point in front of the picture.**  If the point `z₀` of the plane
lies in front of all the limit positions of the edges of the picture of a Morse string link,
there is a function `C` of the height, continuous on the interval of heights of the box, whose
derivative at a height strictly inside the box that is not an end of the interval of any edge is
`(2πi)⁻¹` times the sum over the edges `f` that live at the height of the sign of `f` times the
coefficient of `dt` in `-dlog (z₀ - z_f(t))`, and which takes the same value at the bottom and
at the top of the box. -/
theorem exists_frontPhase_of_im_lt (hM : M.IsMorseLike h p) {z₀ : ℂ}
    (hz₀ : ∀ f, ∀ t ∈ Icc (M.lo f) (M.hi f), z₀.im < (M.endPos f t).im) :
    ∃ C : ℝ → ℂ, ContinuousOn C (Icc 0 h) ∧
      (∀ t ∈ Ioo 0 h, (∀ f, t ≠ M.lo f ∧ t ≠ M.hi f) →
        HasDerivAt C ((2 * (π : ℂ) * Complex.I)⁻¹ * ∑ f : Fin M.c, if M.Alive f t then
          M.dir f * (deriv (M.pos f) t / (M.pos f t - z₀)) else 0) t) ∧
      C 0 = C h := by
  obtain ⟨P, hPc, hP0, hPd⟩ := hM.exists_frontPotential (q := M.endPos)
    hM.continuousOn_endPos (fun f t ht => hM.endPos_of_alive ht)
    (fun e he => hM.endPos_next he) (fun e he => hM.endPos_of_isFirst he)
    (fun e he => hM.endPos_of_not_isTip he) hz₀
  refine ⟨P, hPc.continuousOn, fun t _ ht => ?_, hP0⟩
  have h1 := hPd t ht
  have e : ∀ f : Fin M.c, -(deriv (M.pos f) t) / (z₀ - M.pos f t) =
      deriv (M.pos f) t / (M.pos f t - z₀) := fun f => by
    rw [← neg_sub (M.pos f t) z₀, neg_div_neg_eq]
  simpa only [e] using h1

end IsMorseLike

namespace PresentsBy

variable {T : TangleB m 0} {a b : Fin M.c → ℝ}

/-- The limit positions of an edge of a picture that presents a tangle are points of the closed
arc of the edge. -/
theorem exists_endPos_eq_planar (hP : M.PresentsBy T a b) (hM : M.IsMorseLike h p)
    (e : Fin M.c) {E : ℝ} (hE : E ∈ Icc (M.lo e) (M.hi e)) :
    ∃ x ∈ Icc (a e) (b e), M.endPos e E = stringLinkIntegral.planar T (M.strand e) x := by
  have hK : IsClosed (stringLinkIntegral.planar T (M.strand e) '' Icc (a e) (b e)) :=
    (isCompact_Icc.image (TangleB.contDiff_planar T (M.strand e)).continuous).isClosed
  have := hM.nhdsWithin_alive_neBot (e := e) (E := E) ⟨hE.1, hE.2⟩
  have hmem : M.endPos e E ∈ stringLinkIntegral.planar T (M.strand e) '' Icc (a e) (b e) := by
    refine hK.mem_of_tendsto (hM.tendsto_pos_endPos e hE) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨x, hx, rfl⟩ := hP.exists_mem_Ioo_arcHeight_eq ht
    exact ⟨x, Ioo_subset_Icc_self hx, (hP.pos e x hx).symm⟩
  obtain ⟨x, hx, hxe⟩ := hmem
  exact ⟨x, hx, hxe.symm⟩

end PresentsBy

end StringPicture

/-- A point of a string of a string link lies behind the front wall `y = -1` of the box. -/
theorem _root_.TangleB.IsStringLink.neg_one_lt_im_planar {m : ℕ} {T : TangleB m 0}
    {p : Fin m → ℝ} (hT : T.IsStringLink p) (i : Fin m) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    -1 < (stringLinkIntegral.planar T i x).im := by
  change -1 < (T.arc i x).2.1
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · rw [← h0, (hT.2 i).1]
    norm_num
  rcases eq_or_lt_of_le hx.2 with h1 | h1
  · rw [h1, (hT.2 i).2]
    norm_num
  · exact (T.arc_mem_openBox i x ⟨h0, h1⟩).2.2.1

open Classical in
/-- **The potential on the front edge of the box of a Morse string link.**  Let the string
picture `M` present the Morse string link `T`.  On the vertical line through the midpoint
`width / 2 - i` of the front edge of the box there is a function `C` of the height, continuous
on the interval of heights of the box, whose derivative at a height strictly inside the box
that is not an end of the interval of any edge is `(2πi)⁻¹` times the sum over the edges `f`
that live at the height of the sign of `f` times the coefficient of `dt` in
`-dlog (z₀ - z_f(t))`, and which takes the same value at the bottom and at the top of the box:
the points of the strings stay behind the front wall, and along each string the logarithms
telescope from its initial point to its end point, which lie over the same point of the
plane. -/
theorem exists_frontPhase {m : ℕ} {M : StringPicture m} {T : TangleB m 0} {p : Fin m → ℝ}
    (hT : T.IsStringLink p) (hMT : M.Presents T)
    (hML : M.IsMorseLike T.height (fun i => ((p i : ℝ) : ℂ))) :
    ∃ C : ℝ → ℂ, ContinuousOn C (Icc 0 T.height) ∧
      (∀ t ∈ Ioo 0 T.height, (∀ f, t ≠ M.lo f ∧ t ≠ M.hi f) →
        HasDerivAt C ((2 * (π : ℂ) * Complex.I)⁻¹ * ∑ f : Fin M.c, if M.Alive f t then
          M.dir f * (deriv (M.pos f) t /
            (M.pos f t - (((T.width / 2 : ℝ) : ℂ) - Complex.I))) else 0) t) ∧
      C 0 = C T.height := by
  obtain ⟨a, b, hP⟩ := StringPicture.presents_iff.1 hMT
  refine hML.exists_frontPhase_of_im_lt fun f t ht => ?_
  obtain ⟨x, hx, hxe⟩ := hP.exists_endPos_eq_planar hML f ht
  rw [hxe]
  have h1 := hT.neg_one_lt_im_planar (M.strand f)
    (x := x) ⟨(hP.mem f).1.trans hx.1, hx.2.trans (hP.mem f).2.2⟩
  simpa using h1

end Milnor

end Kontsevich

end
