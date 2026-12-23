/-
A picture that presents a Morse knot has the properties of the pictures of Morse knots.
-/
import Canon.Lemmas.Kontsevich.Invariance.EdgeArcs
import Canon.Lemmas.Kontsevich.Invariance.PictureOfKnot

/-!
# Pictures that present a Morse knot

The properties `Picture.IsMorseLike` of the pictures of Morse knots hold for every picture that
presents a Morse knot, and not only for the picture cut out of the knot in
`Kontsevich.Invariance.exists_picture_presents`.

A picture that presents a knot with given critical parameters is determined by the knot and the
parameters except for the positions of its edges at the heights outside their intervals of
heights, and the properties `Picture.IsMorseLike` do not see these positions
(`Picture.IsMorseLike.congr_pos`).  The picture cut out of the knot at the same critical
parameters (`Kontsevich.Invariance.exists_picture_presentsBy`) has the properties, and it agrees
with the given picture in everything else.

## Main results

* `Kontsevich.Invariance.Picture.IsMorseLike.congr_pos`: the properties of the pictures of Morse
  knots depend on the positions of the edges only at the heights of the edges.
* `Kontsevich.Invariance.Picture.Presents.isMorseLike`: a picture that presents a Morse knot has
  the properties of the pictures of Morse knots.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The height at the distance `u ^ 2` with `0 < u < δ` from the critical point number `e` of a
picture is a height of the edge `e`, if `δ ^ 2` is less than the length of the interval of
heights of `e`. -/
theorem Picture.alive_tipHeight {M : Picture} {e : Fin M.c} {δ u : ℝ}
    (hδ : δ ^ 2 < M.hi e - M.lo e) (hu : u ∈ Ioo (0 : ℝ) δ) : M.Alive e (M.tipHeight e u) := by
  have h1 : 0 < u ^ 2 := pow_pos hu.1 2
  have h2 : u ^ 2 < δ ^ 2 := pow_lt_pow_left₀ hu.2 hu.1.le two_ne_zero
  unfold Picture.Alive Picture.tipHeight
  cases he : M.up e
  · exact ⟨by simp only [Bool.false_eq_true, if_false]; linarith,
      by simp only [Bool.false_eq_true, if_false]; linarith⟩
  · exact ⟨by simp only [if_true]; linarith, by simp only [if_true]; linarith⟩

/-- In a picture with the properties of the pictures of Morse knots, the height at the distance
`u ^ 2` with `0 < u < δ` from the critical point number `e` is a height of the edge after `e`,
if `δ ^ 2` is less than the length of the interval of heights of that edge. -/
theorem Picture.IsMorseLike.alive_succ_tipHeight {M : Picture} (hM : M.IsMorseLike)
    {e : Fin M.c} {δ u : ℝ} (hδ : δ ^ 2 < M.hi (M.succ e) - M.lo (M.succ e))
    (hu : u ∈ Ioo (0 : ℝ) δ) : M.Alive (M.succ e) (M.tipHeight e u) := by
  have h1 : 0 < u ^ 2 := pow_pos hu.1 2
  have h2 : u ^ 2 < δ ^ 2 := pow_lt_pow_left₀ hu.2 hu.1.le two_ne_zero
  unfold Picture.Alive Picture.tipHeight
  cases he : M.up e
  · have h3 := hM.lo_succ e he
    exact ⟨by simp only [Bool.false_eq_true, if_false]; linarith,
      by simp only [Bool.false_eq_true, if_false]; linarith⟩
  · have h3 := hM.hi_succ e he
    exact ⟨by simp only [if_true]; linarith, by simp only [if_true]; linarith⟩

/-- The properties of the pictures of Morse knots depend on the positions of the edges only at
the heights of the edges: they pass to the picture with the same edges, directions and intervals
of heights whose positions `pos'` agree with the old ones at the heights of each edge. -/
theorem Picture.IsMorseLike.congr_pos {M : Picture} (hM : M.IsMorseLike)
    (pos' : Fin M.c → ℝ → ℂ) (h : ∀ e t, M.Alive e t → pos' e t = M.pos e t) :
    Picture.IsMorseLike { M with pos := pos' } := by
  obtain ⟨f, δ, hδ, hf, hsep1, hsep2⟩ := hM.tips
  refine
    { lo_lt_hi := hM.lo_lt_hi
      up_succ := hM.up_succ
      hi_succ := hM.hi_succ
      lo_succ := hM.lo_succ
      smooth := fun e => (hM.smooth e).congr fun t ht => h e t ht
      pos_ne := fun e g t heg he hg => ?_
      tips := ⟨f, δ, hδ, fun e => ⟨(hf e).1, (hf e).2.1, (hf e).2.2.1, fun u hu => ⟨?_, ?_⟩⟩,
        fun e g hge hgs hg => ?_, hsep2⟩ }
  · change pos' e t ≠ pos' g t
    rw [h e t he, h g t hg]
    exact hM.pos_ne e g t heg he hg
  · change pos' e (M.tipHeight e u) = f e (-u)
    rw [h e _ (Picture.alive_tipHeight (hf e).2.2.1 hu)]
    exact ((hf e).2.2.2 u hu).1
  · change pos' (M.succ e) (M.tipHeight e u) = f e u
    rw [h _ _ (hM.alive_succ_tipHeight (hf (M.succ e)).2.2.1 hu)]
    exact ((hf e).2.2.2 u hu).2
  · change pos' g (M.tipLevel e) ≠ f e 0
    rw [h g (M.tipLevel e) hg]
    exact hsep1 e g hge hgs hg

/-- Two pictures with the same number of edges that present one knot with the same critical
parameters have the properties of the pictures of Morse knots together: they differ only in the
positions of the edges at the heights outside the intervals of heights. -/
theorem Picture.PresentsBy.isMorseLike_of_presentsBy {K : Knot3} {c : ℕ} {up up' : Fin c → Bool}
    {lo lo' hi hi' : Fin c → ℝ} {pos pos' : Fin c → ℝ → ℂ} {s : Fin (c + 1) → ℝ}
    (hP : (⟨c, up, lo, hi, pos⟩ : Picture).PresentsBy K s)
    (hP' : (⟨c, up', lo', hi', pos'⟩ : Picture).PresentsBy K s)
    (hM : (⟨c, up, lo, hi, pos⟩ : Picture).IsMorseLike) :
    (⟨c, up', lo', hi', pos'⟩ : Picture).IsMorseLike := by
  have hup : up = up' := funext fun e => Bool.eq_iff_iff.2 ((hP.up e).trans (hP'.up e).symm)
  have hlo : lo = lo' := funext fun e => (hP.lo e).trans (hP'.lo e).symm
  have hhi : hi = hi' := funext fun e => (hP.hi e).trans (hP'.hi e).symm
  subst hup hlo hhi
  refine hM.congr_pos pos' fun e t ht => ?_
  obtain ⟨x, hx, rfl⟩ := hP.exists_mem_Ioo_height_eq ht
  exact (hP'.pos e x hx).trans (hP.pos e x hx).symm

/-- **A picture that presents a Morse knot.**  A picture that presents a Morse knot has the
properties of the pictures of Morse knots. -/
theorem Picture.Presents.isMorseLike {K : Knot3} {M : Picture} (hP : M.Presents K)
    (hK : K.IsMorse) : M.IsMorseLike := by
  obtain ⟨c, upM, loM, hiM, posM⟩ := M
  obtain ⟨s, hs⟩ := Picture.presents_iff.1 hP
  obtain ⟨up, lo, hi, pos, hN, hNs⟩ :=
    exists_picture_presentsBy hK hs.strictMono hs.last hs.crit
  exact hNs.isMorseLike_of_presentsBy hs hN

end Invariance

end Kontsevich

end
