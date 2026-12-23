/-
A Morse string link is presented by a string picture.
-/
import Canon.Lemmas.Kontsevich.Milnor.StringPicture
import Canon.Lemmas.Tangle.MorsePieces.Edges
import Canon.Lemmas.Tangle.MorsePieces.Tips

/-!
# The string picture of a Morse string link

A Morse string link is presented by a string picture with the properties of the pictures of
Morse string links (`Kontsevich.Milnor.exists_stringPicture`).  The picture is cut out of the
string link by its edges (`TangleB.IsEdgeCut`): the edge `e` is ascending if the height is larger
at its end than at its start, its interval of heights is spanned by the heights of its two ends,
and its position at a height is the complex coordinate of its point at that height
(`Kontsevich.Milnor.edgePicture`).

## Main results

* `Kontsevich.Milnor.edgePicture_presents`: the picture cut out by the edges presents the tangle.
* `Kontsevich.Milnor.exists_tipChart`: the chart at the critical point between two edges.
* `Kontsevich.Milnor.exists_firstChart`, `Kontsevich.Milnor.exists_lastChart`: the charts at the
  two ends of a string of a string link.
* `Kontsevich.Milnor.edgePicture_isMorseLike`: the picture cut out of a Morse string link by its
  edges has the properties of the pictures of Morse string links.
* `Kontsevich.Milnor.exists_stringPicture`: a Morse string link is presented by such a picture.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance TangleB

variable {m : ℕ}

/-- The string picture cut out of a tangle by edges: the edge `e` is the part of the arc
`strand e` between the parameters `a e` and `b e`; it is ascending if the height is larger at
`b e` than at `a e`, its interval of heights is spanned by the heights of its ends, and its
position at a height is the complex coordinate of its point at that height. -/
def edgePicture (T : TangleB m 0) {c : ℕ} (strand : Fin c → Fin m) (a b : Fin c → ℝ) :
    StringPicture m where
  c := c
  up := fun e => decide (T.arcHeight (strand e) (a e) < T.arcHeight (strand e) (b e))
  lo := fun e => min (T.arcHeight (strand e) (a e)) (T.arcHeight (strand e) (b e))
  hi := fun e => max (T.arcHeight (strand e) (a e)) (T.arcHeight (strand e) (b e))
  pos := fun e t => stringLinkIntegral.planar T (strand e)
    (Function.invFunOn (T.arcHeight (strand e)) (Ioo (a e) (b e)) t)
  strand := strand

variable {T : TangleB m 0} {c : ℕ} {strand : Fin c → Fin m} {a b : Fin c → ℝ}

/-- The position of an edge of the picture cut out by the edges, at the height of a point of the
edge, is the complex coordinate of that point. -/
theorem edgePicture_pos_arcHeight (hE : T.IsEdgeCut strand a b) (e : Fin c) {x : ℝ}
    (hx : x ∈ Ioo (a e) (b e)) :
    (edgePicture T strand a b).pos e (T.arcHeight (strand e) x) =
      stringLinkIntegral.planar T (strand e) x := by
  change stringLinkIntegral.planar T (strand e) (Function.invFunOn _ _ _) = _
  rw [MorsePieces.invFunOn_apply (contDiff_arcHeight T _) (hE.regular e) hx]

/-- The heights of the points inside an edge are heights of the edge in the picture. -/
theorem edgePicture_alive_arcHeight (hE : T.IsEdgeCut strand a b) (e : Fin c) {x : ℝ}
    (hx : x ∈ Ioo (a e) (b e)) :
    (edgePicture T strand a b).Alive e (T.arcHeight (strand e) x) :=
  MorsePieces.mem_Ioo_min_max (contDiff_arcHeight T _) (hE.regular e) hx

/-- A height of an edge of the picture is the height of a point inside the edge, and the position
of the edge at that height is the complex coordinate of the point. -/
theorem edgePicture_exists_of_alive (hE : T.IsEdgeCut strand a b) (e : Fin c) {t : ℝ}
    (ht : (edgePicture T strand a b).Alive e t) :
    ∃ x ∈ Ioo (a e) (b e), T.arcHeight (strand e) x = t ∧
      (edgePicture T strand a b).pos e t = stringLinkIntegral.planar T (strand e) x := by
  obtain ⟨x, hx, rfl⟩ := MorsePieces.exists_mem_Ioo_eq (contDiff_arcHeight T (strand e))
    (hE.mem e).2.1 (hE.regular e) (t := t) ⟨ht.1, ht.2⟩
  exact ⟨x, hx, rfl, edgePicture_pos_arcHeight hE e hx⟩

/-- The picture cut out of a tangle by its edges presents the tangle. -/
theorem edgePicture_presents (hE : T.IsEdgeCut strand a b) :
    (edgePicture T strand a b).Presents T := by
  refine ⟨a, b, hE.mem, hE.first, hE.last, fun e he => ?_, fun e => ⟨hE.regular e, ?_, rfl, rfl,
    fun x hx => edgePicture_pos_arcHeight hE e hx⟩⟩
  · obtain ⟨h, hs⟩ := he
    have hnext : (edgePicture T strand a b).next e = ⟨(e : ℕ) + 1, h⟩ := dif_pos h
    rw [hnext]
    exact hE.tip e h hs
  · exact decide_eq_true_iff

/-- An edge along which the height increases is ascending in the picture cut out by the edges,
from the height of its start to the height of its end. -/
theorem edgePicture_of_lt (e : Fin c)
    (hlt : T.arcHeight (strand e) (a e) < T.arcHeight (strand e) (b e)) :
    (edgePicture T strand a b).up e = true ∧
      (edgePicture T strand a b).lo e = T.arcHeight (strand e) (a e) ∧
      (edgePicture T strand a b).hi e = T.arcHeight (strand e) (b e) :=
  ⟨decide_eq_true hlt, min_eq_left hlt.le, max_eq_right hlt.le⟩

/-- An edge along which the height decreases is descending in the picture cut out by the edges,
from the height of its start to the height of its end. -/
theorem edgePicture_of_gt (e : Fin c)
    (hgt : T.arcHeight (strand e) (b e) < T.arcHeight (strand e) (a e)) :
    (edgePicture T strand a b).up e = false ∧
      (edgePicture T strand a b).lo e = T.arcHeight (strand e) (b e) ∧
      (edgePicture T strand a b).hi e = T.arcHeight (strand e) (a e) :=
  ⟨decide_eq_false (not_lt.2 hgt.le), min_eq_right hgt.le, max_eq_left hgt.le⟩

/-- The level of the critical point at the end of an ascending edge is the upper end of the
interval of heights of the edge. -/
theorem StringPicture.tipLevel_of_up {M : StringPicture m} {e : Fin M.c} (h : M.up e = true) :
    M.tipLevel e = M.hi e := by
  simp [StringPicture.tipLevel, Picture.tipLevel, h]

/-- The level of the critical point at the end of a descending edge is the lower end of the
interval of heights of the edge. -/
theorem StringPicture.tipLevel_of_not_up {M : StringPicture m} {e : Fin M.c}
    (h : M.up e = false) : M.tipLevel e = M.lo e := by
  simp [StringPicture.tipLevel, Picture.tipLevel, h]

/-- The height at the distance `u ^ 2` from the critical point at the end of an ascending edge
lies below the upper end of the edge. -/
theorem StringPicture.tipHeight_of_up {M : StringPicture m} {e : Fin M.c} (h : M.up e = true)
    (u : ℝ) : M.tipHeight e u = M.hi e - u ^ 2 := by
  simp [StringPicture.tipHeight, Picture.tipHeight, h]

/-- The height at the distance `u ^ 2` from the critical point at the end of a descending edge
lies above the lower end of the edge. -/
theorem StringPicture.tipHeight_of_not_up {M : StringPicture m} {e : Fin M.c}
    (h : M.up e = false) (u : ℝ) : M.tipHeight e u = M.lo e + u ^ 2 := by
  simp [StringPicture.tipHeight, Picture.tipHeight, h]

/-- The chart at a critical point between two edges `e` and `e'` of a cut of a Morse tangle, `e'`
starting where `e` ends: in the picture cut out by the edges, the two edges have opposite
directions and end on the level of the critical point between them, and there are a smooth curve
`f` in the plane with nonzero velocity at `0`, starting at the critical point, and a `δ > 0` such
that for `0 < u ≤ δ` the height at the distance `u ^ 2` from the critical level is a height of
both edges, at which `e` is at `f (-u)` and `e'` at `f u`. -/
theorem exists_tipChart_aux (hM : T.IsMorse) (hE : T.IsEdgeCut strand a b) (e e' : Fin c)
    (hs : strand e' = strand e) (hae' : a e' = b e)
    (hcrit : deriv (T.arcHeight (strand e)) (b e) = 0) (hb01 : b e ∈ Ioo (0 : ℝ) 1) :
    ∃ (f : ℝ → ℂ) (δ : ℝ), ContDiff ℝ ∞ f ∧ deriv f 0 ≠ 0 ∧ 0 < δ ∧
      f 0 = stringLinkIntegral.planar T (strand e) (b e) ∧
      (edgePicture T strand a b).up e' = !(edgePicture T strand a b).up e ∧
      ((edgePicture T strand a b).up e = true →
        (edgePicture T strand a b).hi e' = (edgePicture T strand a b).hi e) ∧
      ((edgePicture T strand a b).up e = false →
        (edgePicture T strand a b).lo e' = (edgePicture T strand a b).lo e) ∧
      (edgePicture T strand a b).tipLevel e = T.arcHeight (strand e) (b e) ∧
      ∀ u ∈ Ioc (0 : ℝ) δ,
        (edgePicture T strand a b).Alive e ((edgePicture T strand a b).tipHeight e u) ∧
        (edgePicture T strand a b).Alive e' ((edgePicture T strand a b).tipHeight e u) ∧
        (edgePicture T strand a b).pos e ((edgePicture T strand a b).tipHeight e u) = f (-u) ∧
        (edgePicture T strand a b).pos e' ((edgePicture T strand a b).tipHeight e u) = f u := by
  have hr : 0 < min (b e - a e) (b e' - a e') :=
    lt_min (sub_pos.2 (hE.mem e).2.1) (sub_pos.2 (hE.mem e').2.1)
  obtain ⟨φ, f, δ, hφ, hφ0, hf, hfdef, hf0, hδ, hφu⟩ :=
    hM.exists_tip (strand e) (Ioo_subset_Icc_self hb01) hcrit hr
  -- the two points at the distance `u ^ 2` from the critical level
  have hpts : ∀ u ∈ Ioc (0 : ℝ) δ, φ (-u) ∈ Ioo (a e) (b e) ∧ φ u ∈ Ioo (a e') (b e') := by
    intro u hu
    have h1 := (hφu (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).1
    have h2 := (hφu u ⟨by linarith [hu.1], hu.2⟩).1
    have h3 : φ (-u) < b e := hφ0 ▸ hφ.strictMono (by linarith [hu.1])
    have h4 : b e < φ u := hφ0 ▸ hφ.strictMono hu.1
    rw [abs_lt] at h1 h2
    refine ⟨⟨?_, h3⟩, ⟨by rw [hae']; exact h4, ?_⟩⟩
    · linarith [h1.1, min_le_left (b e - a e) (b e' - a e')]
    · linarith [h2.2, min_le_right (b e - a e) (b e' - a e')]
  have hval : ∀ u ∈ Ioc (0 : ℝ) δ,
      T.arcHeight (strand e) (φ (-u)) = T.arcHeight (strand e) (b e) +
        SignType.sign (deriv (deriv (T.arcHeight (strand e))) (b e)) * u ^ 2 ∧
      T.arcHeight (strand e') (φ u) = T.arcHeight (strand e) (b e) +
        SignType.sign (deriv (deriv (T.arcHeight (strand e))) (b e)) * u ^ 2 := by
    intro u hu
    have h1 := (hφu (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).2
    have h2 := (hφu u ⟨by linarith [hu.1], hu.2⟩).2
    rw [neg_sq] at h1
    rw [hs]
    exact ⟨h1, h2⟩
  have hf0' : f 0 = stringLinkIntegral.planar T (strand e) (b e) := by rw [hfdef, hφ0]
  have hposL : ∀ u ∈ Ioc (0 : ℝ) δ,
      (edgePicture T strand a b).pos e (T.arcHeight (strand e) (φ (-u))) = f (-u) := fun u hu => by
    rw [edgePicture_pos_arcHeight hE e (hpts u hu).1, hfdef]
  have hposR : ∀ u ∈ Ioc (0 : ℝ) δ,
      (edgePicture T strand a b).pos e' (T.arcHeight (strand e') (φ u)) = f u := fun u hu => by
    rw [edgePicture_pos_arcHeight hE e' (hpts u hu).2, hfdef, hs]
  have haL := fun u (hu : u ∈ Ioc (0 : ℝ) δ) => edgePicture_alive_arcHeight hE e (hpts u hu).1
  have haR := fun u (hu : u ∈ Ioc (0 : ℝ) δ) => edgePicture_alive_arcHeight hE e' (hpts u hu).2
  have hδmem : δ ∈ Ioc (0 : ℝ) δ := ⟨hδ, le_rfl⟩
  have hae : a e ∈ Icc (a e) (b e) := ⟨le_rfl, (hE.mem e).2.1.le⟩
  have hbe : b e ∈ Icc (a e) (b e) := ⟨(hE.mem e).2.1.le, le_rfl⟩
  have hae'' : a e' ∈ Icc (a e') (b e') := ⟨le_rfl, (hE.mem e').2.1.le⟩
  have hbe' : b e' ∈ Icc (a e') (b e') := ⟨(hE.mem e').2.1.le, le_rfl⟩
  have hH' : T.arcHeight (strand e') (a e') = T.arcHeight (strand e) (b e) := by rw [hs, hae']
  have hδ2 : 0 < δ ^ 2 := pow_pos hδ 2
  refine ⟨f, δ, hf, hf0, hδ, hf0', ?_⟩
  rcases lt_or_gt_of_ne (hM.1 (strand e) (b e) (Ioo_subset_Icc_self hb01) hcrit) with hneg | hpos
  · -- a maximum
    rw [sign_neg hneg] at hval
    simp only [SignType.coe_neg_one, neg_mul, one_mul] at hval
    have h1 : T.arcHeight (strand e) (a e) < T.arcHeight (strand e) (b e) := by
      rcases MorsePieces.strictMonoOn_or_strictAntiOn (contDiff_arcHeight T (strand e))
        (hE.regular e) with hm | hm
      · exact hm hae hbe (hE.mem e).2.1
      · have h2 := hm (Ioo_subset_Icc_self (hpts δ hδmem).1) hbe (hpts δ hδmem).1.2
        rw [(hval δ hδmem).1] at h2
        linarith
    have h2 : T.arcHeight (strand e') (b e') < T.arcHeight (strand e') (a e') := by
      rcases MorsePieces.strictMonoOn_or_strictAntiOn (contDiff_arcHeight T (strand e'))
        (hE.regular e') with hm | hm
      · have h2 := hm hae'' (Ioo_subset_Icc_self (hpts δ hδmem).2) (hpts δ hδmem).2.1
        rw [(hval δ hδmem).2, hH'] at h2
        linarith
      · exact hm hae'' hbe' (hE.mem e').2.1
    obtain ⟨hup, hlo, hhi⟩ := edgePicture_of_lt e h1
    obtain ⟨hup', hlo', hhi'⟩ := edgePicture_of_gt e' h2
    refine ⟨by rw [hup, hup']; rfl, fun _ => by rw [hhi, hhi', hH'],
      fun hcon => by rw [hup] at hcon; exact absurd hcon (by simp),
      by rw [StringPicture.tipLevel_of_up hup, hhi], fun u hu => ?_⟩
    have ht : (edgePicture T strand a b).tipHeight e u = T.arcHeight (strand e) (φ (-u)) := by
      rw [StringPicture.tipHeight_of_up hup, hhi, (hval u hu).1]
      ring
    have ht' : (edgePicture T strand a b).tipHeight e u = T.arcHeight (strand e') (φ u) := by
      rw [ht, (hval u hu).1, (hval u hu).2]
    refine ⟨ht ▸ haL u hu, ht' ▸ haR u hu, by rw [ht]; exact hposL u hu,
      by rw [ht']; exact hposR u hu⟩
  · -- a minimum
    rw [sign_pos hpos] at hval
    simp only [SignType.coe_one, one_mul] at hval
    have h1 : T.arcHeight (strand e) (b e) < T.arcHeight (strand e) (a e) := by
      rcases MorsePieces.strictMonoOn_or_strictAntiOn (contDiff_arcHeight T (strand e))
        (hE.regular e) with hm | hm
      · have h2 := hm (Ioo_subset_Icc_self (hpts δ hδmem).1) hbe (hpts δ hδmem).1.2
        rw [(hval δ hδmem).1] at h2
        linarith
      · exact hm hae hbe (hE.mem e).2.1
    have h2 : T.arcHeight (strand e') (a e') < T.arcHeight (strand e') (b e') := by
      rcases MorsePieces.strictMonoOn_or_strictAntiOn (contDiff_arcHeight T (strand e'))
        (hE.regular e') with hm | hm
      · exact hm hae'' hbe' (hE.mem e').2.1
      · have h2 := hm hae'' (Ioo_subset_Icc_self (hpts δ hδmem).2) (hpts δ hδmem).2.1
        rw [(hval δ hδmem).2, hH'] at h2
        linarith
    obtain ⟨hup, hlo, hhi⟩ := edgePicture_of_gt e h1
    obtain ⟨hup', hlo', hhi'⟩ := edgePicture_of_lt e' h2
    refine ⟨by rw [hup, hup']; rfl, fun hcon => by rw [hup] at hcon; exact absurd hcon (by simp),
      fun _ => by rw [hlo, hlo', hH'], by rw [StringPicture.tipLevel_of_not_up hup, hlo],
      fun u hu => ?_⟩
    have ht : (edgePicture T strand a b).tipHeight e u = T.arcHeight (strand e) (φ (-u)) := by
      rw [StringPicture.tipHeight_of_not_up hup, hlo, (hval u hu).1]
    have ht' : (edgePicture T strand a b).tipHeight e u = T.arcHeight (strand e') (φ u) := by
      rw [ht, (hval u hu).1, (hval u hu).2]
    refine ⟨ht ▸ haL u hu, ht' ▸ haR u hu, by rw [ht]; exact hposL u hu,
      by rw [ht']; exact hposR u hu⟩

/-- **The chart at the critical point between two edges.**  Let the edge `e` of a cut of a Morse
tangle be followed on its arc by the edge `next e`.  Then, in the picture cut out by the edges,
the two edges have opposite directions and end on the level of the critical point between them,
and there are a smooth curve `f` in the plane with nonzero velocity at `0`, starting at the
critical point, and a `δ > 0` such that for `0 < u ≤ δ` the height at the distance `u ^ 2` from
the critical level is a height of both edges, at which `e` is at `f (-u)` and `next e` at
`f u`. -/
theorem exists_tipChart (hM : T.IsMorse) (hE : T.IsEdgeCut strand a b) (e : Fin c)
    (htip : (edgePicture T strand a b).IsTip e) :
    ∃ (f : ℝ → ℂ) (δ : ℝ), ContDiff ℝ ∞ f ∧ deriv f 0 ≠ 0 ∧ 0 < δ ∧
      f 0 = stringLinkIntegral.planar T (strand e) (b e) ∧
      (edgePicture T strand a b).up ((edgePicture T strand a b).next e) =
        !(edgePicture T strand a b).up e ∧
      ((edgePicture T strand a b).up e = true →
        (edgePicture T strand a b).hi ((edgePicture T strand a b).next e) =
          (edgePicture T strand a b).hi e) ∧
      ((edgePicture T strand a b).up e = false →
        (edgePicture T strand a b).lo ((edgePicture T strand a b).next e) =
          (edgePicture T strand a b).lo e) ∧
      (edgePicture T strand a b).tipLevel e = T.arcHeight (strand e) (b e) ∧
      ∀ u ∈ Ioc (0 : ℝ) δ,
        (edgePicture T strand a b).Alive e ((edgePicture T strand a b).tipHeight e u) ∧
        (edgePicture T strand a b).Alive ((edgePicture T strand a b).next e)
          ((edgePicture T strand a b).tipHeight e u) ∧
        (edgePicture T strand a b).pos e ((edgePicture T strand a b).tipHeight e u) = f (-u) ∧
        (edgePicture T strand a b).pos ((edgePicture T strand a b).next e)
          ((edgePicture T strand a b).tipHeight e u) = f u := by
  obtain ⟨h, hs⟩ := htip
  have hnext : (edgePicture T strand a b).next e = ⟨(e : ℕ) + 1, h⟩ := dif_pos h
  rw [hnext]
  exact exists_tipChart_aux hM hE e ⟨(e : ℕ) + 1, h⟩ hs (hE.tip e h hs).1 (hE.tip e h hs).2
    (hE.tip_mem_Ioo e h hs)

/-! ### The ends of the strings of a string link -/

/-- The strings of a string link start at the top of the box. -/
theorem _root_.TangleB.IsStringLink.arcHeight_zero {p : Fin m → ℝ} (hT : T.IsStringLink p)
    (i : Fin m) : T.arcHeight i 0 = T.height :=
  congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hT.2 i).1

/-- The strings of a string link end at the bottom of the box. -/
theorem _root_.TangleB.IsStringLink.arcHeight_one {p : Fin m → ℝ} (hT : T.IsStringLink p)
    (i : Fin m) : T.arcHeight i 1 = 0 :=
  congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hT.2 i).2

/-- The `i`-th string of a string link over the points `p` starts over `p i`. -/
theorem _root_.TangleB.IsStringLink.planar_zero {p : Fin m → ℝ} (hT : T.IsStringLink p)
    (i : Fin m) : stringLinkIntegral.planar T i 0 = ((p i : ℝ) : ℂ) := by
  unfold stringLinkIntegral.planar
  rw [(hT.2 i).1]
  rfl

/-- The `i`-th string of a string link over the points `p` ends over `p i`. -/
theorem _root_.TangleB.IsStringLink.planar_one {p : Fin m → ℝ} (hT : T.IsStringLink p)
    (i : Fin m) : stringLinkIntegral.planar T i 1 = ((p i : ℝ) : ℂ) := by
  unfold stringLinkIntegral.planar
  rw [(hT.2 i).2]
  rfl

/-- The sign of a nonzero real number, as a real number, is `1` or `-1`. -/
theorem sign_eq_one_or_eq_neg_one {x : ℝ} (hx : x ≠ 0) :
    ((SignType.sign x : SignType) : ℝ) = 1 ∨ ((SignType.sign x : SignType) : ℝ) = -1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact Or.inr (by rw [sign_neg h]; simp)
  · exact Or.inl (by rw [sign_pos h]; simp)

/-- **The chart at the start of a string.**  Let `e` be an edge of a cut of a Morse string link
that starts at the parameter `0` of its string.  Then there are a smooth curve `g` in the plane,
starting at the point `p i` over which the string starts, and a `δ > 0` such that for
`0 < u ≤ δ` the point of the string at the depth `u ^ 2` under the top of the box that is near
the start of the string lies inside the edge `e`, at the position `g u`. -/
theorem exists_firstChart {p : Fin m → ℝ} (hT : T.IsStringLink p) (hM : T.IsMorse)
    (hE : T.IsEdgeCut strand a b) (e : Fin c) (ha : a e = 0) :
    ∃ (g : ℝ → ℂ) (δ : ℝ), ContDiff ℝ ∞ g ∧ g 0 = ((p (strand e) : ℝ) : ℂ) ∧ 0 < δ ∧
      ∀ u ∈ Ioc (0 : ℝ) δ, ∃ x ∈ Ioo (a e) (b e),
        T.arcHeight (strand e) x = T.height - u ^ 2 ∧
        stringLinkIntegral.planar T (strand e) x = g u := by
  have hb : 0 < b e := ha ▸ (hE.mem e).2.1
  have hH0 : T.arcHeight (strand e) 0 = T.height := hT.arcHeight_zero (strand e)
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hlt : ∀ x ∈ Ioo (a e) (b e), T.arcHeight (strand e) x < T.height := fun x hx =>
    (T.arcHeight_mem_Ioo (strand e) (hE.Ioo_subset e hx)).2
  by_cases hc : deriv (T.arcHeight (strand e)) 0 = 0
  · -- a critical end
    obtain ⟨φ, f, δ, hφ, hφ0, hf, hfdef, -, hδ, hφu⟩ := hM.exists_tip (strand e) h0mem hc hb
    refine ⟨f, δ, hf, by rw [hfdef, hφ0, hT.planar_zero], hδ, fun u hu => ?_⟩
    obtain ⟨h1, h2⟩ := hφu u ⟨by linarith [hu.1], hu.2⟩
    have h3 : 0 < φ u := hφ0 ▸ hφ.strictMono hu.1
    rw [sub_zero, abs_lt] at h1
    have hmem : φ u ∈ Ioo (a e) (b e) := ⟨ha ▸ h3, h1.2⟩
    refine ⟨φ u, hmem, ?_, (hfdef u).symm⟩
    have h4 := hlt _ hmem
    rw [h2, hH0] at h4 ⊢
    rcases sign_eq_one_or_eq_neg_one (hM.1 (strand e) 0 h0mem hc) with h5 | h5
    · rw [h5] at h4
      nlinarith [pow_pos hu.1 2]
    · rw [h5]
      ring
  · -- a regular end
    obtain ⟨σ, p', q', δσ, hσ, hp, hps, hsq, hq, hδ, hσ0, h1, h2, h3, h4⟩ :=
      MorsePieces.exists_localInverse_slab (contDiff_arcHeight T (strand e)) hc hb
    rw [hH0] at hσ0 h2
    have hanti : StrictAnti σ := by
      refine h4 (lt_of_le_of_ne (not_lt.1 fun hpos => ?_) hc)
      have hmono := h3 hpos
      obtain ⟨h5, h6, -⟩ := h2 (T.height + δσ / 2) (by
        rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ)
      have h7 : 0 < σ (T.height + δσ / 2) := hσ0 ▸ hmono (by linarith)
      have h8 := hlt _ ⟨ha ▸ h7, by linarith [h5.2]⟩
      rw [h6] at h8
      linarith
    have hδ' : 0 < min 1 (δσ / 2) := lt_min one_pos (half_pos hδ)
    refine ⟨fun u => stringLinkIntegral.planar T (strand e) (σ (T.height - u ^ 2)),
      min 1 (δσ / 2), (contDiff_planar T (strand e)).comp
        (hσ.comp (contDiff_const.sub (contDiff_id.pow 2))), ?_, hδ', fun u hu => ?_⟩
    · change stringLinkIntegral.planar T (strand e) (σ (T.height - 0 ^ 2)) = _
      rw [zero_pow two_ne_zero, sub_zero, hσ0, hT.planar_zero]
    · have hu1 : u ≤ 1 := hu.2.trans (min_le_left _ _)
      have hu2 : u ^ 2 < δσ := by
        have : u ≤ δσ / 2 := hu.2.trans (min_le_right _ _)
        nlinarith [hu.1]
      have hu3 : 0 < u ^ 2 := pow_pos hu.1 2
      obtain ⟨h5, h6, -⟩ := h2 (T.height - u ^ 2) (by
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos hu3]
        exact hu2)
      have h7 : 0 < σ (T.height - u ^ 2) := hσ0 ▸ hanti (by linarith)
      exact ⟨_, ⟨ha ▸ h7, by linarith [h5.2]⟩, h6, rfl⟩

/-- **The chart at the end of a string.**  Let `e` be an edge of a cut of a Morse string link that
ends at the parameter `1` of its string.  Then there are a smooth curve `g` in the plane, starting
at the point `p i` over which the string ends, and a `δ > 0` such that for `0 < u ≤ δ` the point
of the string at the height `u ^ 2` that is near the end of the string lies inside the edge `e`,
at the position `g u`. -/
theorem exists_lastChart {p : Fin m → ℝ} (hT : T.IsStringLink p) (hM : T.IsMorse)
    (hE : T.IsEdgeCut strand a b) (e : Fin c) (hb : b e = 1) :
    ∃ (g : ℝ → ℂ) (δ : ℝ), ContDiff ℝ ∞ g ∧ g 0 = ((p (strand e) : ℝ) : ℂ) ∧ 0 < δ ∧
      ∀ u ∈ Ioc (0 : ℝ) δ, ∃ x ∈ Ioo (a e) (b e),
        T.arcHeight (strand e) x = u ^ 2 ∧
        stringLinkIntegral.planar T (strand e) x = g u := by
  have ha : 0 < 1 - a e := sub_pos.2 (hb ▸ (hE.mem e).2.1)
  have hH1 : T.arcHeight (strand e) 1 = 0 := hT.arcHeight_one (strand e)
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hgt : ∀ x ∈ Ioo (a e) (b e), 0 < T.arcHeight (strand e) x := fun x hx =>
    (T.arcHeight_mem_Ioo (strand e) (hE.Ioo_subset e hx)).1
  by_cases hc : deriv (T.arcHeight (strand e)) 1 = 0
  · -- a critical end
    obtain ⟨φ, f, δ, hφ, hφ0, hf, hfdef, -, hδ, hφu⟩ := hM.exists_tip (strand e) h1mem hc ha
    refine ⟨fun u => f (-u), δ, hf.comp contDiff_neg, ?_, hδ, fun u hu => ?_⟩
    · change f (-0) = _
      rw [neg_zero, hfdef, hφ0, hT.planar_one]
    · obtain ⟨h1, h2⟩ := hφu (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have h3 : φ (-u) < 1 := hφ0 ▸ hφ.strictMono (by linarith [hu.1])
      rw [abs_lt] at h1
      have hmem : φ (-u) ∈ Ioo (a e) (b e) := ⟨by linarith [h1.1], hb ▸ h3⟩
      refine ⟨φ (-u), hmem, ?_, (hfdef (-u)).symm⟩
      have h4 := hgt _ hmem
      rw [h2, hH1, neg_sq] at h4 ⊢
      rcases sign_eq_one_or_eq_neg_one (hM.1 (strand e) 1 h1mem hc) with h5 | h5
      · rw [h5]
        ring
      · rw [h5] at h4
        nlinarith [pow_pos hu.1 2]
  · -- a regular end
    obtain ⟨σ, p', q', δσ, hσ, hp, hps, hsq, hq, hδ, hσ0, h1, h2, h3, h4⟩ :=
      MorsePieces.exists_localInverse_slab (contDiff_arcHeight T (strand e)) hc ha
    rw [hH1] at hσ0 h2
    have hanti : StrictAnti σ := by
      refine h4 (lt_of_le_of_ne (not_lt.1 fun hpos => ?_) hc)
      have hmono := h3 hpos
      obtain ⟨h5, h6, -⟩ := h2 (-(δσ / 2)) (by
        rw [sub_zero, abs_neg, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ)
      have h7 : σ (-(δσ / 2)) < 1 := hσ0 ▸ hmono (by linarith)
      have h8 := hgt _ ⟨by linarith [h5.1], hb ▸ h7⟩
      rw [h6] at h8
      linarith
    have hδ' : 0 < min 1 (δσ / 2) := lt_min one_pos (half_pos hδ)
    refine ⟨fun u => stringLinkIntegral.planar T (strand e) (σ (u ^ 2)),
      min 1 (δσ / 2), (contDiff_planar T (strand e)).comp (hσ.comp (contDiff_id.pow 2)), ?_, hδ',
      fun u hu => ?_⟩
    · change stringLinkIntegral.planar T (strand e) (σ (0 ^ 2)) = _
      rw [zero_pow two_ne_zero, hσ0, hT.planar_one]
    · have hu1 : u ≤ 1 := hu.2.trans (min_le_left _ _)
      have hu2 : u ^ 2 < δσ := by
        have : u ≤ δσ / 2 := hu.2.trans (min_le_right _ _)
        nlinarith [hu.1]
      have hu3 : 0 < u ^ 2 := pow_pos hu.1 2
      obtain ⟨h5, h6, -⟩ := h2 (u ^ 2) (by
        rw [sub_zero, abs_of_pos hu3]
        exact hu2)
      have h7 : σ (u ^ 2) < 1 := hσ0 ▸ hanti hu3
      exact ⟨_, ⟨by linarith [h5.1], hb ▸ h7⟩, h6, rfl⟩

/-- An edge that starts at the start of a string of a string link descends from the top of the
box. -/
theorem edgePicture_first {p : Fin m → ℝ} (hT : T.IsStringLink p) (hE : T.IsEdgeCut strand a b)
    (e : Fin c) (ha : a e = 0) :
    (edgePicture T strand a b).up e = false ∧ (edgePicture T strand a b).hi e = T.height := by
  have h1 : T.arcHeight (strand e) (a e) = T.height := by rw [ha, hT.arcHeight_zero]
  have h2 : T.arcHeight (strand e) (b e) ≤ T.height :=
    (T.arcHeight_mem_Icc (strand e) ⟨(hE.mem e).1.trans (hE.mem e).2.1.le, (hE.mem e).2.2⟩).2
  exact ⟨decide_eq_false (not_lt.2 (h1 ▸ h2)), (max_eq_left (h1 ▸ h2)).trans h1⟩

/-- An edge that ends at the end of a string of a string link descends to the bottom of the
box. -/
theorem edgePicture_last {p : Fin m → ℝ} (hT : T.IsStringLink p) (hE : T.IsEdgeCut strand a b)
    (e : Fin c) (hb : b e = 1) :
    (edgePicture T strand a b).up e = false ∧ (edgePicture T strand a b).lo e = 0 := by
  have h1 : T.arcHeight (strand e) (b e) = 0 := by rw [hb, hT.arcHeight_one]
  have h2 : 0 ≤ T.arcHeight (strand e) (a e) :=
    (T.arcHeight_mem_Icc (strand e) ⟨(hE.mem e).1, (hE.mem e).2.1.le.trans (hE.mem e).2.2⟩).1
  exact ⟨decide_eq_false (not_lt.2 (h1 ▸ h2)), (min_eq_right (h1 ▸ h2)).trans h1⟩

/-- **The picture cut out of a Morse string link by its edges** has the properties of the
pictures of Morse string links. -/
theorem edgePicture_isMorseLike {p : Fin m → ℝ} (hT : T.IsStringLink p) (hM : T.IsMorse)
    (hE : T.IsEdgeCut strand a b) :
    (edgePicture T strand a b).IsMorseLike T.height (fun i => ((p i : ℝ) : ℂ)) := by
  have hIcc : ∀ e, ∀ x ∈ Ioo (a e) (b e), x ∈ Icc (0 : ℝ) 1 := fun e x hx =>
    Ioo_subset_Icc_self (hE.Ioo_subset e hx)
  have hbIcc : ∀ e, b e ∈ Icc (0 : ℝ) 1 := fun e =>
    ⟨(hE.mem e).1.trans (hE.mem e).2.1.le, (hE.mem e).2.2⟩
  -- the charts at the critical points
  have htc : ∀ e : Fin c, ∃ (f : ℝ → ℂ) (δ : ℝ), 0 < δ ∧
      ((edgePicture T strand a b).IsTip e → ContDiff ℝ ∞ f ∧ deriv f 0 ≠ 0 ∧
        f 0 = stringLinkIntegral.planar T (strand e) (b e) ∧
        (edgePicture T strand a b).up ((edgePicture T strand a b).next e) =
          !(edgePicture T strand a b).up e ∧
        ((edgePicture T strand a b).up e = true →
          (edgePicture T strand a b).hi ((edgePicture T strand a b).next e) =
            (edgePicture T strand a b).hi e) ∧
        ((edgePicture T strand a b).up e = false →
          (edgePicture T strand a b).lo ((edgePicture T strand a b).next e) =
            (edgePicture T strand a b).lo e) ∧
        (edgePicture T strand a b).tipLevel e = T.arcHeight (strand e) (b e) ∧
        ∀ u ∈ Ioc (0 : ℝ) δ,
          (edgePicture T strand a b).Alive e ((edgePicture T strand a b).tipHeight e u) ∧
          (edgePicture T strand a b).Alive ((edgePicture T strand a b).next e)
            ((edgePicture T strand a b).tipHeight e u) ∧
          (edgePicture T strand a b).pos e ((edgePicture T strand a b).tipHeight e u) = f (-u) ∧
          (edgePicture T strand a b).pos ((edgePicture T strand a b).next e)
            ((edgePicture T strand a b).tipHeight e u) = f u) := by
    intro e
    by_cases htip : (edgePicture T strand a b).IsTip e
    · obtain ⟨f, δ, h1, h2, h3, h4⟩ := exists_tipChart hM hE e htip
      exact ⟨f, δ, h3, fun _ => ⟨h1, h2, h4⟩⟩
    · exact ⟨fun _ => 0, 1, one_pos, fun h => absurd h htip⟩
  choose f δ hδ hf using htc
  obtain ⟨δ₀, hδ₀, hδle⟩ := MorsePieces.exists_pos_forall_le δ hδ
  -- the charts at the ends of the strings
  have hfc : ∀ e : Fin c, ∃ (g : ℝ → ℂ) (δ : ℝ), 0 < δ ∧
      ((edgePicture T strand a b).IsFirst e → ContDiff ℝ ∞ g ∧ g 0 = ((p (strand e) : ℝ) : ℂ) ∧
        ∀ u ∈ Ioc (0 : ℝ) δ, ∃ x ∈ Ioo (a e) (b e),
          T.arcHeight (strand e) x = T.height - u ^ 2 ∧
          stringLinkIntegral.planar T (strand e) x = g u) := by
    intro e
    by_cases hfirst : (edgePicture T strand a b).IsFirst e
    · obtain ⟨g, δ, h1, h2, h3, h4⟩ := exists_firstChart hT hM hE e (hE.first e hfirst)
      exact ⟨g, δ, h3, fun _ => ⟨h1, h2, h4⟩⟩
    · exact ⟨fun _ => 0, 1, one_pos, fun h => absurd h hfirst⟩
  choose g₀ η₀ hη₀ hg₀ using hfc
  obtain ⟨η₀', hη₀', hη₀le⟩ := MorsePieces.exists_pos_forall_le η₀ hη₀
  have hlc : ∀ e : Fin c, ∃ (g : ℝ → ℂ) (δ : ℝ), 0 < δ ∧
      (¬ (edgePicture T strand a b).IsTip e → ContDiff ℝ ∞ g ∧ g 0 = ((p (strand e) : ℝ) : ℂ) ∧
        ∀ u ∈ Ioc (0 : ℝ) δ, ∃ x ∈ Ioo (a e) (b e),
          T.arcHeight (strand e) x = u ^ 2 ∧
          stringLinkIntegral.planar T (strand e) x = g u) := by
    intro e
    by_cases hlast : (edgePicture T strand a b).IsTip e
    · exact ⟨fun _ => 0, 1, one_pos, fun h => absurd hlast h⟩
    · obtain ⟨g, δ, h1, h2, h3, h4⟩ := exists_lastChart hT hM hE e (hE.last e hlast)
      exact ⟨g, δ, h3, fun _ => ⟨h1, h2, h4⟩⟩
  choose g₁ η₁ hη₁ hg₁ using hlc
  obtain ⟨η₁', hη₁', hη₁le⟩ := MorsePieces.exists_pos_forall_le η₁ hη₁
  refine
    { strand_mono := hE.strand_mono
      strand_surj := hE.strand_surj
      lo_lt_hi := fun e => ?_
      up_next := fun e htip => (hf e htip).2.2.2.1
      hi_next := fun e htip => (hf e htip).2.2.2.2.1
      lo_next := fun e htip => (hf e htip).2.2.2.2.2.1
      tipLevel_mem := fun e htip => ?_
      first := fun e hfirst => edgePicture_first hT hE e (hE.first e hfirst)
      last := fun e hlast => edgePicture_last hT hE e (hE.last e hlast)
      smooth := fun e => (contDiff_planar T (strand e)).comp_contDiffOn
        (MorsePieces.contDiffOn_invFunOn (contDiff_arcHeight T _) (hE.mem e).2.1 (hE.regular e))
      pos_ne := fun e g t hne he hg => ?_
      tips := ⟨f, δ₀, hδ₀, fun e htip => ?_, fun e g htip _ _ hg => ?_,
        fun e e' htip htip' hne hlev => ?_⟩
      ends := ⟨g₀, g₁, min η₀' η₁', lt_min hη₀' hη₁', fun e hfirst => ?_, fun e hlast => ?_⟩ }
  · -- each edge has heights
    refine min_lt_max.2 fun heq => ?_
    have := MorsePieces.injOn_Icc (contDiff_arcHeight T (strand e)) (hE.regular e)
      ⟨le_rfl, (hE.mem e).2.1.le⟩ ⟨(hE.mem e).2.1.le, le_rfl⟩ heq
    exact (hE.mem e).2.1.ne this
  · -- the critical points lie strictly inside the box
    rw [(hf e htip).2.2.2.2.2.2.1]
    obtain ⟨h, hs⟩ := htip
    exact T.arcHeight_mem_Ioo (strand e) (hE.tip_mem_Ioo e h hs)
  · -- different edges are at different positions
    obtain ⟨x, hx, hxt, hpx⟩ := edgePicture_exists_of_alive hE e he
    obtain ⟨y, hy, hyt, hpy⟩ := edgePicture_exists_of_alive hE g hg
    rw [hpx, hpy]
    refine T.planar_ne_of_arcHeight_eq (hIcc e x hx) (hIcc g y hy) (fun heq => ?_)
      (hxt.trans hyt.symm)
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    exact hne (hE.eq_of_mem_of_mem h1 hx (h2 ▸ Ioo_subset_Icc_self hy))
  · -- the chart at a critical point
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hf e htip
    have hδ2 : δ₀ ^ 2 ≤ δ e ^ 2 := pow_le_pow_left₀ hδ₀.le (hδle e) 2
    obtain ⟨ha1, ha2, -, -⟩ := h8 (δ e) ⟨hδ e, le_rfl⟩
    refine ⟨h1, h2, ?_, ?_, fun u hu => ?_⟩
    · rcases Bool.eq_false_or_eq_true ((edgePicture T strand a b).up e) with hup | hup
      · rw [StringPicture.tipHeight_of_up hup] at ha1
        linarith [ha1.1]
      · rw [StringPicture.tipHeight_of_not_up hup] at ha1
        linarith [ha1.2]
    · rcases Bool.eq_false_or_eq_true ((edgePicture T strand a b).up e) with hup | hup
      · rw [StringPicture.tipHeight_of_up hup, ← h5 hup] at ha2
        linarith [ha2.1]
      · rw [StringPicture.tipHeight_of_not_up hup, ← h6 hup] at ha2
        linarith [ha2.2]
    · obtain ⟨-, -, h9, h10⟩ := h8 u ⟨hu.1, hu.2.le.trans (hδle e)⟩
      exact ⟨h9, h10⟩
  · -- no other edge passes through a critical point
    obtain ⟨-, -, h3, -, -, -, h7, -⟩ := hf e htip
    obtain ⟨x, hx, hxt, hpx⟩ := edgePicture_exists_of_alive hE g hg
    rw [hpx, h3]
    intro heq
    obtain ⟨h1, h2⟩ := T.eq_of_planar_eq_of_arcHeight_eq (hIcc g x hx) (hbIcc e) heq
      (hxt.trans h7)
    obtain ⟨h, hs⟩ := htip
    refine hE.regular g x hx ?_
    rw [h1, h2]
    exact (hE.tip e h hs).2
  · -- different critical points are at different positions
    obtain ⟨-, -, h3, -, -, -, h7, -⟩ := hf e htip
    obtain ⟨-, -, h3', -, -, -, h7', -⟩ := hf e' htip'
    rw [h3, h3']
    intro heq
    obtain ⟨h1, h2⟩ := T.eq_of_planar_eq_of_arcHeight_eq (hbIcc e) (hbIcc e') heq
      (h7.symm.trans (hlev.trans h7'))
    exact hne (hE.eq_of_end_eq h1 h2)
  · -- the chart at the start of a string
    obtain ⟨h1, h2, h3⟩ := hg₀ e hfirst
    obtain ⟨-, hhi⟩ := edgePicture_first hT hE e (hE.first e hfirst)
    refine ⟨h1, h2, ?_, fun u hu => ?_⟩
    · obtain ⟨x, hx, hxt, -⟩ := h3 (η₀ e) ⟨hη₀ e, le_rfl⟩
      have h4 := (edgePicture_alive_arcHeight hE e hx).1
      rw [hxt, ← hhi] at h4
      have h5 : min η₀' η₁' ^ 2 ≤ η₀ e ^ 2 :=
        pow_le_pow_left₀ (lt_min hη₀' hη₁').le ((min_le_left _ _).trans (hη₀le e)) 2
      linarith
    · obtain ⟨x, hx, hxt, hpx⟩ := h3 u ⟨hu.1, hu.2.le.trans ((min_le_left _ _).trans (hη₀le e))⟩
      rw [hhi, ← hxt, edgePicture_pos_arcHeight hE e hx, hpx]
  · -- the chart at the end of a string
    obtain ⟨h1, h2, h3⟩ := hg₁ e hlast
    obtain ⟨-, hlo⟩ := edgePicture_last hT hE e (hE.last e hlast)
    refine ⟨h1, h2, ?_, fun u hu => ?_⟩
    · obtain ⟨x, hx, hxt, -⟩ := h3 (η₁ e) ⟨hη₁ e, le_rfl⟩
      have h4 := (edgePicture_alive_arcHeight hE e hx).2
      rw [hxt] at h4
      have h5 : min η₀' η₁' ^ 2 ≤ η₁ e ^ 2 :=
        pow_le_pow_left₀ (lt_min hη₀' hη₁').le ((min_le_right _ _).trans (hη₁le e)) 2
      rw [hlo]
      linarith
    · obtain ⟨x, hx, hxt, hpx⟩ := h3 u ⟨hu.1, hu.2.le.trans ((min_le_right _ _).trans (hη₁le e))⟩
      rw [hlo, zero_add, ← hxt, edgePicture_pos_arcHeight hE e hx, hpx]

/-- **The string picture of a Morse string link.**  A Morse string link is presented by a string
picture with the properties of the pictures of Morse string links, in the box of its height and
over its end points. -/
theorem exists_stringPicture {p : Fin m → ℝ} (hT : T.IsStringLink p) (hM : T.IsMorse) :
    ∃ M : StringPicture m, M.Presents T ∧ M.IsMorseLike T.height (fun i => ((p i : ℝ) : ℂ)) := by
  obtain ⟨c, strand, a, b, hE⟩ := hM.exists_isEdgeCut
  exact ⟨edgePicture T strand a b, edgePicture_presents hE, edgePicture_isMorseLike hT hM hE⟩

end Milnor

end Kontsevich

end
