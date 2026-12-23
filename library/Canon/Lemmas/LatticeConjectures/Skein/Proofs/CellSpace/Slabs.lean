import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.BodyCoordinates
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.CellSpace.SlabFlags
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.SlabTube

/-!
# The slabs of a cellulated space

Let a chart of space carry the collar of each curve onto the points near its two-cell between the
levels of the inner body and one half, so that the angle is the place along the curve, the radius
a function of the share of the last two coordinates and the height the signed share of the
three-cell. Then the same coordinates reach the whole two-cell, and the inverse of these
coordinates, continued by the collar, is a slab.

## Main definitions

* `LatticeConjectures.Skein.shellRadius`: the radius of a share.
* `LatticeConjectures.Skein.ThickGraph.IsSlabAngle`: what is asked of the angles.
* `LatticeConjectures.Skein.ThickGraph.slabMap`: the slab.

## Main results

* `LatticeConjectures.Skein.ThickGraph.IsSlabAngle.exists_slabs`: the slabs.
-/

open CombinatorialMapB Function Set Topology Filter Real
open RibbonGraphB (outward)
open scoped unitInterval

noncomputable section

namespace LatticeConjectures.Skein

universe u

/-- The radius in a slab of the points at which two-cell and three-cell have the share `s`: one
at the inner level, one half at one half and zero at one. -/
def shellRadius (s : ℝ) : ℝ :=
  max (3 - 5 * s) (1 - s)

/-- The radius decreases. -/
theorem strictAnti_shellRadius : StrictAnti shellRadius := fun _ _ h =>
  max_lt_max (by linarith) (by linarith)

/-- The radius is continuous. -/
theorem continuous_shellRadius : Continuous shellRadius :=
  (continuous_const.sub (continuous_const.mul continuous_id)).max
    (continuous_const.sub continuous_id)

/-- The radius at the inner level. -/
theorem shellRadius_innerLevel : shellRadius innerLevel = 1 := by
  norm_num [shellRadius, innerLevel]

/-- The radius at one half. -/
theorem shellRadius_half : shellRadius (1 / 2) = 1 / 2 := by
  norm_num [shellRadius]

/-- The radius at one. -/
theorem shellRadius_one : shellRadius 1 = 0 := by
  norm_num [shellRadius]

/-- Up to one half the radius gives the level of the body. -/
theorem bodyLevel_eq_shellRadius {s : ℝ} (hs : innerLevel ≤ s) (hs' : s ≤ 1 / 2) :
    bodyLevel s = 3 / 4 - shellRadius s / 8 := by
  simp only [innerLevel] at hs
  rw [bodyLevel, innerLevel, max_eq_right (by linarith : (0 : ℝ) ≤ s - 2 / 5), shellRadius,
    max_eq_left (by linarith : 1 - s ≤ 3 - 5 * s)]
  ring

/-- The inner level as a share. -/
def innerShare : I :=
  ⟨innerLevel, by norm_num [innerLevel], by norm_num [innerLevel]⟩

/-- The radii of the shares from the inner level on lie between zero and one. -/
theorem shellRadius_mem {s : I} (hs : innerLevel ≤ (s : ℝ)) :
    shellRadius s ∈ Icc (0 : ℝ) 1 :=
  ⟨(sub_nonneg.2 s.2.2).trans (le_max_right ..),
    shellRadius_innerLevel ▸ strictAnti_shellRadius.antitone hs⟩

/-- Every radius up to one occurs. -/
theorem exists_shellRadius_eq {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∃ s : I, innerLevel ≤ (s : ℝ) ∧ shellRadius s = r := by
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc' (by norm_num [innerLevel])
    (continuous_shellRadius.continuousOn (s := Icc innerLevel 1))
    (by rw [shellRadius_innerLevel, shellRadius_one]; exact hr)
  exact ⟨⟨s, (innerShare.2.1).trans hs.1, hs.2⟩, hs.1, e⟩

namespace ThickGraph

open SimplexGluing

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} (G : ThickGraph Γ) (L : PlaquetteCurves Γ P)

/-- The height in its slab of a point near a two-cell. -/
def shellHeight (z : L.Flag × I × I × I) : ℝ :=
  3 * (outward (L.cellSide z.1) * (z.2.2.2 : ℝ))

/-- The part of the coordinates of points that the slab of `p` uses. -/
def slabChartDom (p : P) : Set (L.Flag × I × I × I) :=
  {z | L.cellOf z.1 = p ∧ innerLevel ≤ (z.2.1 : ℝ) ∧ (z.2.2.2 : ℝ) < 1 / 2}

/-- Angles for the points near two-cells that `j` carries from the collars: the points at one
place over the shares up to one half are at one angle, and all angles and heights occur. -/
structure IsSlabAngle (j : ℝ × ℝ × ℝ → L.cellulatedSpace) (ang : L.Flag → I → I → ℝ) : Prop where
  /-- The collar at the angle of a place. -/
  shell : ∀ f (a q : I), (q : ℝ) < 1 / 2 → ∀ s : I, innerLevel ≤ (s : ℝ) → (s : ℝ) < 1 / 2 →
    L.shellMap f s a q = j (G.slabTube L (L.cellOf f) (shellRadius s * cos (ang f a q),
      shellRadius s * sin (ang f a q), shellHeight L (f, s, a, q)))
  /-- Every angle and height. -/
  onto : ∀ p φ, ∀ w ∈ Ioo (-(3 / 2) : ℝ) (3 / 2), ∃ z ∈ slabChartDom L p,
    z.2.1 = innerShare ∧ shellHeight L z = w ∧
      L.shellMap z.1 z.2.1 z.2.2.1 z.2.2.2 = j (G.slabTube L p (cos φ, sin φ, w))

/-- The coordinates in its slab of a point near a two-cell. -/
def slabCoords (ang : L.Flag → I → I → ℝ) (z : L.Flag × I × I × I) : ℝ × ℝ × ℝ :=
  (shellRadius z.2.1 * cos (ang z.1 z.2.2.1 z.2.2.2),
    shellRadius z.2.1 * sin (ang z.1 z.2.2.1 z.2.2.2), shellHeight L z)

/-- The slab of a two-cell: the inverse of the coordinates, continued by the collar. -/
def slabMap (j : ℝ × ℝ × ℝ → L.cellulatedSpace) (ang : L.Flag → I → I → ℝ) (p : P) :
    ℝ × ℝ × ℝ → L.cellulatedSpace :=
  Function.extend (fun z : slabChartDom L p => slabCoords L ang z)
    (fun z : slabChartDom L p => L.shellMap z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2)
    fun q => j (G.slabTube L p q)

variable {G L} {j : ℝ × ℝ × ℝ → L.cellulatedSpace} {ang : L.Flag → I → I → ℝ}

/-- The share of the last two coordinates at a point near a two-cell. -/
theorem coordinate_shellMap (f : L.Flag) (s a q : I) :
    coordinate (c := L.change) 2 (L.shellMap f s a q) +
        coordinate (c := L.change) 3 (L.shellMap f s a q) = (s : ℝ) ∧
      coordinate (c := L.change) 3 (L.shellMap f s a q) = (s : ℝ) * q :=
  ⟨shellPoint_sum s a q, (shellPoint_val s a q).2.2.2⟩

/-- The size of a height is three times the share of the three-cell. -/
theorem abs_shellHeight (z : L.Flag × I × I × I) :
    |shellHeight L z| = 3 * (z.2.2.2 : ℝ) := by
  rw [shellHeight, abs_mul, abs_outward_mul _ z.2.2.2.2.1, abs_of_pos (by norm_num : (0 : ℝ) < 3)]

/-- The coordinates of a point are in the closed cylinder. -/
theorem slabCoords_mem {p : P} {z : L.Flag × I × I × I} (hz : z ∈ slabChartDom L p) :
    planarNorm (slabCoords L ang z) = shellRadius z.2.1 ∧ planarNorm (slabCoords L ang z) ≤ 1 ∧
      slabCoords L ang z ∈ slabWide := by
  obtain ⟨hr₀, hr₁⟩ := shellRadius_mem hz.2.1
  have hn : planarNorm (slabCoords L ang z) = shellRadius z.2.1 := planarNorm_polar hr₀ _ _
  refine ⟨hn, hn.trans_le hr₁, by linarith, ?_⟩
  have h := abs_shellHeight z
  have := hz.2.2
  exact abs_lt.1 (show |shellHeight L z| < 3 / 2 by linarith)

variable (hj : IsOpenEmbedding ((G.bodyAt (11 / 16)).domRestrict j))

include hj in
/-- The collar carried by the chart is an open embedding of the shell. -/
theorem isOpenEmbedding_tube (p : P) :
    IsOpenEmbedding
      ({q ∈ slabWide | 1 / 2 < planarNorm q}.domRestrict fun q => j (G.slabTube L p q)) := by
  set S : Set (ℝ × ℝ × ℝ) := {q ∈ slabWide | 1 / 2 < planarNorm q}
  have hmem : ∀ q : S, G.slabTube L p q ∈ G.bodyAt (11 / 16) := fun q =>
    slabTube_mem_bodyAt p q.2.1 q.2.2
  have htube : IsPositiveMap (G.slabTube L p) S := isPositiveMap_slabTube p
  have hopen : IsOpen S := ((isOpen_lt continuous_planarNorm continuous_const).inter
    (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))).inter
      (isOpen_lt continuous_const continuous_planarNorm)
  let τ : S → G.bodyAt (11 / 16) := fun q => ⟨G.slabTube L p q, hmem q⟩
  have hc : Continuous τ :=
    (continuousOn_iff_continuous_domRestrict.1 htube.contDiffOn.continuousOn).subtype_mk _
  have hτ : IsOpenEmbedding τ := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc
      (fun a b h => Subtype.ext (htube.injOn a.2 b.2 (congrArg Subtype.val h))) fun U hU => ?_
    obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
    have himage : IsOpen (G.slabTube L p '' (U' ∩ S)) :=
      htube.isOpen_image hopen (hU'.inter hopen) inter_subset_right
    convert himage.preimage continuous_subtype_val using 1
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, ⟨hq, q.2⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hqS⟩, e⟩
      exact ⟨⟨q, hqS⟩, hq, Subtype.ext e⟩
  exact hj.comp hτ

variable (ha : G.IsSlabAngle L j ang)

include hj ha

/-- The angles vary continuously. -/
theorem continuousOn_angle (f : L.Flag) :
    ContinuousOn (fun x : I × I => (cos (ang f x.1 x.2), sin (ang f x.1 x.2)))
      {x | (x.2 : ℝ) < 1 / 2} := by
  set S : Set (ℝ × ℝ × ℝ) := {q ∈ slabWide | 1 / 2 < planarNorm q}
  set Q : Set (I × I) := {x | (x.2 : ℝ) < 1 / 2}
  have hmem : ∀ x : Q, (cos (ang f x.1.1 x.1.2), sin (ang f x.1.1 x.1.2),
      shellHeight L (f, innerShare, x.1)) ∈ S := fun x => by
    have h := slabCoords_mem (ang := ang) (p := L.cellOf f) (z := (f, innerShare, x.1))
      ⟨rfl, le_rfl, x.2⟩
    simp only [slabCoords, innerShare, shellRadius_innerLevel, one_mul] at h
    exact ⟨h.2.2, h.1.symm ▸ by norm_num⟩
  let g : Q → S := fun x => ⟨_, hmem x⟩
  have hg : Continuous g := by
    refine (isOpenEmbedding_tube hj (L.cellOf f)).isInducing.continuous_iff.2 ?_
    refine ((L.continuous_shellMap f).comp
      ((continuous_const (y := innerShare)).prodMk continuous_subtype_val)).congr fun x => ?_
    have h := ha.shell f x.1.1 x.1.2 x.2 innerShare le_rfl (by norm_num [innerShare, innerLevel])
    simp only [innerShare, shellRadius_innerLevel, one_mul] at h
    exact h
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_subtype_val.comp hg).fst.prodMk (continuous_subtype_val.comp hg).snd.fst

/-- The coordinates are continuous below the share one half of the three-cell. -/
theorem continuousOn_slabCoords (f : L.Flag) :
    ContinuousOn (fun x : I × I × I => slabCoords L ang (f, x))
      {x | (x.2.2 : ℝ) < 1 / 2} := by
  have hang := (continuousOn_angle hj ha f).comp
    (continuous_snd.continuousOn (s := {x : I × I × I | (x.2.2 : ℝ) < 1 / 2})) fun x hx => hx
  have hr : ContinuousOn (fun x : I × I × I => shellRadius x.1) {x | (x.2.2 : ℝ) < 1 / 2} :=
    (continuous_shellRadius.comp (continuous_subtype_val.comp continuous_fst)).continuousOn
  have hw : Continuous fun x : I × I × I => shellHeight L (f, x) := by
    unfold shellHeight
    fun_prop
  exact (hr.mul hang.fst).prodMk ((hr.mul hang.snd).prodMk hw.continuousOn)

/-- Equal points near one two-cell have equal coordinates, and conversely. -/
theorem slabCoords_eq_iff {p : P} {z z' : L.Flag × I × I × I} (hz : z ∈ slabChartDom L p)
    (hz' : z' ∈ slabChartDom L p) :
    slabCoords L ang z = slabCoords L ang z' ↔
      L.shellMap z.1 z.2.1 z.2.2.1 z.2.2.2 = L.shellMap z'.1 z'.2.1 z'.2.2.1 z'.2.2.2 := by
  obtain ⟨f, s, a, q⟩ := z
  obtain ⟨g, s', a', q'⟩ := z'
  obtain ⟨hp, hs, hq⟩ := hz
  obtain ⟨hp', hs', hq'⟩ := hz'
  dsimp only at hp hs hq hp' hs' hq' ⊢
  have h0 : (0 : ℝ) < innerLevel := by norm_num [innerLevel]
  have hi : innerLevel < 1 / 2 := by norm_num [innerLevel]
  have hin : (innerShare : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨h0, show innerLevel < 1 by linarith⟩
  have hone : shellRadius (innerShare : ℝ) = 1 := shellRadius_innerLevel
  have key : ∀ {f : L.Flag} {a q : I}, L.cellOf f = p → (q : ℝ) < 1 / 2 →
      L.shellMap f innerShare a q = j (G.slabTube L p
        (cos (ang f a q), sin (ang f a q), shellHeight L (f, innerShare, a, q))) := by
    intro f a q hp hq
    have h := ha.shell f a q hq innerShare le_rfl hi
    rwa [hone, one_mul, one_mul, hp] at h
  constructor
  · intro h
    have hr : shellRadius s = shellRadius s' := by
      rw [← (slabCoords_mem (ang := ang) (z := (f, s, a, q)) ⟨hp, hs, hq⟩).1, h,
        (slabCoords_mem (ang := ang) (z := (g, s', a', q')) ⟨hp', hs', hq'⟩).1]
    obtain rfl : s = s' := Subtype.ext (strictAnti_shellRadius.injective hr)
    simp only [slabCoords, shellHeight, Prod.mk.injEq, mul_eq_mul_left_iff,
      OfNat.ofNat_ne_zero, or_false] at h
    obtain ⟨hc, hn, hw⟩ := h
    obtain ⟨hqq, hside⟩ := outward_mul_inj q.2.1 q'.2.1 hw
    obtain rfl : q = q' := Subtype.ext hqq
    rcases s.2.2.lt_or_eq with hs1 | hs1
    · have hpos : shellRadius s ≠ 0 := by
        rw [← shellRadius_one]
        exact (strictAnti_shellRadius hs1).ne'
      refine PlaquetteCurves.shellMap_congr hin ?_ s ⟨h0.trans_le hs, hs1⟩
      rw [key hp hq, key hp' hq', (hc.resolve_right hpos), (hn.resolve_right hpos)]
      simp only [shellHeight, hw]
    · obtain rfl : s = 1 := Subtype.ext hs1
      exact PlaquetteCurves.shellMap_one_eq (hp.trans hp'.symm) hside
  · intro h
    obtain ⟨rfl, rfl, -, hside, haa⟩ :=
      PlaquetteCurves.shellMap_eq_spec (h0.trans_le hs) (by linarith) h
    have hw : shellHeight L (f, s, a, q) = shellHeight L (g, s, a', q) := by
      rcases hside with e | e <;> simp [shellHeight, e]
    rcases s.2.2.lt_or_eq with hs1 | hs1
    · have hlow := PlaquetteCurves.shellMap_congr ⟨h0.trans_le hs, hs1⟩ h innerShare hin
      rw [key hp hq, key hp' hq'] at hlow
      have hmem : ∀ {f : L.Flag} {a : I}, L.cellOf f = p →
          (cos (ang f a q), sin (ang f a q), shellHeight L (f, innerShare, a, q)) ∈
            {z ∈ slabWide | 1 / 2 < planarNorm z} := fun {f a} hf => by
        have h := slabCoords_mem (ang := ang) (p := p) (z := (f, innerShare, a, q))
          ⟨hf, le_rfl, hq⟩
        simp only [slabCoords, hone, one_mul] at h
        exact ⟨h.2.2, h.1.symm ▸ by norm_num⟩
      have he := congrArg Subtype.val ((isOpenEmbedding_tube hj p).injective
        (a₁ := ⟨_, hmem hp⟩) (a₂ := ⟨_, hmem hp'⟩) hlow)
      simp only [Prod.mk.injEq] at he
      simp only [slabCoords, he.1, he.2.1, hw]
    · simp only [slabCoords, hs1, shellRadius_one, zero_mul, hw]

/-- The slab on the coordinates of a point is that point. -/
theorem slabMap_coords {p : P} {z : L.Flag × I × I × I} (hz : z ∈ slabChartDom L p) :
    G.slabMap L j ang p (slabCoords L ang z) =
      L.shellMap z.1 z.2.1 z.2.2.1 z.2.2.2 :=
  Function.FactorsThrough.extend_apply
    (g := fun z : slabChartDom L p => L.shellMap z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2)
    (fun a b h => (slabCoords_eq_iff hj ha a.2 b.2).1 h) _ ⟨z, hz⟩

/-- The coordinates fill the closed cylinder. -/
theorem exists_slabCoords_eq (p : P) {x : ℝ × ℝ × ℝ} (hx : x ∈ slabWide)
    (hr : planarNorm x ≤ 1) : ∃ z ∈ slabChartDom L p, slabCoords L ang z = x := by
  set φ := Complex.arg (planarPoint x)
  obtain ⟨⟨f, s₀, a, q⟩, ⟨hp, -, hq⟩, e, hw, hpoint⟩ := ha.onto p φ x.2.2 hx.2
  obtain rfl : s₀ = innerShare := e
  obtain ⟨s, hs, hsr⟩ := exists_shellRadius_eq ⟨planarNorm_nonneg x, hr⟩
  refine ⟨(f, s, a, q), ⟨hp, hs, hq⟩, ?_⟩
  dsimp only at hp hq hw hpoint
  have hi : innerLevel < 1 / 2 := by norm_num [innerLevel]
  have h := ha.shell f a q hq innerShare le_rfl hi
  rw [show shellRadius (innerShare : ℝ) = 1 from shellRadius_innerLevel, one_mul, one_mul, hp, hw,
    hpoint] at h
  have hmem : ∀ ψ : ℝ, (cos ψ, sin ψ, x.2.2) ∈ {z ∈ slabWide | 1 / 2 < planarNorm z} := fun ψ => by
    have hn := planarNorm_polar zero_le_one ψ x.2.2
    rw [one_mul, one_mul] at hn
    exact ⟨⟨by rw [hn]; norm_num, hx.2⟩, by rw [hn]; norm_num⟩
  have he := congrArg Subtype.val ((isOpenEmbedding_tube hj p).injective
    (a₁ := ⟨_, hmem φ⟩) (a₂ := ⟨_, hmem (ang f a q)⟩) h)
  simp only [Prod.mk.injEq] at he
  obtain ⟨hc, hn, -⟩ := he
  have hcoord : shellHeight L (f, s, a, q) = x.2.2 := hw
  simp only [slabCoords, hsr, ← hc, ← hn, hcoord, ← norm_planarPoint]
  exact Prod.ext (Complex.norm_mul_cos_arg _) (Prod.ext (Complex.norm_mul_sin_arg _) rfl)

/-- Beyond the radius one half the slab is the collar. -/
theorem slabMap_of_half_lt (p : P) {x : ℝ × ℝ × ℝ} (hx : x ∈ slabWide)
    (hr : 1 / 2 < planarNorm x) : G.slabMap L j ang p x = j (G.slabTube L p x) := by
  rcases le_or_gt (planarNorm x) 1 with h1 | h1
  · obtain ⟨⟨f, s, a, q⟩, hz, rfl⟩ := exists_slabCoords_eq hj ha p hx h1
    rw [slabMap_coords hj ha hz, (slabCoords_mem hz).1, ← shellRadius_half] at *
    have h := ha.shell f a q hz.2.2 s hz.2.1 (strictAnti_shellRadius.lt_iff_gt.1 hr)
    rw [hz.1] at h
    exact h
  · refine Function.extend_apply' _ _ _ ?_
    rintro ⟨⟨z, hz⟩, rfl⟩
    exact (slabCoords_mem (ang := ang) hz).2.1.not_gt h1

/-- The coordinates up to a share of the three-cell fill their part of the cylinder. -/
theorem mem_image_slabCoords (p : P) {c : ℝ} (hc : c ≤ 1 / 2) {x : ℝ × ℝ × ℝ}
    (hr : planarNorm x ≤ 1) (hw : |x.2.2| < 3 * c) :
    ∃ z ∈ slabChartDom L p, (z.2.2.2 : ℝ) ≤ c ∧ slabCoords L ang z = x := by
  obtain ⟨z, hz, e⟩ := exists_slabCoords_eq hj ha p
    (x := x) ⟨by linarith, abs_lt.1 (by linarith)⟩ hr
  refine ⟨z, hz, ?_, e⟩
  have h := abs_shellHeight z
  rw [show shellHeight L z = x.2.2 from congrArg (fun y : ℝ × ℝ × ℝ => y.2.2) e] at h
  linarith

/-- The slab is continuous on its domain. -/
theorem continuousOn_slabMap (p : P) : ContinuousOn (G.slabMap L j ang p) slabWide := by
  intro x hx
  rcases lt_or_ge (1 / 2) (planarNorm x) with hr | hr
  · refine ContinuousAt.continuousWithinAt ?_
    have hS : {q ∈ slabWide | 1 / 2 < planarNorm q} ∈ 𝓝 x :=
      Filter.inter_mem (((isOpen_lt continuous_planarNorm continuous_const).inter
          (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))).mem_nhds hx)
        ((isOpen_lt continuous_const continuous_planarNorm).mem_nhds hr)
    refine (ContinuousOn.continuousAt ?_ hS)
    exact (continuousOn_iff_continuous_domRestrict.2 (isOpenEmbedding_tube hj p).continuous).congr
      fun q hq => slabMap_of_half_lt hj ha p hq.1 hq.2
  · have := Fintype.ofFinite D
    obtain ⟨c, hwc, hc⟩ := exists_between (show |x.2.2| / 3 < 1 / 2 by
      linarith [abs_lt.2 hx.2])
    set K : L.Flag → Set (I × I × I) := fun f =>
      {y | L.cellOf f = p ∧ innerLevel ≤ (y.1 : ℝ) ∧ (y.2.2 : ℝ) ≤ c}
    have hK : ∀ f, IsClosed (K f) := fun f => by
      by_cases hf : L.cellOf f = p
      · simp only [K, hf, true_and]
        exact (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
          (isClosed_le (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
            continuous_const)
      · simp only [K, hf, false_and, Set.ofPred_false, isClosed_empty]
    set T : Set (ℝ × ℝ × ℝ) := ⋃ f, (fun y => slabCoords L ang (f, y)) '' K f
    have hdom : ∀ {f y}, y ∈ K f → (f, y) ∈ slabChartDom L p := fun {f y} hy =>
      ⟨hy.1, hy.2.1, hy.2.2.trans_lt hc⟩
    have hB : ∀ f, ContinuousOn (fun y => slabCoords L ang (f, y)) (K f) := fun f =>
      (continuousOn_slabCoords hj ha f).mono fun y hy => hy.2.2.trans_lt hc
    have hT : ContinuousOn (G.slabMap L j ang p) T := by
      refine continuousOn_iff_isClosed.2 fun A hA =>
        ⟨⋃ f, (fun y => slabCoords L ang (f, y)) ''
          (K f ∩ (fun y => L.shellMap f y.1 y.2.1 y.2.2) ⁻¹' A), ?_, ?_⟩
      · exact isClosed_iUnion_of_finite fun f => (((hK f).inter
          (hA.preimage (L.continuous_shellMap f))).isCompact.image_of_continuousOn
            ((hB f).mono inter_subset_left)).isClosed
      · refine Set.ext fun y => ⟨?_, ?_⟩
        · rintro ⟨hy, hy'⟩
          obtain ⟨f, z, hz, rfl⟩ := mem_iUnion.1 hy'
          rw [mem_preimage, slabMap_coords hj ha (hdom hz)] at hy
          exact ⟨mem_iUnion.2 ⟨f, z, ⟨hz, hy⟩, rfl⟩, hy'⟩
        · rintro ⟨hy, hy'⟩
          obtain ⟨f, z, ⟨hz, hzA⟩, rfl⟩ := mem_iUnion.1 hy
          exact ⟨by rwa [mem_preimage, slabMap_coords hj ha (hdom hz)], hy'⟩
    have hsub : {y : ℝ × ℝ × ℝ | planarNorm y < 1 ∧ |y.2.2| < 3 * c} ⊆ T := fun y hy => by
      obtain ⟨⟨f, z⟩, hz, hzc, e⟩ := mem_image_slabCoords hj ha p hc.le hy.1.le hy.2
      exact mem_iUnion.2 ⟨f, z, ⟨hz.1, hz.2.1, hzc⟩, e⟩
    exact (hT.continuousAt (mem_of_superset
      (((isOpen_lt continuous_planarNorm continuous_const).inter
      (isOpen_lt (continuous_snd.comp continuous_snd).abs continuous_const)).mem_nhds
        ⟨show planarNorm x < 1 by linarith, show |x.2.2| < 3 * c by linarith⟩)
      hsub)).continuousWithinAt

variable (hΩ : ∀ q ∈ G.collarBody, coordinate (c := L.change) 2 (j q) +
  coordinate (c := L.change) 3 (j q) < innerLevel)

include hΩ in
/-- Where a value of a slab lies tells the radius and the two-cell. -/
theorem slabMap_cases (p : P) {x : ℝ × ℝ × ℝ} (hx : x ∈ slabWide) :
    (1 < planarNorm x ∧ G.slabTube L p x ∈ G.collarBody ∧
        G.slabMap L j ang p x = j (G.slabTube L p x) ∧
        coordinate (c := L.change) 2 (G.slabMap L j ang p x) +
          coordinate (c := L.change) 3 (G.slabMap L j ang p x) < innerLevel) ∨
      ∃ z ∈ slabChartDom L p, planarNorm x ≤ 1 ∧ slabCoords L ang z = x ∧
        G.slabMap L j ang p x = L.shellMap z.1 z.2.1 z.2.2.1 z.2.2.2 ∧
        innerLevel ≤ coordinate (c := L.change) 2 (G.slabMap L j ang p x) +
          coordinate (c := L.change) 3 (G.slabMap L j ang p x) := by
  rcases le_or_gt (planarNorm x) 1 with h | h
  · obtain ⟨z, hz, rfl⟩ := exists_slabCoords_eq hj ha p hx h
    refine Or.inr ⟨z, hz, h, rfl, slabMap_coords hj ha hz, ?_⟩
    rw [slabMap_coords hj ha hz, (coordinate_shellMap ..).1]
    exact hz.2.1
  · have hmem := (slabTube_mem_collarBody_iff (G := G) (L := L) p hx (by linarith)).2 h
    have he := slabMap_of_half_lt hj ha p hx (by linarith)
    exact Or.inl ⟨h, hmem, he, he ▸ hΩ _ hmem⟩

include hΩ in
/-- Values of slabs agree at one two-cell and one point only. -/
theorem slabMap_inj {p p' : P} {x x' : ℝ × ℝ × ℝ} (hx : x ∈ slabWide) (hx' : x' ∈ slabWide)
    (h : G.slabMap L j ang p x = G.slabMap L j ang p' x') : p = p' ∧ x = x' := by
  rcases slabMap_cases hj ha hΩ p hx with ⟨hr, hm, e, hl⟩ | ⟨z, hz, -, rfl, e, hl⟩ <;>
    rcases slabMap_cases hj ha hΩ p' hx' with ⟨hr', hm', e', hl'⟩ | ⟨z', hz', -, rfl, e', hl'⟩
  · have hN : ∀ {q : P} {y : ℝ × ℝ × ℝ}, y ∈ slabWide → 1 < planarNorm y →
        G.slabTube L q y ∈ G.bodyAt (11 / 16) := fun hy hy' =>
      slabTube_mem_bodyAt _ hy (by linarith)
    have hinj := congrArg Subtype.val (hj.injective (a₁ := ⟨_, hN hx hr⟩) (a₂ := ⟨_, hN hx' hr'⟩)
      (e.symm.trans (h.trans e')))
    exact (slabTube_eq_iff hx (by linarith) hx' (by linarith)).1 hinj
  · exact absurd (h ▸ hl) (not_lt.2 hl')
  · exact absurd (h ▸ hl) (not_le.2 hl')
  · rw [e, e'] at h
    obtain ⟨-, -, hp, -⟩ := PlaquetteCurves.shellMap_eq_spec
      (lt_of_lt_of_le (by norm_num [innerLevel]) hz.2.1) (by linarith [hz.2.2]) h
    obtain rfl : p = p' := hz.1.symm.trans (hp.trans hz'.1)
    exact ⟨rfl, (slabCoords_eq_iff hj ha hz hz').2 h⟩

omit hΩ in
/-- Round the axis the image of a neighbourhood is a neighbourhood. -/
theorem image_slabMap_mem_nhds (p : P) {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ slabWide) (hr : planarNorm x ≤ 1 / 2) (hxU : x ∈ W) :
    slabWide.domRestrict (G.slabMap L j ang p) '' (Subtype.val ⁻¹' W) ∈
      𝓝 (G.slabMap L j ang p x) := by
  have := Fintype.ofFinite D
  obtain ⟨c, hwc, hc⟩ := exists_between (show |x.2.2| / 3 < 1 / 2 by
    linarith [abs_lt.2 hx.2])
  set K : L.Flag → Set (I × I × I) := fun f => {y | L.cellOf f = p ∧
    innerLevel ≤ (y.1 : ℝ) ∧ (y.2.2 : ℝ) ≤ c ∧ slabCoords L ang (f, y) ∉ W}
  set Z : Set L.cellulatedSpace :=
    ⋃ f, (fun y : I × I × I => L.shellMap f y.1 y.2.1 y.2.2) '' K f
  set others : Set L.cellulatedSpace :=
    ⋃ f ∈ {f : L.Flag | L.cellOf f ≠ p}, range (L.toCellulatedSpace f)
  have hclosed : IsClosed others := (Set.toFinite _).isClosed_biUnion fun f _ =>
    (isCompact_range (SimplexGluing.continuous_mk L.change f)).isClosed
  have hZ : IsClosed Z := isClosed_iUnion_of_finite fun f => by
    refine (IsClosed.isCompact ?_).image (L.continuous_shellMap f) |>.isClosed
    by_cases hf : L.cellOf f = p
    · simp only [K, hf, true_and]
      refine (isClosed_le continuous_const
        (continuous_subtype_val.comp continuous_fst)).and ?_
      have hQ : IsClosed {y : I × I × I | (y.2.2 : ℝ) ≤ c} := isClosed_le
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)) continuous_const
      exact ((continuousOn_slabCoords hj ha f).mono fun y hy =>
        lt_of_le_of_lt hy hc).preimage_isClosed_of_isClosed hQ hW.isClosed_compl
    · simp only [K, hf, false_and, Set.ofPred_false, isClosed_empty]
  set O : Set L.cellulatedSpace := {y | innerLevel < coordinate (c := L.change) 2 y +
      coordinate (c := L.change) 3 y} ∩ {y | coordinate (c := L.change) 3 y <
      c * (coordinate (c := L.change) 2 y + coordinate (c := L.change) 3 y)} ∩ othersᶜ ∩ Zᶜ
  have hO : IsOpen O := (((isOpen_lt continuous_const
    ((continuous_coordinate 2).add (continuous_coordinate 3))).inter
    (isOpen_lt (continuous_coordinate 3) (continuous_const.mul
      ((continuous_coordinate 2).add (continuous_coordinate 3))))).inter
    hclosed.isOpen_compl).inter hZ.isOpen_compl
  have h0 : (0 : ℝ) < innerLevel := by norm_num [innerLevel]
  refine mem_of_superset (hO.mem_nhds ?_) fun y hy => ?_
  · obtain ⟨⟨f, s, a, q⟩, hz, hzx⟩ := exists_slabCoords_eq hj ha p hx (by linarith)
    obtain ⟨hn, -, -⟩ := slabCoords_mem (ang := ang) hz
    rw [hzx] at hn
    have hs : innerLevel < (s : ℝ) := hz.2.1.lt_of_ne fun e => by
      rw [show shellRadius (s : ℝ) = 1 by rw [← e, shellRadius_innerLevel]] at hn
      linarith
    have hqc : (q : ℝ) < c := by
      have := abs_shellHeight (f, s, a, q) (L := L)
      rw [show shellHeight L (f, s, a, q) = x.2.2 from
        congrArg (fun y : ℝ × ℝ × ℝ => y.2.2) hzx] at this
      linarith
    rw [← hzx, slabMap_coords hj ha hz]
    obtain ⟨e₁, e₂⟩ := coordinate_shellMap (L := L) f s a q
    refine ⟨⟨⟨by rw [mem_ofPred_eq, e₁]; exact hs, ?_⟩, fun hmem => ?_⟩, fun hmem => ?_⟩
    · rw [mem_ofPred_eq, e₁, e₂, mul_comm c]
      exact mul_lt_mul_of_pos_left hqc (h0.trans hs)
    · obtain ⟨g, hg, t, ht⟩ := mem_iUnion₂.1 hmem
      obtain ⟨rfl, -⟩ := (L.toCellulatedSpace_eq_iff g f t (shellPoint s a q)).1 ht
      obtain ⟨-, -, hp, -⟩ := PlaquetteCurves.shellMap_eq_spec (h0.trans hs)
        (by linarith [hz.2.2]) (show L.shellMap f s a q = L.shellMap g s a q from ht.symm)
      exact hg (hp.symm.trans hz.1)
    · obtain ⟨g, y, hy, e⟩ := mem_iUnion.1 hmem
      have hzg : (g, y) ∈ slabChartDom L p := ⟨hy.1, hy.2.1, hy.2.2.1.trans_lt hc⟩
      exact hy.2.2.2 (((slabCoords_eq_iff hj ha hzg hz).2 e).trans hzx ▸ hxU)
  · obtain ⟨⟨⟨hl, h3⟩, hoth⟩, hnZ⟩ := hy
    obtain ⟨g, t, rfl⟩ : ∃ g t, L.toCellulatedSpace g t = y := SimplexGluing.exists_mk_eq _ y
    obtain ⟨s, a, q, rfl⟩ := exists_shellPoint_eq t (show 0 < t.1 2 + t.1 3 from h0.trans hl)
    obtain ⟨e₁, e₂⟩ := coordinate_shellMap (L := L) g s a q
    change innerLevel < _ at hl
    change _ < c * _ at h3
    rw [PlaquetteCurves.shellMap] at e₁ e₂
    rw [e₁] at hl
    rw [e₁, e₂, mul_comm c, mul_lt_mul_iff_of_pos_left (h0.trans hl)] at h3
    have hp : L.cellOf g = p := by
      by_contra hne
      exact hoth (mem_iUnion₂.2 ⟨g, hne, mem_range_self _⟩)
    have hz : (g, s, a, q) ∈ slabChartDom L p := ⟨hp, hl.le, h3.trans hc⟩
    have hin : slabCoords L ang (g, s, a, q) ∈ W := by
      by_contra hn
      exact hnZ (mem_iUnion.2 ⟨g, (s, a, q), ⟨hp, hl.le, h3.le, hn⟩, rfl⟩)
    exact ⟨⟨_, (slabCoords_mem hz).2.2⟩, hin, slabMap_coords hj ha hz⟩

include hΩ in
/-- A slab is an open embedding. -/
theorem isOpenEmbedding_slabMap (p : P) :
    IsOpenEmbedding (slabWide.domRestrict (G.slabMap L j ang p)) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.1 (continuousOn_slabMap hj ha p))
    (fun a b h => Subtype.ext (slabMap_inj hj ha hΩ a.2 b.2 h).2) fun U hU => ?_
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
  clear hU
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨⟨x, hx⟩, hxU, rfl⟩
  change x ∈ W at hxU
  change _ ∈ 𝓝 (G.slabMap L j ang p x)
  rcases lt_or_ge (1 / 2) (planarNorm x) with hr | hr
  · refine mem_of_superset (((isOpenEmbedding_tube hj p).isOpenMap _
      (hW.preimage continuous_subtype_val)).mem_nhds ⟨⟨x, hx, hr⟩,
        (show x ∈ W from hxU),
        (slabMap_of_half_lt hj ha p hx hr).symm⟩) ?_
    rintro _ ⟨⟨y, hy, hy'⟩, hyU, rfl⟩
    exact ⟨⟨y, hy⟩, hyU, slabMap_of_half_lt hj ha p hy hy'⟩
  · exact image_slabMap_mem_nhds hj ha p hW hx hr hxU

include hΩ in
/-- **The slabs.** Open embeddings with disjoint images that continue the collars inwards, stay
off the image of the body up to the radius one and reach the two-cells. -/
theorem IsSlabAngle.exists_slabs :
    ∃ slab : P → ℝ × ℝ × ℝ → L.cellulatedSpace,
      (∀ p, IsOpenEmbedding (slabWide.domRestrict (slab p))) ∧
      (Pairwise fun p p' => Disjoint (slab p '' slabWide) (slab p' '' slabWide)) ∧
      (∀ p, ∀ q ∈ slabWide, 1 / 2 < planarNorm q → slab p q = j (G.slabTube L p q)) ∧
      (∀ p, Disjoint (slab p '' {q ∈ slabWide | planarNorm q ≤ 1}) (j '' G.collarBody)) ∧
      ∀ y, coordinate (c := L.change) 3 y = 0 →
        innerLevel ≤ coordinate (c := L.change) 2 y + coordinate (c := L.change) 3 y →
        ∃ p, y ∈ slab p '' {q ∈ slabDom | |q.2.2| < 1 / 2} := by
  refine ⟨G.slabMap L j ang, isOpenEmbedding_slabMap hj ha hΩ, fun p p' hne => ?_,
    fun p q hq hr => slabMap_of_half_lt hj ha p hq hr, fun p => ?_, fun y h3 hl => ?_⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', h⟩
    exact hne (slabMap_inj hj ha hΩ hx' hx h).1.symm
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, ⟨hx, hr⟩, rfl⟩ ⟨q, hq, e⟩
    rcases slabMap_cases hj ha hΩ p hx with ⟨hr', -⟩ | ⟨-, -, -, -, -, hl⟩
    · exact hr.not_gt hr'
    · exact (hΩ q hq).not_ge (e ▸ hl)
  · obtain ⟨g, t, rfl⟩ : ∃ g t, L.toCellulatedSpace g t = y := SimplexGluing.exists_mk_eq _ y
    have h0 : (0 : ℝ) < innerLevel := by norm_num [innerLevel]
    obtain ⟨s, a, q, rfl⟩ := exists_shellPoint_eq t (show 0 < t.1 2 + t.1 3 from h0.trans_le hl)
    obtain ⟨e₁, e₂⟩ := coordinate_shellMap (L := L) g s a q
    rw [PlaquetteCurves.shellMap] at e₁ e₂
    rw [e₁] at hl
    rw [e₂, mul_eq_zero, or_iff_right (h0.trans_le hl).ne'] at h3
    have hz : (g, s, a, q) ∈ slabChartDom L (L.cellOf g) :=
      ⟨rfl, hl, show (q : ℝ) < 1 / 2 by rw [h3]; norm_num⟩
    obtain ⟨hn, hn1, -⟩ := slabCoords_mem (ang := ang) hz
    refine ⟨L.cellOf g, slabCoords L ang (g, s, a, q), ⟨⟨by linarith, ?_⟩, ?_⟩,
      slabMap_coords hj ha hz⟩ <;>
      simp [slabCoords, shellHeight, h3]

end ThickGraph

end LatticeConjectures.Skein
