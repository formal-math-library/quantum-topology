/-
The maps that carry the closure of a vertical strand onto a ring beside a line, as maps of cubes.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Sliding.Stage
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Sliding.RoundRing
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.BesideCube
import Canon.Lemmas.RibbonGraph.MovingPoints

/-!
# The cubes of the rings

The two maps onto the ring, with the line on the right and with the line on the left, keep the
orientation and are injective on the whole of space. They carry the closed cube into itself, off
the line, and they carry the horizontal line through `(1 / 2, 1 / 2, 9 / 16)` onto the one through
the centre. Before them, the affine map that lays the round meridian about this horizontal line
carries the closed cube into the open one and the vertical middle line into the horizontal one.
So both give coordinate cubes off the line, in which a deformation of a closed diagram is an
isotopy of the graph united with it.

## Main results

* `LatticeConjectures.Skein.injective_ringMap`, `LatticeConjectures.Skein.det3_ringMap_pos`:
  the maps onto the rings are embeddings of space that keep the orientation.
* `LatticeConjectures.Skein.ringMapRight_mem`, `LatticeConjectures.Skein.ringMapLeft_mem`: the
  images of the cube lie in the cube and miss the line.
* `LatticeConjectures.Skein.ringMapRight_snd_eq_iff`,
  `LatticeConjectures.Skein.ringMapLeft_snd_eq_iff`: the axes of the rings.
* `LatticeConjectures.Skein.isLooseIsotopic_beside_of_isDeformationWithin`: a deformation of a
  diagram in a cube inside a set gives an isotopy of the united graphs in the image of this set.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Exists
open RibbonSkein RibbonSkein.EmbeddedRibbonGraph
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace LatticeConjectures.Skein

/-! ### Embeddings of space -/

/-- The derivative of the map onto the ring is triangular with positive diagonal. -/
theorem fderiv_ringMap_triangular (e : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ y, 0 < deriv g y) (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (ringMap e g) p (1, 0, 0) = (1, 0, 0) ∧
      (∃ a, 0 < a ∧ fderiv ℝ (ringMap e g) p (0, 1, 0) = (0, a, 0)) ∧
        ∃ c h, 0 < h ∧ fderiv ℝ (ringMap e g) p (0, 0, 1) = (0, c, h) := by
  refine ⟨fderiv_ringMap_fst e hg p, ?_, ?_⟩
  all_goals obtain ⟨x, y, z⟩ := p
  all_goals have hd := ((contDiff_ringMap e hg).differentiable (by simp) (x, y, z)).hasFDerivAt
  · obtain ⟨hS0, hS1⟩ := spread_mem (ringHeight z)
    have hl : HasDerivAt (fun u : ℝ => ((x, u, z) : ℝ × ℝ × ℝ)) (0, 1, 0) y :=
      (hasDerivAt_const y x).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y z))
    have hu : HasDerivAt (fun u : ℝ => e + u / 2) (1 / 2) y :=
      ((hasDerivAt_id y).div_const 2).const_add e
    have hm : HasDerivAt (fun u : ℝ => (1 - spread (ringHeight z)) * (e + u / 2) +
        spread (ringHeight z) * g (e + u / 2))
        ((1 - spread (ringHeight z)) * (1 / 2) +
          spread (ringHeight z) * (deriv g (e + y / 2) * (1 / 2))) y :=
      (hu.const_mul _).add
        (((hg.differentiable (by simp) _).hasDerivAt.comp y hu).const_mul _)
    have h' : HasDerivAt (ringMap e g ∘ fun u : ℝ => ((x, u, z) : ℝ × ℝ × ℝ)) _ y :=
      (hasDerivAt_const y x).prodMk (hm.prodMk (hasDerivAt_const y (ringHeight z)))
    refine ⟨_, ?_, (hd.comp_hasDerivAt y hl).unique h'⟩
    have := hg' (e + y / 2)
    rcases hS1.lt_or_eq with h | h
    · positivity
    · rw [h]
      positivity
  · have hl : HasDerivAt (fun u : ℝ => ((x, y, u) : ℝ × ℝ × ℝ)) (0, 0, 1) z :=
      (hasDerivAt_const z x).prodMk ((hasDerivAt_const z y).prodMk (hasDerivAt_id z))
    have hs := ((contDiff_spread.comp contDiff_ringHeight).differentiable (by simp) z).hasDerivAt
    have h' : HasDerivAt (ringMap e g ∘ fun u : ℝ => ((x, y, u) : ℝ × ℝ × ℝ)) _ z :=
      (hasDerivAt_const z x).prodMk (((((hasDerivAt_const z (1 : ℝ)).sub hs).mul_const
        (e + y / 2)).add (hs.mul_const (g (e + y / 2)))).prodMk
        (contDiff_ringHeight.differentiable (by simp) z).hasDerivAt)
    exact ⟨_, _, deriv_ringHeight_pos z, (hd.comp_hasDerivAt z hl).unique h'⟩

/-- The map onto the ring keeps the orientation of space. -/
theorem det3_ringMap_pos (e : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ y, 0 < deriv g y)
    (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (ringMap e g) p (1, 0, 0)) (fderiv ℝ (ringMap e g) p (0, 1, 0))
      (fderiv ℝ (ringMap e g) p (0, 0, 1)) := by
  obtain ⟨h1, ⟨a, ha, h2⟩, c, h, hh, h3⟩ := fderiv_ringMap_triangular e hg hg' p
  rw [h1, h2, h3]
  simp only [det3, zero_mul, sub_zero, one_mul, mul_zero, sub_self, add_zero]
  positivity

/-- A mixture of the identity and an increasing function is increasing. -/
theorem strictMono_mix {g : ℝ → ℝ} (hg : StrictMono g) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    StrictMono fun u => (1 - s) * u + s * g u := fun u v h => by
  have := hg h
  rcases hs.2.lt_or_eq with h1 | h1
  · nlinarith [hs.1]
  · simp only [h1]
    linarith

/-- The map onto the ring is injective. -/
theorem injective_ringMap (e : ℝ) {g : ℝ → ℝ} (hg : StrictMono g) :
    Function.Injective (ringMap e g) := fun p q h => by
  simp only [ringMap, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hz := strictMono_ringHeight.injective h3
  rw [hz] at h2
  refine Prod.ext h1 (Prod.ext ?_ hz)
  have := (strictMono_mix hg (spread_mem (ringHeight q.2.2))).injective h2
  linarith

/-- The move that opens the lanes with the line on the right is increasing. -/
theorem strictMono_openRight : StrictMono openRight :=
  strictMono_of_deriv_pos deriv_openRight_pos

/-- The move that opens the lanes with the line on the left is increasing. -/
theorem strictMono_openLeft : StrictMono openLeft :=
  strictMono_of_deriv_pos deriv_openLeft_pos

/-- The map onto the ring with the line on the right is an embedding of space. -/
theorem ringMapRight_embedding :
    ContDiff ℝ ∞ ringMapRight ∧ Function.Injective ringMapRight ∧ ∀ p,
      0 < det3 (fderiv ℝ ringMapRight p (1, 0, 0)) (fderiv ℝ ringMapRight p (0, 1, 0))
        (fderiv ℝ ringMapRight p (0, 0, 1)) :=
  ⟨contDiff_ringMap 0 contDiff_openRight, injective_ringMap 0 strictMono_openRight,
    det3_ringMap_pos 0 contDiff_openRight deriv_openRight_pos⟩

/-- The map onto the ring with the line on the left is an embedding of space. -/
theorem ringMapLeft_embedding :
    ContDiff ℝ ∞ ringMapLeft ∧ Function.Injective ringMapLeft ∧ ∀ p,
      0 < det3 (fderiv ℝ ringMapLeft p (1, 0, 0)) (fderiv ℝ ringMapLeft p (0, 1, 0))
        (fderiv ℝ ringMapLeft p (0, 0, 1)) :=
  ⟨contDiff_ringMap _ contDiff_openLeft, injective_ringMap _ strictMono_openLeft,
    det3_ringMap_pos _ contDiff_openLeft deriv_openLeft_pos⟩

/-! ### The images of the cube -/

/-- The heights of the ring. -/
theorem ringHeight_mem {z : ℝ} (h : z ∈ Icc (0 : ℝ) 1) :
    ringHeight z ∈ Icc (3 / 16 : ℝ) (103 / 128) := by
  have h0 : ringHeight 0 = 3 / 16 := by rw [ringHeight_of_le (by norm_num)]; norm_num
  have h1 : ringHeight 1 = 103 / 128 := by rw [ringHeight_of_ge (by norm_num)]; norm_num
  exact ⟨h0 ▸ strictMono_ringHeight.monotone h.1, h1 ▸ strictMono_ringHeight.monotone h.2⟩

/-- The height of the axis of the ring. -/
theorem ringHeight_middle : ringHeight (9 / 16) = 1 / 2 := by
  rw [ringHeight, show (9 / 16 : ℝ) = (17 / 32 + 19 / 32) / 2 by norm_num,
    smoothStep_midpoint (by norm_num)]
  norm_num

/-- The line at the heights of the ring. -/
theorem lineProfile_of_mem {t : ℝ} (h : t ∈ Icc (3 / 16 : ℝ) (103 / 128)) :
    lineProfile t = 3 / 4 + 3 / 16 * spread t := by
  rw [lineProfile, slideStep, smoothStep_of_ge (by norm_num) (by linarith [h.1]),
    smoothStep_of_le (by norm_num) (by linarith [h.2])]
  norm_num

/-- The bounds of the move that opens the lanes with the line on the right. -/
theorem openRight_mem {y : ℝ} (h : y ∈ Icc (0 : ℝ) (1 / 2)) :
    openRight y ∈ Icc (1 / 16 : ℝ) (7 / 8) := by
  have h0 : openRight 0 = 1 / 16 := by
    rw [openRight, smoothStep_of_le (by norm_num) (by norm_num),
      smoothStep_of_le (by norm_num) (by norm_num)]
    norm_num
  have h1 : openRight (1 / 2) = 7 / 8 := by
    rw [openRight, smoothStep_of_ge (by norm_num) (by norm_num),
      smoothStep_of_ge (by norm_num) (by norm_num)]
    norm_num
  exact ⟨h0 ▸ strictMono_openRight.monotone h.1, h1 ▸ strictMono_openRight.monotone h.2⟩

/-- **The cube onto the ring with the line on the right**: it stays in the cube and on the left
of the line. -/
theorem ringMapRight_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    ringMapRight p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ∧
      (ringMapRight p).2.2 ∈ Icc (3 / 16 : ℝ) (103 / 128) ∧
        (ringMapRight p).2.1 < lineProfile (ringMapRight p).2.2 := by
  obtain ⟨⟨hx0, hy0, hz0⟩, hx1, hy1, hz1⟩ := hp
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at hx0 hx1 hy0 hy1 hz0 hz1
  have ht := ringHeight_mem ⟨hz0, hz1⟩
  obtain ⟨hg0, hg1⟩ := openRight_mem (y := 0 + p.2.1 / 2) ⟨by linarith, by linarith⟩
  obtain ⟨hS0, hS1⟩ := spread_mem (ringHeight p.2.2)
  have hl := lineProfile_of_mem ht
  have k1 := mul_nonneg hS0 (show 0 ≤ openRight (0 + p.2.1 / 2) by linarith)
  have k2 := mul_nonneg (sub_nonneg.2 hS1) hy0
  have k3 := mul_le_mul_of_nonneg_left hg1 hS0
  have k4 := mul_le_mul_of_nonneg_left hy1 (sub_nonneg.2 hS1)
  simp only [ringMapRight, ringMap]
  refine ⟨⟨⟨hx0, ?_, le_trans (by norm_num) ht.1⟩, hx1, ?_, le_trans ht.2 (by norm_num)⟩, ht, ?_⟩
  all_goals simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one, hl]
  all_goals nlinarith

/-- **The cube onto the ring with the line on the left**: it stays in the cube and on the right
of the line. -/
theorem ringMapLeft_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    ringMapLeft p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ∧
      (ringMapLeft p).2.2 ∈ Icc (3 / 16 : ℝ) (103 / 128) ∧
        1 - lineProfile (ringMapLeft p).2.2 < (ringMapLeft p).2.1 := by
  obtain ⟨⟨hx0, hy0, hz0⟩, hx1, hy1, hz1⟩ := hp
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at hx0 hx1 hy0 hy1 hz0 hz1
  have ht := ringHeight_mem ⟨hz0, hz1⟩
  obtain ⟨hg0, hg1⟩ := openRight_mem (y := 1 - (1 / 2 + p.2.1 / 2)) ⟨by linarith, by linarith⟩
  obtain ⟨hS0, hS1⟩ := spread_mem (ringHeight p.2.2)
  have hl := lineProfile_of_mem ht
  have k1 := mul_nonneg hS0 (show 0 ≤ openRight (1 - (1 / 2 + p.2.1 / 2)) by linarith)
  have k2 := mul_nonneg (sub_nonneg.2 hS1) hy0
  have k3 := mul_le_mul_of_nonneg_left hg1 hS0
  have k4 := mul_le_mul_of_nonneg_left hy1 (sub_nonneg.2 hS1)
  simp only [ringMapLeft, ringMap, openLeft]
  refine ⟨⟨⟨hx0, ?_, le_trans (by norm_num) ht.1⟩, hx1, ?_, le_trans ht.2 (by norm_num)⟩, ht, ?_⟩
  all_goals simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one, hl]
  all_goals nlinarith

/-! ### The axes -/

/-- The axis of a map onto the ring. -/
theorem ringMap_snd_eq_iff {e : ℝ} {g : ℝ → ℝ} (hg : StrictMono g)
    (h : g (e + 1 / 4) = 1 / 2) (p : ℝ × ℝ × ℝ) :
    (ringMap e g p).2 = (1 / 2, 1 / 2) ↔ p.2 = (1 / 2, 9 / 16) := by
  simp only [ringMap, Prod.ext_iff]
  constructor
  · rintro ⟨hy, hz⟩
    have hz' := strictMono_ringHeight.injective (hz.trans ringHeight_middle.symm)
    rw [hz, spread_of_mem ⟨by norm_num, by norm_num⟩, sub_self, zero_mul, zero_add, one_mul] at hy
    exact ⟨by linarith [hg.injective (hy.trans h.symm)], hz'⟩
  · rintro ⟨hy, hz⟩
    rw [hy, hz, ringHeight_middle, spread_of_mem ⟨by norm_num, by norm_num⟩, sub_self, zero_mul,
      zero_add, one_mul, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]
    exact ⟨h, rfl⟩

/-- **The axis of the ring with the line on the right.** -/
theorem ringMapRight_snd_eq_iff (p : ℝ × ℝ × ℝ) :
    (ringMapRight p).2 = (1 / 2, 1 / 2) ↔ p.2 = (1 / 2, 9 / 16) :=
  ringMap_snd_eq_iff strictMono_openRight
    (by rw [zero_add]; exact openRight_values.2.1) p

/-- **The axis of the ring with the line on the left.** -/
theorem ringMapLeft_snd_eq_iff (p : ℝ × ℝ × ℝ) :
    (ringMapLeft p).2 = (1 / 2, 1 / 2) ↔ p.2 = (1 / 2, 9 / 16) :=
  ringMap_snd_eq_iff strictMono_openLeft
    (by norm_num; exact openLeft_values.2.1) p

/-! ### The cubes about the horizontal line -/

/-- The map that lays the meridian about the horizontal line is injective. -/
theorem injective_meridianPlace : Function.Injective meridianPlace := fun x y h => by
  simp only [meridianPlace, Prod.mk.injEq] at h
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> linarith [h.1, h.2.1, h.2.2]

/-- The map that lays the meridian about the horizontal line carries the closed cube into the open
one. -/
theorem meridianPlace_mem {y : ℝ × ℝ × ℝ} (hy : y ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    meridianPlace y ∈ openCube := by
  obtain ⟨⟨hx0, hy0, hz0⟩, hx1, hy1, hz1⟩ := hy
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at hx0 hx1 hy0 hy1 hz0 hz1
  simp only [openCube, openSquare, meridianPlace, mem_ofPred_eq, mem_prod, mem_Ioo]
  exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The map that lays the meridian about the horizontal line carries the vertical middle line onto
the horizontal line. -/
theorem meridianPlace_snd_eq_iff (y : ℝ × ℝ × ℝ) :
    (meridianPlace y).2 = (1 / 2, 9 / 16) ↔ y.1 = 1 / 2 ∧ y.2.1 = 1 / 2 := by
  simp only [meridianPlace, Prod.mk.injEq]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The composite with the laying of the meridian keeps the orientation. -/
theorem det3_ringMap_meridianPlace_pos (e : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ y, 0 < deriv g y) (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (ringMap e g ∘ meridianPlace) p (1, 0, 0))
      (fderiv ℝ (ringMap e g ∘ meridianPlace) p (0, 1, 0))
      (fderiv ℝ (ringMap e g ∘ meridianPlace) p (0, 0, 1)) := by
  obtain ⟨h1, ⟨a, ha, h2⟩, c, h, hh, h3⟩ :=
    fderiv_ringMap_triangular e hg hg' (meridianPlace p)
  set l := fderiv ℝ (ringMap e g) (meridianPlace p)
  have hl : HasFDerivAt (ringMap e g) l (meridianPlace p) :=
    ((contDiff_ringMap e hg).differentiable (by simp) _).hasFDerivAt
  have hm : HasFDerivAt meridianPlace
      (((-(1 / 2 : ℝ)) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
        (((-(1 / 2 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((1 / 2 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))) p := by
    have hz : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.2.2) _ p :=
      (hasFDerivAt_snd (𝕜 := ℝ)).comp p (hasFDerivAt_snd (𝕜 := ℝ))
    have hy : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.2.1) _ p :=
      (hasFDerivAt_fst (𝕜 := ℝ)).comp p (hasFDerivAt_snd (𝕜 := ℝ))
    have := ((hz.const_smul (-(1 / 2 : ℝ))).const_add (3 / 4)).prodMk
      ((((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_smul (-(1 / 2 : ℝ))).const_add (3 / 4)).prodMk
        ((hy.const_smul (1 / 2 : ℝ)).const_add (5 / 16)))
    refine this.congr_of_eventuallyEq (.of_forall fun y => ?_)
    simp only [meridianPlace, smul_eq_mul, Pi.smul_apply, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  rw [(hl.comp p hm).fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_zero, mul_one]
  rw [show ((0 : ℝ), (-(1 / 2) : ℝ), (0 : ℝ)) = (-(1 / 2) : ℝ) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) by
      simp,
    show ((0 : ℝ), (0 : ℝ), (1 / 2 : ℝ)) = (1 / 2 : ℝ) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp,
    show ((-(1 / 2) : ℝ), (0 : ℝ), (0 : ℝ)) = (-(1 / 2) : ℝ) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) by
      simp, map_smul, map_smul, map_smul, h1, h2, h3]
  simp only [det3, one_div, neg_smul, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.neg_mk, neg_zero,
    mul_one, sub_self, mul_neg, sub_neg_eq_add, zero_add, neg_mul, zero_mul, add_zero, gt_iff_lt]
  positivity

/-- The map onto the ring with the line on the right, after the laying of the meridian, is an
embedding of space. -/
theorem ringMapRight_meridianPlace_embedding :
    ContDiff ℝ ∞ (ringMapRight ∘ meridianPlace) ∧
      Function.Injective (ringMapRight ∘ meridianPlace) ∧ ∀ p,
        0 < det3 (fderiv ℝ (ringMapRight ∘ meridianPlace) p (1, 0, 0))
          (fderiv ℝ (ringMapRight ∘ meridianPlace) p (0, 1, 0))
          (fderiv ℝ (ringMapRight ∘ meridianPlace) p (0, 0, 1)) :=
  ⟨ringMapRight_embedding.1.comp (by unfold meridianPlace; fun_prop),
    ringMapRight_embedding.2.1.comp injective_meridianPlace,
    det3_ringMap_meridianPlace_pos 0 contDiff_openRight deriv_openRight_pos⟩

/-- The map onto the ring with the line on the left, after the laying of the meridian, is an
embedding of space. -/
theorem ringMapLeft_meridianPlace_embedding :
    ContDiff ℝ ∞ (ringMapLeft ∘ meridianPlace) ∧
      Function.Injective (ringMapLeft ∘ meridianPlace) ∧ ∀ p,
        0 < det3 (fderiv ℝ (ringMapLeft ∘ meridianPlace) p (1, 0, 0))
          (fderiv ℝ (ringMapLeft ∘ meridianPlace) p (0, 1, 0))
          (fderiv ℝ (ringMapLeft ∘ meridianPlace) p (0, 0, 1)) :=
  ⟨ringMapLeft_embedding.1.comp (by unfold meridianPlace; fun_prop),
    ringMapLeft_embedding.2.1.comp injective_meridianPlace,
    det3_ringMap_meridianPlace_pos _ contDiff_openLeft deriv_openLeft_pos⟩

/-! ### A deformation beside a graph -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {β : ℝ × ℝ × ℝ → M} [T2Space M]

/-- **A deformation inside a set of the cube gives an isotopy** of the graphs united with the two
diagrams, inside every set that contains the image of this set and the graph. -/
theorem isLooseIsotopic_beside_of_isDeformationWithin (hβ : IsOrientedCube o β) {U : Set M}
    {T : InManifold C o} (hT : T.support ⊆ U) (hdisj : Disjoint T.support (β '' Icc 0 1))
    {D D' : Diagram (Boundary.empty : Boundary C) Boundary.empty} {K : Set (ℝ × ℝ × ℝ)}
    (h : D.IsDeformationWithin K D') (hK : K ⊆ openCube) (hU : β '' K ⊆ U)
    {T₁ T₂ : InManifold C o} (h₁ : T₁.figure = T.figure ⊔ Figure.image I β D.figure)
    (h₂ : T₂.figure = T.figure ⊔ Figure.image I β D'.figure) : IsLooseIsotopic U T₁ T₂ := by
  obtain ⟨La, hLa, hLas⟩ := exists_graph_openCube hβ D
  obtain ⟨Lb, hLb, hLbs⟩ := exists_graph_openCube hβ D'
  have hK' : β '' K ⊆ β '' Icc 0 1 :=
    image_mono (hK.trans (openCube_subset_interior_cube.trans interior_subset))
  have hmove : IsLooseMove (β '' K) La Lb :=
    isLooseMove_of_isDeformationWithin (isSpaceChart_openCube hβ) h hK Subset.rfl hLa hLb
  have e₁ : T₁ = unionGraph La T := InManifold.ext_figure (by
    rw [h₁, figure_unionGraph (hdisj.symm.mono_left hLas), hLa, sup_comm])
  have e₂ : T₂ = unionGraph Lb T := InManifold.ext_figure (by
    rw [h₂, figure_unionGraph (hdisj.symm.mono_left hLbs), hLb, sup_comm])
  rw [e₁, e₂]
  exact .rel _ _ ((hmove.unionGraph (hdisj.symm.mono_left hK')).mono (union_subset hU hT))

end LatticeConjectures.Skein
