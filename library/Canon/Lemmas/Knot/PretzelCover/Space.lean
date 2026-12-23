/-
The double cover of a pretzel knot: three refilled fibres.
-/
import Canon.Lemmas.Knot.PretzelCover.Outer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Three refilled fibres of the product of the sphere and the circle

The space is glued from the product of the 2-sphere, less the centres of three discs, with the
circle, and from three open solid tori.  The point `(v, b)` of the `i`-th solid torus with
`v = ‖v‖ a ≠ 0` is glued to the point with disc coordinate `w = ‖v‖ b a ^ p i` over `u = a`; so a
meridian of the solid torus goes `p i` times about the centre and once along the circle.  It is
written as a compact subset of a euclidean space, on which the two charts are scaled by cut-off
functions.

## Main definitions

* `Knot.PretzelCover.outerEmb`, `Knot.PretzelCover.tubeEmb`: the two kinds of pieces.
* `Knot.PretzelCover.space`: the union of their images.
* `Knot.PretzelCover.swapSheets`: the involution.

## Main results

* `Knot.PretzelCover.isCompact_space`, `Knot.PretzelCover.space_eq_closed_pieces`.
* `Knot.PretzelCover.isOpenEmbedding_outerChart`, `Knot.PretzelCover.isOpenEmbedding_tubeChart`.
-/

open Real Metric Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace Knot.PretzelCover

/-- The space in which the glued space lies: the scaled outer coordinates with their scale, and
for each solid torus its scaled coordinates with their scale. -/
abbrev Ambient : Type := (ℂ × ℝ × ℂ × ℝ) × (Fin 3 → ℂ × ℂ × ℝ)

/-- The scale: twice a number, cut off at one. -/
def cutoff (t : ℝ) : ℝ := min 1 (2 * t)

theorem cutoff_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ cutoff t := le_min one_pos.le (by linarith)

theorem cutoff_le_one (t : ℝ) : cutoff t ≤ 1 := min_le_left _ _

theorem cutoff_pos {t : ℝ} (h : 0 < t) : 0 < cutoff t := lt_min one_pos (by linarith)

theorem cutoff_zero : cutoff 0 = 0 := by simp [cutoff]

theorem cutoff_eq_one_iff {t : ℝ} : cutoff t = 1 ↔ 1 / 2 ≤ t := by
  unfold cutoff
  rw [min_eq_left_iff]
  constructor <;> intro h <;> linarith

@[fun_prop]
theorem continuous_cutoff : Continuous cutoff := by
  unfold cutoff
  fun_prop

/-- The disc coordinate glued to a point of a solid torus. -/
def glueCoord (p : ℤ) (v : ℂ) (b : Circle) : ℂ := ‖v‖ * (b * (v / ‖v‖) ^ p)

/-- The direction of a nonzero complex number, as a point of the circle. -/
def direction (v : ℂ) (hv : v ≠ 0) : Circle :=
  ⟨v / ‖v‖, mem_sphere_zero_iff_norm.2 (by simp [hv])⟩

theorem norm_glueCoord (p : ℤ) (v : ℂ) (b : Circle) : ‖glueCoord p v b‖ = ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [glueCoord]
  · simp [glueCoord, norm_zpow, hv, Circle.norm_coe]

theorem glueCoord_conj (p : ℤ) (v : ℂ) (b : Circle) :
    glueCoord p (conj v) b⁻¹ = conj (glueCoord p v b) := by
  simp [glueCoord, map_zpow₀, Circle.coe_inv_eq_conj, -Circle.coe_inv]

variable (σ : ℝ) (p : Fin 3 → ℤ)

/-- The product of the scales about the three centres. -/
def outerScale (q : ℂ × ℝ) : ℝ := ∏ i, cutoff (discRadius σ i q)

/-- The scale of the `i`-th solid torus on the outer piece. -/
def tubeScale (i : Fin 3) (q : ℂ × ℝ) : ℝ := cutoff (1 - discRadius σ i q)

/-- The coordinates in the `i`-th solid torus of a point of the outer piece, scaled. -/
def tubeBlock (i : Fin 3) (x : sphereTwo × Circle) : ℂ × ℂ × ℝ :=
  ((tubeScale σ i x.1 : ℂ) * (discRadius σ i x.1 * x.2),
    (tubeScale σ i x.1 : ℂ) *
      (discCoord σ i x.1 / discRadius σ i x.1 * ((x.2 : ℂ) ^ p i)⁻¹),
    tubeScale σ i x.1)

/-- The outer piece in the ambient space. -/
def outerEmb (x : sphereTwo × Circle) : Ambient :=
  (((outerScale σ x.1 : ℂ) * x.1.1.1, outerScale σ x.1 * x.1.1.2,
      (outerScale σ x.1 : ℂ) * x.2, outerScale σ x.1),
    fun i => tubeBlock σ p i x)

/-- The scaled outer coordinates of a point of a solid torus. -/
def outerBlock (i : Fin 3) (x : ℂ × Circle) : ℂ × ℝ × ℂ × ℝ :=
  ((cutoff ‖x.1‖ : ℂ) * (disc σ i (glueCoord (p i) x.1 x.2)).1,
    cutoff ‖x.1‖ * (disc σ i (glueCoord (p i) x.1 x.2)).2,
    (cutoff ‖x.1‖ : ℂ) * (x.1 / ‖x.1‖), cutoff ‖x.1‖)

/-- The `i`-th solid torus in the ambient space. -/
def tubeEmb (i : Fin 3) (x : ℂ × Circle) : Ambient :=
  (outerBlock σ p i x,
    Pi.single i ((cutoff (1 - ‖x.1‖) : ℂ) * x.1, (cutoff (1 - ‖x.1‖) : ℂ) * x.2,
      cutoff (1 - ‖x.1‖)))

/-- The points of the product off the three centres. -/
def outerSet : Set (sphereTwo × Circle) := {x | ∀ i, discRadius σ i x.1 ≠ 0}

/-- The open solid torus. -/
def tubeSet : Set (ℂ × Circle) := {x | ‖x.1‖ < 1}

/-- The glued space. -/
def space : Set Ambient := outerEmb σ p '' outerSet σ ∪ ⋃ i, tubeEmb σ p i '' tubeSet

/-- The involution of the ambient space. -/
def swapSheets (e : Ambient) : Ambient :=
  ((e.1.1, -e.1.2.1, conj e.1.2.2.1, e.1.2.2.2),
    fun i => (conj (e.2 i).1, conj (e.2 i).2.1, (e.2 i).2.2))

theorem continuous_swapSheets : Continuous swapSheets := by
  unfold swapSheets
  fun_prop

theorem swapSheets_swapSheets (e : Ambient) : swapSheets (swapSheets e) = e := by
  simp [swapSheets]

/-- The outer coordinates read from the ambient space. -/
def outerRead (e : Ambient) : (ℂ × ℝ) × ℂ :=
  ((e.1.1 / e.1.2.2.2, e.1.2.1 / e.1.2.2.2), e.1.2.2.1 / e.1.2.2.2)

/-- The coordinates in the `i`-th solid torus read from the ambient space. -/
def tubeRead (i : Fin 3) (e : Ambient) : ℂ × ℂ :=
  ((e.2 i).1 / (e.2 i).2.2, (e.2 i).2.1 / (e.2 i).2.2)

variable {σ p}

theorem outerScale_nonneg (q : ℂ × ℝ) : 0 ≤ outerScale σ q :=
  Finset.prod_nonneg fun i _ => cutoff_nonneg (discRadius_nonneg σ i q)

theorem outerScale_pos {x : sphereTwo × Circle} (hx : x ∈ outerSet σ) : 0 < outerScale σ x.1 :=
  Finset.prod_pos fun i _ => cutoff_pos (lt_of_le_of_ne (discRadius_nonneg σ i _) (hx i).symm)

theorem outerRead_outerEmb {x : sphereTwo × Circle} (hx : x ∈ outerSet σ) :
    outerRead (outerEmb σ p x) = (x.1.1, (x.2 : ℂ)) := by
  have h : (outerScale σ x.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (outerScale_pos hx).ne'
  simp [outerRead, outerEmb, mul_div_cancel_left₀ _ h,
    mul_div_cancel_left₀ _ (outerScale_pos hx).ne']

theorem injOn_outerEmb : InjOn (outerEmb σ p) (outerSet σ) := fun x hx y hy h => by
  have := congrArg outerRead h
  rw [outerRead_outerEmb hx, outerRead_outerEmb hy, Prod.mk.injEq] at this
  exact Prod.ext (Subtype.ext this.1) (Circle.ext this.2)

theorem tubeRead_tubeEmb {i : Fin 3} {x : ℂ × Circle} (hx : x ∈ tubeSet) :
    tubeRead i (tubeEmb σ p i x) = (x.1, (x.2 : ℂ)) := by
  have h0 : 0 < cutoff (1 - ‖x.1‖) := cutoff_pos (sub_pos.2 hx)
  simp [tubeRead, tubeEmb, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 h0.ne')]

theorem injOn_tubeEmb (i : Fin 3) : InjOn (tubeEmb σ p i) tubeSet := fun x hx y hy h => by
  have := congrArg (tubeRead i) h
  rw [tubeRead_tubeEmb hx, tubeRead_tubeEmb hy, Prod.mk.injEq] at this
  exact Prod.ext this.1 (Circle.ext this.2)

theorem swapSheets_tubeEmb (i : Fin 3) (x : ℂ × Circle) :
    swapSheets (tubeEmb σ p i x) = tubeEmb σ p i (conj x.1, x.2⁻¹) := by
  refine Prod.ext ?_ ?_
  · simp [swapSheets, tubeEmb, outerBlock, glueCoord_conj, disc_conj, map_div₀]
  · funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [swapSheets, tubeEmb, Circle.coe_inv_eq_conj, -Circle.coe_inv]
    · simp [swapSheets, tubeEmb, hj]

theorem swapSheets_outerEmb (x : sphereTwo × Circle) :
    swapSheets (outerEmb σ p x) = outerEmb σ p (outerFlip x) := by
  refine Prod.ext ?_ ?_
  · simp [swapSheets, outerEmb, outerFlip, outerScale, discRadius_conj, Circle.coe_inv_eq_conj,
      -Circle.coe_inv]
  · funext j
    simp [swapSheets, outerEmb, tubeBlock, tubeScale, outerFlip, discRadius_conj, discCoord_conj,
      Circle.coe_inv_eq_conj, map_zpow₀, map_div₀, -Circle.coe_inv]

section

variable (hσ : 0 < σ) (hσ1 : σ < 1)
include hσ hσ1

theorem outerScale_eq_cutoff {i : Fin 3} {q : ℂ × ℝ} (hq : q ∈ sphereTwo)
    (h : discRadius σ i q < 1) : outerScale σ q = cutoff (discRadius σ i q) :=
  Finset.prod_eq_single i
    (fun j _ hj => by
      rw [discRadius_eq_one_of_lt hσ hσ1 hj.symm hq h]
      norm_num [cutoff])
    (by simp)

theorem outerScale_eq_one_iff {q : ℂ × ℝ} (hq : q ∈ sphereTwo) :
    outerScale σ q = 1 ↔ ∀ i, 1 / 2 ≤ discRadius σ i q := by
  constructor
  · intro h i
    by_contra hi
    rw [outerScale_eq_cutoff hσ hσ1 hq (i := i) (by linarith), cutoff_eq_one_iff] at h
    exact hi h
  · exact fun h => Finset.prod_eq_one fun i _ => cutoff_eq_one_iff.2 (h i)

/-- The gluing point on the outer piece. -/
def gluePoint (p : Fin 3 → ℤ) (i : Fin 3) (x : ℂ × Circle) (hx : x ∈ tubeSet) (h0 : x.1 ≠ 0) :
    sphereTwo × Circle :=
  (⟨disc σ i (glueCoord (p i) x.1 x.2),
    disc_mem_sphereTwo hσ hσ1 i ((norm_glueCoord _ _ _).le.trans (le_of_lt hx))⟩,
    direction x.1 h0)

theorem gluePoint_mem {i : Fin 3} {x : ℂ × Circle} (hx : x ∈ tubeSet) (h0 : x.1 ≠ 0) :
    gluePoint hσ hσ1 p i x hx h0 ∈ outerSet σ := fun j hj => by
  have hn : discRadius σ i (disc σ i (glueCoord (p i) x.1 x.2)) = ‖x.1‖ := by
    rw [discRadius_disc hσ hσ1 i ((norm_glueCoord _ _ _).le.trans (le_of_lt hx)), norm_glueCoord]
  rcases eq_or_ne j i with rfl | hji
  · exact h0 (norm_eq_zero.1 (hn.symm.trans hj))
  · have := discRadius_eq_one_of_lt hσ hσ1 hji.symm
      (gluePoint hσ hσ1 p i x hx h0).1.2 (hn.trans_lt hx)
    exact one_ne_zero (this.symm.trans hj)

/-- The two embeddings agree on the glued points. -/
theorem outerEmb_gluePoint {i : Fin 3} {x : ℂ × Circle} (hx : x ∈ tubeSet) (h0 : x.1 ≠ 0) :
    outerEmb σ p (gluePoint hσ hσ1 p i x hx h0) = tubeEmb σ p i x := by
  have hw : ‖glueCoord (p i) x.1 x.2‖ ≤ 1 := (norm_glueCoord _ _ _).le.trans (le_of_lt hx)
  have hn : discRadius σ i (disc σ i (glueCoord (p i) x.1 x.2)) = ‖x.1‖ := by
    rw [discRadius_disc hσ hσ1 i hw, norm_glueCoord]
  have hscale : outerScale σ (gluePoint hσ hσ1 p i x hx h0).1 = cutoff ‖x.1‖ := by
    rw [outerScale_eq_cutoff hσ hσ1 (gluePoint hσ hσ1 p i x hx h0).1.2 (i := i) (hn.trans_lt hx)]
    exact congrArg cutoff hn
  refine Prod.ext ?_ ?_
  · show (_, _, _, _) = outerBlock σ p i x
    rw [outerBlock, hscale]
    rfl
  funext j
  show tubeBlock σ p j _ = _
  rcases eq_or_ne j i with rfl | hji
  · have hne : (‖x.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
    simp only [tubeBlock, tubeScale, tubeEmb, gluePoint, hn, direction, Pi.single_eq_same,
      discCoord_disc hσ hσ1 _ hw]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show _ * ((‖x.1‖ : ℂ) * (x.1 / ‖x.1‖)) = _
      rw [mul_div_cancel₀ _ hne]
    · show _ * (glueCoord (p j) x.1 x.2 / ‖x.1‖ * ((x.1 / ‖x.1‖) ^ p j)⁻¹) = _
      rw [glueCoord, mul_div_cancel_left₀ _ hne,
        mul_inv_cancel_right₀ (zpow_ne_zero _ (div_ne_zero h0 hne))]
  · have h1 := discRadius_eq_one_of_lt hσ hσ1 hji.symm
      (gluePoint hσ hσ1 p i x hx h0).1.2 (hn.trans_lt hx)
    simp [tubeBlock, tubeScale, tubeEmb, hji, h1, cutoff]

/-- A point of the outer piece near a centre is glued to a point of that solid torus. -/
theorem exists_tubeEmb_eq {i : Fin 3} {x : sphereTwo × Circle} (hx : x ∈ outerSet σ)
    (h : discRadius σ i x.1 < 1) :
    ∃ y ∈ tubeSet, ‖y.1‖ = discRadius σ i x.1 ∧ y.1 ≠ 0 ∧
      tubeEmb σ p i y = outerEmb σ p x := by
  set n := discRadius σ i x.1
  have hn0 : 0 < n := lt_of_le_of_ne (discRadius_nonneg σ i _) (hx i).symm
  have hnc : ‖discCoord σ i x.1‖ = n := norm_discCoord hσ hσ1 x.1.2 h
  set w : Circle := ⟨discCoord σ i x.1 / n, mem_sphere_zero_iff_norm.2 (by
    simp [hnc, abs_of_pos hn0, hn0.ne'])⟩ with hw
  set y : ℂ × Circle := ((n : ℂ) * x.2, w * (x.2 ^ p i)⁻¹)
  have hy : ‖y.1‖ = n := by simp [y, abs_of_pos hn0, Circle.norm_coe]
  have hy0 : y.1 ≠ 0 := norm_ne_zero_iff.1 (hy ▸ hn0.ne')
  have hyT : y ∈ tubeSet := by
    show ‖y.1‖ < 1
    rw [hy]
    exact h
  refine ⟨y, hyT, hy, hy0, ?_⟩
  rw [← outerEmb_gluePoint hσ hσ1 hyT hy0]
  have hnC : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn0.ne'
  have hdir : y.1 / (‖y.1‖ : ℂ) = x.2 := by
    rw [hy]
    exact mul_div_cancel_left₀ _ hnC
  refine congrArg _ (Prod.ext (Subtype.ext ?_) (Circle.ext hdir))
  show disc σ i (glueCoord (p i) y.1 y.2) = x.1.1
  have : glueCoord (p i) y.1 y.2 = discCoord σ i x.1 := by
    rw [glueCoord, hdir, hy]
    show (n : ℂ) * (((w * (x.2 ^ p i)⁻¹ : Circle) : ℂ) * (x.2 : ℂ) ^ p i) = _
    rw [← Circle.coe_zpow, ← Circle.coe_mul, inv_mul_cancel_right, hw]
    exact mul_div_cancel₀ _ hnC
  rw [this, disc_discCoord hσ x.1.2]

theorem isClosed_outerPart : IsClosed {x : sphereTwo × Circle | ∀ i, 1 / 2 ≤ discRadius σ i x.1} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const
    ((continuous_discRadius hσ hσ1 i).comp continuous_fst)

/-- The space is the union of the outer part, away from the centres, and three solid tori of
radius one half. -/
theorem space_eq_closed_pieces :
    space σ p = outerEmb σ p '' {x | ∀ i, 1 / 2 ≤ discRadius σ i x.1} ∪
      ⋃ i, tubeEmb σ p i '' {y | ‖y.1‖ ≤ 1 / 2} := by
  apply Subset.antisymm
  · rintro e (⟨x, hx, rfl⟩ | he)
    · by_cases hbig : ∀ i, 1 / 2 ≤ discRadius σ i x.1
      · exact Or.inl ⟨x, hbig, rfl⟩
      · simp only [not_forall, not_le] at hbig
        obtain ⟨i, hi⟩ := hbig
        obtain ⟨y, -, hy, -, he⟩ := exists_tubeEmb_eq (p := p) hσ hσ1 (i := i) hx (by linarith)
        exact Or.inr (mem_iUnion.2 ⟨i, y, (hy.le.trans hi.le : ‖y.1‖ ≤ 1 / 2), he⟩)
    · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 he
      rcases le_total ‖y.1‖ (1 / 2) with h | h
      · exact Or.inr (mem_iUnion.2 ⟨i, y, h, rfl⟩)
      · have h0 : y.1 ≠ 0 := norm_ne_zero_iff.1 (by linarith)
        refine Or.inl ⟨gluePoint hσ hσ1 p i y hy h0, fun j => ?_, outerEmb_gluePoint hσ hσ1 hy h0⟩
        have hn : discRadius σ i (disc σ i (glueCoord (p i) y.1 y.2)) = ‖y.1‖ := by
          rw [discRadius_disc hσ hσ1 i ((norm_glueCoord _ _ _).le.trans (le_of_lt hy)),
            norm_glueCoord]
        rcases eq_or_ne j i with rfl | hji
        · exact h.trans hn.ge
        · rw [discRadius_eq_one_of_lt hσ hσ1 hji.symm
            (gluePoint hσ hσ1 p i y hy h0).1.2 (hn.trans_lt hy)]
          norm_num
  · rintro e (⟨x, hx, rfl⟩ | he)
    · exact Or.inl ⟨x, fun i => (lt_of_lt_of_le (by norm_num) (hx i)).ne', rfl⟩
    · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 he
      exact Or.inr (mem_iUnion.2 ⟨i, y, (lt_of_le_of_lt hy (by norm_num) : ‖y.1‖ < 1), rfl⟩)

theorem continuousOn_outerEmb : ContinuousOn (outerEmb σ p) (outerSet σ) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  have hr : ∀ i : Fin 3, Continuous fun x : sphereTwo × Circle => discRadius σ i x.1 := fun i =>
    (continuous_discRadius hσ hσ1 i).comp continuous_fst
  have hs : Continuous fun x : sphereTwo × Circle => outerScale σ x.1 := by
    unfold outerScale
    fun_prop
  refine ContinuousAt.prodMk (by fun_prop) (continuousAt_pi.2 fun i => ?_)
  have hμ : Continuous fun x : sphereTwo × Circle => tubeScale σ i x.1 :=
    continuous_cutoff.comp (continuous_const.sub (hr i))
  unfold tubeBlock
  refine ContinuousAt.prodMk (by fun_prop) (ContinuousAt.prodMk ?_ hμ.continuousAt)
  rcases (discRadius_le_one σ i x.1).lt_or_eq with hlt | heq
  · refine (Complex.continuous_ofReal.continuousAt.comp hμ.continuousAt).mul (ContinuousAt.mul
      (ContinuousAt.div ?_ (Complex.continuous_ofReal.continuousAt.comp (hr i).continuousAt)
        (Complex.ofReal_ne_zero.2 (hx i)))
      (ContinuousAt.inv₀ ?_ (zpow_ne_zero _ (Circle.coe_ne_zero _))))
    · exact (continuousAt_discCoord hσ hσ1 i hlt).comp continuousAt_fst
    · exact (ContinuousAt.zpow₀ (by fun_prop) _ (Or.inl (Circle.coe_ne_zero _)))
  · have h0 : tubeScale σ i x.1 = 0 := by rw [tubeScale, heq, sub_self, cutoff_zero]
    rw [ContinuousAt, h0, Complex.ofReal_zero, zero_mul]
    refine squeeze_zero_norm (a := fun x : sphereTwo × Circle => tubeScale σ i x.1) (fun y => ?_)
      (h0 ▸ hμ.continuousAt.tendsto)
    have hμ0 : 0 ≤ tubeScale σ i y.1 := cutoff_nonneg (sub_nonneg.2 (discRadius_le_one _ _ _))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hμ0]
    rcases (discRadius_le_one σ i y.1).lt_or_eq with hy | hy
    · refine mul_le_of_le_one_right hμ0 ?_
      rw [norm_mul, norm_div, norm_inv, norm_zpow, Circle.norm_coe, one_zpow, inv_one, mul_one,
        norm_discCoord hσ hσ1 y.1.2 hy, Complex.norm_real,
        Real.norm_of_nonneg (discRadius_nonneg _ _ _)]
      exact div_self_le_one _
    · have : tubeScale σ i y.1 = 0 := by rw [tubeScale, hy, sub_self, cutoff_zero]
      rw [this, zero_mul]

theorem continuousOn_tubeEmb (i : Fin 3) : ContinuousOn (tubeEmb σ p i) tubeSet := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  have hf : ContinuousAt (fun x : ℂ × Circle => ((cutoff (1 - ‖x.1‖) : ℂ) * x.1,
      (cutoff (1 - ‖x.1‖) : ℂ) * (x.2 : ℂ), cutoff (1 - ‖x.1‖))) x := by fun_prop
  refine ContinuousAt.prodMk ?_ ((continuous_single i).continuousAt.comp hf)
  rcases eq_or_ne x.1 0 with h0 | h0
  · have hz : outerBlock σ p i x = 0 := by simp [outerBlock, h0, cutoff_zero]
    rw [ContinuousAt, hz]
    refine squeeze_zero_norm' (a := fun y : ℂ × Circle => cutoff ‖y.1‖) ?_ ?_
    · have ho : ∀ᶠ y : ℂ × Circle in 𝓝 x, ‖y.1‖ < 1 :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds hx
      filter_upwards [ho] with y hy
      have hc : 0 ≤ cutoff ‖y.1‖ := cutoff_nonneg (norm_nonneg _)
      have hm := disc_mem_sphereTwo hσ hσ1 i
        ((norm_glueCoord (p i) y.1 y.2).le.trans (le_of_lt hy))
      have h1 : ‖(disc σ i (glueCoord (p i) y.1 y.2)).1‖ ≤ 1 := by
        have h : _ ^ 2 + _ ^ 2 = (1 : ℝ) := hm
        nlinarith [norm_nonneg (disc σ i (glueCoord (p i) y.1 y.2)).1]
      have h2 : ‖(disc σ i (glueCoord (p i) y.1 y.2)).2‖ ≤ 1 := by
        have h : _ ^ 2 + _ ^ 2 = (1 : ℝ) := hm
        rw [Real.norm_eq_abs]
        exact (sq_le_one_iff_abs_le_one _).1 (by nlinarith)
      have h3 : ‖y.1 / (‖y.1‖ : ℂ)‖ ≤ 1 := by simp [div_self_le_one]
      simp only [outerBlock, Prod.norm_def, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hc, max_le_iff]
      exact ⟨mul_le_of_le_one_right hc h1, mul_le_of_le_one_right hc h2,
        mul_le_of_le_one_right hc h3, le_rfl⟩
    · have hc : Continuous fun y : ℂ × Circle => cutoff ‖y.1‖ := by fun_prop
      simpa [h0, cutoff_zero] using hc.tendsto x
  · have hn : (‖x.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
    have hd : ContinuousAt (fun x : ℂ × Circle => x.1 / (‖x.1‖ : ℂ)) x :=
      ContinuousAt.div (by fun_prop) (by fun_prop) hn
    have hw : ContinuousAt (fun x : ℂ × Circle => glueCoord (p i) x.1 x.2) x := by
      unfold glueCoord
      exact ContinuousAt.mul (by fun_prop) (ContinuousAt.mul (by fun_prop)
        (hd.zpow₀ _ (Or.inl (div_ne_zero h0 hn))))
    have hD : Continuous fun w : ℂ => disc σ i w := by
      unfold disc discLongitude
      fun_prop
    have hW : ContinuousAt (fun x : ℂ × Circle => disc σ i (glueCoord (p i) x.1 x.2)) x :=
      hD.continuousAt.comp hw
    have hc : ContinuousAt (fun x : ℂ × Circle => cutoff ‖x.1‖) x :=
      (continuous_cutoff.comp (continuous_norm.comp continuous_fst)).continuousAt
    have hcC := Complex.continuous_ofReal.continuousAt.comp hc
    exact (hcC.mul hW.fst).prodMk ((hc.mul hW.snd).prodMk ((hcC.mul hd).prodMk hc))

/-- The glued space is compact. -/
theorem isCompact_space : IsCompact (space σ p) := by
  rw [space_eq_closed_pieces hσ hσ1]
  refine IsCompact.union ((isClosed_outerPart hσ hσ1).isCompact.image_of_continuousOn
    ((continuousOn_outerEmb hσ hσ1).mono fun x hx i =>
      (lt_of_lt_of_le (by norm_num) (hx i)).ne')) (isCompact_iUnion fun i => ?_)
  have hK : IsCompact {y : ℂ × Circle | ‖y.1‖ ≤ 1 / 2} := by
    have : {y : ℂ × Circle | ‖y.1‖ ≤ 1 / 2} = closedBall 0 (1 / 2) ×ˢ univ := by
      ext y
      simp
    rw [this]
    exact (isCompact_closedBall _ _).prod isCompact_univ
  exact hK.image_of_continuousOn
    ((continuousOn_tubeEmb hσ hσ1 i).mono fun y hy =>
      (lt_of_le_of_lt hy (by norm_num : (1 / 2 : ℝ) < 1) : ‖y.1‖ < 1))

/-- The points with positive outer scale are those of the outer piece. -/
theorem exists_outerEmb_eq {e : Ambient} (he : e ∈ space σ p) (h : e.1.2.2.2 ≠ 0) :
    ∃ x ∈ outerSet σ, outerEmb σ p x = e := by
  rcases he with ⟨x, hx, rfl⟩ | he
  · exact ⟨x, hx, rfl⟩
  · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 he
    have h0 : y.1 ≠ 0 := fun h0 => h (by simp [tubeEmb, outerBlock, h0, cutoff_zero])
    exact ⟨_, gluePoint_mem hσ hσ1 hy h0, outerEmb_gluePoint hσ hσ1 hy h0⟩

/-- The points with positive scale in a solid torus are those of that solid torus. -/
theorem exists_tubeEmb_eq_of_scale {e : Ambient} {i : Fin 3} (he : e ∈ space σ p)
    (h : (e.2 i).2.2 ≠ 0) : ∃ y ∈ tubeSet, tubeEmb σ p i y = e := by
  rcases he with ⟨x, hx, rfl⟩ | he
  · have hlt : discRadius σ i x.1 < 1 := lt_of_le_of_ne (discRadius_le_one _ _ _) fun h1 =>
      h (by simp [outerEmb, tubeBlock, tubeScale, h1, cutoff_zero])
    obtain ⟨y, hy, -, -, h⟩ := exists_tubeEmb_eq (p := p) hσ hσ1 hx hlt
    exact ⟨y, hy, h⟩
  · obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 he
    rcases eq_or_ne i j with rfl | hij
    · exact ⟨y, hy, rfl⟩
    · exact absurd (by simp [tubeEmb, hij]) h

end

/-! ### The charts -/

/-- The outer piece as a part of the glued space. -/
def outerChart (σ : ℝ) (p : Fin 3 → ℤ) (x : outerSet σ) : space σ p :=
  ⟨outerEmb σ p x, Or.inl (mem_image_of_mem _ x.2)⟩

/-- A solid torus as a part of the glued space. -/
def tubeChart (σ : ℝ) (p : Fin 3 → ℤ) (i : Fin 3) (x : tubeSet) : space σ p :=
  ⟨tubeEmb σ p i x, Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ x.2⟩)⟩

theorem continuousOn_outerRead :
    ContinuousOn outerRead {e : Ambient | e.1.2.2.2 ≠ 0} := by
  have hc : ContinuousOn (fun e : Ambient => (e.1.2.2.2 : ℂ)) {e | e.1.2.2.2 ≠ 0} := by fun_prop
  have hne : ∀ e ∈ {e : Ambient | e.1.2.2.2 ≠ 0}, (e.1.2.2.2 : ℂ) ≠ 0 := fun e he =>
    Complex.ofReal_ne_zero.2 he
  exact ((ContinuousOn.div (by fun_prop) hc hne).prodMk
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun e he => he)).prodMk
    (ContinuousOn.div (by fun_prop) hc hne)

theorem continuousOn_tubeRead (i : Fin 3) :
    ContinuousOn (tubeRead i) {e : Ambient | (e.2 i).2.2 ≠ 0} := by
  have hc : ContinuousOn (fun e : Ambient => ((e.2 i).2.2 : ℂ)) {e | (e.2 i).2.2 ≠ 0} := by
    fun_prop
  have hne : ∀ e ∈ {e : Ambient | (e.2 i).2.2 ≠ 0}, ((e.2 i).2.2 : ℂ) ≠ 0 := fun e he =>
    Complex.ofReal_ne_zero.2 he
  exact (ContinuousOn.div (by fun_prop) hc hne).prodMk (ContinuousOn.div (by fun_prop) hc hne)

theorem isOpenEmbedding_outerChart (hσ : 0 < σ) (hσ1 : σ < 1) :
    IsOpenEmbedding (outerChart σ p) := by
  let U : Set (space σ p) := {e | (e : Ambient).1.2.2.2 ≠ 0}
  have hU : IsOpen U :=
    isOpen_ne.preimage (f := fun e : space σ p => (e : Ambient).1.2.2.2) (by fun_prop)
  have hmem : ∀ x : outerSet σ, outerChart σ p x ∈ U := fun x => (outerScale_pos x.2).ne'
  have hcont : Continuous (outerChart σ p) :=
    (continuousOn_outerEmb hσ hσ1).domRestrict.subtype_mk _
  have hread : Continuous fun e : U => outerRead ((e : space σ p) : Ambient) :=
    continuousOn_outerRead.comp_continuous (by fun_prop) fun e => e.2
  have hval : IsEmbedding fun x : outerSet σ =>
      ((x.1.1 : ℂ × ℝ), ((x.1.2 : Circle) : ℂ)) :=
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
  have hf' : IsEmbedding fun x : outerSet σ => (⟨outerChart σ p x, hmem x⟩ : U) := by
    refine IsEmbedding.of_comp (hcont.subtype_mk _) hread ?_
    convert hval using 1
    funext x
    exact outerRead_outerEmb x.2
  refine ⟨IsEmbedding.subtypeVal.comp hf', ?_⟩
  convert hU using 1
  ext e
  refine ⟨?_, fun he => ?_⟩
  · rintro ⟨x, rfl⟩
    exact hmem x
  · obtain ⟨x, hx, h⟩ := exists_outerEmb_eq hσ hσ1 e.2 he
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩

theorem isOpenEmbedding_tubeChart (hσ : 0 < σ) (hσ1 : σ < 1) (i : Fin 3) :
    IsOpenEmbedding (tubeChart σ p i) := by
  let U : Set (space σ p) := {e | ((e : Ambient).2 i).2.2 ≠ 0}
  have hU : IsOpen U :=
    isOpen_ne.preimage (f := fun e : space σ p => ((e : Ambient).2 i).2.2) (by fun_prop)
  have hmem : ∀ x : tubeSet, tubeChart σ p i x ∈ U := fun x => by
    simp [U, tubeChart, tubeEmb, (cutoff_pos (sub_pos.2 x.2)).ne']
  have hcont : Continuous (tubeChart σ p i) :=
    (continuousOn_tubeEmb hσ hσ1 i).domRestrict.subtype_mk _
  have hread : Continuous fun e : U => tubeRead i ((e : space σ p) : Ambient) :=
    (continuousOn_tubeRead i).comp_continuous (by fun_prop) fun e => e.2
  have hval : IsEmbedding fun x : tubeSet => ((x.1.1 : ℂ), ((x.1.2 : Circle) : ℂ)) :=
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
  have hf' : IsEmbedding fun x : tubeSet => (⟨tubeChart σ p i x, hmem x⟩ : U) := by
    refine IsEmbedding.of_comp (hcont.subtype_mk _) hread ?_
    convert hval using 1
    funext x
    exact tubeRead_tubeEmb x.2
  refine ⟨IsEmbedding.subtypeVal.comp hf', ?_⟩
  convert hU using 1
  ext e
  refine ⟨?_, fun he => ?_⟩
  · rintro ⟨x, rfl⟩
    exact hmem x
  · obtain ⟨x, hx, h⟩ := exists_tubeEmb_eq_of_scale hσ hσ1 e.2 he
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩

/-- The involution of the glued space. -/
theorem mapsTo_swapSheets (σ : ℝ) (p : Fin 3 → ℤ) :
    MapsTo swapSheets (space σ p) (space σ p) := by
  rintro e (⟨x, hx, rfl⟩ | he)
  · refine Or.inl ⟨outerFlip x, fun i => ?_, (swapSheets_outerEmb x).symm⟩
    rw [show ((outerFlip x).1 : ℂ × ℝ) = ((x.1 : ℂ × ℝ).1, -(x.1 : ℂ × ℝ).2) from rfl,
      discRadius_conj]
    exact hx i
  · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 he
    refine Or.inr (mem_iUnion.2 ⟨i, (conj y.1, y.2⁻¹), ?_, (swapSheets_tubeEmb i y).symm⟩)
    show ‖conj y.1‖ < 1
    rw [RCLike.norm_conj]
    exact hy

end Knot.PretzelCover
