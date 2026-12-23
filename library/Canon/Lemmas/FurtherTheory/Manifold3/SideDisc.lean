/-
The thickened one-holed torus with a disc on its side.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.DiscSide
import Canon.Lemmas.FurtherTheory.Manifold3.MarkedPair
import Canon.Lemmas.FurtherTheory.Manifold3.ModelPairs
import Canon.Lemmas.FurtherTheory.Manifold3.SideCollar
import Canon.Lemmas.FurtherTheory.Manifold3.SquareCollar

/-!
# A disc on the side of the thickened one-holed torus

The side of the one-holed torus times an interval is an annulus over the square around the hole.
The two ends and a disc on this side form an incompressible surface in the boundary.

## Main results

* `FurtherTheory.exists_side_collar`.
* `FurtherTheory.nonempty_homeomorph_sideDisc`.
* `FurtherTheory.sideDisc_pair`.
-/

open Set Metric Topology TopManifold Manifold3 Manifold3.CharacteristicPairExamples
open scoped unitInterval

namespace FurtherTheory

/-- A disc on the side of the thickened one-holed torus: it lies over one edge of the square. -/
def sideDisc : Set TorusBlock :=
  {p | (p.1.1.1 : ℂ) = Complex.I ∧ (p.1.1.2 : ℂ).re ≤ 0 ∧ |(p.2 : ℝ) - 1 / 2| ≤ 1 / 4}

/-- The collar of the side. -/
theorem exists_side_collar : ∃ κ : Circle × I → HoledTorus.Surface, Continuous κ ∧
    Function.Injective κ ∧ IsOpen (κ '' {q | q.2 ≠ 1}) ∧
    κ '' {q | (q.2 : ℝ) < 1 / 2} = {x | (x.1.1 : ℂ).re < 1 / 2 ∧ (x.1.2 : ℂ).re < 1 / 2} ∧
    κ '' {q | (q.2 : ℝ) ≤ 1 / 2} = {x | (x.1.1 : ℂ).re ≤ 1 / 2 ∧ (x.1.2 : ℂ).re ≤ 1 / 2} ∧
    (∀ p ∈ sideDisc, ∃ z, κ (z, 0) = p.1) ∧
    ∀ (d : closedBall (0 : ℂ) 1 → HoledTorus.Surface) (ζ : Circle → Circle), Continuous d →
      Continuous ζ → (∀ z, d (Circle.toClosedBall z) = κ (ζ z, ⟨1 / 2, by norm_num⟩)) →
      ∃ Z : closedBall (0 : ℂ) 1 → Circle, Continuous Z ∧ ∀ z, Z (Circle.toClosedBall z) = ζ z := by
  obtain ⟨κ, hκ, hinj, hsin, hr, hdisc⟩ := exists_square_collar
  have hle : ∀ s : I, Real.sin (s * (Real.pi / 3)) ≤ √3 / 2 := fun s => by
    have h2 := not_lt.1 (mt (sin_third_lt_iff 1 s).1 (not_lt.2 unitInterval.le_one'))
    rwa [Icc.coe_one, one_mul, Real.sin_pi_div_three] at h2
  let h : I := ⟨1 / 2, by norm_num⟩
  have h6 : Real.sin (h * (Real.pi / 3)) = 1 / 2 := sin_third_half
  have himg : ∀ s : I, κ '' {q | q.2 < s} = {x | max (x.1.1 : ℂ).re (x.1.2 : ℂ).re <
      Real.sin (s * (Real.pi / 3))} := fun s => by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (hsin q).trans_lt ((sin_third_lt_iff _ _).2 hq)
    · intro hx
      obtain ⟨q, rfl⟩ := hr x (le_of_lt (lt_of_lt_of_le hx (hle s)))
      exact ⟨q, (sin_third_lt_iff _ _).1 ((hsin q).symm.trans_lt hx), rfl⟩
  refine ⟨κ, hκ, hinj, ?_, ?_, ?_, fun p hp => ?_, hdisc _⟩
  · simp only [← unitInterval.lt_one_iff_ne_one]
    rw [himg 1]
    exact isOpen_lt (by fun_prop) continuous_const
  · refine (himg h).trans ?_
    simp only [h6, max_lt_iff]
  · ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine max_le_iff.1 ((hsin q).trans_le ?_)
      rw [← h6, ← not_lt, sin_third_lt_iff]
      exact not_lt.2 (show q.2 ≤ h from hq)
    · intro hx
      have h1 := max_le_iff.2 hx
      obtain ⟨q, rfl⟩ := hr x (h1.trans (h6 ▸ hle h))
      rw [hsin, ← h6, ← not_lt, sin_third_lt_iff] at h1
      exact ⟨q, not_lt.1 h1, rfl⟩
  · have h1 : max (p.1.1.1 : ℂ).re (p.1.1.2 : ℂ).re = 0 := by
      rw [hp.1, Complex.I_re, max_eq_left hp.2.1]
    obtain ⟨q, hq⟩ := hr p.1 (h1.trans_le (by positivity))
    have h2 : q.2 = 0 := le_antisymm (not_lt.1 fun h => by
      have h3 := (sin_third_lt_iff 0 q.2).2 h
      rw [← hsin, hq, h1] at h3
      simp at h3) unitInterval.nonneg'
    exact ⟨q.1, hq ▸ congrArg κ (Prod.ext rfl h2.symm)⟩

/-- The square of an edge and an interval is a disc. -/
theorem nonempty_homeomorph_sideDisc : Nonempty (↥sideDisc ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨e, -, hle, -⟩ := exists_square_homeomorph_disc
  have hb : ∀ z : closedBall (0 : ℂ) 1, |(e.symm z).re| ≤ 1 ∧ |(e.symm z).im| ≤ 1 := fun z => by
    rw [← hle, e.apply_symm_apply]
    exact mem_closedBall_zero_iff.1 z.2
  have ht : ∀ z : closedBall (0 : ℂ) 1, 1 / 2 + (e.symm z).im / 4 ∈ Icc (0 : ℝ) 1 := fun z => by
    have h := abs_le.1 (hb z).2
    constructor <;> linarith
  let f : closedBall (0 : ℂ) 1 → TorusBlock := fun z =>
    (⟨(Circle.ofNormOne Complex.I (by simp), -rightPoint (e.symm z).re), Or.inl le_rfl⟩, ⟨_, ht z⟩)
  have hf : Continuous f := by
    have := continuous_rightPoint
    fun_prop
  have hinj : Function.Injective f := fun z w h => by
    have h1 : rightPoint (e.symm z).re = rightPoint (e.symm w).re :=
      neg_injective (congrArg (fun x : TorusBlock => x.1.1.2) h)
    have h2 : 1 / 2 + (e.symm z).im / 4 = 1 / 2 + (e.symm w).im / 4 :=
      congrArg (fun x : TorusBlock => (x.2 : ℝ)) h
    refine Subtype.ext (e.symm.injective (Complex.ext ?_ (by linarith)))
    rw [← im_rightPoint (hb z).1, h1, im_rightPoint (hb w).1]
  have hr : range f = sideDisc := by
    refine Subset.antisymm (range_subset_iff.2 fun z => ⟨rfl, ?_, ?_⟩) fun x hx => ?_
    · show (-(rightPoint (e.symm z).re : ℂ)).re ≤ 0
      rw [Complex.neg_re, re_rightPoint, neg_nonpos]
      exact Real.sqrt_nonneg _
    · show |1 / 2 + (e.symm z).im / 4 - 1 / 2| ≤ 1 / 4
      rw [add_sub_cancel_left, abs_div, abs_of_pos (four_pos : (0 : ℝ) < 4)]
      linarith [(hb z).2]
    · have h1 : (rightPoint ((-x.1.1.2 : Circle) : ℂ).im : ℂ) = ((-x.1.1.2 : Circle) : ℂ) :=
        rightPoint_im (Circle.norm_coe _) (by
          show 0 ≤ (-(x.1.1.2 : ℂ)).re
          rw [Complex.neg_re, neg_nonneg]
          exact hx.2.1)
      have h2 := abs_le.1 hx.2.2
      have hw : ‖e ⟨((-x.1.1.2 : Circle) : ℂ).im, 4 * ((x.2 : ℝ) - 1 / 2)⟩‖ ≤ 1 := (hle _).2
        ⟨(Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe _),
          abs_le.2 ⟨by linarith, by linarith⟩⟩
      refine ⟨⟨_, mem_closedBall_zero_iff.2 hw⟩,
        Prod.ext (Subtype.ext (Prod.ext (Circle.ext hx.1.symm) ?_)) (Subtype.ext ?_)⟩
      · simp only [f, e.symm_apply_apply]
        rw [Circle.ext h1, neg_neg]
      · simp only [f, e.symm_apply_apply]
        ring
  exact ⟨((hf.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).symm⟩

theorem disjoint_ends_sideDisc : Disjoint (ends HoledTorus.Surface) sideDisc := by
  refine disjoint_left.2 fun p hp hpD => ?_
  have h := abs_le.1 hpD.2.2
  rcases hp with hp | hp <;> rw [hp] at h <;> norm_num at h

/-- **The two ends and the disc on the side** satisfy all the conditions on an incompressible
pair. -/
theorem sideDisc_pair :
    IsTopologicalManifold 3 TorusBlock ∧ CompactSpace TorusBlock ∧
      Nonempty (Orientation 3 TorusBlock) ∧ IsIrreducible TorusBlock ∧
      IsClosed (ends HoledTorus.Surface ∪ sideDisc) ∧
      ends HoledTorus.Surface ∪ sideDisc ⊆ boundary 3 TorusBlock ∧
      IsTopologicalManifold 2 ↥(ends HoledTorus.Surface ∪ sideDisc) ∧
      IsPi1Injective (ends HoledTorus.Surface ∪ sideDisc) := by
  have := HoledTorus.compactSpace_surface
  obtain ⟨e⟩ := nonempty_homeomorph_sideDisc
  obtain ⟨κ, hκ, hinj, hopen, -, -, hD, -⟩ := exists_side_collar
  have hb : sideDisc ⊆ boundary 3 TorusBlock := fun p hp => by
    have h := HoledTorus.isTopologicalManifold_surface.boundary_prod_unitInterval
    change boundary 3 TorusBlock = _ at h
    obtain ⟨z, hz⟩ := hD p hp
    exact h ▸ Or.inl (hz ▸ mem_boundary_collar hκ hinj hopen z)
  obtain ⟨h1, h2, h3, h4⟩ :=
    ends_union_disc HoledTorus.isTopologicalManifold_surface hb disjoint_ends_sideDisc e
  exact holedTorus_pair h1 h2 h3 h4

end FurtherTheory
