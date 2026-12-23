/-
A ribbon diagram in closed collars of the bottom and the top face of the cube.
-/
import Canon.Lemmas.RibbonGraph.NearFace
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# A ribbon diagram in collars of the faces

In thin closed collars of the bottom and the top face a ribbon diagram (`RibbonGraphB.Diagram`)
consists of the vertical segments that end in the points of its two boundaries.

## Main definitions

* `Published2.Links.RibbonGraph.IsCollar`: the collars.

## Main results

* `Published2.Links.RibbonGraph.isVerticalAt_of_depth_eq_zero`: at the faces the ribbons are
  vertical.
* `Published2.Links.RibbonGraph.exists_isCollar`: a diagram has collars.
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Published2.Links.RibbonGraph

open RibbonGraphB (level outward openCube unitSquare)
open RibbonGraphB.Diagram (depth)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : RibbonGraphB.Boundary C} (D : RibbonGraphB.Diagram A B)

/-- A point of a ribbon that is inside its parameters lies in the open cube. -/
theorem strand_mem_openCube_of_mem_Ioo (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    D.strand r s ∈ openCube :=
  D.strand_mem_openCube r s (Ioo_subset_Icc_self hs) fun e _ he => by
    cases e <;> simp [level] at he <;> linarith [hs.1, hs.2]

/-- **At the faces the ribbons of a diagram are vertical.** -/
theorem isVerticalAt_of_depth_eq_zero {top : Bool} {r : Fin D.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h0 : depth top (D.strand r s) = 0) : D.IsVerticalAt top r s := by
  obtain ⟨η, hη, hvert, -, -⟩ := D.exists_nearFace top
  have hne : (𝓝[Ioo (0 : ℝ) 1] s).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (by rwa [closure_Ioo zero_ne_one])
  have hd : Continuous fun s => depth top (D.strand r s) :=
    (RibbonGraphB.Diagram.continuous_depth top).comp (D.strand_contDiff r).continuous
  -- one point of the boundary serves for parameters arbitrarily near
  let P : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool → ℝ → Prop := fun a s =>
    (D.strand r s).1 = a.1.1 ∧ (D.strand r s).2.1 = a.1.2 ∧
      D.framing r s = (a.2.1.1, a.2.1.2, 0) ∧ D.colouring.ribbon r = a.2.2.1 ∧
      ∃ k : ℝ, deriv (D.strand r) s = (0, 0, k) ∧
        0 < (if a.2.2.2 then 1 else -1) * (outward (D.graph.dir r) * k)
  obtain ⟨a, ha, hfr⟩ : ∃ a ∈ (if top then B else A).pts, ∃ᶠ s in 𝓝[Ioo (0 : ℝ) 1] s, P a s := by
    by_contra! h
    have h1 := (eventually_all_finite (if top then B else A).finite).2 h
    have h2 : ∀ᶠ s in 𝓝[Ioo (0 : ℝ) 1] s, D.IsVerticalAt top r s := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (hd.continuousAt.eventually_lt continuousAt_const (h0.trans_lt hη.1))] with t ht hlt
      exact hvert r t (Ioo_subset_Icc_self ht) (strand_mem_openCube_of_mem_Ioo D r ht) hlt
    obtain ⟨t, ht, a, ha, hP⟩ := (h1.and h2).exists
    exact ht a ha hP
  -- the conditions are closed
  have hv : Continuous (deriv (D.strand r)) := (D.strand_contDiff r).continuous_deriv (by simp)
  have hc := (D.strand_contDiff r).continuous
  let S : Set ℝ := {t | (D.strand r t).1 = a.1.1 ∧ (D.strand r t).2.1 = a.1.2 ∧
    D.framing r t = (a.2.1.1, a.2.1.2, 0) ∧ (deriv (D.strand r) t).1 = 0 ∧
      (deriv (D.strand r) t).2.1 = 0 ∧
      0 ≤ (if a.2.2.2 then 1 else -1) * (outward (D.graph.dir r) * (deriv (D.strand r) t).2.2)}
  have hS : IsClosed S :=
    (isClosed_eq hc.fst continuous_const).inter <|
      (isClosed_eq hc.snd.fst continuous_const).inter <|
      (isClosed_eq (D.framing_contDiff r).continuous continuous_const).inter <|
        (isClosed_eq hv.fst continuous_const).inter <|
          (isClosed_eq hv.snd.fst continuous_const).inter <|
            isClosed_le continuous_const (continuous_const.mul (continuous_const.mul hv.snd.snd))
  have hcol : D.colouring.ribbon r = a.2.2.1 := by
    obtain ⟨t, -, -, -, h, -⟩ := hfr.exists
    exact h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ : s ∈ S := by
    rw [← hS.closure_eq, mem_closure_iff_frequently]
    refine (hfr.filter_mono nhdsWithin_le_nhds).mono ?_
    rintro t ⟨h1, h2, h3, -, k, hk, hpos⟩
    exact ⟨h1, h2, h3, by rw [hk], by rw [hk], by rw [hk]; exact hpos.le⟩
  have hk : deriv (D.strand r) s = (0, 0, (deriv (D.strand r) s).2.2) :=
    Prod.ext h4 (Prod.ext h5 rfl)
  refine ⟨a, ha, h1, h2, h3, hcol, _, hk, lt_of_le_of_ne h6 fun h => ?_⟩
  have h7 : (deriv (D.strand r) s).2.2 = 0 := by
    revert h
    cases a.2.2.2 <;> cases D.graph.dir r <;> simp [outward, eq_comm]
  exact (D.framing_independent r s hs).ne_zero (0 : Fin 2) (by
    rw [Matrix.cons_val_zero, hk, h7]
    rfl)

/-- In the closed collars of width `η` of the bottom and the top face the diagram consists of the
vertical segments that end in the points of its boundaries. -/
structure IsCollar (η : ℝ) : Prop where
  pos : 0 < η
  lt_half : η < 1 / 2
  vertical : ∀ top r, ∀ s ∈ Icc (0 : ℝ) 1, depth top (D.strand r s) ≤ η → D.IsVerticalAt top r s
  plaque : ∀ top c, ∀ q ∈ unitSquare, η < depth top (D.plaque c q)
  covered : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, ∀ h ∈ Icc 0 η,
    ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = (a.1.1, a.1.2, level top - outward top * h)

variable {D} in
/-- Thinner collars are collars. -/
theorem IsCollar.mono {η η' : ℝ} (h : IsCollar D η) (hη : 0 < η') (hle : η' ≤ η) :
    IsCollar D η' where
  pos := hη
  lt_half := hle.trans_lt h.lt_half
  vertical top r s hs hd := h.vertical top r s hs (hd.trans hle)
  plaque top c q hq := hle.trans_lt (h.plaque top c q hq)
  covered top a ha t ht := h.covered top a ha t ⟨ht.1, ht.2.trans hle⟩

/-- **A ribbon diagram has collars.** -/
theorem exists_isCollar : ∃ η, IsCollar D η := by
  choose η hη hvert hplaque hcov using fun top => D.exists_nearFace top
  obtain ⟨ε, hε, hε2, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∀ top, ε < η top := by
    refine ⟨min (1 / 2) (min (η false) (η true)) / 2, ?_, ?_, ?_⟩
    · exact half_pos (lt_min (by norm_num) (lt_min (hη _).1 (hη _).1))
    · linarith [min_le_left (1 / 2 : ℝ) (min (η false) (η true))]
    · have h1 := min_le_right (1 / 2 : ℝ) (min (η false) (η true))
      have h2 : 0 < min (1 / 2 : ℝ) (min (η false) (η true)) :=
        lt_min (by norm_num) (lt_min (hη _).1 (hη _).1)
      rintro (_ | _)
      · linarith [min_le_left (η false) (η true)]
      · linarith [min_le_right (η false) (η true)]
  refine ⟨ε, hε, hε2, fun top r s hs hd => ?_, fun top c q hq =>
    (hεη top).trans_le (hplaque top c q hq), fun top a ha h hh => ?_⟩
  · by_cases hc : D.strand r s ∈ openCube
    · exact hvert top r s hs hc (hd.trans_lt (hεη top))
    obtain ⟨e, hfree, rfl⟩ : ∃ e, D.graph.IsFree (r, e) ∧ s = level e := by
      by_contra! h
      exact hc (D.strand_mem_openCube r s hs h)
    obtain ⟨top', a, -, -, -, hend⟩ := D.free_end (r, e) hfree
    refine isVerticalAt_of_depth_eq_zero D hs ?_
    have h1 : (D.strand r (level e)).2.2 = level top' := by rw [hend.1]
    rw [depth, h1] at hd ⊢
    cases top <;> cases top' <;> simp [level, outward] at hd ⊢ <;> linarith
  · rcases hh.1.eq_or_lt with rfl | h0
    · obtain ⟨⟨r, e⟩, -, he⟩ := D.boundary_covered top a ha
      exact ⟨r, level e, by cases e <;> simp [level], he.trans (by simp)⟩
    · obtain ⟨r, s, hs, he⟩ := hcov top a ha h ⟨h0, hh.2.trans_lt (hεη top)⟩
      exact ⟨r, s, Ioo_subset_Icc_self hs, he⟩

end Published2.Links.RibbonGraph
