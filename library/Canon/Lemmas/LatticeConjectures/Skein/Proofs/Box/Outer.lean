/-
Boxes in space and the loose data outside them.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic
import Canon.Lemmas.RibbonGraph.Straighten
import Canon.Lemmas.Skein.RibbonSkein.Local

/-!
# Boxes in space and the loose data outside them

A box is the image of the closed cube under a map of space that is injective on the cube and has
positive Jacobian. The data of a diagram outside finitely many disjoint boxes are loose, except
that their free bases lie on the bottoms and tops of the boxes, at the points of given boundaries,
where they continue the vertical lines of the cubes at unit speed.

## Main definitions

* `LatticeConjectures.Skein.IsBoxes`: finitely many disjoint boxes.
* `LatticeConjectures.Skein.IsOuterEnd`: a framed curve leaves a box vertically.
* `LatticeConjectures.Skein.IsOuter`: the data of a diagram outside boxes.

## Main results

* `LatticeConjectures.Skein.isOuterEnd_of_eventuallyEq`: the curves given near their end by a
  vertical line of the cube leave the box vertically.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {ι : Type} {σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- Finitely many disjoint boxes: maps of space with positive Jacobian that are injective on the
closed cube, with disjoint images of it. -/
structure IsBoxes (σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff : ∀ j, ContDiff ℝ ∞ (σ j)
  det_pos : ∀ j x, 0 < det3 (fderiv ℝ (σ j) x (1, 0, 0)) (fderiv ℝ (σ j) x (0, 1, 0))
    (fderiv ℝ (σ j) x (0, 0, 1))
  injOn : ∀ j, InjOn (σ j) (Icc 0 1)
  disjoint : ∀ j j', j ≠ j' → Disjoint (σ j '' Icc 0 1) (σ j' '' Icc 0 1)

/-- The map of a box is differentiable. -/
theorem IsBoxes.differentiable (h : IsBoxes σ) (j : ι) : Differentiable ℝ (σ j) :=
  (h.contDiff j).differentiable (by simp)

/-- The boxes have only one point of one cube over each of their points. -/
theorem IsBoxes.eq_of_eq (h : IsBoxes σ) {j j' : ι} {x x' : ℝ × ℝ × ℝ}
    (hx : x ∈ Icc (0 : ℝ × ℝ × ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ × ℝ × ℝ) 1) (he : σ j x = σ j' x') :
    j = j' ∧ x = x' := by
  obtain rfl : j = j' := by
    by_contra hne
    exact (h.disjoint j j' hne).le_bot ⟨mem_image_of_mem _ hx, he ▸ mem_image_of_mem _ hx'⟩
  exact ⟨rfl, h.injOn j hx hx' he⟩

/-- The differential of the map of a box is injective. -/
theorem IsBoxes.injective_fderiv (h : IsBoxes σ) (j : ι) (x : ℝ × ℝ × ℝ) :
    Function.Injective (fderiv ℝ (σ j) x) :=
  injective_of_det3_pos _ (h.det_pos j x)

/-- The point over `p` of the bottom or top of the closed cube. -/
def facePoint (top : Bool) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2, level top)

/-- The points over the open square of the faces lie in the closed cube. -/
theorem facePoint_mem {top : Bool} {p : ℝ × ℝ} (hp : p ∈ openSquare) :
    facePoint top p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
  mem_Icc_space_iff.2 ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2, by
    cases top <;> simp [facePoint, level]⟩

/-- The points of the faces are not in the open cube. -/
theorem facePoint_notMem_openCube (top : Bool) (p : ℝ × ℝ) : facePoint top p ∉ openCube := by
  rintro ⟨-, h0, h1⟩
  cases top <;> simp [facePoint, level] at h0 h1

/-- A point of the faces determines the face and the position. -/
theorem facePoint_inj {top top' : Bool} {p p' : ℝ × ℝ} (h : facePoint top p = facePoint top' p') :
    top = top' ∧ p = p' := by
  simp only [facePoint, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, Prod.ext h1 h2⟩
  cases top <;> cases top' <;> simp [level] at h3 ⊢

/-- The curve `γ` with framing `ν` leaves the box `τ` at its end `e` vertically, from the point
`p` of the face `top` with framing vector `v`: near the end, on both sides, it is the image of
the vertical line through the point, run through at unit speed, with the image of the constant
framing. -/
def IsOuterEnd (τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (γ ν : ℝ → ℝ × ℝ × ℝ) (e top : Bool)
    (p v : ℝ × ℝ) : Prop :=
  ∀ᶠ t in 𝓝 (0 : ℝ), γ (fromEnd e t) = τ (p.1, p.2, level top - outward top * t) ∧
    ν (fromEnd e t) = fderiv ℝ τ (p.1, p.2, level top - outward top * t) (v.1, v.2, 0)

/-- A curve which is near its end the image of the vertical line of the cube, with the image of
the constant framing, leaves the box vertically. -/
theorem isOuterEnd_of_eventuallyEq {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {γ ν : ℝ → ℝ × ℝ × ℝ}
    {e top : Bool} {p v : ℝ × ℝ}
    (hγ : γ =ᶠ[𝓝 (level e)] fun s => τ (p.1, p.2, level top - outward top * toEnd e s))
    (hν : ν =ᶠ[𝓝 (level e)]
      fun s => fderiv ℝ τ (p.1, p.2, level top - outward top * toEnd e s) (v.1, v.2, 0)) :
    IsOuterEnd τ γ ν e top p v := by
  have ht : Tendsto (fromEnd e) (𝓝 0) (𝓝 (level e)) :=
    (continuous_fromEnd e).tendsto' 0 _ (fromEnd_zero e)
  filter_upwards [ht.eventually hγ, ht.eventually hν] with t h1 h2
  rw [h1, h2, toEnd_fromEnd]
  exact ⟨rfl, rfl⟩

/-- The end of a curve that leaves a box vertically is the point on the face of the box. -/
theorem IsOuterEnd.apply_level {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {γ ν : ℝ → ℝ × ℝ × ℝ}
    {e top : Bool} {p v : ℝ × ℝ} (h : IsOuterEnd τ γ ν e top p v) :
    γ (level e) = τ (facePoint top p) := by
  have h0 := h.self_of_nhds.1
  rwa [fromEnd_zero, mul_zero, sub_zero] at h0

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The data of a diagram outside the boxes `σ j`, whose bottoms and tops carry the boundaries
`A j` and `B j`: they are loose, except that their free bases leave the boxes vertically at the
points of the boundaries, one at each point, and otherwise they do not meet the boxes. A base
leaving at a point of a top is directed upwards there when its point is `+`, as a ribbon above
the point, and likewise below the point at a bottom. -/
structure IsOuter (σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (A B : ι → Boundary C) (S : Shape C) :
    Prop where
  strand_contDiff : ∀ r, ContDiff ℝ ∞ (S.strand r)
  framing_contDiff : ∀ r, ContDiff ℝ ∞ (S.framing r)
  plaque_contDiff : ∀ c, ContDiff ℝ ∞ (S.plaque c)
  framing_independent : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![deriv (S.strand r) s, S.framing r s]
  plaque_immersion : ∀ c, ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ (S.plaque c) q)
  annular_periodic : ∀ r, S.graph.annular r = true →
    Function.Periodic (S.strand r) 1 ∧ Function.Periodic (S.framing r) 1
  strand_injective : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    S.strand r s = S.strand r' s' → r = r' ∧ (s = s' ∨ S.graph.annular r = true ∧ |s - s'| = 1)
  plaque_injective : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
    S.plaque c q = S.plaque c' q' → c = c' ∧ q = q'
  strand_plaque : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
    S.strand r s = S.plaque c q → ∃ e top, (r, e) ∈ S.graph.legs c top ∧ s = level e ∧
      q.2 = level top
  legs_attached : ∀ c top, ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
    List.Forall₂ (fun b x => IsLegAt (S.strand b.1) (S.framing b.1) (S.plaque c) b.2 top x)
      (S.graph.legs c top) xs
  free_end : ∀ b, S.graph.IsFree b → ∃ j top, ∃ a ∈ (if top then B j else A j).pts,
    S.colouring.ribbon b.1 = a.2.2.1 ∧ a.2.2.2 = S.graph.upward b (!top) ∧
      IsOuterEnd (σ j) (S.strand b.1) (S.framing b.1) b.2 top a.1 a.2.1
  boundary_covered : ∀ j top, ∀ a ∈ (if top then B j else A j).pts, ∃ b,
    S.graph.IsFree b ∧ S.strand b.1 (level b.2) = σ j (facePoint top a.1)
  strand_box : ∀ j r, ∀ s ∈ Icc (0 : ℝ) 1, S.strand r s ∈ σ j '' Icc 0 1 →
    ∃ e, S.graph.IsFree (r, e) ∧ s = level e
  plaque_box : ∀ j c, ∀ q ∈ unitSquare, S.plaque c q ∉ σ j '' Icc 0 1

end LatticeConjectures.Skein
