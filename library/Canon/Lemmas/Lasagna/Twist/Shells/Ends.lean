/-
The two ends of a shell over a link cobordism.
-/
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Lasagna.Twist.Handle.Exists.SurfaceTangent
import Canon.Lemmas.Lasagna.Twist.Shells.Angles
import Canon.Lemmas.Lasagna.Twist.Shells.Motion

/-!
# The ends of shells

A shell over a link cobordism meets both of its spheres in the links of the cobordism put on the
sphere, is a product with a segment near both, and has the two level ends as boundary.

## Main results

* `Lasagna.Diagram.IsShellOver.carrier_eq`: the links of a shell.
* `Lasagna.Diagram.IsShellOver.exists_collar`: the collars of a shell.
* `Lasagna.Diagram.IsShellOver.hasAngles`: a shell has angles if its cobordism has.
* `Lasagna.hasAngles_of_isotopicB`: angles pass along isotopies of cobordisms.
-/

open scoped Manifold ContDiff
open Metric Set Function

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Space times time. -/
private abbrev E31 : Type := EuclideanSpace ℝ (Fin 3) × ℝ

variable {K K' : SphereLink} {m m' : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S S' : Knot.LinkCobordism L L'}
  {E : Diagram (fun _ : Unit => K) K'}

/-- The rays of `radialPoint`. -/
theorem eq_of_radialPoint_eq_smul {q : E31} (hq : -1 < q.2) {p : sphere (0 : E4) 1} {t : ℝ}
    (ht : 0 < t) (h : radialPoint q = t • (p : E4)) :
    q.2 = 2 * t - 1 ∧ Knot.stereoInv q.1 = p :=
  RadialProduct.eq_of_radial_eq_smul hq ht h

namespace Diagram.IsShellOver

variable (h : E.IsShellOver S)

include h

/-- **The links of a shell.** -/
theorem carrier_eq :
    K.carrier = Knot.stereoInv '' L.carrier ∧ K'.carrier = Knot.stereoInv '' L'.carrier := by
  constructor
  · ext p
    constructor
    · intro hp
      obtain ⟨hx, -⟩ := (E.inter_image' ()).symm.subset (mem_image_of_mem _ hp)
      rw [h.2, show (E.ball ()).sphereMap p = (1 / 2 : ℝ) • (p : E4) from
        h.1 p (sphere_subset_closedBall p.2)] at hx
      obtain ⟨⟨x, τ⟩, hq, he⟩ := hx
      obtain ⟨e₁, e₂⟩ := eq_of_radialPoint_eq_smul (by linarith [hq.2.1]) (by norm_num) he
      obtain rfl : τ = 0 := by norm_num at e₁; exact e₁
      exact ⟨x, mem_surface_levels.1.1 hq, e₂⟩
    · rintro ⟨x, hx, rfl⟩
      have hmem : radialPoint (x, 0) ∈ E.surface.carrier :=
        h.2.symm ▸ mem_image_of_mem _ (mem_surface_levels.1.2 hx)
      have hball : radialPoint (x, 0) ∈ (E.ball ()).image := by
        refine ⟨_, sphere_subset_closedBall (Knot.stereoInv x).2, ?_⟩
        rw [h.1 _ (sphere_subset_closedBall (Knot.stereoInv x).2), radialPoint]
        norm_num
      obtain ⟨p, hp, he⟩ := (E.inter_image' ()).subset ⟨hmem, hball⟩
      rw [show (E.ball ()).sphereMap p = (1 / 2 : ℝ) • (p : E4) from
        h.1 p (sphere_subset_closedBall p.2)] at he
      exact (eq_of_radialPoint_eq_smul (q := (x, 0)) (by norm_num) (by norm_num) he.symm).2 ▸ hp
  · ext p
    constructor
    · intro hp
      obtain ⟨hx, -⟩ := E.crosses_standard'.1.symm.subset (mem_image_of_mem _ hp)
      rw [h.2] at hx
      obtain ⟨⟨x, τ⟩, hq, he⟩ := hx
      obtain ⟨e₁, e₂⟩ := eq_of_radialPoint_eq_smul (t := 1) (p := p) (by linarith [hq.2.1]) one_pos
        (he.trans (one_smul ℝ _).symm)
      obtain rfl : τ = 1 := by norm_num at e₁; exact e₁
      exact ⟨x, mem_surface_levels.2.1 hq, e₂⟩
    · rintro ⟨x, hx, rfl⟩
      have hmem : radialPoint (x, 1) ∈ E.surface.carrier :=
        h.2.symm ▸ mem_image_of_mem _ (mem_surface_levels.2.2 hx)
      have hsph : radialPoint (x, 1) ∈ range Ball.standard.sphereMap :=
        ⟨Knot.stereoInv x, by simp [radialPoint, Ball.sphereMap, Ball.standard]⟩
      obtain ⟨p, hp, he⟩ := E.crosses_standard'.1.subset ⟨hmem, hsph⟩
      exact (eq_of_radialPoint_eq_smul (q := (x, 1)) (p := p) (by norm_num) one_pos
        (he.symm.trans (one_smul ℝ _).symm)).2 ▸ hp

/-- **The collars of a shell.** -/
theorem exists_collar :
    (∃ δ > (0 : ℝ), ∀ p : sphere (0 : E4) 1, ∀ t ∈ Icc (1 / 2 : ℝ) (1 / 2 + δ),
      t • (p : E4) ∈ E.surface.carrier ↔ p ∈ K.carrier) ∧
    ∃ δ > (0 : ℝ), ∀ p : sphere (0 : E4) 1, ∀ t ∈ Icc (1 - δ) 1,
      t • (p : E4) ∈ E.surface.carrier ↔ p ∈ K'.carrier := by
  obtain ⟨hK, hK'⟩ := h.carrier_eq
  have key : ∀ (p : sphere (0 : E4) 1) (t : ℝ), t ∈ Icc (1 / 2 : ℝ) 1 →
      (t • (p : E4) ∈ E.surface.carrier ↔
        ∃ x, Knot.stereoInv x = p ∧ (x, 2 * t - 1) ∈ S.carrier) := fun p t ht => by
    rw [h.2]
    constructor
    · rintro ⟨⟨x, τ⟩, hq, he⟩
      obtain ⟨e₁, e₂⟩ := eq_of_radialPoint_eq_smul (by linarith [hq.2.1])
        (by linarith [ht.1]) he
      exact ⟨x, e₂, e₁ ▸ hq.1⟩
    · rintro ⟨x, rfl, hx⟩
      refine ⟨(x, 2 * t - 1), ⟨hx, by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [radialPoint]
      congr 1
      ring
  obtain ⟨ε, hε, hbot⟩ := S.bottom'
  obtain ⟨η, hη, htop⟩ := S.top'
  refine ⟨⟨min (ε / 4) (1 / 2), lt_min (by linarith) (by norm_num), fun p t ht => ?_⟩,
    ⟨min (η / 4) (1 / 2), lt_min (by linarith) (by norm_num), fun p t ht => ?_⟩⟩
  · have := min_le_left (ε / 4) (1 / 2 : ℝ)
    rw [key p t ⟨ht.1, by linarith [ht.2, min_le_right (ε / 4) (1 / 2 : ℝ)]⟩, hK]
    exact exists_congr fun x =>
      and_comm.trans (and_congr_left' ((hbot _ (by linarith [ht.2])).1 x))
  · have := min_le_left (η / 4) (1 / 2 : ℝ)
    rw [key p t ⟨by linarith [ht.1, min_le_right (η / 4) (1 / 2 : ℝ)], ht.2⟩, hK']
    exact exists_congr fun x =>
      and_comm.trans (and_congr_left' ((htop _ (by linarith [ht.1])).1 x))

/-- **A shell has angles** if its cobordism has, relative to the two level ends. -/
theorem hasAngles (hang : HasAngles S.surface (S.surface ∩ {q | q.2 = 0 ∨ q.2 = 1})) :
    HasAngles E.surface.carrier E.surface.boundary := by
  have hi : InjOn radialPoint S.surface :=
    injOn_radialPoint.mono fun q hq => show -1 < q.2 by linarith [hq.2.1]
  suffices hB : E.surface.boundary = radialPoint '' (S.surface ∩ {q | q.2 = 0 ∨ q.2 = 1}) by
    rw [h.2, hB]
    exact hang.image S.isCompact' contDiff_radialPoint.continuous.continuousOn hi
  obtain ⟨hK, hK'⟩ := h.carrier_eq
  rw [E.boundary_eq', show (⋃ i, (E.ball i).sphereMap '' K.carrier) =
    (E.ball ()).sphereMap '' K.carrier from iSup_unique _, hK, hK', image_image, image_image]
  have e₀ : ∀ x, (E.ball ()).sphereMap (Knot.stereoInv x) = radialPoint (x, 0) := fun x => by
    show (E.ball ()).toFun _ = _
    rw [h.1 _ (sphere_subset_closedBall (Knot.stereoInv x).2), radialPoint]
    norm_num
  have e₁ : ∀ x, Ball.standard.sphereMap (Knot.stereoInv x) = radialPoint (x, 1) := fun x => by
    simp [radialPoint, Ball.sphereMap, Ball.standard]
  simp only [e₀, e₁]
  ext y
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨(x, 1), ⟨mem_surface_levels.2.2 hx, .inr rfl⟩, rfl⟩
    · exact ⟨(x, 0), ⟨mem_surface_levels.1.2 hx, .inl rfl⟩, rfl⟩
  · rintro ⟨⟨x, τ⟩, ⟨hq, hl⟩, rfl⟩
    rcases hl with hl | hl <;> obtain rfl : τ = _ := hl
    · exact .inr ⟨x, mem_surface_levels.1.1 hq, rfl⟩
    · exact .inl ⟨x, mem_surface_levels.2.1 hq, rfl⟩

end Diagram.IsShellOver

/-- **Angles pass along isotopies** of cobordisms. -/
theorem hasAngles_of_isotopicB (h : S.IsotopicB S')
    (hang : HasAngles S.surface (S.surface ∩ {q | q.2 = 0 ∨ q.2 = 1})) :
    HasAngles S'.surface (S'.surface ∩ {q | q.2 = 0 ∨ q.2 = 1}) := by
  obtain ⟨ψ, -, -, hfix, himg, -⟩ := h
  have hS := S.image_surface_of_fixed (ψ 1) (hfix 1) himg
  have hl : ∀ q : E31, q.2 = 0 ∨ q.2 = 1 → ψ 1 q = q := fun q hq =>
    hfix 1 q (hq.imp le_of_eq ge_of_eq)
  have hB : ψ 1 '' (S.surface ∩ {q | q.2 = 0 ∨ q.2 = 1}) =
      S'.surface ∩ {q | q.2 = 0 ∨ q.2 = 1} := by
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
      exact ⟨hS.subset (mem_image_of_mem _ hq), (hl q hq').symm ▸ hq'⟩
    · obtain ⟨p, hp, rfl⟩ := hS.symm.subset hq.1
      have e := (ψ 1).injective (hl _ hq.2)
      exact ⟨p, ⟨hp, e ▸ hq.2⟩, rfl⟩
  rw [← hB, ← hS]
  exact hang.image S.isCompact' (ψ 1).continuous.continuousOn
    (ψ 1).injective.injOn

end Lasagna

end
