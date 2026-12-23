/-
The discs at the ends of tubes, in the coordinates of triangles.
-/
import Canon.Lemmas.Topology.DiscHomeomorph
import Canon.Lemmas.Topology.FundamentalShadowLink.Slab

/-!
# The discs at the ends of tubes

A disc that covers a triangle of a truncated tetrahedron takes the coordinates of the triangle after
an isotopy, if the corners of the triangle are numbered in one of the two cyclic orders.

## Main results

* `FurtherNotions.ShadowDrawing.exists_end`.
-/

noncomputable section

open Metric Set Topology Homeomorph

open FundamentalShadowLink

namespace FurtherNotions.ShadowDrawing

/-- The restriction to the circle of a homeomorphism of the disc. -/
def rim (φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) : Circle ≃ₜ Circle :=
  circleSphereHomeomorph.trans ((sphereRestrict φ (norm_apply_closedBall_eq_one φ)
    (norm_apply_closedBall_eq_one φ.symm)).trans circleSphereHomeomorph.symm)

theorem coe_rim (φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) {w : Circle}
    {z : closedBall (0 : ℂ) 1} (h : (z : ℂ) = w) : (rim φ w : ℂ) = φ z :=
  congrArg (fun z => (φ z : ℂ)) (Subtype.ext h.symm)

/-- A homeomorphism of the disc that keeps the direction of the circle is isotopic to the
identity. -/
theorem isotopicB_refl_of_degree_rim {φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}
    (h : Circle.degree (rim φ : C(Circle, Circle)) = 1) : φ.IsotopicB (.refl _) :=
  (isotopicB_coneHomeomorph_sphereRestrict φ _ _).trans
    (isotopicB_refl_coneHomeomorph_of_degree_eq_one _ h).symm

/-- An involution of the circle with a fixed point that keeps the direction is the identity. -/
theorem eq_of_degree_eq_one {θ : Circle ≃ₜ Circle}
    (hθ : Circle.degree (θ : C(Circle, Circle)) = 1) (h : ∀ z, θ (θ z) = z) {z₀ : Circle}
    (h₀ : θ z₀ = z₀) (z : Circle) : θ z = z := by
  obtain ⟨F, hF, hF', hFθ, -⟩ := Circle.exists_strictMono_lift θ hθ
  obtain ⟨x₀, rfl⟩ := Circle.exp_surjective z₀
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hFθ x₀).trans h₀)
  let G : ℝ → ℝ := fun x => F x - m * (2 * Real.pi)
  have hG : ∀ x, Circle.exp (G x) = θ (Circle.exp x) := fun x => by
    rw [← hFθ, Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one]
  have hG' : StrictMono G := fun x y hxy => sub_lt_sub_right (hF' hxy) _
  have hGc : Continuous G := hF.sub continuous_const
  have h1 : G x₀ = x₀ := by
    simp only [G, hm]
    ring
  have h2 := congrFun (Circle.eq_of_exp_eq (F := fun x => G (G x)) (G := id) (hGc.comp hGc)
    continuous_id (fun x => by rw [hG, hG, h]; rfl) x₀ (by rw [h1, h1]; rfl))
  obtain ⟨x, rfl⟩ := Circle.exp_surjective z
  rw [← hG]
  congr 1
  rcases lt_trichotomy (G x) x with h3 | h3 | h3
  · exact absurd (h2 x) (((hG' h3).trans h3).ne)
  · exact h3
  · exact absurd (h2 x) ((h3.trans (hG' h3)).ne')

/-- The reflection of a triangle that exchanges two corners. -/
def flip (w : stdSimplex ℝ (Fin 3)) : stdSimplex ℝ (Fin 3) :=
  ⟨fun k => w.1 (Equiv.swap 1 2 k), fun _ => w.2.1 _,
    (Equiv.sum_comp (Equiv.swap 1 2) w.1).trans w.2.2⟩

theorem flip_flip (w : stdSimplex ℝ (Fin 3)) : flip (flip w) = w :=
  Subtype.ext (funext fun k => congrArg w.1 (Equiv.swap_apply_self 1 2 k))

theorem continuous_flip : Continuous flip := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  exact (continuous_apply (Equiv.swap 1 2 k)).comp continuous_subtype_val

/-- On the triangle at a corner of a truncated tetrahedron. -/
theorem slab_flip (w : stdSimplex ℝ (Fin 3)) :
    slab 1 (flip w) = permBlock (.swap 2 3) (slab 1 w) := by
  refine Subtype.ext (funext fun k => ?_)
  fin_cases k <;> rfl

variable {θ : stdSimplex ℝ (Fin 3) ≃ₜ closedBall (0 : ℂ) 1}

/-- The reflection of a disc that exchanges two corners. -/
def discFlip (θ : stdSimplex ℝ (Fin 3) ≃ₜ closedBall (0 : ℂ) 1) :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  θ.symm.trans (.trans ⟨⟨flip, flip, flip_flip, flip_flip⟩, continuous_flip, continuous_flip⟩ θ)

theorem discFlip_apply (w : stdSimplex ℝ (Fin 3)) : discFlip θ (θ w) = θ (flip w) :=
  congrArg (fun w => θ (flip w)) (θ.symm_apply_apply w)

theorem flip_vertex (k : Fin 3) :
    flip (stdSimplex.vertex k) = stdSimplex.vertex (Equiv.swap 1 2 k) := by
  refine Subtype.ext (funext fun j => ?_)
  fin_cases k <;> fin_cases j <;> rfl

/-- It reverses the direction of the circle. -/
theorem degree_rim_discFlip (hθ : ∀ w, ‖(θ w : ℂ)‖ = 1 ↔ ∃ k, w.1 k = 0) :
    Circle.degree (rim (discFlip θ) : C(Circle, Circle)) = -1 := by
  refine (Circle.degree_homeomorph _).resolve_left fun h => ?_
  have h1 : ∀ k : Fin 3, ∃ z : Circle, (θ (stdSimplex.vertex k) : ℂ) = z := fun k => by
    have h : ‖(θ (stdSimplex.vertex k) : ℂ)‖ = 1 := (hθ _).2 (by
      obtain ⟨j, hj⟩ := exists_ne k
      exact ⟨j, Pi.single_eq_of_ne hj _⟩)
    exact ⟨⟨_, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩
  choose z hz using h1
  have h2 : ∀ k, rim (discFlip θ) (z k) = z (Equiv.swap 1 2 k) := fun k => Circle.ext
    ((coe_rim _ (hz k)).trans (by rw [discFlip_apply, flip_vertex, hz]))
  have h3 := eq_of_degree_eq_one h (fun w => Circle.ext ?_) (h2 0) (z 1)
  · rw [h2, Equiv.swap_apply_left] at h3
    have h4 := θ.injective (Subtype.ext ((hz 2).trans ((congrArg _ h3).trans (hz 1).symm)))
    exact absurd (stdSimplex.vertex_injective h4) (by decide)
  · have h4 : (w : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 w.norm_coe.le
    rw [coe_rim (z := discFlip θ ⟨w, h4⟩) _ (coe_rim _ rfl).symm, ← θ.apply_symm_apply ⟨w, h4⟩,
      discFlip_apply, discFlip_apply, flip_flip, θ.apply_symm_apply]

/-- **The coordinates of a disc on a triangle**, up to isotopy. -/
theorem exists_end {M : Type*} [TopologicalSpace M] [T2Space M] {b : C(Block, M)}
    (hb : Function.Injective b) {c : C(closedBall (0 : ℂ) 1, M)} (hc : Function.Injective c)
    {i : Fin 4} (h : range c = b '' {p | p.1 i = 2 / 3})
    (hθ : ∀ w, ‖(θ w : ℂ)‖ = 1 ↔ ∃ k, w.1 k = 0) :
    ∃ π : Equiv.Perm (Fin 4), π 0 = i ∧ ∃ φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      φ.IsotopicB (.refl _) ∧ ∀ w, c (φ (θ w)) = b (permBlock π (slab 1 w)) := by
  have hπ : Equiv.swap 0 i 0 = i := Equiv.swap_apply_left 0 i
  have hr : (range fun w => b (permBlock (Equiv.swap 0 i) (slab 1 w))) = range c := by
    rw [h]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      refine ⟨_, ?_, rfl⟩
      have h1 := permBlock_slab_zero (Equiv.swap 0 i) 1 w
      rw [hπ] at h1
      exact h1.trans (by norm_num)
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨w, rfl⟩ := exists_permBlock_slab_one_eq (π := .swap 0 i) (p := p) (by rwa [hπ])
      exact ⟨w, rfl⟩
  choose f hf using fun w => (hr ▸ mem_range_self w :
    b (permBlock (Equiv.swap 0 i) (slab 1 w)) ∈ range c)
  have hf1 : Continuous f := (c.continuous.isClosedEmbedding hc).isInducing.continuous_iff.2 <| by
    refine Continuous.congr ?_ fun w => (hf w).symm
    exact b.continuous.comp ((continuous_permBlock _).comp (continuous_slab.comp
      (continuous_const.prodMk continuous_id)))
  have hf2 : Function.Bijective f := by
    refine ⟨fun w w' h => ?_, fun z => ?_⟩
    · have h1 := congrArg c h
      rw [hf, hf] at h1
      exact (slab_injective (injective_permBlock _ (hb h1))).2
    · obtain ⟨w, hw⟩ := hr ▸ mem_range_self z
      exact ⟨w, hc ((hf w).trans hw)⟩
  let χ := hf1.homeoOfEquivCompactToT2 (f := .ofBijective f hf2)
  let φ := θ.symm.trans χ
  have hφ : ∀ w, c (φ (θ w)) = b (permBlock (Equiv.swap 0 i) (slab 1 w)) := fun w =>
    (congrArg (fun w => c (f w)) (θ.symm_apply_apply w)).trans (hf w)
  rcases Circle.degree_homeomorph (rim φ) with h1 | h1
  · exact ⟨_, hπ, φ, isotopicB_refl_of_degree_rim h1, hφ⟩
  · refine ⟨Equiv.swap 0 i * Equiv.swap 2 3, hπ, (discFlip θ).trans φ,
      isotopicB_refl_of_degree_rim ?_, fun w => ?_⟩
    · exact (Circle.degree_comp (rim φ : C(Circle, Circle)) (rim (discFlip θ))).trans (by
        rw [h1, degree_rim_discFlip hθ, neg_mul_neg, one_mul])
    · rw [Homeomorph.trans_apply, discFlip_apply, hφ, slab_flip, permBlock_mul]

end FurtherNotions.ShadowDrawing
