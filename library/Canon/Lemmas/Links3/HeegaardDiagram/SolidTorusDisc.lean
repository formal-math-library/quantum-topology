/-
The solid torus, cut open along a thickened meridian disc.
-/
import Canon.Lemmas.Manifold3.DiscNhds
import Canon.Lemmas.Surface.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A meridian disc of the solid torus

The solid torus `S¹ × D²` becomes a ball when a thickened meridian disc is taken out of it, and is
itself no ball.

## Main results

* `Published3.SolidTorusDisc.nonempty_homeomorph_component`: the rest is a ball.
* `Published3.SolidTorusDisc.isEmpty_homeomorph_component`: the solid torus is no ball.
-/

noncomputable section

namespace Published3.SolidTorusDisc

open Set Metric Topology

/-- The solid torus `S¹ × D²`. -/
abbrev solidTorus : Set (Circle × ℂ) := {p | ‖p.2‖ ≤ 1}

/-- Its boundary. -/
abbrev boundary : Set (Circle × ℂ) := {p | ‖p.2‖ = 1}

/-- The meridian of the solid torus at the point `1`. -/
abbrev meridian : Set (Circle × ℂ) := {p | p.1 = 1 ∧ ‖p.2‖ = 1}

/-- The thickened meridian disc at the point `1`. -/
def thickDisc (p : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1) : solidTorus :=
  ⟨(Circle.exp p.2, p.1), mem_closedBall_zero_iff.1 p.1.2⟩

/-- Two angles less than a full turn apart are equal when their points on the circle are. -/
theorem exp_inj {s t : ℝ} (h : Circle.exp s = Circle.exp t) (hst : |s - t| < 2 * Real.pi) :
    s = t := by
  obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h
  have h1 : |(m : ℝ)| < 1 := by
    rwa [add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos,
      mul_lt_iff_lt_one_left Real.two_pi_pos] at hst
  have h2 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [h2, Int.cast_zero, zero_mul, add_zero]

/-- The thickened disc is embedded. -/
theorem isEmbedding_thickDisc : IsEmbedding thickDisc := by
  refine (Continuous.isClosedEmbedding (by unfold thickDisc; fun_prop) ?_).isEmbedding
  rintro ⟨z, t⟩ ⟨z', t'⟩ h
  have h1 := congrArg (fun p : solidTorus => (p : Circle × ℂ).1) h
  have h2 := congrArg (fun p : solidTorus => (p : Circle × ℂ).2) h
  have hpi := Real.pi_gt_three
  have h3 := exp_inj h1 (abs_lt.2 ⟨by linarith [t.2.1, t'.2.2], by linarith [t.2.2, t'.2.1]⟩)
  exact Prod.ext (Subtype.ext h2) (Subtype.ext h3)

/-- The boundary of the disc is the meridian. -/
theorem image_boundary : (fun p => (thickDisc p : Circle × ℂ)) ''
    {p | ‖(p.1 : ℂ)‖ = 1 ∧ (p.2 : ℝ) = 0} = meridian := by
  ext p
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    exact ⟨(congrArg Circle.exp h2).trans Circle.exp_zero, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(⟨p.2, mem_closedBall_zero_iff.2 h2.le⟩, ⟨0, by norm_num⟩), ⟨h2, rfl⟩,
      Prod.ext (Circle.exp_zero.trans h1.symm) rfl⟩

/-- A solid cylinder is a closed ball. -/
theorem nonempty_homeomorph_cylinder {a b : ℝ} (h : a < b) :
    Nonempty (↥(Icc a b ×ˢ closedBall (0 : ℂ) 1) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Complex.finrank_real_complex])
  have hK : IsCompact (Icc a b ×ˢ closedBall (0 : ℂ) 1) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨f⟩ := Manifold3.nonempty_homeomorph_closedBall_of_convex
    (s := e ⁻¹' (Icc a b ×ˢ closedBall (0 : ℂ) 1))
    (((convex_Icc a b).prod (convex_closedBall _ _)).linear_preimage e.toLinearMap)
    (hK.isClosed.preimage e.continuous)
    ((e.toHomeomorph.isCompact_preimage.2 hK).isBounded) (by
      rw [show interior (e ⁻¹' _) = e ⁻¹' interior _ from
        (e.toHomeomorph.preimage_interior _).symm, interior_prod_eq, interior_Icc,
        interior_closedBall _ one_ne_zero]
      exact (((nonempty_Ioo.2 h).prod (nonempty_ball.2 one_pos)).preimage e.surjective))
  exact ⟨(e.toHomeomorph.sets rfl).symm.trans f⟩

/-- The solid torus without the thickened disc, unrolled. -/
def unroll (p : ↥(Icc (1 : ℝ) (2 * Real.pi - 1) ×ˢ closedBall (0 : ℂ) 1)) : solidTorus :=
  ⟨(Circle.exp (p : ℝ × ℂ).1, (p : ℝ × ℂ).2), mem_closedBall_zero_iff.1 p.2.2⟩

/-- The unrolled rest is embedded. -/
theorem isEmbedding_unroll : IsEmbedding unroll := by
  have : CompactSpace ↥(Icc (1 : ℝ) (2 * Real.pi - 1) ×ˢ closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod (isCompact_closedBall _ _))
  refine (Continuous.isClosedEmbedding (by unfold unroll; fun_prop) ?_).isEmbedding
  rintro ⟨⟨s, z⟩, hs, hz⟩ ⟨⟨s', z'⟩, hs', hz'⟩ h
  have h1 := congrArg (fun p : solidTorus => (p : Circle × ℂ).1) h
  have h2 := congrArg (fun p : solidTorus => (p : Circle × ℂ).2) h
  have hs0 : s = s' :=
    exp_inj h1 (abs_lt.2 ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩)
  exact Subtype.ext (Prod.ext hs0 h2)

/-- What is left of the solid torus is the image of the cylinder. -/
theorem compl_image_thickDisc : (thickDisc '' {p | |(p.2 : ℝ)| < 1})ᶜ = range unroll := by
  have hpi := Real.pi_gt_three
  ext p
  constructor
  · intro hp
    have hz : (p : Circle × ℂ).2 ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 p.2
    have h1 := Complex.neg_pi_lt_arg ((p : Circle × ℂ).1 : ℂ)
    have h2 := Complex.arg_le_pi ((p : Circle × ℂ).1 : ℂ)
    have he := Circle.exp_arg (p : Circle × ℂ).1
    by_cases h3 : |Complex.arg ((p : Circle × ℂ).1 : ℂ)| < 1
    · exact absurd ⟨(⟨_, hz⟩, ⟨_, (abs_lt.1 h3).1.le, (abs_lt.1 h3).2.le⟩), h3,
        Subtype.ext (Prod.ext he rfl)⟩ hp
    rcases le_abs.1 (not_lt.1 h3) with h4 | h4
    · exact ⟨⟨(Complex.arg ((p : Circle × ℂ).1 : ℂ), _), ⟨h4, h2.trans (by linarith)⟩, hz⟩,
        Subtype.ext (Prod.ext he rfl)⟩
    · exact ⟨⟨(Complex.arg ((p : Circle × ℂ).1 : ℂ) + 2 * Real.pi, _), ⟨by linarith, by linarith⟩,
        hz⟩, Subtype.ext (Prod.ext ((Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩).trans he) rfl)⟩
  · rintro ⟨⟨⟨s, z⟩, hs, hz⟩, rfl⟩ ⟨⟨z', t⟩, ht, h⟩
    have h1 := congrArg (fun p : solidTorus => (p : Circle × ℂ).1) h
    obtain ⟨ht1, ht2⟩ : -1 < (t : ℝ) ∧ (t : ℝ) < 1 := abs_lt.1 ht
    have := exp_inj h1 (abs_lt.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    exact absurd hs.1 (not_le.2 (this ▸ ht2))

/-- **The solid torus without a thickened meridian disc is a ball.** -/
theorem nonempty_homeomorph_component {A : Set solidTorus}
    (hA : A = (thickDisc '' {p | |(p.2 : ℝ)| < 1})ᶜ) (x : A) :
    Nonempty (connectedComponent x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [compl_image_thickDisc] at hA
  subst hA
  have hpi := Real.pi_gt_three
  have : PreconnectedSpace ↥(Icc (1 : ℝ) (2 * Real.pi - 1) ×ˢ closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1
      ((convex_Icc _ _).prod (convex_closedBall _ _)).isPreconnected
  have : PreconnectedSpace (range unroll) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_range isEmbedding_unroll.continuous)
  obtain ⟨e⟩ := nonempty_homeomorph_cylinder (show (1 : ℝ) < 2 * Real.pi - 1 by linarith)
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact ⟨(Homeomorph.Set.univ _).trans (isEmbedding_unroll.toHomeomorph.symm.trans e)⟩

/-- **The solid torus is no ball**, as its core is not null-homotopic. -/
theorem isEmpty_homeomorph_component (x : solidTorus) :
    IsEmpty (connectedComponent x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun e => ?_⟩
  have hx : ‖(x : Circle × ℂ).2‖ ≤ 1 := x.2
  let γ : C(Circle, solidTorus) := ⟨fun w => ⟨(w, (x : Circle × ℂ).2), hx⟩, by fun_prop⟩
  have hγ : ∀ w, γ w ∈ connectedComponent x := fun w =>
    (isPreconnected_range γ.continuous).subset_connectedComponent
      ⟨(x : Circle × ℂ).1, rfl⟩ (mem_range_self w)
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  have : ContractibleSpace (connectedComponent x) := e.contractibleSpace
  let γ' : C(Circle, connectedComponent x) := ⟨fun w => ⟨γ w, hγ w⟩, by fun_prop⟩
  exact Circle.not_nullhomotopic_of_comp_eq_id γ' ⟨fun p => (p : solidTorus).1.1, by fun_prop⟩
    (fun _ => rfl) ((id_nullhomotopic _).comp_left γ')

end Published3.SolidTorusDisc

end
