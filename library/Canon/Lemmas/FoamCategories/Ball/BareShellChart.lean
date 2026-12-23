/-
The radial shell around the morphisms of the bare ball.
-/
import Canon.Lemmas.FoamCategories.Ball.BareCobordism
import Canon.Lemmas.FoamCategories.Ball.ShellChart
import Canon.Lemmas.FoamCategories.Ball.ShellTwist

/-!
# The shell of a bare morphism

## Main results

* `FoamCat.BareShell.exists_product_near`: a surface inside the shell is, in the radial shell, a
  product over the two empty links near both ends.
* `FoamCat.BareShell.shell_pole_notMem_southCobordism`: the segment over the north pole misses
  the small sphere that is turned to the south.
-/

open scoped Manifold ContDiff
open Set Metric Module Manifold

noncomputable section

namespace FoamCat.BareShell

open FoamCat.UnitBall

/-- A surface inside the shell is a product over empty links near both ends of the radial shell. -/
theorem exists_product_near (S : OrientedSurface (𝓡∂ 4) Pt)
    (hS : ∀ q ∈ S.carrier, 9 / 16 ≤ ‖(q : EuclideanSpace ℝ (Fin 4))‖ ∧
      ‖(q : EuclideanSpace ℝ (Fin 4))‖ ≤ 15 / 16)
    (hb : S.boundary = ∅) : ∃ ε > 0, ∀ p, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (t < ε → (shell (p, t) ∈ (cobordism S hS hb).surface.carrier ↔
        shell (p, 0) ∈ (cobordism S hS hb).embedding '' ball.link.carrier)) ∧
      (1 - ε < t → (shell (p, t) ∈ (cobordism S hS hb).surface.carrier ↔
        shell (p, 1) ∈ ball.link.carrier)) := by
  refine ⟨1 / 16, by norm_num, fun p t ht => ?_⟩
  have hn := norm_radialCollar (a := 1 / 2) (b := 1 / 2) (q := (p, t))
    (shell_radius ht).1.le (shell_radius ht).2
  refine ⟨fun hl => iff_of_false (fun h => ?_) fun h => ?_,
    fun hl => iff_of_false (fun h => ?_) fun h => ?_⟩
  · linarith [(hS _ h).1, show ‖val (shell (p, t))‖ = 1 / 2 + 1 / 2 * t from hn]
  · obtain ⟨y, hy, -⟩ := h
    exact (mem_iUnion.1 hy).elim fun i _ => i.elim0
  · linarith [(hS _ h).2, show ‖val (shell (p, t))‖ = 1 / 2 + 1 / 2 * t from hn]
  · exact (mem_iUnion.1 h).elim fun i _ => i.elim0

/-- The small sphere turned to the south. -/
def southSphere : OrientedSurface (𝓡∂ 4) Pt :=
  sphereSurface.mapImmersion (twist 1) (twist 1).contMDiff (twist 1).injective fun x =>
    ((twist 1).mfderivToContinuousLinearEquiv (by simp) x).injective

/-- The morphism whose surface is the small sphere in the south of the shell. -/
def southCobordism : BallCobordism ball ball :=
  cobordism southSphere (fun q ⟨y, ⟨p, hp⟩, hq⟩ => by
    subst hp
    subst hq
    rw [norm_twist]
    exact ⟨by linarith [(norm_sphereEmb p).1], by linarith [(norm_sphereEmb p).2]⟩)
    (image_empty _)

/-- The turn changes the sign of the last coordinate of a point of the small sphere, so that it is
negative, and keeps the second. -/
theorem twist_sphereEmb_coords (p : OverHalfSpace 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    (twist 1 (sphereEmb p) : EuclideanSpace ℝ (Fin 4)) 3 < 0 ∧
      (twist 1 (sphereEmb p) : EuclideanSpace ℝ (Fin 4)) 1 =
        (sphereEmb p : EuclideanSpace ℝ (Fin 4)) 1 := by
  have hn := norm_sphereEmb p
  have hone : profile (‖(sphereEmb p : EuclideanSpace ℝ (Fin 4))‖ ^ 2) = 1 :=
    profile_eq_one (by norm_num; nlinarith [hn.1]) (by norm_num; nlinarith [hn.2, hn.1])
  have hv : (twist 1 (sphereEmb p) : EuclideanSpace ℝ (Fin 4)) =
      turn Real.pi (sphereEmb p : EuclideanSpace ℝ (Fin 4)) := by
    show (twistFun 1 (sphereEmb p) : EuclideanSpace ℝ (Fin 4)) = _
    rw [coe_twistFun, twistSpace, hone, one_mul, mul_one]
  refine ⟨?_, by rw [hv]; simp [turn]⟩
  rw [hv]
  simp [turn]
  rw [sphereEmb, coe_retract ((norm_le _).2.trans (by norm_num))]
  set s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := (ModelChange.equiv _ _ _).symm p
  have h := PiLp.norm_apply_le (include3 (s : EuclideanSpace ℝ (Fin 3))) 3
  rw [norm_include3, mem_sphere_zero_iff_norm.1 s.2, Real.norm_eq_abs, abs_le] at h
  simp
  linarith [h.1]

/-- The segment over the north pole misses the sphere in the south. -/
theorem shell_pole_notMem_southCobordism {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    shell (Knot.spherePole, t) ∉ southCobordism.surface.carrier := by
  rintro ⟨_, ⟨p, rfl⟩, hz⟩
  have h := congrArg (fun z : Pt => (z : EuclideanSpace ℝ (Fin 4)) 3) hz
  change (twist 1 (sphereEmb p) : EuclideanSpace ℝ (Fin 4)) 3 =
    ((radialCollar (1 / 2) (1 / 2) (Knot.spherePole, t) : Pt) : EuclideanSpace ℝ (Fin 4)) 3 at h
  rw [coe_radialCollar (shell_radius ht).1.le (shell_radius ht).2] at h
  have hlt := (twist_sphereEmb_coords p).1
  simp [Knot.spherePole] at h
  linarith [(shell_radius ht).1]

end FoamCat.BareShell

end
