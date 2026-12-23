/-
A cohomology class of a knot exterior that is one on the meridians, up to sign.
-/
import Canon.KnotResurgence.TriangulationDatum
import Canon.Lemmas.Knot.CircleWinding
import Canon.Lemmas.Knot.ComplementCircleMap
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.PeripheralLoops
import Canon.Lemmas.FurtherProofs.StokesIntegrality.TorusLoops
import Canon.Lemmas.Skein.FirstCohomologyLoopClass
import Canon.Lemmas.SpineCalculus.PathCocycle

/-!
# A cocycle that sees the meridian

The complement of a knot in the 3-sphere has a map to the circle that turns once, in one of the two
senses, along the meridian of every tube.  Counting its turns gives a cocycle on the paths of the
exterior with the values one or minus one on all meridians.
-/

noncomputable section

open SpineCalculus
open scoped Manifold unitInterval

namespace FurtherProofs.StokesIntegrality

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **A map of a knot complement to the circle that turns once along the meridians of a tube.** -/
theorem exists_circleMap_isMeridianPath (N : Knot.Tube K) :
    ∃ u : C(↥K.complement, Circle), ∀ {x : ↥K.complement} (γ : Path x x),
      N.IsMeridianPath (γ.map continuous_subtype_val) → ∀ F : C(I, ℝ),
        (∀ s, Circle.exp (F s) = u (γ s)) →
          ∃ d : ℤ, F 1 - F 0 = d * (2 * Real.pi) ∧ (d = 1 ∨ d = -1) := by
  obtain ⟨u, -, -, hu⟩ := K.exists_circle_map_complement_surjective
  -- the torus of the tube
  let P : C(ℝ × ℝ, ↥K.complement) := ⟨fun p => ⟨N 0 (p.1, Complex.exp (p.2 * Complex.I)),
    N.mem_complement 0 _ (Complex.exp_ne_zero _)⟩,
    ((N.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _⟩
  obtain ⟨G, hG⟩ := Circle.exists_lift_plane (u.comp P)
  -- the turns along the meridian of the tube
  let w : FundamentalGroup ↥K.complement (N.basePoint 0) →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv _).toMonoidHom.comp (FundamentalGroup.map u _)
  let k : ℤ := Multiplicative.toAdd (w (N.meridianClass 0))
  have hk : k = 1 ∨ k = -1 := by
    obtain ⟨g, hg⟩ := hu (N.basePoint 0) ((Circle.fundamentalGroupEquiv _).symm (.ofAdd 1))
    have hg' : w g = .ofAdd 1 := by
      show Circle.fundamentalGroupEquiv _ (FundamentalGroup.map u _ g) = _
      rw [hg, MulEquiv.apply_symm_apply]
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1
      (N.zpowers_of_meridianClass ▸ Subgroup.mem_top (Abelianization.of g))
    have h1 := congrArg (Abelianization.lift w) hj
    rw [map_zpow, Abelianization.lift_apply_of, Abelianization.lift_apply_of, hg'] at h1
    have h2 : j * k = 1 := by simpa [toAdd_zpow] using congrArg Multiplicative.toAdd h1
    exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ ((mul_comm k j).trans h2))
  have hmer : G (0, 2 * Real.pi) = G (0, 0) + k * (2 * Real.pi) := by
    have h := (Circle.fundamentalGroupEquiv_apply_eq_iff ((N.torusLoop 0 1 0).map u.continuous)
      ⟨fun s : I => G (0, 2 * Real.pi * s), by fun_prop⟩ (fun s => (hG _).trans
        (congrArg u (Subtype.ext (by simp [P, Knot.Tube.torusLoop])))) k).1 rfl
    simpa using h
  have hper : ∀ a b : ℝ, G (a, b + 2 * Real.pi) = G (a, b) + k * (2 * Real.pi) := fun a b => by
    have h := sub_eq_sub_of_lifts
      ⟨fun p : ℝ × ℝ => G (p.1, p.2 + 2 * Real.pi), by fun_prop⟩ G
      (fun p => (hG _).trans ((congrArg u (Subtype.ext (by
        simp [P, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]))).trans (hG p).symm))
      (0, 0) (a, b)
    simp only [ContinuousMap.coe_mk, zero_add, hmer] at h
    linarith
  refine ⟨u, fun {x} γ hγ F hF => ?_⟩
  have key : ∀ (a b : C(I, ℝ)), (∀ s, (γ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      N 0 (a s, Complex.exp (b s * Complex.I))) →
        F 1 - F 0 = G (a 1, b 1) - G (a 0, b 0) := fun a b h =>
    sub_eq_sub_of_lifts F ⟨fun s => G (a s, b s), by fun_prop⟩
      (fun s => (hF s).trans ((congrArg u (Subtype.ext (h s))).trans (hG (a s, b s)).symm)) 0 1
  rcases hγ with ⟨a, b, ha, hb, hab⟩ | ⟨a, b, ha, hb, hab⟩
  · refine ⟨k, ?_, hk⟩
    rw [key a b hab, show a 1 = a 0 by simpa [sub_eq_zero] using ha,
      show b 1 = b 0 + 2 * Real.pi by push_cast at hb; linarith, hper]
    ring
  · refine ⟨-k, ?_, by omega⟩
    have h := hper (a 0) (b 1)
    rw [key a b hab, show a 1 = a 0 by simpa [sub_eq_zero] using ha]
    rw [show b 1 + 2 * Real.pi = b 0 by push_cast at hb; linarith] at h
    push_cast
    linarith

/-- **A cocycle that sees the meridian**: its value on every meridian path is one or minus one. -/
theorem exists_pathCocycle_isMeridianPath (N : Knot.Tube K) :
    ∃ ψ : PathCocycle ↥N.exterior ℤ, ∀ {x : ↥N.exterior} (γ : Path x x),
      N.IsMeridianPath (γ.map continuous_subtype_val) → ψ.toFun γ = 1 ∨ ψ.toFun γ = -1 := by
  obtain ⟨u, hu⟩ := exists_circleMap_isMeridianPath N
  let j : C(↥N.exterior, ↥K.complement) :=
    ⟨Set.inclusion N.exterior_subset_coe_complement, continuous_inclusion _⟩
  obtain ⟨ψ, hψ⟩ := PathCocycle.exists_toClass_eq
    (FirstCohomologyClass.windingClass (u.comp j) (u.comp j) (1 : ℤ) 0)
  refine ⟨ψ, fun γ hγ => ?_⟩
  obtain ⟨F, hF⟩ := exists_lift_unitInterval ((u.comp j).comp γ.toContinuousMap)
  obtain ⟨d, hd, hd1⟩ := hu (γ.map j.continuous) hγ F hF
  have h : FirstCohomologyClass.windingNumber (u.comp j) γ = d :=
    congrArg Multiplicative.toAdd ((Circle.fundamentalGroupEquiv_apply_eq_iff
      (γ.map (u.comp j).continuous) F hF d).2 (by linarith))
  rw [← ψ.toClass_toFun, hψ]
  simpa [FirstCohomologyClass.windingClass, h] using hd1

end FurtherProofs.StokesIntegrality

end
