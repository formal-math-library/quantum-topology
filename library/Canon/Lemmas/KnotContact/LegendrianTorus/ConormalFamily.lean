/-
The conormal tori of a smooth family of knots are Legendrian isotopic.
-/
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.KnotContact.LegendrianTorus.Periodic
import Canon.Lemmas.KnotContact.TorusCoordinates
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Conormal tori in families

A unit normal field along a knot of three-space gives coordinates on its unit conormal torus.  So
the conormal tori of a smooth family of knots with unit normal fields are a Legendrian isotopy.

## Main result

* `KnotContact.legendrianIsotopic_of_family`.
-/

open Manifold Set Real
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- The cross product of smooth maps is smooth. -/
theorem contDiff_cross_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → Space}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => cross (f x) (g x) := by
  simpa only [cross, Knot.cross_eq_crossProduct] using Knot.contDiff_cross hf hg

/-- The covectors with coordinates have length one and vanish on the tangent line of the knot. -/
theorem norm_torusPoint_snd_and_inner_deriv {K : SpaceKnot} {N : ℝ → Space}
    (hu : ∀ s, IsUnitPair (unitTangent K s) (N s)) (s θ : ℝ) :
    ‖(torusPoint K N s θ).2‖ = 1 ∧ ⟪(torusPoint K N s θ).2, deriv (K 0) s⟫ = 0 := by
  refine ⟨norm_tangent (hu s) θ, ?_⟩
  have h : deriv (K 0) s = ‖deriv (K 0) s‖ • unitTangent K s := by
    rw [unitTangent, smul_inv_smul₀ (norm_ne_zero_iff.2 (K.deriv_ne_zero 0 s))]
  rw [h, real_inner_smul_right]
  simp only [torusPoint, inner_add_left, real_inner_smul_left, (hu s).2.2,
    real_inner_comm (unitTangent K s) (cross _ _), (inner_self_cross (unitTangent K s) (N s)).1]
  simp

/-- The points with coordinates make up the torus. -/
theorem range_torusPoint {K : SpaceKnot} {N : ℝ → Space}
    (hu : ∀ s, IsUnitPair (unitTangent K s) (N s)) :
    range (fun x : ℝ × ℝ => torusPoint K N x.1 x.2) = unitConormal K := by
  refine Subset.antisymm ?_ fun x hx => exists_torusPoint_of_isUnitPair hu hx
  rintro _ ⟨x, rfl⟩
  exact ⟨x.1, rfl, norm_torusPoint_snd_and_inner_deriv hu x.1 x.2⟩

/-- The velocities of a smooth family of knots are smooth. -/
private theorem contDiff_deriv_family {K : ℝ → SpaceKnot}
    (hK : ContDiff ℝ ∞ fun p : ℝ × ℝ => K p.1 0 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (K p.1 0) p.2 := by
  have h : (fun p : ℝ × ℝ => deriv (K p.1 0) p.2) =
      fun p => fderiv ℝ (fun p : ℝ × ℝ => K p.1 0 p.2) p (0, 1) := by
    funext p
    exact ((hK.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) rfl).deriv
  rw [h]
  exact (hK.fderiv_right (by simp)).clm_apply contDiff_const

/-- The unit tangents of a smooth family of knots are smooth. -/
theorem contDiff_unitTangent_family {K : ℝ → SpaceKnot}
    (hK : ContDiff ℝ ∞ fun p : ℝ × ℝ => K p.1 0 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => unitTangent (K p.1) p.2 :=
  (((contDiff_deriv_family hK).norm ℝ fun p => (K p.1).deriv_ne_zero 0 p.2).inv fun p =>
    norm_ne_zero_iff.2 ((K p.1).deriv_ne_zero 0 p.2)).smul (contDiff_deriv_family hK)

/-- The unit tangent is periodic. -/
theorem periodic_unitTangent (K : SpaceKnot) : Function.Periodic (unitTangent K) (2 * π) := by
  intro s
  have : deriv (K 0) (s + 2 * π) = deriv (K 0) s := by
    rw [← deriv_comp_add_const, show (fun y => K 0 (y + 2 * π)) = K 0 from funext (K.periodic 0)]
  rw [unitTangent, this, unitTangent]

/-- In coordinates the conormal torus is an immersion that is killed by `p dq`. -/
theorem fderiv_torusPoint {K : SpaceKnot} {N : ℝ → Space} {G : ℝ × ℝ → Phase}
    (hG : ∀ x, G x = torusPoint K N x.1 x.2) (hGs : ContDiff ℝ ∞ G)
    (hu : ∀ s, IsUnitPair (unitTangent K s) (N s)) (x : ℝ × ℝ) :
    Function.Injective (fderiv ℝ G x) ∧ ∀ v, ⟪(G x).2, (fderiv ℝ G x v).1⟫ = 0 := by
  have hG' : HasFDerivAt G (fderiv ℝ G x) x := (hGs.differentiable (by simp) x).hasFDerivAt
  have hfst : ∀ v, (fderiv ℝ G x v).1 = v.1 • deriv (K 0) x.1 := fun v => by
    have h := ((K.contDiff 0).differentiable (by simp) x.1).hasDerivAt.hasFDerivAt.comp x
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x))
    exact DFunLike.congr_fun ((hasFDerivAt_fst.comp x hG').unique (h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => congrArg Prod.fst (hG y)))) v
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun v => ?_⟩
  · have h1 : v.1 = 0 :=
      (smul_eq_zero.1 ((hfst v).symm.trans (congrArg Prod.fst hv))).resolve_right
        (K.deriv_ne_zero 0 _)
    have h2 : HasDerivAt (fun θ => (G (x.1, θ)).2) (-sin x.2 • N x.1 +
        cos x.2 • cross (unitTangent K x.1) (N x.1)) x.2 := by
      simp only [hG, torusPoint]
      exact ((hasDerivAt_cos x.2).smul_const _).add ((hasDerivAt_sin x.2).smul_const _)
    have h3 := hasFDerivAt_snd.comp_hasDerivAt x.2 (hG'.comp_hasDerivAt_of_eq x.2
      ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)) rfl)
    have h4 := norm_tangent (hu x.1) (x.2 + π / 2)
    rw [cos_add_pi_div_two, sin_add_pi_div_two, h2.unique h3] at h4
    have h5 : v = v.2 • ((0, 1) : ℝ × ℝ) := Prod.ext (by simp [h1]) (by simp)
    have h6 : v.2 = 0 := by
      rw [h5, map_smul] at hv
      refine (smul_eq_zero.1 (congrArg Prod.snd hv)).resolve_right fun h => ?_
      rw [ContinuousLinearMap.coe_snd', h, norm_zero] at h4
      exact zero_ne_one h4
    exact Prod.ext h1 h6
  · rw [hfst, hG, real_inner_smul_right, (norm_torusPoint_snd_and_inner_deriv hu _ _).2, mul_zero]

/-- **The conormal tori of a smooth family of knots with unit normal fields are Legendrian
isotopic.** -/
theorem legendrianIsotopic_of_family {K : ℝ → SpaceKnot} {N : ℝ → ℝ → Space}
    (hK : ContDiff ℝ ∞ fun p : ℝ × ℝ => K p.1 0 p.2)
    (hN : ContDiff ℝ ∞ fun p : ℝ × ℝ => N p.1 p.2)
    (hp : ∀ t, Function.Periodic (N t) (2 * π))
    (hu : ∀ t s, IsUnitPair (unitTangent (K t) s) (N t s)) :
    LegendrianIsotopic (unitConormal (K 0)) (unitConormal (K 1)) := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ × ℝ → Phase, ∀ t x, G t x = torusPoint (K t) (N t) x.1 x.2 :=
    ⟨_, fun _ _ => rfl⟩
  have hr : ∀ t, range (G t) = unitConormal (K t) := fun t => by
    rw [← range_torusPoint (hu t), ← funext (hG t)]
  have hGs : ContDiff ℝ ∞ (Function.uncurry G) := by
    have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (x.1, x.2.1) :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.2 := contDiff_snd.comp contDiff_snd
    have h3 := (contDiff_cross_comp (contDiff_unitTangent_family hK) hN).comp h1
    rw [show Function.uncurry G = fun x => torusPoint (K x.1) (N x.1) x.2.1 x.2.2 from
      funext fun x => hG _ _]
    exact (hK.comp h1).prodMk (((contDiff_cos.comp h2).smul (hN.comp h1)).add
      ((contDiff_sin.comp h2).smul h3))
  have hGt : ∀ t, ContDiff ℝ ∞ (G t) := fun t => hGs.comp (contDiff_const.prodMk contDiff_id)
  rw [← hr, ← hr]
  refine legendrianIsotopic_of_periodic hGs (fun t a b => ?_) (fun t a b => ?_) (fun t x => ?_)
    (fun t x y h => ?_) (fun t x => (fderiv_torusPoint (hG t) (hGt t) (hu t) x).1)
    fun t x => (fderiv_torusPoint (hG t) (hGt t) (hu t) x).2
  · simp only [hG, torusPoint, (K t).periodic 0 a, hp t a, periodic_unitTangent (K t) a]
  · simp only [hG, torusPoint, cos_add_two_pi, sin_add_two_pi]
  · rw [hG]
    exact (norm_torusPoint_snd_and_inner_deriv (hu t) _ _).1
  · rw [hG, hG] at h
    obtain ⟨m, n, hm, hn⟩ := exists_int_of_torusPoint_eq_of_isUnitPair (hu t) (hp t) h
    exact Prod.ext (Circle.exp_eq_exp.2 ⟨m, by linarith⟩) (Circle.exp_eq_exp.2 ⟨n, by linarith⟩)

end KnotContact
