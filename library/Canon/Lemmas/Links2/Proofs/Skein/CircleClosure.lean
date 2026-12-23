/-
The closure of the skeins of a thickened surface around the circle, in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumRep.GraphKnotBridge
import Canon.Lemmas.Links2.Proofs.Skein.AlgebraMap
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.Closure
import Canon.Published2.SkeinClosure

/-!
# Closing skeins around the circle

The proofs close a skein of `F × (0, 1)` around the circle by `h ↦ exp (2 π i h)` and read the
result in a three-manifold `N` that is diffeomorphic to `F × S¹`.  Officially the line of heights is
wrapped around the circle by `t ↦ exp (2 i arctan t)`.  The linear map does not depend on the
wrapping, and the two closures agree.

## Main results

* `Published2.Links.SkeinBoundary.closure_eq_map`: every wrapping of the line around the circle
  gives the official closure.
* `Published2.Links.SkeinBoundary.moduleEquiv_closure`: the closures agree.
-/

noncomputable section

open Function Real
open scoped Manifold ContDiff

namespace Published2.Links.SkeinBoundary

open Skein Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

omit [TopologicalSpace F] in
/-- A wrapping of the line that runs at most once around the circle is injective. -/
theorem injective_wrap {h : ℝ → ℝ} (hd : ∀ t, 0 < deriv h t) (hr : ∀ s t, h s < h t + 2 * π) :
    Injective (Prod.map id fun t => Circle.exp (h t) : F × ℝ → F × Circle) := by
  refine injective_id.prodMap fun s t hst => (strictMono_of_deriv_pos hd).injective ?_
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hst
  have h₁ : (n : ℝ) < 1 := by nlinarith [pi_pos, hr s t]
  have h₂ : (-1 : ℝ) < n := by nlinarith [pi_pos, hr t s]
  obtain rfl : n = 0 := by
    have h₃ : n < 1 := by exact_mod_cast h₁
    have h₄ : -1 < n := by exact_mod_cast h₂
    omega
  simpa using hn

/-- A wrapping of the line counterclockwise around the circle preserves orientation. -/
theorem preserves_wrap (o : Manifold.Orientation I F) {h : ℝ → ℝ} (hd : ∀ t, 0 < deriv h t) :
    (thickenedOrientation o).Preserves (o.prod Surface.circleOrientation)
      (Prod.map id fun t => Circle.exp (h t)) := by
  have hh t : DifferentiableAt ℝ h t := differentiableAt_of_deriv_ne_zero (hd t).ne'
  have he : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp :=
    (contMDiff_circleExp (m := 1)).mdifferentiable one_ne_zero
  exact (Manifold.Orientation.Preserves.id o).prodMap (fun t => (Surface.preserves_circleExp _).comp
    (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hh t).hasDerivAt (hd t) _)
    (he _) (hh t).mdifferentiableAt) mdifferentiable_id fun t =>
      (he _).comp t (hh t).mdifferentiableAt

variable [T2Space F] (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- Every wrapping of the line of heights counterclockwise around the circle gives the official
closure: two wrappings are joined by their convex combinations. -/
theorem closure_eq_map {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hd : ∀ t, 0 < deriv h t)
    (hr : ∀ s t, h s < h t + 2 * π) :
    SkeinClosure.closure o R A = SkeinModule.map (thickenedOrientation o)
      (o.prod Surface.circleOrientation) R A (Prod.map id fun t => Circle.exp (h t)) := by
  let G (u t : ℝ) : ℝ := (1 - u) * (2 * arctan t) + u * h t
  have hG (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) : 0 < deriv (G u) t := by
    have h₁ := (((hasDerivAt_arctan t).const_mul 2).const_mul (1 - u)).add
      ((hh.differentiable (by simp) t).hasDerivAt.const_mul u)
    rw [show G u = (fun s => (1 - u) * (2 * arctan s)) + fun s => u * h s from rfl, h₁.deriv]
    have h₂ : 0 < 2 * (1 / (1 + t ^ 2)) := by positivity
    rcases hu.1.eq_or_lt with rfl | h0
    · simpa using h₂
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) h₂.le) (mul_pos h0 (hd t))
  have hr' (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (s t : ℝ) : G u s < G u t + 2 * π := by
    have h₁ : 0 < 2 * arctan t + 2 * π - 2 * arctan s := by
      linarith [arctan_lt_pi_div_two s, neg_pi_div_two_lt_arctan t]
    have h₂ : 0 < h t + 2 * π - h s := sub_pos.2 (hr s t)
    have h₃ : 0 < (1 - u) * (2 * arctan t + 2 * π - 2 * arctan s) + u * (h t + 2 * π - h s) := by
      rcases hu.1.eq_or_lt with rfl | h0
      · simpa using h₁
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) h₁.le) (mul_pos h0 h₂)
    show (1 - u) * (2 * arctan s) + u * h s < (1 - u) * (2 * arctan t) + u * h t + 2 * π
    linarith
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 p.2 :=
    ((contDiff_const.sub contDiff_fst).mul
      (contDiff_const.mul (contDiff_arctan.comp contDiff_snd))).add
        (contDiff_fst.mul (hh.comp contDiff_snd))
  have := SkeinModule.map_eq_of_family (R := R) (A := A) (o := thickenedOrientation o)
    (o' := o.prod Surface.circleOrientation) (G := fun u => Prod.map id fun t => Circle.exp (G u t))
    ((contMDiff_fst.comp contMDiff_snd).prodMk (contMDiff_circleExp.comp
      (hs.contMDiff.comp (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)))))
    (fun u hu => injective_wrap (hG u hu) (hr' u hu)) fun u hu => preserves_wrap o (hG u hu)
  simp only [G, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at this
  exact this

omit [T2Space F] in
/-- The closure of the proofs is the map of the wrapping `t ↦ exp (2 π i σ(t))`, where `σ` is the
sigmoid function, after the change of height from `(0, 1)` to the line. -/
theorem closureMap_eq {S : Canon.ClosedOrientedManifold 2} {N : Canon.ClosedOrientedManifold 3}
    (e : (S.carrier × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier) :
    Canon.TraceClosure.closureMap e =
      (⇑e ∘ Prod.map id fun t => Circle.exp (2 * π * sigmoid t)) ∘ fromThickening := by
  refine funext fun p => congrArg (fun s : ℝ => e (p.1, Circle.exp (2 * π * s))) ?_
  exact (congrArg Subtype.val (unitHeight_lineHeight p.2)).symm

/-- Closed manifolds are second countable. -/
local instance (n : ℕ) (M : Canon.ClosedOrientedManifold n) : SecondCountableTopology M.carrier :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) M.carrier

/-- **The closures agree**: the closure in the proofs is the official closure, read in the
three-manifold that is diffeomorphic to the product with the circle. -/
theorem moduleEquiv_closure {S : Canon.ClosedOrientedManifold 2}
    {N : Canon.ClosedOrientedManifold 3}
    (e : (S.carrier × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (he : Canon.IsOrientationPreserving (S.orientation.prod Canon.TQFT.circleOrientation)
      N.orientation e) (x : Canon.SkeinAlgebra S.orientation R A) :
    moduleEquiv (.ofOther N.orientation) finrank_euclideanSpace_fin R A
        (Canon.TraceClosure.closure e he R A x) =
      SkeinModule.map ((Manifold.Orientation.ofOther S.orientation).prod Surface.circleOrientation)
        (.ofOther N.orientation) R A e (SkeinClosure.closure (.ofOther S.orientation) R A
          (algebraEquiv (.ofOther S.orientation) finrank_euclideanSpace_fin R A x)) := by
  let o := Manifold.Orientation.ofOther S.orientation
  let o' := Manifold.Orientation.ofOther N.orientation
  have hs : ContDiff ℝ ∞ fun t => 2 * π * sigmoid t :=
    contDiff_const.mul (contDiff_sigmoid.of_le le_top)
  have hd t : 0 < deriv (fun t => 2 * π * sigmoid t) t := by
    rw [((hasDerivAt_sigmoid t).const_mul _).deriv]
    exact mul_pos two_pi_pos (mul_pos (sigmoid_pos t) (sub_pos.2 (sigmoid_lt_one t)))
  have hr s t : 2 * π * sigmoid s < 2 * π * sigmoid t + 2 * π := by
    nlinarith [two_pi_pos, sigmoid_pos t, sigmoid_lt_one s]
  have hw : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 1)) ∞
      (Prod.map id fun t => Circle.exp (2 * π * sigmoid t) : S.carrier × ℝ → S.carrier × Circle) :=
    contMDiff_id.prodMap (contMDiff_circleExp.comp hs.contMDiff)
  have he' : (o.prod Surface.circleOrientation).Preserves o' e := by
    refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_
    rw [Manifold.Orientation.toOther_prod, Surface.toOther_circleOrientation]
    exact he
  have hp : (thickenedOrientation o).Preserves o' (e ∘ Prod.map id fun t =>
      Circle.exp (2 * π * sigmoid t)) := fun p =>
    (he' _).comp (preserves_wrap o hd p) (e.mdifferentiable (by simp) _)
      (hw.mdifferentiable (by simp) _)
  have hi := e.injective.comp (injective_wrap (F := S.carrier) hd hr)
  have hp' := (Manifold.Orientation.preserves_toOther_iff _ _ _).2 hp
  rw [closure_eq_map _ R A hs hd hr, ← LinearMap.comp_apply, ← SkeinModule.map_comp e.contMDiff
    e.injective he' hw (injective_wrap hd hr) (preserves_wrap o hd)]
  refine Eq.trans (congrArg (moduleEquiv o' finrank_euclideanSpace_fin R A) ?_)
    (moduleEquiv_map (o := thickenedOrientation o) (o' := o') (finrank_thickening
      finrank_euclideanSpace_fin) finrank_euclideanSpace_fin (e.contMDiff.comp hw) hi hp'
      (Canon.SkeinModule.map R A contMDiff_fromThickening fromThickening_injective
        (isOrientationPreserving_fromThickening o) x))
  exact (Canon.SkeinModule.map_map_apply (closureMap_eq e) _ _ _ _ _ _ _ _ _ x).symm

end Published2.Links.SkeinBoundary
