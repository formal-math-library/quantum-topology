/-
The fundamental group of a space homeomorphic to the product of the circle and a simply connected
space.
-/
import Canon.Lemmas.FundamentalGroup.Abelianization
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Spaces homeomorphic to the circle times a simply connected space

Let `e : X ≃ₜ Circle × Y` with `Y` simply connected, for instance an annulus in polar
coordinates.

* `FundamentalGroup.homeoCircleProdEquiv e x₀`: the fundamental group of `X` is infinite cyclic, by
  the winding number of the circle coordinate;
* `FundamentalGroup.RepresentsLoop.homeoCircleProdEquiv_eq`: an element representing a free loop `γ`
  goes to the degree of the circle coordinate of `γ`;
* `FundamentalGroup.circleProdBasis e x₀`: the abelianised fundamental group, written additively,
  is free of rank one on the class of the loops of degree one;
* `FundamentalGroup.eq_one_of_basis_circleProd`: so every basis of it has exactly one element.
-/

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace Y]

/-- For a space `X` homeomorphic to `Circle × Y` with `Y` simply connected, the fundamental group
of `X` is infinite cyclic: a class goes to the winding number of its circle coordinate. -/
noncomputable def homeoCircleProdEquiv (e : X ≃ₜ Circle × Y) (x₀ : X) :
    FundamentalGroup X x₀ ≃* Multiplicative ℤ :=
  (MulEquiv.ofBijective (map (e : C(X, Circle × Y)) x₀) (map_homeomorph_bijective e x₀)).trans
    ((fstMulEquiv (e x₀).1 (e x₀).2).trans (Circle.fundamentalGroupEquiv (e x₀).1))

/-- The winding number of a class is that of its image under the homeomorphism followed by the
projection to the circle. -/
theorem homeoCircleProdEquiv_apply (e : X ≃ₜ Circle × Y) (x₀ : X) (g : FundamentalGroup X x₀) :
    homeoCircleProdEquiv e x₀ g = Circle.fundamentalGroupEquiv (e x₀).1
      (map ContinuousMap.fst (e x₀) (map (e : C(X, Circle × Y)) x₀ g)) := rfl

/-- An element of the fundamental group that represents the free loop `γ` has winding number the
degree of the circle coordinate of `γ`. -/
theorem RepresentsLoop.homeoCircleProdEquiv_eq (e : X ≃ₜ Circle × Y) {x₀ : X}
    {g : FundamentalGroup X x₀} {γ : C(Circle, X)} (h : RepresentsLoop g γ) :
    homeoCircleProdEquiv e x₀ g = Multiplicative.ofAdd
      (Circle.degree ((ContinuousMap.fst.comp (e : C(X, Circle × Y))).comp γ)) := by
  have h1 := (h.map (e : C(X, Circle × Y))).map (ContinuousMap.fst : C(Circle × Y, Circle))
  rw [homeoCircleProdEquiv_apply]
  exact (Circle.representsLoop_iff _ _).1 h1

/-- The abelianised fundamental group of a space homeomorphic to `Circle × Y`, with `Y` simply
connected, is infinite cyclic. -/
noncomputable def circleProdAbEquiv (e : X ≃ₜ Circle × Y) (x₀ : X) :
    Additive (Abelianization (FundamentalGroup X x₀)) ≃+ ℤ :=
  (MulEquiv.toAdditive ((homeoCircleProdEquiv e x₀).abelianizationCongr.trans
    (Abelianization.equivOfComm (H := Multiplicative ℤ)).symm)).trans
    (AddEquiv.additiveMultiplicative ℤ)

/-- The abelianised class of an element of the fundamental group goes to its winding number. -/
theorem circleProdAbEquiv_of (e : X ≃ₜ Circle × Y) (x₀ : X) (g : FundamentalGroup X x₀) :
    circleProdAbEquiv e x₀ (Additive.ofMul (Abelianization.of g)) =
      Multiplicative.toAdd (homeoCircleProdEquiv e x₀ g) := by
  simp [circleProdAbEquiv]

/-- A basis with one element of the abelianised fundamental group of a space homeomorphic to
`Circle × Y`, with `Y` simply connected: the class of the loops of winding number one. -/
noncomputable def circleProdBasis (e : X ≃ₜ Circle × Y) (x₀ : X) :
    Module.Basis (Fin 1) ℤ (Additive (Abelianization (FundamentalGroup X x₀))) :=
  (Module.Basis.singleton (Fin 1) ℤ).map (circleProdAbEquiv e x₀).toIntLinearEquiv.symm

/-- The element of the basis `circleProdBasis` is the class of any element of winding number
one. -/
theorem circleProdBasis_apply (e : X ≃ₜ Circle × Y) (x₀ : X) (i : Fin 1)
    {g : FundamentalGroup X x₀} (hg : homeoCircleProdEquiv e x₀ g = Multiplicative.ofAdd 1) :
    circleProdBasis e x₀ i = Additive.ofMul (Abelianization.of g) := by
  rw [circleProdBasis, Module.Basis.map_apply, Module.Basis.singleton_apply,
    LinearEquiv.symm_apply_eq]
  show (1 : ℤ) = circleProdAbEquiv e x₀ (Additive.ofMul (Abelianization.of g))
  rw [circleProdAbEquiv_of, hg]
  rfl

/-- Every basis of the abelianised fundamental group of a space homeomorphic to `Circle × Y`,
with `Y` simply connected, has exactly one element. -/
theorem eq_one_of_basis_circleProd (e : X ≃ₜ Circle × Y) {x₀ : X} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup X x₀)))) : r = 1 := by
  have h := Fintype.card_congr (b.indexEquiv (circleProdBasis e x₀))
  simpa using h

/-- A space homeomorphic to `Circle × Y`, with `Y` simply connected, is path-connected. -/
theorem pathConnectedSpace_of_circleProd (e : X ≃ₜ Circle × Y) : PathConnectedSpace X :=
  e.symm.surjective.pathConnectedSpace e.symm.continuous

/-- A free loop whose circle coordinate has degree one is represented by an element of the
fundamental group whose class is the element of the basis `circleProdBasis`. -/
theorem exists_representsLoop_circleProdBasis (e : X ≃ₜ Circle × Y) (x₀ : X) (γ : C(Circle, X))
    (hγ : Circle.degree ((ContinuousMap.fst.comp (e : C(X, Circle × Y))).comp γ) = 1) (i : Fin 1) :
    ∃ g : FundamentalGroup X x₀, RepresentsLoop g γ ∧
      circleProdBasis e x₀ i = Additive.ofMul (Abelianization.of g) := by
  have := pathConnectedSpace_of_circleProd e
  obtain ⟨g, hg⟩ := exists_representsLoop x₀ γ
  refine ⟨g, hg, circleProdBasis_apply e x₀ i ?_⟩
  rw [hg.homeoCircleProdEquiv_eq e, hγ]

/-- If the class of an element `g` of the fundamental group is the element of a basis of the
abelianised fundamental group, and `g` represents the free loop `γ`, then the circle coordinate
of `γ` has degree `1` or `-1`. -/
theorem degree_eq_one_or_neg_one_of_basis (e : X ≃ₜ Circle × Y) {x₀ : X}
    (b : Module.Basis (Fin 1) ℤ (Additive (Abelianization (FundamentalGroup X x₀))))
    {g : FundamentalGroup X x₀} {γ : C(Circle, X)} (h : RepresentsLoop g γ)
    (hb : b 0 = Additive.ofMul (Abelianization.of g)) :
    Circle.degree ((ContinuousMap.fst.comp (e : C(X, Circle × Y))).comp γ) = 1 ∨
      Circle.degree ((ContinuousMap.fst.comp (e : C(X, Circle × Y))).comp γ) = -1 := by
  set d := Circle.degree ((ContinuousMap.fst.comp (e : C(X, Circle × Y))).comp γ) with hd
  have h1 : circleProdAbEquiv e x₀ (b 0) = d := by
    rw [hb, circleProdAbEquiv_of, h.homeoCircleProdEquiv_eq e]
    rfl
  set b' : Module.Basis (Fin 1) ℤ ℤ := b.map (circleProdAbEquiv e x₀).toIntLinearEquiv with hb'
  have h2 : b' 0 = d := by
    rw [hb', Module.Basis.map_apply]
    exact h1
  have h3 := b'.sum_repr 1
  rw [Fin.sum_univ_one, h2, smul_eq_mul] at h3
  exact Int.eq_one_or_neg_one_of_mul_eq_one' h3 |>.imp (fun h => h.2) (fun h => h.2)

end FundamentalGroup
