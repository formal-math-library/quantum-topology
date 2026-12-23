/-
The charge carried across the seam by pairs of residual fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.SeamForm
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossForm
import Canon.Lemmas.Manifold.LocalCohomology.ProductPeriods
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.CrossCharge

/-!
# The charge of pairs of residual fields

A manifold is glued from a connected piece `M₁` with `∂₁M₁` empty and a piece `M₂`.  A sum of
products of dual residual fields, one on each piece, has an integral over the outer part of `∂₁M₂`
that depends only on the signs of the products with a function on `M₁`.

## Main results

* `BVBFV.BoundaryGluing.integral_outer_eq_seam`: a closed form on `M₂` that vanishes on `∂₂M₂` has
  the same integral over the outer part of `∂₁M₂` and over the seam.
* `BVBFV.BoundaryGluing.integral_redshirtForms`: the integral of the sum of products.
-/

open Set Filter Module Function
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- A product of forms at two points, on vectors at the second. -/
theorem crossValue_second {n p q N : ℕ} (h : p + q = N)
    (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue a b (fun i => (0, w i)) = a 0 * b (w ∘ Fin.castLE (by omega)) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  refine (wedgeValue_pair _ _ h _).trans ?_
  subst h
  refine (DFunLike.congr_fun (WedgeAlgebra.wedgeAt_compContinuousLinearMap
    (a.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E E))
    (b.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E E)) (ContinuousLinearMap.inr ℝ E E))
      w).symm.trans ?_
  cases p with
  | zero =>
    refine (wedgeAt_degree_zero (E := E) _ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
    · exact congrArg a (Subsingleton.elim _ _)
    · exact congrArg b (funext fun i => congrArg w (Fin.ext (by simp)))
  | succ p =>
    have h0 : (a.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E E)).compContinuousLinearMap
        (ContinuousLinearMap.inr ℝ E E) = 0 :=
      ContinuousAlternatingMap.ext fun v => a.toAlternatingMap.map_coord_zero 0 rfl
    have h1 : a 0 = 0 := a.toAlternatingMap.map_coord_zero 0 rfl
    rw [h0, h1, wedgeAt_zero_fst, zero_mul]
    rfl

/-- The product of two functions at two points. -/
theorem crossValue_functions {n : ℕ} (a b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin 0]→L[ℝ] ℝ)
    (u : Fin 0 → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue a b u = a ![] * b ![] :=
  (wedgeValue_pair _ _ rfl _).trans ((wedgeAt_degree_zero
    (E := EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) _ _ _).trans
      (congrArg₂ (· * ·) (congrArg a (Subsingleton.elim _ _)) (congrArg b (Subsingleton.elim _ _))))

/-- A product of forms at two points, on images of vectors at the second. -/
theorem crossValue_second_map {n p q N : ℕ} (h : p + q = N)
    (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ)
    (A B : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue a b (fun i => (0, B (w i))) =
      crossValue (a.compContinuousLinearMap A) (b.compContinuousLinearMap B) fun i => (0, w i) := by
  rw [crossValue_second h a b fun i => B (w i), crossValue_second h _ _ w]
  exact congrArg (a · * _) (funext fun _ => (map_zero A).symm)

namespace BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

open Classical in
/-- **The integral over the outer part of `∂₁M₂`** of a closed form that vanishes on `∂₂M₂` is that
over the seam. -/
theorem integral_outer_eq_seam (β : P₂.closedB n)
    {θ : (y : P₂.N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ}
    (hθ : ∀ y ∈ P₂.aPart \ range G.seam₂, θ y = pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl β.1.1 y)
    (hθ' : ∀ y ∉ P₂.aPart \ range G.seam₂, θ y = 0) :
    integral (𝓡 n) P₂.boundaryOrientation θ = integral (𝓡 n) G.seamOrientation
      (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) β.1.1) := by
  set T := pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl β.1.1 with hT
  have hTs : IsSmoothForm (𝓡 n) T := β.1.2.1.pullback P₂.smooth_incl
  have hTd : Manifold.extDeriv (𝓡 n) T = 0 := eq_zero_of_finrank_lt (by simp) _
  let ψ : (y : P₂.N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ := fun y =>
    if y ∈ range G.seam₂ then T y else 0
  have hψ : IsSmoothForm (𝓡 n) ψ := isSmoothForm_of_forall_contDiffWithinAt fun y =>
    ((piecewise_mem_cocyclesOn G.seam₂_spec.2.2.2.1 (η := T) ⟨fun y _ =>
      ⟨hTs.contDiffWithinAt y, trivial⟩, fun y _ => congrFun hTd y⟩).1 y (mem_univ y)).1
  have hsum : θ = T + (-1 : ℝ) • ψ := funext fun y => by
    show θ y = T y + (-1 : ℝ) • ψ y
    by_cases hs : y ∈ range G.seam₂
    · rw [hθ' y fun h => h.2 hs, show ψ y = T y from if_pos hs, neg_one_smul, add_neg_cancel]
    · rw [show ψ y = 0 from if_neg hs, smul_zero, add_zero]
      by_cases ha : y ∈ P₂.aPart
      · exact hθ y ⟨ha, hs⟩
      · exact (hθ' y fun h => ha h.1).trans (β.1.2.2 y ha).symm
  have hT0 : integral (𝓡 n) P₂.boundaryOrientation T = 0 := by
    have h := P₂.isBoundary.integral_wedge_pullback P₂.smooth_incl (add_zero n) β.1.2.1
      (isSmoothForm_constOfIsEmpty_const (1 : ℝ))
    have hd : Manifold.extDeriv (𝓡∂ (n + 1)) β.1.1 = 0 := LinearMap.mem_ker.1 β.2
    rw [wedgeForms_eq_of_one fun y => Or.inr (pullback_apply _ _ _ _), hd,
      extDeriv_constOfIsEmpty_const,
      BoundaryKernel.integral_eq_zero _ (fun x => BoundaryKernel.wedgeForms_eq_zero_left rfl),
      BoundaryKernel.integral_eq_zero _ (fun x => BoundaryKernel.wedgeForms_eq_zero_right rfl),
      mul_zero] at h
    exact h.trans (add_zero 0)
  have hn := (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm
  refine (congrArg _ hsum).trans ((integral_add_of_continuousInCharts (𝓡 n) _
    (hTs.continuousInCharts _) ((hψ.const_smul (-1)).continuousInCharts _) hn).trans ?_)
  rw [hT0, zero_add, integral_smul_top _ hn, integral_eq_neg_of_reverses_range G.seam₂_spec.1
    G.seam₂_spec.2.1.injective G.seam₂_spec.2.2.1 hψ fun y hy => if_neg hy, neg_one_smul, neg_neg,
    pullback_comp (P₂.smooth_incl.mdifferentiable (by simp))
      (G.seam₂_spec.1.mdifferentiable (by simp))]
  refine congrArg _ (funext fun s => ?_)
  exact congrArg (fun a => (show EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ from
    a).compContinuousLinearMap (mfderiv (𝓡 n) (𝓡 n) G.seam₂ s)) (if_pos (mem_range_self s))

/-- Residual fields that are dual on the seam have complementary degrees. -/
theorem add_eq_of_dual {p q : ℕ} {b : P₂.cohomologyB q} {a : P₁.cohomologyA p}
    (h : G.classSeamPairing p q b a = 1) : p + q = n := by
  by_contra h'
  rw [G.classSeamPairing_eq_zero (by omega)] at h
  exact zero_ne_one h

variable (g₁ : GaugeFixing P₁) (g₂ : GaugeFixing P₂) {one : P₁.closedA 0}
  (hone : ∀ y, one.1.1 y ![] = 1)

/-- The pairing on the seam through the representatives. -/
theorem classSeamPairing_eq_integral {p q : ℕ} (b : P₂.cohomologyB q) (a : P₁.cohomologyA p) :
    G.classSeamPairing p q b a = integral (𝓡 n) G.seamOrientation (wedgeForms
      (pullback (𝓡 n) (𝓡∂ (n + 1)) (fun s => P₂.incl (G.seam₂ s)) (g₂.repB q b).1.1)
      (pullback (𝓡 n) (𝓡∂ (n + 1)) (fun s => P₁.incl (G.seam₁ s)) (g₁.repA p a).1.1)) := by
  conv_lhs => rw [← g₁.classA_repA p a, ← g₂.classB_repB q b]
  exact G.classSeamPairing_apply (g₂.repB q b) (g₁.repA p a)

include hone in
/-- On a connected first piece the pairing with a class is its value at a point times that with the
constant one. -/
theorem classSeamPairing_eq_value_mul [PreconnectedSpace P₁.M] {p : ℕ} (a : P₁.cohomologyA p)
    (b : P₂.cohomologyB n) (x : P₁.M) : G.classSeamPairing p n b a =
      (g₁.repA p a).1.1 x 0 * G.classSeamPairing 0 n b (P₁.classA 0 one) := by
  cases p with
  | zero =>
    have h : g₁.repA 0 a = ((g₁.repA 0 a).1.1 x 0) • one := by
      refine Subtype.ext (Subtype.ext (funext fun y => ContinuousAlternatingMap.ext fun v => ?_))
      obtain rfl : v = ![] := Subsingleton.elim _ _
      refine (eq_of_extDeriv_eq_zero (g₁.repA 0 a).1.2.1 (LinearMap.mem_ker.1 (g₁.repA 0 a).2) y
        x).trans ?_
      refine ((congrArg _ (Subsingleton.elim _ _)).trans (mul_one _).symm).trans
        (congrArg _ (hone y).symm)
    conv_lhs => rw [← g₁.classA_repA 0 a, h, map_smul, map_smul, smul_eq_mul]
  | succ p =>
    rw [G.classSeamPairing_eq_zero (by omega)]
    refine (zero_mul (G.classSeamPairing 0 n b (P₁.classA 0 one))).symm.trans
      (congrArg (· * _) ?_)
    exact ((g₁.repA (p + 1) a).1.1 x).toAlternatingMap.map_coord_zero 0 rfl |>.symm

/-- A pair of residual fields, on vectors of the second piece, as a closed form there. -/
theorem exists_closedB_pair {p q : ℕ} (h : p + q = n) (a : P₁.closedA p) (f : P₂.cohomologyB q)
    (x : P₁.M) : ∃ B : P₂.closedB n, (∀ z w, crossValue (a.1.1 x) ((g₂.repB q f).1.1 z)
      (fun i => (0, w i)) = B.1.1 z w) ∧ G.classSeamPairing 0 n (P₂.classB n B) (P₁.classA 0 one) =
        a.1.1 x 0 * G.classSeamPairing 0 q f (P₁.classA 0 one) := by
  cases p with
  | zero =>
    obtain rfl : q = n := by omega
    refine ⟨a.1.1 x 0 • g₂.repB q f, fun z w => crossValue_second h _ _ w, ?_⟩
    rw [map_smul, map_smul, g₂.classB_repB]
    rfl
  | succ p =>
    have h0 : a.1.1 x 0 = 0 := (a.1.1 x).toAlternatingMap.map_coord_zero 0 rfl
    refine ⟨0, fun z w => (crossValue_second h _ _ w).trans ?_, ?_⟩
    · exact (congrArg (· * _) h0).trans (zero_mul _)
    · rw [h0, map_zero, map_zero, zero_mul]
      rfl

include hone in
/-- The integral over the outer part of `∂₁M₂` as a pairing on the seam. -/
theorem integral_outer_eq_pairing (B : P₂.closedB n)
    {θ : (y : P₂.N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ}
    (hθ : ∀ y ∈ P₂.aPart \ range G.seam₂, θ y = pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl B.1.1 y)
    (hθ' : ∀ y ∉ P₂.aPart \ range G.seam₂, θ y = 0) :
    integral (𝓡 n) P₂.boundaryOrientation θ =
      G.classSeamPairing 0 n (P₂.classB n B) (P₁.classA 0 one) := by
  rw [G.integral_outer_eq_seam B hθ hθ', classSeamPairing_apply]
  refine congrArg (integral (𝓡 n) G.seamOrientation)
    (wedgeForms_eq_of_one fun s => Or.inr ?_).symm
  exact (pullback_apply _ _ _ _).trans ((congrArg _ (Subsingleton.elim _ _)).trans (hone _))

/-- Values of a combination of closed forms. -/
theorem sum_smul_apply {J : Type*} [Fintype J] (c : J → ℝ) (B : J → P₂.closedB n) (z : P₂.M)
    (w : Fin n → TangentSpace (𝓡∂ (n + 1)) z) :
    (∑ j, c j • B j).1.1 z w = ∑ j, c j * (B j).1.1 z w := by
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

include hone in
/-- **Dual residual fields carry the charge one across the seam**, when the first piece is connected
with `∂₁M₁` empty and some field of the second has an integral over the seam. -/
theorem integral_redshirts [PreconnectedSpace P₁.M] {J : Type*} [Fintype J] {deg : J → ℕ}
    (e : ∀ j, P₁.cohomologyA (deg j)) (f : ∀ j, P₂.cohomologyB (n - deg j))
    (hdual : ∀ j, G.classSeamPairing (deg j) (n - deg j) (f j) (e j) = 1) {b : P₂.cohomologyB n}
    (hb : G.classSeamPairing 0 n b (P₁.classA 0 one) ≠ 0)
    (hcomplete : G.classSeamPairing 0 n b (P₁.classA 0 one) = ∑ j,
      G.classSeamPairing (deg j) n b (e j) *
        G.classSeamPairing 0 (n - deg j) (f j) (P₁.classA 0 one))
    (x : P₁.M) {c : J → ℝ} {t : ℝ} (hc : ∀ j, deg j = 0 → c j = t)
    {θ : (y : P₂.N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ}
    (hθ : ∀ y ∈ P₂.aPart \ range G.seam₂, ∀ v : Fin n → TangentSpace (𝓡 n) y, θ y v =
      ∑ j, c j * crossValue ((g₁.repA _ (e j)).1.1 x) ((g₂.repB _ (f j)).1.1 (P₂.incl y)) fun i =>
        (0, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₂.incl y (v i)))
    (hθ' : ∀ y ∉ P₂.aPart \ range G.seam₂, θ y = 0) :
    integral (𝓡 n) P₂.boundaryOrientation θ = t := by
  have hdeg := fun j => G.add_eq_of_dual (hdual j)
  choose B hB hB' using fun j =>
    G.exists_closedB_pair g₂ (one := one) (hdeg j) (g₁.repA _ (e j)) (f j) x
  have hsum := G.integral_outer_eq_pairing hone (∑ j, c j • B j) (fun y hy =>
    ContinuousAlternatingMap.ext fun v => (hθ y hy v).trans ((Finset.sum_congr rfl fun j _ =>
      congrArg (c j * ·) (hB j _ _)).trans (sum_smul_apply c B _ _).symm)) hθ'
  have hone' : ∑ j, (g₁.repA _ (e j)).1.1 x 0 *
      G.classSeamPairing 0 (n - deg j) (f j) (P₁.classA 0 one) = 1 := by
    refine mul_left_cancel₀ hb (Eq.trans ?_ (hcomplete.symm.trans (mul_one _).symm))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [G.classSeamPairing_eq_value_mul g₁ hone (e j) b x]
    ring
  let L : P₂.closedB n →ₗ[ℝ] ℝ :=
    ((G.classSeamPairing 0 n).flip (P₁.classA 0 one)).comp (P₂.classB n)
  have hL : L (∑ j, c j • B j) = ∑ j, c j * L (B j) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => L.map_smul _ _
  refine hsum.trans (hL.trans ((Finset.sum_congr rfl fun j _ => ?_).trans
    ((Finset.mul_sum _ _ _).symm.trans ((congrArg (t * ·) hone').trans (mul_one t)))))
  refine (congrArg (c j * ·) (hB' j)).trans ?_
  by_cases h : deg j = 0
  · rw [hc j h]
  · have h0 : (g₁.repA _ (e j)).1.1 x 0 = 0 :=
      ((g₁.repA _ (e j)).1.1 x).toAlternatingMap.map_coord_zero ⟨0, Nat.pos_of_ne_zero h⟩ rfl
    rw [h0, zero_mul, mul_zero, mul_zero]

include hone in
/-- **The charge of products of forms on the glued manifold** that are dual residual fields on the
pieces. -/
theorem integral_redshirtForms [PreconnectedSpace P₁.M] {J : Type*} [Fintype J] {deg : J → ℕ}
    (e : ∀ j, P₁.cohomologyA (deg j)) (f : ∀ j, P₂.cohomologyB (n - deg j))
    (hdual : ∀ j, G.classSeamPairing (deg j) (n - deg j) (f j) (e j) = 1) {b : P₂.cohomologyB n}
    (hb : G.classSeamPairing 0 n b (P₁.classA 0 one) ≠ 0)
    (hcomplete : G.classSeamPairing 0 n b (P₁.classA 0 one) = ∑ j,
      G.classSeamPairing (deg j) n b (e j) *
        G.classSeamPairing 0 (n - deg j) (f j) (P₁.classA 0 one))
    {χ : ∀ j, (z : P.M) → TangentSpace (𝓡∂ (n + 1)) z [⋀^Fin (deg j)]→L[ℝ] ℝ}
    {χ' : ∀ j, (z : P.M) → TangentSpace (𝓡∂ (n + 1)) z [⋀^Fin (n - deg j)]→L[ℝ] ℝ} {x : P₁.M}
    (hχ : ∀ j, pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) (χ j) x =
      (g₁.repA _ (e j)).1.1 x)
    (hχ' : ∀ j, ∀ y ∈ P₂.aPart \ range G.seam₂, pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
      (G.fold ∘ Sum.inr) (χ' j) (P₂.incl y) = (g₂.repB _ (f j)).1.1 (P₂.incl y))
    {c : J → ℝ} {t : ℝ} (hc : ∀ j, deg j = 0 → c j = t)
    {η : P.PairForm n} (hη : ∀ y ∈ P₂.aPart \ range G.seam₂, ∀ u,
      η (G.fold (Sum.inl x), G.fold (Sum.inr (P₂.incl y))) u = ∑ j, c j *
        crossValue (χ j (G.fold (Sum.inl x))) (χ' j (G.fold (Sum.inr (P₂.incl y)))) u)
    {θ : (y : P₂.N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ}
    (hθ : ∀ y ∈ P₂.aPart \ range G.seam₂, θ y = pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (fun y => (G.fold (Sum.inl x), G.fold (Sum.inr (P₂.incl y)))) η y)
    (hθ' : ∀ y ∉ P₂.aPart \ range G.seam₂, θ y = 0) :
    integral (𝓡 n) P₂.boundaryOrientation θ = t := by
  refine G.integral_redshirts g₁ g₂ hone e f hdual hb hcomplete x hc (fun y hy v => ?_) hθ'
  rw [hθ y hy]
  have h₂ := G.contMDiff_fold_inr.mdifferentiable (n := ∞) (by simp)
  have hi := P₂.smooth_incl.mdifferentiable (n := ∞) (by simp)
  have hd : mfderiv (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (fun y => (G.fold (Sum.inl x), G.fold (Sum.inr (P₂.incl y)))) y = _ :=
    ((hasMFDerivAt_const (G.fold (Sum.inl x)) y).prodMk
      ((h₂ (P₂.incl y)).hasMFDerivAt.comp y (hi y).hasMFDerivAt)).mfderiv
  refine (pullback_apply _ _ _ _).trans ((hη y hy _).trans (Finset.sum_congr rfl fun j _ =>
    congrArg (c j * ·) ?_))
  refine (congrArg (fun T => crossValue (χ j (G.fold (Sum.inl x)))
    (χ' j (G.fold (Sum.inr (P₂.incl y)))) fun i => T (v i)) hd).trans ?_
  refine (crossValue_second_map (G.add_eq_of_dual (hdual j)) _ _
    (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) x)
    (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) (P₂.incl y)) _).trans ?_
  exact congrArg₂ (fun a b => crossValue (n := n) a b _) (hχ j) (hχ' j y hy)

end BoundaryGluing

end BVBFV
