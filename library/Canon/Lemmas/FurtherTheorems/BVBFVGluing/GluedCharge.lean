/-
Charges of forms continued across the seam of a gluing.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.CrossCharge
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.FibreForm

/-!
# Charges of continued forms

Two pieces are glued along a seam.  The constant one on one of the pieces, continued to the other by
its propagator, is one up to sign.  The two propagators joined at the seam have the charge of a
propagator up to sign.

## Main results

* `BVBFV.BoundaryGluing.integral_extensionA_one`, `BVBFV.BoundaryGluing.integral_extensionB_one`
* `BVBFV.BoundaryGluing.integral_joined`
-/

open Set Filter Module Function
open scoped Manifold ContDiff Topology
open Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- **The constant one of the first piece** continued to the second. -/
theorem integral_extensionA_one (g₂ : GaugeFixing P₂) (hs : P₂.aPart ⊆ range G.seam₂)
    [Subsingleton (P₂.cohomologyA 0)]
    {a : (y : P₁.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin 0]→L[ℝ] ℝ} (ha : ∀ y, a y ![] = 1)
    {x : P₂.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (u : Fin 0 → TangentSpace (𝓡∂ (n + 1)) x) :
    integral (𝓡 n) G.seamOrientation (sliceRight (wedgeForms
      (pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (fun z : P₂.M × G.S => (z.1, P₂.incl (G.seam₂ z.2))) g₂.propagator)
      (pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) (𝓡∂ (n + 1)) (fun z => P₁.incl (G.seam₁ z.2)) a))
        (Nat.add_comm 0 n) x u) = (-1) ^ n := by
  have hf : ContMDiff (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡 n)) ∞ fun s : G.S => (x, s) :=
    contMDiff_const.prodMk contMDiff_id
  have hg : ContMDiff ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞
      fun z : P₂.M × G.S => (z.1, P₂.incl (G.seam₂ z.2)) :=
    contMDiff_fst.prodMk (G.contMDiff_incl_seam₂.comp contMDiff_snd)
  rw [sliceRight_wedgeForms_function, ← G.integral_seam₂_propagator g₂ hs hx,
    ← pullback_comp (hg.mdifferentiable (by simp)) (hf.mdifferentiable (by simp))]
  exact congrArg _ (funext fun s => (congrArg (· • _) ((pullback_function _ a _).trans
    (ha _))).trans (one_smul ℝ _))

/-- **The constant one of the second piece** continued to the first. -/
theorem integral_extensionB_one (g₁ : GaugeFixing P₁) (hs : P₁.bPart ⊆ range G.seam₁)
    [Subsingleton (P₁.cohomologyB 0)]
    {b : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin 0]→L[ℝ] ℝ} (hb : ∀ x, b x ![] = 1)
    {y : P₁.M} (hy : (𝓡∂ (n + 1)).IsInteriorPoint y) (u : Fin 0 → TangentSpace (𝓡∂ (n + 1)) y) :
    integral (𝓡 n) G.seamOrientation (sliceRight (wedgeForms
      (pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (fun z : P₁.M × G.S => (P₁.incl (G.seam₁ z.2), z.1)) g₁.propagator)
      (pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) (𝓡∂ (n + 1)) (fun z => P₂.incl (G.seam₂ z.2)) b))
        (Nat.add_comm 0 n) y u) = 1 := by
  have hf : ContMDiff (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡 n)) ∞ fun s : G.S => (y, s) :=
    contMDiff_const.prodMk contMDiff_id
  have hg : ContMDiff ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞
      fun z : P₁.M × G.S => (P₁.incl (G.seam₁ z.2), z.1) :=
    (G.contMDiff_incl_seam₁.comp contMDiff_snd).prodMk contMDiff_fst
  rw [sliceRight_wedgeForms_function, ← G.integral_seam₁_propagator g₁ hs hy,
    ← pullback_comp (hg.mdifferentiable (by simp)) (hf.mdifferentiable (by simp))]
  exact congrArg _ (funext fun s => (congrArg (· • _) ((pullback_function _ b _).trans
    (hb _))).trans (one_smul ℝ _))

/-- **Joined propagators exist**, with any factor `c` before the integral over the seam. -/
theorem exists_joined (g₁ : GaugeFixing P₁) (g₂ : GaugeFixing P₂) (c : ℝ) :
    let I₂ := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
    let f₁ : P₁.M → P.M := G.fold ∘ Sum.inl
    let f₂ : P₂.M → P.M := G.fold ∘ Sum.inr
    ∃ η : P.PairForm n,
      (∀ x y, f₁ x ∉ range G.seam → f₁ y ∉ range G.seam →
        pullback I₂ I₂ (Prod.map f₁ f₁) η (x, y) = g₁.propagator (x, y)) ∧
      (∀ x y, f₂ x ∉ range G.seam → f₂ y ∉ range G.seam →
        pullback I₂ I₂ (Prod.map f₂ f₂) η (x, y) = g₂.propagator (x, y)) ∧
      (∀ x y, f₁ x ∉ range G.seam → f₂ y ∉ range G.seam → η (f₁ x, f₂ y) = 0) ∧
      ∀ x y, f₂ x ∉ range G.seam → f₁ y ∉ range G.seam → ∀ u : Fin n → TangentSpace I₂ (x, y),
        pullback I₂ I₂ (Prod.map f₂ f₁) η (x, y) u =
          c * integral (𝓡 n) G.seamOrientation (sliceRight (wedgeForms
            (pullback (I₂.prod (𝓡 n)) I₂
              (fun z : (P₂.M × P₁.M) × G.S => (z.1.1, P₂.incl (G.seam₂ z.2))) g₂.propagator)
            (pullback (I₂.prod (𝓡 n)) I₂
              (fun z : (P₂.M × P₁.M) × G.S => (P₁.incl (G.seam₁ z.2), z.1.2)) g₁.propagator))
              (Nat.add_comm n n) (x, y) u) := by
  intro I₂ f₁ f₂
  let Θ := wedgeForms
    (pullback (I₂.prod (𝓡 n)) I₂
      (fun z : (P₂.M × P₁.M) × G.S => (z.1.1, P₂.incl (G.seam₂ z.2))) g₂.propagator)
    (pullback (I₂.prod (𝓡 n)) I₂
      (fun z : (P₂.M × P₁.M) × G.S => (P₁.incl (G.seam₁ z.2), z.1.2)) g₁.propagator)
  have hT : ∀ z : P₂.M × P₁.M, ∃ T : TangentSpace I₂ z [⋀^Fin n]→L[ℝ] ℝ,
      f₂ z.1 ∉ range G.seam → f₁ z.2 ∉ range G.seam → ∀ u, T u =
        c * integral (𝓡 n) G.seamOrientation (sliceRight Θ (Nat.add_comm n n) z u) := fun z => by
    by_cases hz : f₂ z.1 ∉ range G.seam ∧ f₁ z.2 ∉ range G.seam
    · obtain ⟨T, hT⟩ := exists_integral_sliceRight (x := z) G.seamOrientation
        (G.contDiffWithinAt_crossing hz.1 hz.2) (Nat.add_comm n n)
      exact ⟨c • T, fun _ _ u => congrArg (c * ·) (hT u)⟩
    · exact ⟨0, fun h h' => (hz ⟨h, h'⟩).elim⟩
  choose T hT using hT
  obtain ⟨η, h11, h22, h12, h21⟩ := G.exists_pairForm g₁.propagator g₂.propagator 0 T
  refine ⟨η, h11, h22, fun x y hx hy => ?_, fun x y hx hy u =>
    (DFunLike.congr_fun (h21 x y hx hy) u).trans (hT (x, y) hx hy u)⟩
  have h := (pullback_prodMap (G.contMDiff_fold_inl.mdifferentiable (n := ∞) (by simp) x)
    (G.contMDiff_fold_inr.mdifferentiable (n := ∞) (by simp) y) η).symm.trans (h12 x y hx hy)
  exact ContinuousAlternatingMap.eq_of_comp_eq
    ((G.foldEquiv (Sum.inl x)).prodCongr (G.foldEquiv (Sum.inr y))) h

/-- **The charge of the two propagators joined at the seam**: `η` is from the second piece to the
first `c` times the integral over the seam. -/
theorem integral_joined (g₁ : GaugeFixing P₁) (g₂ : GaugeFixing P₂) (hs : P₂.aPart ⊆ range G.seam₂)
    [Subsingleton (P₁.cohomologyA 0)] [Subsingleton (P₂.cohomologyA 0)] {η : P.PairForm n}
    {x : P₂.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) {c : ℝ}
    (hη : let I₂ := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
      ∀ y ∈ P₁.aPart, ∀ u : Fin n → TangentSpace I₂ (x, P₁.incl y),
        pullback I₂ I₂ (Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inl)) η (x, P₁.incl y) u =
          c * integral (𝓡 n) G.seamOrientation (sliceRight (wedgeForms
            (pullback (I₂.prod (𝓡 n)) I₂
              (fun z : (P₂.M × P₁.M) × G.S => (z.1.1, P₂.incl (G.seam₂ z.2))) g₂.propagator)
            (pullback (I₂.prod (𝓡 n)) I₂
              (fun z : (P₂.M × P₁.M) × G.S => (P₁.incl (G.seam₁ z.2), z.1.2)) g₁.propagator))
              (Nat.add_comm n n) (x, P₁.incl y) u))
    {θ : (y : P₁.N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ}
    (hθ : ∀ y ∈ P₁.aPart, θ y = pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (fun y => (G.fold (Sum.inr x), G.fold (Sum.inl (P₁.incl y)))) η y)
    (hθ' : ∀ y ∉ P₁.aPart, θ y = 0) :
    integral (𝓡 n) P₁.boundaryOrientation θ = -(c * (-1) ^ n) := by
  set α := pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    (fun s => (x, P₂.incl (G.seam₂ s))) g₂.propagator with hα
  have hαs : IsSmoothForm (𝓡 n) α := g₂.isPropagator.1.isSmoothForm_pullback
    (contMDiff_const.prodMk G.contMDiff_incl_seam₂) fun s => PolarisedManifold.ne_incl hx _
  have hodd : (-1 : ℝ) ^ (n * n) = (-1) ^ n := neg_one_pow_congr (by simp [Nat.even_mul])
  have h2 : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [G.integral_crossing g₁ hαs (c := c * (-1) ^ n) (fun y hy v => ?_) hθ',
    G.integral_seam₂_propagator g₂ hs hx]
  · linear_combination -(c * (-1) ^ n) * h2
  · have h₁ := P₁.smooth_incl.mdifferentiable (n := ∞) (by simp)
    have hf : MDifferentiable (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) fun y => (x, P₁.incl y) :=
      (contMDiff_const.prodMk P₁.smooth_incl).mdifferentiable (n := ∞) (by simp)
    have hF : MDifferentiable ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inl)) :=
      (G.contMDiff_fold_inr.prodMap G.contMDiff_fold_inl).mdifferentiable (n := ∞) (by simp)
    have hθy : θ y v = pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inl)) η (x, P₁.incl y) fun i =>
          (0, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₁.incl y (v i)) := by
      rw [hθ y hy]
      refine (congrArg (fun T => T y v) (pullback_comp hF hf η)).trans ?_
      exact congrArg (fun T => pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inl)) η
          (x, P₁.incl y) fun i => T (v i))
        ((hasMFDerivAt_const x y).prodMk (h₁ y).hasMFDerivAt).mfderiv
    rw [hθy]
    refine (hη y hy _).trans ((congrArg (c * integral (𝓡 n) G.seamOrientation ·)
      (G.sliceRight_crossing g₁.propagator g₂.propagator x (P₁.incl y) fun i =>
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₁.incl y (v i))).trans ?_)
    rw [mul_assoc]
    refine congrArg (c * ·) ?_
    refine Eq.trans ?_ (integral_smul_top G.seamOrientation
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm _ _)
    exact congrArg (integral (𝓡 n) G.seamOrientation) (funext fun s =>
      (congrArg (fun t : ℝ => (t * _) • α s) hodd).trans (smul_smul ((-1 : ℝ) ^ n) _ (α s)).symm)

end BVBFV.BoundaryGluing
