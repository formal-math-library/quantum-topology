/-
The charge of two propagators composed along a seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.SeamKernel
import Canon.Lemmas.Manifold.WedgeAlgebra.SecondFactor
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.PieceForms
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.SeamCharge

/-!
# The charge of composed propagators

Two pieces are glued along a seam.  A point `x` of the second piece is joined to a point `y` of the
first by the product of the two propagators, integrated over the seam.  When every component of the
first piece meets `∂₁M₁`, the integral over `y` in `∂₁M₁` leaves, up to a sign, the integral of the
second propagator over the seam.

## Main results

* `BVBFV.BoundaryGluing.sliceRight_crossing`: the product on vectors at `y`.
* `BVBFV.BoundaryGluing.integral_crossing`: **its integral over `∂₁M₁`.**
-/

open Set Filter Module Function
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- A product with a function that is one where the form is not zero. -/
theorem wedgeForms_eq_of_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {q : ℕ} {K : (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    {f : (x : X) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ} (h : ∀ x, K x = 0 ∨ f x ![] = 1) :
    wedgeForms K f = K := funext fun x => ContinuousAlternatingMap.ext fun v => by
  refine (WedgeAlgebra.wedgeAt_comm (E := E) _ _ _).trans ?_
  rw [Nat.mul_zero, pow_zero, one_smul, wedgeAt_degree_zero]
  obtain h | h := h x
  · rw [h]
    exact mul_zero _
  · exact (congrArg (· * _) h).trans ((one_mul _).trans (congrArg (K x) (funext fun i =>
      congrArg v (Fin.ext rfl))))

/-- **The charge of the first propagator** from the seam to `∂₁M₁`, against a form on the seam. -/
theorem integral_wedge_boundaryPart_seam₁ (g₁ : GaugeFixing P₁) [Subsingleton (P₁.cohomologyA 0)]
    {α : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin n]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 n) α) :
    integral ((𝓡 n).prod (𝓡 n)) (G.seamOrientation.prod P₁.boundaryOrientation)
      (wedgeForms (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst α)
        (pullback ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) (Prod.map G.seam₁ id)
          (boundaryPart g₁.propagator))) =
      (-1) ^ (n + 1) * integral (𝓡 n) G.seamOrientation α := by
  classical
  obtain ⟨ψ, hψ⟩ := G.exists_formsOn_seam₁ hα
  obtain ⟨r, eA, eB, -, hdη⟩ := g₁.isPropagator.exists_bases
  let one : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin 0]→L[ℝ] ℝ := fun x =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ (n + 1)) x) (Fin 0) 1
  let φ : (y : P₁.N) → TangentSpace (𝓡 n) y [⋀^Fin 0]→L[ℝ] ℝ := fun y =>
    if y ∈ P₁.aPart then pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl one y else 0
  have hkernel := g₁.isPropagator.boundaryKernelIntegral_eq hdη (add_zero n) ψ.2.1
    (eq_zero_of_finrank_lt (by simp) _)
    (fun y hy => ψ.2.2 y fun h => G.seam₁_spec.2.2.2.2 h hy)
    (isSmoothForm_constOfIsEmpty_const 1) (extDeriv_constOfIsEmpty_const 1) (φ := φ)
    (fun y hy => if_pos hy) fun y hy => if_neg hy
  have hsum : ∑ k : Fin (n + 2), ∑ i, boundaryWedgeIntegral ψ.1
      (pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl (g₁.repA _ (eA k i)).1.1) *
        P₁.wedgeIntegral (g₁.repB _ (eB k i)).1.1 one = 0 := by
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ?_
    by_cases hk : (k : ℕ) = 0
    · obtain rfl : k = 0 := Fin.ext hk
      exact absurd (Subsingleton.elim (α := P₁.cohomologyA 0) _ _) ((eA 0).ne_zero i)
    · rw [boundaryWedgeIntegral_eq_zero_of_degree _ _ (by omega), zero_mul]
  let one' : (y : P₁.N) → TangentSpace (𝓡 n) y [⋀^Fin 0]→L[ℝ] ℝ := fun y =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 n) y) (Fin 0) 1
  have hφ : wedgeForms (boundaryPart g₁.propagator) (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n)
      (Prod.snd : P₁.N × P₁.N → P₁.N) φ) = wedgeForms (boundaryPart g₁.propagator)
        (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.snd : P₁.N × P₁.N → P₁.N) one') :=
    (wedgeForms_eq_of_one fun z => by
      by_cases hz : z.2 ∈ P₁.aPart
      · refine Or.inr ((pullback_apply _ _ _ _).trans ?_)
        rw [show φ z.2 = _ from if_pos hz]
        rfl
      · exact Or.inl (boundaryPart_eq_zero _ (Or.inr hz))).trans
      (wedgeForms_eq_of_one fun z => Or.inr (pullback_apply _ _ _ _)).symm
  rw [hsum, boundaryKernelIntegral_eq_boundaryPart _
      (fun y hy => ψ.2.2 y fun h => G.seam₁_spec.2.2.2.2 h hy) (fun y hy => if_neg hy), hφ,
    integral_wedge_prodMap G.seam₁_spec.1 contMDiff_id G.seam₁_spec.2.1.injective injective_id
      G.seam₁_spec.2.2.1 (Orientation.Preserves.id _) ψ.2.1
      g₁.isPropagator.isSmoothForm_boundaryPart (isSmoothForm_constOfIsEmpty_const 1)
      (fun z hz => Or.inl (ψ.2.2 _ fun ⟨s, hs⟩ => hz ⟨(s, z.2), Prod.ext hs rfl⟩)), hψ,
    wedgeForms_eq_of_one (fun z => Or.inr rfl)] at hkernel
  have hodd : (-1 : ℝ) ^ (n * n) = (-1) ^ n := neg_one_pow_congr (by simp [Nat.even_mul])
  rw [hkernel, boundaryWedgeIntegral, wedgeForms_eq_of_one fun z => Or.inr (pullback_apply _ _ _ _),
    integral_eq_of_preserves_range G.seam₁_spec.1 G.seam₁_spec.2.1.injective G.seam₁_spec.2.2.1
      ψ.2.1 ψ.2.2, hψ, hodd]
  ring

/-- The product of two propagators joined at the seam, on vectors at the second point. -/
theorem sliceRight_crossing (η₁ : P₁.PairForm n) (η₂ : P₂.PairForm n) (x : P₂.M) (y : P₁.M)
    (b : Fin n → TangentSpace (𝓡∂ (n + 1)) y) :
    let I₂ := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
    sliceRight (wedgeForms
      (pullback (I₂.prod (𝓡 n)) I₂
        (fun z : (P₂.M × P₁.M) × G.S => (z.1.1, P₂.incl (G.seam₂ z.2))) η₂)
      (pullback (I₂.prod (𝓡 n)) I₂
        (fun z : (P₂.M × P₁.M) × G.S => (P₁.incl (G.seam₁ z.2), z.1.2)) η₁)) (Nat.add_comm n n)
        (x, y) (fun i => (0, b i)) = fun s =>
      ((-1) ^ (n * n) * η₁ (P₁.incl (G.seam₁ s), y) fun i => (0, b i)) •
        pullback (𝓡 n) I₂ (fun s => (x, P₂.incl (G.seam₂ s))) η₂ s := by
  intro I₂
  funext s
  refine ContinuousAlternatingMap.ext fun w => ?_
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let F := EuclideanSpace ℝ (Fin n)
  let D₁ : F →L[ℝ] E := mfderiv (𝓡 n) (𝓡∂ (n + 1)) (fun s => P₁.incl (G.seam₁ s)) s
  let D₂ : F →L[ℝ] E := mfderiv (𝓡 n) (𝓡∂ (n + 1)) (fun s => P₂.incl (G.seam₂ s)) s
  have h₁ := (G.contMDiff_incl_seam₁.mdifferentiable (n := ∞) (by simp) s).hasMFDerivAt
  have h₂ := (G.contMDiff_incl_seam₂.mdifferentiable (n := ∞) (by simp) s).hasMFDerivAt
  have hf := hasMFDerivAt_fst (I := I₂) (I' := 𝓡 n) (((x, y), s) : (P₂.M × P₁.M) × G.S)
  have hs := hasMFDerivAt_snd (I := I₂) (I' := 𝓡 n) (((x, y), s) : (P₂.M × P₁.M) × G.S)
  have e₂ := ((HasMFDerivAt.comp ((x, y), s) (hasMFDerivAt_fst (x, y)) hf).prodMk
    (HasMFDerivAt.comp ((x, y), s) h₂ hs)).mfderiv
  have e₁ := ((HasMFDerivAt.comp ((x, y), s) h₁ hs).prodMk
    (HasMFDerivAt.comp ((x, y), s) (hasMFDerivAt_snd (x, y)) hf)).mfderiv
  let L : E × F →L[ℝ] (E × E) × F := ((ContinuousLinearMap.inr ℝ E E).comp
    (ContinuousLinearMap.fst ℝ E F)).prod (ContinuousLinearMap.snd ℝ E F)
  let α : (E × E) [⋀^Fin n]→L[ℝ] ℝ := η₂ (x, P₂.incl (G.seam₂ s))
  let β : (E × E) [⋀^Fin n]→L[ℝ] ℝ := η₁ (P₁.incl (G.seam₁ s), y)
  let A : (E × E) × F →L[ℝ] E × E := ((ContinuousLinearMap.fst ℝ E E).comp
    (ContinuousLinearMap.fst ℝ (E × E) F)).prod (D₂.comp (ContinuousLinearMap.snd ℝ (E × E) F))
  let B : (E × E) × F →L[ℝ] E × E := (D₁.comp (ContinuousLinearMap.snd ℝ (E × E) F)).prod
    ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.fst ℝ (E × E) F))
  have key : wedgeAt (α.compContinuousLinearMap A) (β.compContinuousLinearMap B)
      (Fin.append (fun i => (((0, b i), 0) : (E × E) × F)) fun j => ((0, w j) : (E × E) × F)) =
        (-1) ^ (n * n) * ((β fun i => (0, b i)) *
          α.compContinuousLinearMap ((0 : F →L[ℝ] E).prod D₂) w) := by
    have hL : (Fin.append (fun i => (((0, b i), 0) : (E × E) × F)) fun j =>
        ((0, w j) : (E × E) × F)) = L ∘ Fin.append (fun i => (b i, (0 : F))) fun j =>
          ((0 : E), w j) := by
      funext k
      induction k using Fin.addCases with
      | left i =>
        rw [comp_apply, Fin.append_left, Fin.append_left]
        rfl
      | right j =>
        rw [comp_apply, Fin.append_right, Fin.append_right]
        exact Prod.ext (Prod.ext rfl rfl) rfl
    have hA : (α.compContinuousLinearMap A).compContinuousLinearMap L =
        (α.compContinuousLinearMap ((0 : F →L[ℝ] E).prod D₂)).compContinuousLinearMap
          (ContinuousLinearMap.snd ℝ E F) := rfl
    rw [hL, ← ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ← WedgeAlgebra.wedgeAt_compContinuousLinearMap, hA, WedgeAlgebra.wedgeAt_comm, smul_eq_mul]
    refine congrArg (_ * ·) ((WedgeAlgebra.wedgeAt_snd (E := E) (F := F) _ _ b w).trans
      (congrArg (· * _) (congrArg β (funext fun i => Prod.ext (map_zero D₁) rfl))))
  refine (sliceRight_apply _ _ _ _ _).trans ((congrArg _ (elimVectors_eq_append (I := I₂)
    (x := (x, y)) (Nat.add_comm n n) (fun i => (0, b i)) w)).trans ?_)
  have hα : pullback (𝓡 n) I₂ (fun s => (x, P₂.incl (G.seam₂ s))) η₂ s w =
      α.compContinuousLinearMap ((0 : F →L[ℝ] E).prod D₂) w :=
    congrArg (fun T => α.compContinuousLinearMap T w)
      ((hasMFDerivAt_const x s).prodMk h₂).mfderiv
  refine Eq.trans ?_ ((mul_assoc _ _ _).trans (congrArg (fun t => _ * (_ * t)) hα)).symm
  refine Eq.trans ?_ key
  exact congrArg₂ (fun T T' => wedgeAt (α.compContinuousLinearMap T) (β.compContinuousLinearMap T')
    (Fin.append (fun i => (((0, b i), 0) : (E × E) × F)) fun j => ((0, w j) : (E × E) × F))) e₂ e₁

/-- **Integrating the composed propagators over `∂₁M₁`.** -/
theorem integral_crossing (g₁ : GaugeFixing P₁) [Subsingleton (P₁.cohomologyA 0)]
    {α : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin n]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 n) α) {c : ℝ}
    {θ : (y : P₁.N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ}
    (hθ : ∀ y ∈ P₁.aPart, ∀ v : Fin n → TangentSpace (𝓡 n) y, θ y v =
      c * integral (𝓡 n) G.seamOrientation fun s =>
        (g₁.propagator (P₁.incl (G.seam₁ s), P₁.incl y) fun i =>
          (0, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₁.incl y (v i))) • α s)
    (hθ' : ∀ y ∉ P₁.aPart, θ y = 0) :
    integral (𝓡 n) P₁.boundaryOrientation θ =
      c * ((-1) ^ (n + 1) * integral (𝓡 n) G.seamOrientation α) := by
  set K := pullback ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n))
    (Prod.map G.seam₁ id : G.S × P₁.N → P₁.N × P₁.N) (boundaryPart g₁.propagator) with hK
  have hKs : IsSmoothForm ((𝓡 n).prod (𝓡 n)) K :=
    g₁.isPropagator.isSmoothForm_boundaryPart.pullback (G.seam₁_spec.1.prodMap contMDiff_id)
  have hn : n = finrank ℝ (EuclideanSpace ℝ (Fin n)) := finrank_euclideanSpace_fin.symm
  have hm : n + n = finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := by simp
  set γ := c • wedgeForms (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.fst : G.S × P₁.N → G.S) α) K
  have hγ : IsSmoothForm ((𝓡 n).prod (𝓡 n)) γ :=
    (WedgeAlgebra.isSmoothForm_wedgeForms (hα.pullback contMDiff_fst) hKs).const_smul c
  rw [← G.integral_wedge_boundaryPart_seam₁ g₁ hα, ← integral_smul_form _ _ _ hm]
  refine (integral_prod_eq_integral_integral_swap G.seamOrientation P₁.boundaryOrientation hn hn hm
    (hγ.continuousInCharts _) (β := fun y w s =>
      (c * K (s, y) fun i => (0, w (Fin.cast hn i))) • α s) (fun s y v w => ?_)
      fun y w => ?_).symm
  · let F := EuclideanSpace ℝ (Fin n)
    have hα' : pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.fst : G.S × P₁.N → G.S) α (s, y) =
        (show F [⋀^Fin n]→L[ℝ] ℝ from α s).compContinuousLinearMap
          (ContinuousLinearMap.fst ℝ F F) :=
      congrArg (show F [⋀^Fin n]→L[ℝ] ℝ from α s).compContinuousLinearMap mfderiv_fst
    refine (congrArg (γ (s, y)) ((concatFrame_eq_elimVectors v w rfl hn hn hm).trans
      (elimVectors_eq_append _ _ _))).trans ?_
    refine (congrArg (c * ·) ((congrArg (fun T => wedgeAt (E := F × F) T (K (s, y)) _) hα').trans
      (WedgeAlgebra.wedgeAt_fst (E := F) (F := F) _ (K (s, y)) (fun i => v (Fin.cast hn i))
        fun i => w (Fin.cast hn i)))).trans ?_
    exact (congrArg (c * ·) (mul_comm _ _)).trans (mul_assoc _ _ _).symm
  · by_cases hy : y ∈ P₁.aPart
    · refine (hθ y hy _).trans ((integral_smul_top G.seamOrientation hn c _).symm.trans
        (congrArg (integral (𝓡 n) G.seamOrientation) (funext fun s => ?_)))
      refine (smul_smul c _ _).trans (congrArg (fun t => (c * t) • α s) ?_)
      have hd₁ := mfderiv_prodMap (p := (s, y)) (G.seam₁_spec.1.mdifferentiableAt (by simp))
        (mdifferentiableAt_id (I := 𝓡 n))
      have hd₂ := mfderiv_prodMap (p := (G.seam₁ s, y)) (P₁.smooth_incl.mdifferentiableAt (by simp))
        (P₁.smooth_incl.mdifferentiableAt (by simp))
      rw [mfderiv_id] at hd₁
      refine Eq.trans ?_ (congrArg (fun T => T fun i => mfderiv ((𝓡 n).prod (𝓡 n))
        ((𝓡 n).prod (𝓡 n)) (Prod.map G.seam₁ id) (s, y) (0, w (Fin.cast hn i)))
          (boundaryPart_of_mem g₁.propagator (z := (G.seam₁ s, y))
            (G.seam₁_spec.2.2.2.2 ⟨s, rfl⟩) hy)).symm
      refine congrArg (g₁.propagator (P₁.incl (G.seam₁ s), P₁.incl y)) (funext fun i => ?_)
      refine Eq.trans ?_ (congrArg (fun T => T (mfderiv ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n))
        (Prod.map G.seam₁ id) (s, y) (0, w (Fin.cast hn i)))) hd₂).symm
      have h0 := congrArg (fun T => T (0, w (Fin.cast hn i))) hd₁
      refine Eq.trans ?_ (congrArg (fun u => ((mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₁.incl
        (G.seam₁ s)).prodMap (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₁.incl y)) u) h0).symm
      refine Prod.ext ?_ rfl
      exact ((congrArg (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₁.incl (G.seam₁ s)) (map_zero
        (mfderiv (𝓡 n) (𝓡 n) G.seam₁ s))).trans (map_zero _)).symm
    · rw [hθ' y hy]
      refine (BoundaryKernel.integral_eq_zero G.seamOrientation fun s => ?_).symm
      have h0 : K (s, y) = 0 := BoundaryKernel.pullback_eq_zero_apply
        (boundaryPart_eq_zero _ (Or.inr hy))
      rw [h0]
      exact (congrArg (· • α s) (mul_zero c)).trans (zero_smul _ _)

end BVBFV.BoundaryGluing
