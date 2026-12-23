/-
Forms on a glued manifold given by forms on the pieces.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GluingStokes
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Basic
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.FibreForm

/-!
# Forms given on the pieces

A manifold is glued from two pieces along a seam.  A form on it is determined off the seam by its
pull-backs to the pieces, and these can be prescribed.  The same holds for forms on pairs of points.

## Main results

* `BVBFV.BoundaryGluing.exists_form`, `BVBFV.BoundaryGluing.exists_pairForm`: **existence.**
* `BVBFV.BoundaryGluing.eq_of_pullback_inl`, `BVBFV.BoundaryGluing.eq_of_pullback_inr`:
  **uniqueness.**
* `BVBFV.BoundaryGluing.contDiffWithinAt_extensionA`, `contDiffWithinAt_extensionB`,
  `contDiffWithinAt_crossing`: the integrands over the seam are smooth.
-/

open Set Filter Module Function
open scoped Manifold ContDiff Topology
open Manifold

set_option maxSynthPendingDepth 3

noncomputable section

/-- Alternating maps on a family of spaces, along a map to other spaces which is injective off a
set, with isomorphisms. -/
theorem ContinuousAlternatingMap.exists_forall_comp_eq {W M E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {q : ℕ} {F : W → M} {σ : Set M}
    (hF : InjOn F (F ⁻¹' σ)ᶜ) (A : W → E ≃L[ℝ] E') (θ : W → E [⋀^Fin q]→L[ℝ] ℝ) :
    ∃ χ : M → E' [⋀^Fin q]→L[ℝ] ℝ, ∀ w, F w ∉ σ →
      (χ (F w)).compContinuousLinearMap (A w : E →L[ℝ] E') = θ w := by
  classical
  refine ⟨fun z => if h : ∃ w, F w = z ∧ F w ∉ σ then
    (θ h.choose).compContinuousLinearMap ((A h.choose).symm : E' →L[ℝ] E) else 0, fun w hw => ?_⟩
  have h : ∃ w', F w' = F w ∧ F w' ∉ σ := ⟨w, rfl, hw⟩
  have hc : h.choose = w := hF h.choose_spec.2 hw h.choose_spec.1
  refine (congrArg (compContinuousLinearMap · (A w : E →L[ℝ] E')) (dif_pos h)).trans ?_
  ext u
  simp [hc, compContinuousLinearMap_apply, Function.comp_def]

/-- An alternating map is determined by its composite with an isomorphism. -/
theorem ContinuousAlternatingMap.eq_of_comp_eq {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {q : ℕ} (A : E ≃L[ℝ] E')
    {a b : E' [⋀^Fin q]→L[ℝ] ℝ} (h : a.compContinuousLinearMap (A : E →L[ℝ] E') =
      b.compContinuousLinearMap (A : E →L[ℝ] E')) : a = b := by
  ext u
  simpa [Function.comp_def] using congrArg (fun c => c (A.symm ∘ u)) h

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]

/-- A product of forms that are smooth at a point is smooth there. -/
theorem contDiffWithinAt_wedgeForms {p q : ℕ} {α : (x : X) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    {β : (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} {x : X} {s : Set E} {z : E}
    (hα : ContDiffWithinAt ℝ ∞ (formInChartB I x α) s z)
    (hβ : ContDiffWithinAt ℝ ∞ (formInChartB I x β) s z) :
    ContDiffWithinAt ℝ ∞ (formInChartB I x (wedgeForms α β)) s z := by
  obtain ⟨B, hB⟩ := WedgeAlgebra.exists_continuousBilinear_wedgeAt (E := E) (A := ℝ) (p := p)
    (q := q)
  exact ((B.contDiff.contDiffAt.comp_contDiffWithinAt _ hα).clm_apply hβ).congr_of_eventuallyEq
    (Eventually.of_forall fun z =>
      (WedgeAlgebra.formInChartB_wedgeForms α β x z).trans (hB _ _).symm)
    ((WedgeAlgebra.formInChartB_wedgeForms α β x _).trans (hB _ _).symm)

end Manifold

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {q : ℕ}

/-- The differentials of the folding map on the first piece are isomorphisms. -/
theorem bijective_mfderiv_inl (x : P₁.M) :
    Bijective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) x) :=
  mfderiv_comp_inl (I := 𝓡∂ (n + 1)) (I₂ := 𝓡∂ (n + 1)) G.fold x ▸
    G.isCutAlong.2.2.2.2.2.1.2.2.2 (Sum.inl x)

/-- The differentials of the folding map on the second piece are isomorphisms. -/
theorem bijective_mfderiv_inr (x : P₂.M) :
    Bijective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) x) :=
  mfderiv_comp_inr (I := 𝓡∂ (n + 1)) (I₂ := 𝓡∂ (n + 1)) G.fold x ▸
    G.isCutAlong.2.2.2.2.2.1.2.2.2 (Sum.inr x)

/-- The differentials of the folding map on the pieces, as isomorphisms. -/
def foldEquiv : P₁.M ⊕ P₂.M → EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1))
  | .inl x => (LinearEquiv.ofBijective (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) from mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl)
        x).toLinearMap (G.bijective_mfderiv_inl x)).toContinuousLinearEquiv
  | .inr x => (LinearEquiv.ofBijective (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) from mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr)
        x).toLinearMap (G.bijective_mfderiv_inr x)).toContinuousLinearEquiv

/-- **Forms on the glued manifold with given pull-backs to the pieces**, off the seam. -/
theorem exists_form (θ₁ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
    (θ₂ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) :
    ∃ χ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ,
      (∀ x, G.fold (Sum.inl x) ∉ range G.seam →
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) χ x = θ₁ x) ∧
      ∀ x, G.fold (Sum.inr x) ∉ range G.seam →
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) χ x = θ₂ x := by
  obtain ⟨χ, hχ⟩ := ContinuousAlternatingMap.exists_forall_comp_eq
    (G.isCutAlong.2.2.2.2.2.2.1.2.2.2) G.foldEquiv
    (fun w => Sum.casesOn w (fun x => (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ from
      θ₁ x)) fun x => (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ from θ₂ x))
  exact ⟨χ, fun x hx => hχ (Sum.inl x) hx, fun x hx => hχ (Sum.inr x) hx⟩

/-- The differential of a product of two maps. -/
theorem pullback_prodMap {M₁ M₂ : Type} [TopologicalSpace M₁]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M₁] [TopologicalSpace M₂]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M₂] {f₁ : M₁ → P.M} {f₂ : M₂ → P.M} {x : M₁} {y : M₂}
    (h₁ : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f₁ x)
    (h₂ : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f₂ y) (η : P.PairForm q) :
    pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map f₁ f₂) η
        (x, y) =
      (η (f₁ x, f₂ y)).compContinuousLinearMap
        ((mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f₁ x).prodMap
          (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f₂ y)) :=
  congrArg (fun L => (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
    [⋀^Fin q]→L[ℝ] ℝ from η (f₁ x, f₂ y)).compContinuousLinearMap L)
    (mfderiv_prodMap (p := (x, y)) h₁ h₂)

/-- **Forms on pairs of points with given pull-backs to the pieces**, off the seam. -/
theorem exists_pairForm
    (θ₁₁ : (x : P₁.M × P₁.M) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x [⋀^Fin q]→L[ℝ] ℝ)
    (θ₂₂ : (x : P₂.M × P₂.M) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x [⋀^Fin q]→L[ℝ] ℝ)
    (θ₁₂ : (x : P₁.M × P₂.M) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x [⋀^Fin q]→L[ℝ] ℝ)
    (θ₂₁ : (x : P₂.M × P₁.M) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x [⋀^Fin q]→L[ℝ] ℝ) :
    let I₂ := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
    let f₁ : P₁.M → P.M := G.fold ∘ Sum.inl
    let f₂ : P₂.M → P.M := G.fold ∘ Sum.inr
    ∃ η : P.PairForm q,
      (∀ x y, f₁ x ∉ range G.seam → f₁ y ∉ range G.seam →
        pullback I₂ I₂ (Prod.map f₁ f₁) η (x, y) = θ₁₁ (x, y)) ∧
      (∀ x y, f₂ x ∉ range G.seam → f₂ y ∉ range G.seam →
        pullback I₂ I₂ (Prod.map f₂ f₂) η (x, y) = θ₂₂ (x, y)) ∧
      (∀ x y, f₁ x ∉ range G.seam → f₂ y ∉ range G.seam →
        pullback I₂ I₂ (Prod.map f₁ f₂) η (x, y) = θ₁₂ (x, y)) ∧
      ∀ x y, f₂ x ∉ range G.seam → f₁ y ∉ range G.seam →
        pullback I₂ I₂ (Prod.map f₂ f₁) η (x, y) = θ₂₁ (x, y) := by
  intro I₂ f₁ f₂
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have hinj := G.isCutAlong.2.2.2.2.2.2.1.2.2.2
  have h₁ := G.contMDiff_fold_inl.mdifferentiable (n := ∞) (by simp)
  have h₂ := G.contMDiff_fold_inr.mdifferentiable (n := ∞) (by simp)
  obtain ⟨η, hη⟩ := ContinuousAlternatingMap.exists_forall_comp_eq (q := q)
    (F := Prod.map G.fold G.fold) (σ := {z | z.1 ∈ range G.seam ∨ z.2 ∈ range G.seam})
    (fun z hz w hw h => Prod.ext
      (hinj (fun h' => hz (Or.inl h')) (fun h' => hw (Or.inl h')) (congrArg Prod.fst h))
      (hinj (fun h' => hz (Or.inr h')) (fun h' => hw (Or.inr h')) (congrArg Prod.snd h)))
    (fun z => (G.foldEquiv z.1).prodCongr (G.foldEquiv z.2))
    (fun z => match z with
      | (Sum.inl x, Sum.inl y) => (show (E × E) [⋀^Fin q]→L[ℝ] ℝ from θ₁₁ (x, y))
      | (Sum.inr x, Sum.inr y) => (show (E × E) [⋀^Fin q]→L[ℝ] ℝ from θ₂₂ (x, y))
      | (Sum.inl x, Sum.inr y) => (show (E × E) [⋀^Fin q]→L[ℝ] ℝ from θ₁₂ (x, y))
      | (Sum.inr x, Sum.inl y) => (show (E × E) [⋀^Fin q]→L[ℝ] ℝ from θ₂₁ (x, y)))
  exact ⟨η, fun x y hx hy => (pullback_prodMap (h₁ x) (h₁ y) η).trans
      (hη (Sum.inl x, Sum.inl y) (not_or.2 ⟨hx, hy⟩)),
    fun x y hx hy => (pullback_prodMap (h₂ x) (h₂ y) η).trans
      (hη (Sum.inr x, Sum.inr y) (not_or.2 ⟨hx, hy⟩)),
    fun x y hx hy => (pullback_prodMap (h₁ x) (h₂ y) η).trans
      (hη (Sum.inl x, Sum.inr y) (not_or.2 ⟨hx, hy⟩)),
    fun x y hx hy => (pullback_prodMap (h₂ x) (h₁ y) η).trans
      (hη (Sum.inr x, Sum.inl y) (not_or.2 ⟨hx, hy⟩))⟩

/-- A form is determined by its pull-back to the first piece. -/
theorem eq_of_pullback_inl {χ χ' : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    {x : P₁.M} (h : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) χ x =
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) χ' x) :
    χ (G.fold (Sum.inl x)) = χ' (G.fold (Sum.inl x)) :=
  ContinuousAlternatingMap.eq_of_comp_eq (G.foldEquiv (Sum.inl x)) h

/-- A form is determined by its pull-back to the second piece. -/
theorem eq_of_pullback_inr {χ χ' : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    {x : P₂.M} (h : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) χ x =
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) χ' x) :
    χ (G.fold (Sum.inr x)) = χ' (G.fold (Sum.inr x)) :=
  ContinuousAlternatingMap.eq_of_comp_eq (G.foldEquiv (Sum.inr x)) h

/-- A point of the second piece off the seam is not on its copy of the seam. -/
theorem ne_incl_seam₂ {x : P₂.M} (hx : G.fold (Sum.inr x) ∉ range G.seam) (s : G.S) :
    x ≠ P₂.incl (G.seam₂ s) := by
  rintro rfl
  exact hx ⟨s, (congrFun G.fold_comp_seam₂ s).symm⟩

/-- A point of the first piece off the seam is not on its copy of the seam. -/
theorem ne_incl_seam₁ {x : P₁.M} (hx : G.fold (Sum.inl x) ∉ range G.seam) (s : G.S) :
    P₁.incl (G.seam₁ s) ≠ x := by
  rintro rfl
  exact hx ⟨s, (congrFun G.fold_comp_seam₁ s).symm⟩

variable {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂}

/-- The integrand that extends a form `a` on the first piece to the second is smooth. -/
theorem contDiffWithinAt_extensionA
    {a : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡∂ (n + 1)) a) {x : P₂.M} (hx : G.fold (Sum.inr x) ∉ range G.seam)
    (s : G.S) :
    ContDiffWithinAt ℝ ∞ (formInChartB ((𝓡∂ (n + 1)).prod (𝓡 n)) (x, s) (wedgeForms
      (pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (fun z : P₂.M × G.S => (z.1, P₂.incl (G.seam₂ z.2))) g₂.propagator)
      (pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) (𝓡∂ (n + 1))
        (fun z : P₂.M × G.S => P₁.incl (G.seam₁ z.2)) a)))
      (range ((𝓡∂ (n + 1)).prod (𝓡 n))) (extChartAt ((𝓡∂ (n + 1)).prod (𝓡 n)) (x, s) (x, s)) :=
  contDiffWithinAt_wedgeForms
    (contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun z =>
      (contMDiff_fst.prodMk (G.contMDiff_incl_seam₂.comp contMDiff_snd)) z)
      (g₂.isPropagator.1.contDiffWithinAt _ (G.ne_incl_seam₂ hx s)))
    ((ha.pullback (G.contMDiff_incl_seam₁.comp contMDiff_snd)).contDiffWithinAt _)

/-- The integrand that extends a form `b` on the second piece to the first is smooth. -/
theorem contDiffWithinAt_extensionB
    {b : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hb : IsSmoothForm (𝓡∂ (n + 1)) b) {y : P₁.M} (hy : G.fold (Sum.inl y) ∉ range G.seam)
    (s : G.S) :
    ContDiffWithinAt ℝ ∞ (formInChartB ((𝓡∂ (n + 1)).prod (𝓡 n)) (y, s) (wedgeForms
      (pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (fun z : P₁.M × G.S => (P₁.incl (G.seam₁ z.2), z.1)) g₁.propagator)
      (pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) (𝓡∂ (n + 1))
        (fun z : P₁.M × G.S => P₂.incl (G.seam₂ z.2)) b)))
      (range ((𝓡∂ (n + 1)).prod (𝓡 n))) (extChartAt ((𝓡∂ (n + 1)).prod (𝓡 n)) (y, s) (y, s)) :=
  contDiffWithinAt_wedgeForms
    (contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun z =>
      ((G.contMDiff_incl_seam₁.comp contMDiff_snd).prodMk contMDiff_fst) z)
      (g₁.isPropagator.1.contDiffWithinAt _ (G.ne_incl_seam₁ hy s)))
    ((hb.pullback (G.contMDiff_incl_seam₂.comp contMDiff_snd)).contDiffWithinAt _)

/-- The integrand of the propagator from the second piece to the first is smooth. -/
theorem contDiffWithinAt_crossing {x : P₂.M} (hx : G.fold (Sum.inr x) ∉ range G.seam) {y : P₁.M}
    (hy : G.fold (Sum.inl y) ∉ range G.seam) (s : G.S) :
    let I₂ := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
    ContDiffWithinAt ℝ ∞ (formInChartB (I₂.prod (𝓡 n)) ((x, y), s) (wedgeForms
      (pullback (I₂.prod (𝓡 n)) I₂
        (fun z : (P₂.M × P₁.M) × G.S => (z.1.1, P₂.incl (G.seam₂ z.2))) g₂.propagator)
      (pullback (I₂.prod (𝓡 n)) I₂
        (fun z : (P₂.M × P₁.M) × G.S => (P₁.incl (G.seam₁ z.2), z.1.2)) g₁.propagator)))
      (range (I₂.prod (𝓡 n))) (extChartAt (I₂.prod (𝓡 n)) ((x, y), s) ((x, y), s)) :=
  contDiffWithinAt_wedgeForms
    (contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun z =>
      ((contMDiff_fst.comp contMDiff_fst).prodMk (G.contMDiff_incl_seam₂.comp contMDiff_snd)) z)
      (g₂.isPropagator.1.contDiffWithinAt _ (G.ne_incl_seam₂ hx s)))
    (contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun z =>
      ((G.contMDiff_incl_seam₁.comp contMDiff_snd).prodMk (contMDiff_snd.comp contMDiff_fst)) z)
      (g₁.isPropagator.1.contDiffWithinAt _ (G.ne_incl_seam₁ hy s)))

end BVBFV.BoundaryGluing
