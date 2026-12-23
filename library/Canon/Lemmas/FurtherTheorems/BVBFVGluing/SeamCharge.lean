/-
The charge of the propagators of two pieces over their seam.
-/
import Canon.FieldTheory.BVBFV.BoundaryGluing
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.MirrorPeriods
import Canon.Lemmas.Manifold.Integral.BoundaryParts

/-!
# Charges over the seam

Two manifolds are glued along a seam.  When the seam is all of `∂₁M₂` and meets every component of
`M₂`, the propagator of `M₂` has the integral `(-1) ^ n` over second points on the seam.  When it is
all of `∂₂M₁` and meets every component of `M₁`, that of `M₁` has the integral one over first points
on the seam.

## Main results

* `BVBFV.BoundaryGluing.integral_seam₂_propagator`
* `BVBFV.BoundaryGluing.integral_seam₁_propagator`
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- The pull-back of a function has its values. -/
theorem _root_.Manifold.pullback_function {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y] (f : X → Y)
    (χ : (y : Y) → TangentSpace I' y [⋀^Fin 0]→L[ℝ] ℝ) (x : X) :
    pullback I I' f χ x ![] = χ (f x) ![] :=
  congrArg (χ (f x)) (Subsingleton.elim _ _)

/-- The pull-back of a form of positive degree along a constant map vanishes. -/
theorem pullback_const_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {p : ℕ} (hp : p ≠ 0) (x : P.M)
    (α : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) (y : X) :
    pullback I (𝓡∂ (n + 1)) (fun _ : X => x) α y = 0 := by
  ext v
  rw [pullback_apply, mfderiv_const]
  exact (α x).toAlternatingMap.map_coord_zero ⟨0, Nat.pos_of_ne_zero hp⟩ rfl

/-- A form that is smooth off the diagonal has smooth pull-backs along maps that avoid it. -/
theorem IsSmoothOnTwoPoints.isSmoothForm_pullback {q : ℕ} {η : P.PairForm q}
    (h : IsSmoothOnTwoPoints P η) {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y] {f : Y → P.M × P.M}
    (hf : ContMDiff (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ f) (hne : ∀ y, (f y).1 ≠ (f y).2) :
    IsSmoothForm (𝓡 n) (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f η) :=
  isSmoothForm_of_forall_contDiffWithinAt fun y => contDiffWithinAt_formInChart_pullback
    (Eventually.of_forall fun y' => hf y') (h.contDiffWithinAt _ (hne y))

/-- An interior point is not on the boundary. -/
theorem PolarisedManifold.ne_incl {x : P.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (y : P.N) :
    x ≠ P.incl y := by
  rintro rfl
  exact ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hx
    (P.isBoundary.2.2.1.subset (mem_range_self y))

namespace BoundaryGluing

variable {P₁ P₂ : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- Interior points of the first piece are off the seam. -/
theorem fold_inl_notMem {x : P₁.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    G.fold (Sum.inl x) ∉ range G.seam := fun h => by
  obtain ⟨s, hs⟩ | ⟨s, hs⟩ := G.isCutAlong.2.2.2.2.2.2.1.2.2.1.subset h
  · exact PolarisedManifold.ne_incl hx _ (Sum.inl_injective hs).symm
  · exact Sum.inr_ne_inl hs

/-- Interior points of the second piece are off the seam. -/
theorem fold_inr_notMem {x : P₂.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    G.fold (Sum.inr x) ∉ range G.seam := fun h => by
  obtain ⟨s, hs⟩ | ⟨s, hs⟩ := G.isCutAlong.2.2.2.2.2.2.1.2.2.1.subset h
  · exact Sum.inl_ne_inr hs
  · exact PolarisedManifold.ne_incl hx _ (Sum.inr_injective hs).symm

/-- Boundary points of the first piece that are not on its copy of the seam are off the seam. -/
theorem fold_inl_incl_notMem {y : P₁.N} (hy : y ∉ range G.seam₁) :
    G.fold (Sum.inl (P₁.incl y)) ∉ range G.seam := fun h => by
  obtain ⟨s, hs⟩ | ⟨s, hs⟩ := G.isCutAlong.2.2.2.2.2.2.1.2.2.1.subset h
  · exact hy ⟨s, P₁.isBoundary.2.1.injective (Sum.inl_injective hs)⟩
  · exact Sum.inr_ne_inl hs

/-- Boundary points of the second piece that are not on its copy of the seam are off the seam. -/
theorem fold_inr_incl_notMem {y : P₂.N} (hy : y ∉ range G.seam₂) :
    G.fold (Sum.inr (P₂.incl y)) ∉ range G.seam := fun h => by
  obtain ⟨s, hs⟩ | ⟨s, hs⟩ := G.isCutAlong.2.2.2.2.2.2.1.2.2.1.subset h
  · exact Sum.inl_ne_inr hs
  · exact hy ⟨s, P₂.isBoundary.2.1.injective (Sum.inr_injective hs)⟩

/-- **The charge of the second propagator over the seam.** -/
theorem integral_seam₂_propagator (g₂ : GaugeFixing P₂) (hs : P₂.aPart ⊆ range G.seam₂)
    [Subsingleton (P₂.cohomologyA 0)] {x : P₂.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    integral (𝓡 n) G.seamOrientation (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (fun s => (x, P₂.incl (G.seam₂ s))) g₂.propagator) = (-1) ^ n := by
  have h := g₂.isPropagator
  obtain ⟨r, eA, eB, -, hdη⟩ := h.exists_bases
  have hι : ContMDiff (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ fun y : P₂.M => (x, y) :=
    contMDiff_const.prodMk contMDiff_id
  have hslice := h.integral_slice hx (crossForm_smooth_closed _ _).1 hdη
  rw [show pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun y => (x, y))
      (crossForm (fun p i => g₂.repA _ (eA p i)) fun p i => g₂.repB _ (eB p i)) = 0 from
    funext fun y => pullback_crossForm_eq_zero _ _ fun p i => by
      have hp : (p : ℕ) ≠ 0 := fun hp => by
        obtain rfl : p = 0 := Fin.ext hp
        exact (eA 0).ne_zero i (Subsingleton.elim (α := P₂.cohomologyA 0) _ _)
      rw [← pullback_comp mdifferentiable_fst (hι.mdifferentiable (by simp))]
      exact (congrArg (fun a => wedgeAt (E := EuclideanSpace ℝ (Fin (n + 1))) a _)
        (pullback_const_eq_zero hp x _ y)).trans (wedgeAt_zero_fst _)] at hslice
  have hf : ContMDiff (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ fun y => (x, P₂.incl y) :=
    contMDiff_const.prodMk P₂.smooth_incl
  rw [integral_eq_neg_of_reverses_range G.seam₂_spec.1 G.seam₂_spec.2.1.injective
    G.seam₂_spec.2.2.1 (h.1.isSmoothForm_pullback hf (PolarisedManifold.ne_incl hx))
    fun y hy => ?_, ← pullback_comp (hf.mdifferentiable (by simp))
      (G.seam₂_spec.1.mdifferentiable (by simp)),
    BoundaryKernel.integral_eq_zero P₂.orientation (α := 0) fun _ => rfl] at hslice
  · exact (neg_eq_iff_eq_neg.1 hslice).trans (by ring)
  · have hj : ContMDiff (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡 n)) ∞ fun y : P₂.N => (x, y) :=
      contMDiff_const.prodMk contMDiff_id
    rw [show (fun y => (x, P₂.incl y)) = Prod.map id P₂.incl ∘ fun y => (x, y) from rfl,
      pullback_comp ((contMDiff_id.prodMap P₂.smooth_incl).mdifferentiable (by simp))
        (hj.mdifferentiable (by simp))]
    exact BoundaryKernel.pullback_eq_zero_apply
      (h.pullback_snd_eq_zero x (fun ha => hy (hs ha)) (PolarisedManifold.ne_incl hx y))

/-- **The charge of the first propagator over the seam.** -/
theorem integral_seam₁_propagator (g₁ : GaugeFixing P₁) (hs : P₁.bPart ⊆ range G.seam₁)
    [Subsingleton (P₁.cohomologyB 0)] {y : P₁.M} (hy : (𝓡∂ (n + 1)).IsInteriorPoint y) :
    integral (𝓡 n) G.seamOrientation (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (fun s => (P₁.incl (G.seam₁ s), y)) g₁.propagator) = 1 := by
  have h := g₁.isPropagator
  obtain ⟨r, eA, eB, -, hdη⟩ := h.exists_bases
  have hι : ContMDiff (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ fun x : P₁.M => (x, y) :=
    contMDiff_id.prodMk contMDiff_const
  have hslice := h.integral_slice_fst hy (crossForm_smooth_closed _ _).1 hdη
  rw [show pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun x => (x, y))
      (crossForm (fun p i => g₁.repA _ (eA p i)) fun p i => g₁.repB _ (eB p i)) = 0 from
    funext fun x => pullback_crossForm_eq_zero _ _ fun p i => by
      have hp : n + 1 - (p : ℕ) ≠ 0 := fun hp => by
        have : Subsingleton (P₁.cohomologyB (n + 1 - (p : ℕ))) := hp.symm ▸ ‹_›
        exact (eB p).ne_zero i (Subsingleton.elim _ _)
      rw [← pullback_comp mdifferentiable_snd (hι.mdifferentiable (by simp))]
      exact (congrArg (fun b => wedgeAt (E := EuclideanSpace ℝ (Fin (n + 1))) _ b)
        (pullback_const_eq_zero hp y _ x)).trans (wedgeAt_zero_snd _)] at hslice
  have hf : ContMDiff (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ fun x => (P₁.incl x, y) :=
    P₁.smooth_incl.prodMk contMDiff_const
  rw [integral_eq_of_preserves_range G.seam₁_spec.1 G.seam₁_spec.2.1.injective
    G.seam₁_spec.2.2.1 (h.1.isSmoothForm_pullback hf fun x => (PolarisedManifold.ne_incl hy x).symm)
    fun x hx => ?_, ← pullback_comp (hf.mdifferentiable (by simp))
      (G.seam₁_spec.1.mdifferentiable (by simp)),
    BoundaryKernel.integral_eq_zero P₁.orientation (α := 0) fun _ => rfl] at hslice
  · exact hslice.trans (add_zero 1)
  · have hj : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡∂ (n + 1))) ∞ fun x : P₁.N => (x, y) :=
      contMDiff_id.prodMk contMDiff_const
    rw [show (fun x => (P₁.incl x, y)) = Prod.map P₁.incl id ∘ fun x => (x, y) from rfl,
      pullback_comp ((P₁.smooth_incl.prodMap contMDiff_id).mdifferentiable (by simp))
        (hj.mdifferentiable (by simp))]
    exact BoundaryKernel.pullback_eq_zero_apply
      (h.pullback_fst_eq_zero (not_not.1 fun hb => hx (hs hb)) y
        (PolarisedManifold.ne_incl hy x).symm)

end BoundaryGluing

end BVBFV
