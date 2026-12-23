/-
The lowest eigensection of the covariant Laplacian over a closed orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Eigensection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Extended
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Field

/-!
# The lowest eigensection over an orbifold

Among the sections of a metric bundle over a closed orbifold whose square has integral one, the
integral of the square of the covariant derivative has a minimum, which is a smooth eigensection of
the covariant Laplacian.  This is shown for the dimensions in which the Laplacian is, up to a term
of order zero, the square of an operator of Dirac type on a larger bundle.  Over a three-orbifold
this is the operator `(f, a) ↦ (div a, curl a - grad f)`.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.IsLowestEigensection`: lowest eigensections.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.exists_isLowestEigensection`: three-orbifolds.
-/

open Set Module MeasureTheory Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (hessianSymbol symbolMap symbolMap_apply)
open InstantonKnot.IsLaplaceSymbol (curvaturePart)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A **lowest eigensection** of the covariant Laplacian, with the eigenvalue `μ`. -/
structure MetricBundle.IsLowestEigensection (F : MetricBundle T V) (μ : ℝ) (f : X → V) : Prop where
  isSmooth : F.IsSmooth f
  integral_eq_one : ∫ x, ‖f x‖ ^ 2 ∂T.volume = 1
  divergence_gradient (x : X) : F.divergence (F.gradient f) x = -(μ • f x)
  le_integral (g : X → V) (hg : F.IsSmooth g) :
    μ * ∫ x, ‖g x‖ ^ 2 ∂T.volume ≤ ∫ x, ‖F.gradient g x‖ ^ 2 ∂T.volume

variable {F : MetricBundle T V} {G : MetricBundle T W} {σ : Fin n → W →L[ℝ] W} {L : V →L[ℝ] W}
  (h : InstantonKnot.IsLaplaceSymbol F.cover G.cover σ L) {f : X → V}
include h

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] in
/-- The square of the operator on a section. -/
private theorem sum_symbol_symbolMap (hf : F.IsSmooth f) (x : X) :
    ∑ i, σ i (G.deriv i (fun y => symbolMap (fun i => σ i ∘L L) (F.gradient f y)) x) =
      -L (F.divergence (F.gradient f) x) + curvaturePart F.cover σ L (lift x) (L (f x)) := by
  have h1 := h.sum_symbol_symbolMap hf (lift x)
  rw [← hf.gradient_comp_proj, Function.comp_apply, proj_lift] at h1
  exact h1

variable [T2Space X] [CompactSpace X]

/-- **The lowest eigensection of the covariant Laplacian.** -/
private theorem exists_isLowestEigensection_of_isLaplaceSymbol [Nontrivial V] [Nonempty X] :
    ∃ μ f, F.IsLowestEigensection μ f := by
  -- a section which does not vanish
  obtain ⟨s, hs, x₀, hs0⟩ := F.exists_isSmooth_ne_zero
  set L' := ContinuousLinearMap.adjoint L
  have hL : IsParallel F G (L : V →ₗ[ℝ] W) := h.isParallel
  have hL' : IsParallel G F (L' : W →ₗ[ℝ] V) := hL.adjoint
  have hσ : IsParallelSymbol G G σ := h.isParallelSymbol
  set D : Module.End ℝ (SmoothSection G) := hσ.operator
  set ρ : X → W →L[ℝ] W := fun x => curvaturePart F.cover σ L (lift x)
  have hD1 {f : X → V} (hf : F.IsSmooth f) : ⇑(D (.mk G (fun x => L (f x)) (hL.isSmooth hf))) =
      fun x => symbolMap (fun i => σ i ∘L L) (F.gradient f x) := by
    funext x
    have h1 := hL.deriv (hf.isDiffAt x)
    simp only [ContinuousLinearMap.coe_coe] at h1
    simp only [D, hσ.operator_apply, SmoothSection.coe_mk, h1, symbolMap_apply,
      ContinuousLinearMap.comp_apply, MetricBundle.gradient_apply]
  -- the square of the operator on the sections of `F`
  have hD {u : SmoothSection G} (hu : ∀ x, L (L' (u x)) = u x) (x : X) :
      D (D u) x = -L (F.divergence (F.gradient fun x => L' (u x)) x) + ρ x (u x) := by
    have hf : F.IsSmooth fun x => L' (u x) := hL'.isSmooth u.isSmooth
    have h1 : .mk G (fun x => L (L' (u x))) (hL.isSmooth hf) = u := DFunLike.ext _ _ hu
    have h2 := sum_symbol_symbolMap h hf x
    have h3 := hD1 hf
    rw [h1] at h3
    rw [hu, ← h3] at h2
    exact (hσ.operator_apply (D u) x).trans h2
  have hR {u : SmoothSection G} (hu : ∀ x, L (L' (u x)) = u x) (x : X) :
      D (D u) x = L (L' (D (D u) x)) + ρ x (u x) := by
    rw [hD hu, map_add, map_neg, h.adjoint_map, h.adjoint_curvaturePart, add_zero, map_neg]
  have hLL (q : W) : L' (L (L' q)) = L' q := h.adjoint_map _
  have hζ (q r : W) : ⟪L (L' q), r⟫ = ⟪q, L (L' r)⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  have hY (k : T.cover.Index) (p : W) : ContMDiffOn I 𝓘(ℝ, W) ∞ (fun u => G.cover.turn k u
      ((0 : X → W →L[ℝ] W) (proj u) ((G.cover.turn k u).symm p))) (T.cover.source k) :=
    (contMDiffOn_const (c := 0)).congr fun u _ => map_zero (G.cover.turn k u)
  have hDY (u : SmoothSection G) (x : X) :
      D u x = ∑ i, σ i (G.deriv i u x) + (0 : X → W →L[ℝ] W) x (u x) :=
    (hσ.operator_apply u x).trans (add_zero _).symm
  have hρ (u : Cover I X) : ρ (proj u) = curvaturePart F.cover σ L u := by
    have h1 (i j : Fin n) : F.cover.curvatureMap i j (lift (proj u)) = F.cover.curvatureMap i j u :=
      F.curvatureMap_proj i j u
    simp only [ρ, curvaturePart, h1]
  have hρ' := InstantonKnot.MetricBundle.contMDiffOn_turn_comp
    (F' := G.cover) (Y := fun u => (ρ (proj u)).toLinearMap) fun s hs => by
      simpa only [hρ, ContinuousLinearMap.coe_coe] using h.isSmooth_curvaturePart hs
  obtain ⟨w, hw⟩ : ∃ w : SmoothSection G, ∀ x, w x = L (s x) :=
    ⟨.mk G _ (hL.isSmooth hs), fun x => rfl⟩
  obtain ⟨μ, u, hu, hu1, hu2, hmin⟩ := MetricBundle.exists_square_eq_smul h.inner_symbol
    h.symbol_symbol (fun k x hx i p => hσ.turn hx i p) hY hDY
    (hσ.isSymmetric_operator h.inner_symbol) (ζ := L ∘L L')
    (fun q => congrArg L (hLL q)) hζ (fun k x hx q => (h.isParallel.comp hL').turn hx q) hρ'
    (fun u hu x => hR hu x) (w := w) (fun x => by rw [hw]; exact congrArg L (h.adjoint_map _))
    fun h0 => hs0 <| by
      rw [← h.adjoint_map (s x₀), ← hw, h0]
      exact map_zero L'
  have hf : F.IsSmooth fun x => L' (u x) := hL'.isSmooth u.isSmooth
  have hn (f : X → V) (hf : F.IsSmooth f) :
      ‖SmoothSection.mk G (fun x => L (f x)) (hL.isSmooth hf)‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂T.volume := by
    rw [← real_inner_self_eq_norm_sq, SmoothSection.inner_def]
    simp only [SmoothSection.coe_mk, h.inner_map, real_inner_self_eq_norm_sq]
  refine ⟨μ, fun x => L' (u x), hf, ?_, fun x => ?_, fun g hg => ?_⟩
  · rw [← hn _ hf, ← one_pow 2, ← hu1]
    exact congrArg (‖·‖ ^ 2) (DFunLike.ext _ _ hu)
  · have h1 : L' (L (L' (D (D u) x))) = L' (μ • u x) := congrArg L' (hu2 x)
    rw [hLL, hD hu, map_add, map_neg, h.adjoint_map, h.adjoint_curvaturePart, add_zero,
      map_smul] at h1
    exact neg_eq_iff_eq_neg.1 h1
  · have h1 := hmin (.mk G (fun x => L (g x)) (hL.isSmooth hg))
      fun x => congrArg L (h.adjoint_map (g x))
    rw [hn g hg] at h1
    refine h1.trans_eq ?_
    rw [← real_inner_self_eq_norm_sq, SmoothSection.inner_def]
    simp only [hD1 hg, real_inner_self_eq_norm_sq, h.norm_symbolMap]

omit h in
/-- **The lowest eigensection** over a closed three-orbifold. -/
theorem MetricBundle.exists_isLowestEigensection [Nontrivial V] [Nonempty X]
    {T : MetricFrame I X 3} (F : MetricBundle T V) : ∃ μ f, F.IsLowestEigensection μ f :=
  exists_isLowestEigensection_of_isLaplaceSymbol (G := F.prod F.forms)
    (InstantonKnot.isLaplaceSymbol_hessianSymbol F.cover)

end FurtherProofs.Orbifold
