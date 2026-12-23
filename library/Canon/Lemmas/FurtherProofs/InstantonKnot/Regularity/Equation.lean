/-
Regularity of solutions of equations of Dirac type for sections of metric bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceWeak
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Symbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Class
import Canon.Lemmas.SeibergWitten.Generic.FieldsOfMaps

/-!
# Regularity of solutions on Riemannian four-manifolds

A section `f` of class `L²_1` on compact sets which solves the equation
`∑ i, γ i (∇ i f) + Z f + q f f = κ`, with a parallel Dirac symbol `γ`, smooth fields `Z` and `q`
and a right side `κ`, is as regular as `κ` allows.  So it is smooth if `κ` is as regular as `f`.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsLocalJet.memLoc_succ`: the gain of a derivative.
* `FurtherProofs.InstantonKnot.MetricBundle.IsLocalJet.exists_isSmooth`: smoothness.
-/

open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {Z : M → V →L[ℝ] W}

/-- A field of linear maps which keeps smooth sections smooth is smooth in each gauge. -/
theorem contMDiff_read_field (hZ : ∀ x u, F.IsSmoothAt u x → F'.IsSmoothAt (fun y => Z y (u y)) x)
    (k : T.Index) : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ fun x : T.piece k =>
      (F'.turn k x : W →L[ℝ] W) ∘L Z x ∘L ((F.turn k x).symm : V →L[ℝ] V) := by
  refine contMDiff_clm_of_apply fun p x => ?_
  have h1 : (fun y : T.piece k => F.read k (F.ofPiece k fun _ => p) y) = fun _ => p :=
    funext (F.read_ofPiece _)
  have h2 : F.IsSmoothAt (F.ofPiece k fun _ => p) x := by
    refine (isSmoothAt_iff x.2).2 ((contMDiffAt_subtype_iff (U := T.piece k)).1 ?_)
    rw [h1]
    exact contMDiffAt_const
  refine ((contMDiffAt_subtype_iff (U := T.piece k)).2
    ((isSmoothAt_iff x.2).1 (hZ x _ h2))).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp only [read, ofPiece_apply]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **The gain of a derivative.** -/
theorem IsLocalJet.memLoc_succ (hE : finrank ℝ E = 4) (hγ : IsParallelSymbol F F' γ)
    (hD : IsDiracSymbol γ)
    (hZ : ∀ x u, F.IsSmoothAt u x → F'.IsSmoothAt (fun y => Z y (u y)) x)
    {q : V →ₗ[ℝ] V →ₗ[ℝ] W} (hq : IsParallelPairing F F F' q) {f : M → V}
    {g : M → PiLp 2 fun _ : Fin n => V} (h : F.IsLocalJet f g) {κ : M → W}
    (heq : ∀ᵐ x ∂T.volume, ∑ i, γ i (g x i) + Z x (f x) + q (f x) (f x) = κ x) {m : ℕ}
    (hf : F.MemLoc (m + 1) f) (hκ : F'.MemLoc (m + 1) κ) : F.MemLoc (m + 2) f := by
  intro k
  have := T.sigmaCompactSpace_piece k
  refine memLocFrameL2Sobolev_succ_of_isLocalJet hE hD (Z := fun x : T.piece k =>
      (F'.turn k x : W →L[ℝ] W) ∘L Z x ∘L ((F.turn k x).symm : V →L[ℝ] V) +
        ∑ i, γ i ∘L F.piecePotential k i x)
    ((contMDiff_read_field hZ k).add (contMDiff_finsetSum fun i _ => ?_))
    q.toContinuousBilinearMap (h.read k) (κ := fun x => F'.read k κ x) ?_ (hf k) (hκ k)
  · exact ((ContinuousLinearMap.compL ℝ V V W (γ i)).contDiff.comp_contMDiff
      (F.contMDiff_piecePotential k i))
  · filter_upwards [(T.ae_gaugeFrame_iff k (p := fun x => ∑ i, γ i (g x i) + Z x (f x) +
      q (f x) (f x) = κ x)).2 (heq.mono fun _ hx _ => hx)] with x hx
    have h1 : F'.turn k x (∑ i, γ i (g x i)) =
        ∑ i, γ i (∑ j, T.turn k x i j • F.turn k x (g x j)) := by
      simp only [map_sum, hγ.turn x.2, map_smul]
      exact Finset.sum_comm
    have h2 : F'.read k κ x = ∑ i, γ i (∑ j, T.turn k x i j • F.turn k x (g x j)) +
        F'.turn k x (Z x (f x)) + q (F.read k f x) (F.read k f x) := by
      rw [MetricBundle.read, ← hx, map_add, map_add, h1, hq.turn x.2]
      rfl
    have h3 : (F.turn k x).symm (F.read k f x) = f x := (F.turn k x).symm_apply_apply _
    simp only [h2, map_sub, Finset.sum_sub_distrib, add_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, FunLike.coe_sum, Finset.sum_apply]
    change _ = _ - (F'.turn k x (Z x ((F.turn k x).symm (F.read k f x))) +
      ∑ i, γ i (F.gaugeForm k i x (F.read k f x)) + q (F.read k f x) (F.read k f x))
    rw [h3]
    abel

/-- **Solutions are smooth**, if the right side is as regular as the solution. -/
theorem IsLocalJet.exists_isSmooth (hE : finrank ℝ E = 4) (hγ : IsParallelSymbol F F' γ)
    (hD : IsDiracSymbol γ)
    (hZ : ∀ x u, F.IsSmoothAt u x → F'.IsSmoothAt (fun y => Z y (u y)) x)
    {q : V →ₗ[ℝ] V →ₗ[ℝ] W} (hq : IsParallelPairing F F F' q) {f : M → V}
    {g : M → PiLp 2 fun _ : Fin n => V} (h : F.IsLocalJet f g) {κ : M → W}
    (heq : ∀ᵐ x ∂T.volume, ∑ i, γ i (g x i) + Z x (f x) + q (f x) (f x) = κ x)
    (hκ : ∀ m, F.MemLoc (m + 1) f → F'.MemLoc (m + 1) κ) :
    ∃ w, F.IsSmooth w ∧ f =ᵐ[T.volume] w := by
  have key (m : ℕ) : F.MemLoc (m + 1) f := by
    induction m with
    | zero => exact h.memLoc
    | succ m ih => exact h.memLoc_succ hE hγ hD hZ hq heq ih (hκ m ih)
  exact exists_isSmooth_of_forall_memLoc fun m => (key m).of_le m.le_succ

end FurtherProofs.InstantonKnot.MetricBundle
