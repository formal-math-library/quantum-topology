/-
Isomorphisms of bifold bundles over the ends of a cobordism are bounded with all derivatives.
-/
import Canon.Lemmas.Analysis.DerivBound
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Affine
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Conjugation
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Paths
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Piece

/-!
# Isomorphisms with bounded derivatives

Let an isomorphism of bundles over an end of a cobordism carry one connection to another, and let
both connections tend exponentially to limits.  Then all derivatives of the isomorphism are bounded
on the end.  So it keeps exponential decay.

## Main definition

* `FurtherProofs.Orbifold.Official.IsBoundedPath`: sections with bounded derivatives.

## Main results

* `FurtherProofs.Orbifold.Official.IsBoundedPath.isExpSmall_conjPair`: exponential decay.
* `InstantonWeb.ProductEnd.isBoundedPath_of_carries`: isomorphisms of connections with limits.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection FurtherProofs.Orbifold.Official
open GaugeAnalysis.TwistedOrientation (conjPair)
open GaugeAnalysis.WebProductCylinder (IsSmoothPath)

noncomputable section

/-- Sums of linear images inherit a common bound. -/
private theorem derivBoundOn_sum {X V V' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {O S : Set X} (hO : IsOpen O) (hS : S ⊆ O) {ι : Type*} (s : Finset ι) (L : ι → V →L[ℝ] V')
    {f : ι → X → V} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) O) {N : ℕ} {w : X → ℝ}
    (h : ∀ i, DerivBoundOn N w (f i) S) : DerivBoundOn N w (fun x => ∑ i ∈ s, L i (f i x)) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .zero S
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((h i).clm hO hS (L i) (hf i)).add hO hS ((L i).contDiff.comp_contDiffOn (hf i))
      (.sum fun j _ => (L j).contDiff.comp_contDiffOn (hf j)) ih

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A₃ : BifoldAtlas 3 I M S}

namespace FurtherProofs.Orbifold.Official

/-- All derivatives of the path `ρ` of sections are bounded for the times in `J`, on each compact
set of each chart. -/
def IsBoundedPath (J : Set ℝ) (ρ : ℝ → FrameZeroForm A₃) : Prop :=
  ∀ i (C : Set (Coord 3)), IsCompact C → C ⊆ A₃.domain i → ∀ N,
    DerivBoundOn N (fun _ => 1) (fun p : ℝ × Coord 3 => ρ p.1 i p.2) (J ×ˢ C)

variable {J : Set ℝ}

/-- Sections which do not depend on the time are bounded. -/
theorem isBoundedPath_const {σ : FrameZeroForm A₃} (hσ : ∀ i, ContDiffOn ℝ ∞ (σ i) (A₃.domain i)) :
    IsBoundedPath J fun _ => σ := fun i C hC hCD N =>
  .of_invariant (isOpen_univ.prod (A₃.isOpen_domain i))
    ((hσ i).comp contDiffOn_snd fun _ hp => hp.2) (isCompact_singleton.prod hC)
      (prod_mono (subset_univ ({0} : Set ℝ)) hCD) fun p hp =>
        ⟨(p.1, 0), ⟨sub_self p.1, by simpa using hp.2⟩, fun q => by simp⟩

/-- **Exponential decay** is kept by conjugation with rotations whose derivatives are bounded. -/
theorem IsBoundedPath.isExpSmall_conjPair {ρ : ℝ → FrameZeroForm A₃} (hρ : IsBoundedPath J ρ)
    {O : Set ℝ} (hO : IsOpen O) (hJ : J ⊆ O)
    (hs : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => ρ p.1 i p.2) (O ×ˢ A₃.domain i))
    {u : ℝ → FramePair A₃} (hu : IsSmoothPath O u) (h : IsExpSmall J u) :
    IsExpSmall J fun t => conjPair (ρ t) (u t) := by
  obtain ⟨δ, hδ, h⟩ := h
  have key {i : A₃.Index} {C : Set (Coord 3)} (hC : IsCompact C) (hCD : C ⊆ A₃.domain i) (k : ℕ)
      {f : ℝ × Coord 3 → End3} (hf : ContDiffOn ℝ ∞ f (O ×ˢ A₃.domain i))
      (hb : ∀ n, ∃ c, ∀ p ∈ J ×ˢ C, ‖iteratedFDeriv ℝ n f p‖ ≤ c * Real.exp (-δ * |p.1|)) :
      ∃ c, 0 ≤ c ∧ ∀ p ∈ J ×ˢ C, ‖iteratedFDeriv ℝ k
        (fun p => ρ p.1 i p.2 * f p * star (ρ p.1 i p.2)) p‖ ≤ c * Real.exp (-δ * |p.1|) := by
    have hO' := hO.prod (A₃.isOpen_domain i)
    have hJ' := prod_mono hJ hCD
    have he (p : ℝ × Coord 3) : 0 ≤ Real.exp (-δ * |p.1|) := (Real.exp_pos _).le
    have h1 := (hρ i C hC hCD k).bilinear hO' hJ' (.compL ℝ _ _ _) (hs i) hf
      (fun _ _ => zero_le_one) (fun p _ => he p) ⟨fun n _ => hb n⟩
    have h2 := h1.bilinear hO' hJ' (.compL ℝ _ _ _) ((hs i).clm_comp hf)
      (contDiff_star.comp_contDiffOn (hs i)) (fun p _ => mul_nonneg zero_le_one (he p))
        (fun _ _ => zero_le_one) ((hρ i C hC hCD k).clm hO' hJ'
          (starL' ℝ : End3 ≃L[ℝ] End3).toContinuousLinearMap (hs i))
    obtain ⟨c, hc, h3⟩ := h2.exists_le fun p _ => mul_nonneg (mul_nonneg zero_le_one (he p))
      zero_le_one
    exact ⟨c, hc, fun p hp => (h3 k le_rfl p hp).trans_eq (by ring)⟩
  refine ⟨δ, hδ, fun i C hC hCD k => ?_⟩
  obtain ⟨c, hc, h1⟩ := key hC hCD k (hu i).1 fun n => (h i C hC hCD n).imp fun c hc p hp =>
    (hc p.1 hp.1 p.2 hp.2).1
  choose c' hc' h2 using fun μ => key hC hCD k ((hu i).2 μ) fun n =>
    (h i C hC hCD n).imp fun c hc p hp => (hc p.1 hp.1 p.2 hp.2).2 μ
  refine ⟨c + ∑ μ, c' μ, fun t ht x hx => ⟨(h1 (t, x) ⟨ht, hx⟩).trans ?_, fun μ =>
    (h2 μ (t, x) ⟨ht, hx⟩).trans ?_⟩⟩ <;> refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun μ _ => hc' μ)
  · exact (Finset.single_le_sum (fun μ _ => hc' μ) (Finset.mem_univ μ)).trans
      (le_add_of_nonneg_left hc)

end FurtherProofs.Orbifold.Official

namespace InstantonWeb.ProductEnd

variable {S₄ : Set (ℝ × M)} {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄} {g : BifoldMetric A}
  {g₃ : BifoldMetric A₃} {T J : Set ℝ} (e : ProductEnd g g₃ T) {P P' : BifoldBundle A}
  {Q Q' : BifoldBundle A₃} {B B' : FrameOneForm A} {α α' : FrameOneForm A₃} (hT : IsOpen T)
  (hJ : J ⊆ T)
include hT hJ

/-- Connections with limits are bounded with all derivatives. -/
private theorem derivBoundOn_of_isExpSmall (hB : P.IsConnection B) (hα : Q.IsConnection α)
    (h : IsExpSmall J fun t => e.oneFormPath B t - ((0 : FrameZeroForm A₃), α)) {i : A₃.Index}
    {C : Set (Coord 3)} (hC : IsCompact C) (hCD : C ⊆ A₃.domain i) (μ : Fin 4) (N : ℕ) :
    DerivBoundOn N (fun _ => 1) (fun p : ℝ × Coord 3 => B (e.index i) (timeCons p.1 p.2) μ)
      (J ×ˢ C) := by
  obtain ⟨δ, hδ, h⟩ := h
  have hs (ν : Fin 4) : ContDiffOn ℝ ∞
      (fun p : ℝ × Coord 3 => B (e.index i) (timeCons p.1 p.2) ν) (T ×ˢ A₃.domain i) :=
    (hB.1 _ ν).comp timeEquiv.contDiff.contDiffOn fun p hp =>
      (e.isPiece hT).timeCons_mem hp.1 hp.2
  have h1 {f : ℝ × Coord 3 → End3} (hf : ∀ k, ∃ c, ∀ p ∈ J ×ˢ C,
      ‖iteratedFDeriv ℝ k f p‖ ≤ c * Real.exp (-δ * |p.1|)) :
      DerivBoundOn N (fun _ => 1) f (J ×ˢ C) :=
    DerivBoundOn.mono_weight (w := fun p => Real.exp (-δ * |p.1|)) (K := 1)
      (fun p _ => (Real.exp_pos _).le) ⟨fun k _ => hf k⟩ fun p _ => by
        rw [mul_one, Real.exp_le_one_iff]
        nlinarith [abs_nonneg p.1]
  cases μ using Fin.cases with
  | zero =>
    refine h1 fun k => (h i C hC hCD k).imp fun c hc p hp => ?_
    simpa [oneFormPath] using (hc p.1 hp.1 p.2 hp.2).1
  | succ μ =>
    have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => α i p.2 μ) (T ×ˢ A₃.domain i) :=
      (hα.1 i μ).comp contDiffOn_snd fun p hp => hp.2
    have h3 := (h1 fun k => (h i C hC hCD k).imp fun c hc p hp =>
      (hc p.1 hp.1 p.2 hp.2).2 μ).add (hT.prod (A₃.isOpen_domain i)) (prod_mono hJ hCD)
        ((hs μ.succ).sub h2) h2 (isBoundedPath_const (σ := fun i x => α i x μ)
          (fun i => hα.1 i μ) i C hC hCD N)
    exact h3.congr_eventuallyEq fun p _ => .of_forall fun q => (sub_add_cancel _ _).symm

/-- **Isomorphisms of connections with limits** are bounded with all derivatives. -/
theorem isBoundedPath_of_carries {τ : FrameZeroForm A} (hτ : P.IsBundleIso P' τ)
    (hc : Carries τ B B') (hB : P.IsConnection B) (hα : Q.IsConnection α)
    (h : IsExpSmall J fun t => e.oneFormPath B t - ((0 : FrameZeroForm A₃), α))
    (hB' : P'.IsConnection B') (hα' : Q'.IsConnection α')
    (h' : IsExpSmall J fun t => e.oneFormPath B' t - ((0 : FrameZeroForm A₃), α')) :
    IsBoundedPath J fun t i x => τ (e.index i) (timeCons t x) := by
  intro i C hC hCD N
  have hO := hT.prod (A₃.isOpen_domain i)
  have hJ' := prod_mono hJ hCD
  have hm (p : ℝ × Coord 3) (hp : p ∈ T ×ˢ A₃.domain i) : timeCons p.1 p.2 ∈ A.domain (e.index i) :=
    (e.isPiece hT).timeCons_mem hp.1 hp.2
  have hs {f : Coord 4 → End3} (hf : ContDiffOn ℝ ∞ f (A.domain (e.index i))) :
      ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => f (timeCons p.1 p.2)) (T ×ˢ A₃.domain i) :=
    hf.comp timeEquiv.contDiff.contDiffOn hm
  let f (p : ℝ × Coord 3) : End3 := τ (e.index i) (timeCons p.1 p.2)
  let b (μ : Fin 4) (p : ℝ × Coord 3) : End3 := B (e.index i) (timeCons p.1 p.2) μ
  let b' (μ : Fin 4) (p : ℝ × Coord 3) : End3 := B' (e.index i) (timeCons p.1 p.2) μ
  let L (μ : Fin 4) : End3 →L[ℝ] ℝ × Coord 3 →L[ℝ] End3 := .smulRightL ℝ _ _
    ((EuclideanSpace.proj μ).comp timeEquiv.toContinuousLinearMap)
  -- the derivatives in terms of the two connections
  have h1 (p) (hp : p ∈ T ×ˢ A₃.domain i) :
      fderiv ℝ f p = ∑ μ, L μ (f p * b μ p + -(b' μ p * f p)) := by
    have h2 := (((hτ.1 _).contDiffAt ((A.isOpen_domain _).mem_nhds
      (hm p hp))).differentiableAt (by simp)).hasFDerivAt.comp p timeEquiv.hasFDerivAt
    refine h2.fderiv.trans (ContinuousLinearMap.ext fun v => ?_)
    have h3 (μ) : f p * b μ p + -(b' μ p * f p) = pderiv μ (τ (e.index i)) (timeCons p.1 p.2) := by
      simp only [f, b, b', hc _ _ (hm p hp) μ, neg_sub, add_sub_cancel]
    simp only [h3, sum_apply]
    show fderiv ℝ (τ (e.index i)) (timeCons p.1 p.2) (timeEquiv v) = ∑ μ, (timeEquiv v) μ • _
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (timeEquiv v)]
    simp [map_sum, pderiv]
  have h2 {F G : ℝ × Coord 3 → End3} {n} (hF : ContDiffOn ℝ ∞ F (T ×ˢ A₃.domain i))
      (hG : ContDiffOn ℝ ∞ G (T ×ˢ A₃.domain i)) (h : DerivBoundOn n (fun _ => 1) F (J ×ˢ C))
      (h' : DerivBoundOn n (fun _ => 1) G (J ×ˢ C)) :
      DerivBoundOn n (fun _ => 1) (fun p => F p * G p) (J ×ˢ C) :=
    (h.bilinear hO hJ' (.compL ℝ _ _ _) hF hG (fun _ _ => zero_le_one)
      (fun _ _ => zero_le_one) h').mono_weight (K := 1) (fun _ _ => by norm_num)
        fun _ _ => by norm_num
  have h3 : ∃ c, ∀ p ∈ J ×ˢ C, ‖f p‖ ≤ c * 1 := ⟨1, fun p hp =>
    (norm_le_one_of_isRotation (hτ.2.1 _ _ (hm p (hJ' hp)))).trans_eq (one_mul 1).symm⟩
  have h4 (μ : Fin 4) : ContDiffOn ℝ ∞ (fun p => f p * b μ p) (T ×ˢ A₃.domain i) :=
    (hs (hτ.1 _)).clm_comp (hs (hB.1 _ μ))
  have h5 (μ : Fin 4) : ContDiffOn ℝ ∞ (fun p => b' μ p * f p) (T ×ˢ A₃.domain i) :=
    (hs (hB'.1 _ μ)).clm_comp (hs (hτ.1 _))
  induction N with
  | zero => exact .of_norm_le h3
  | succ N ih =>
    refine .of_fderiv h3 ((derivBoundOn_sum hO hJ' Finset.univ L (fun μ => (h4 μ).add (h5 μ).neg)
      fun μ => (h2 (hs (hτ.1 _)) (hs (hB.1 _ μ)) ih
        (e.derivBoundOn_of_isExpSmall hT hJ hB hα h hC hCD μ N)).add hO hJ' (h4 μ) (h5 μ).neg
          ((h2 (hs (hB'.1 _ μ)) (hs (hτ.1 _))
            (e.derivBoundOn_of_isExpSmall hT hJ hB' hα' h' hC hCD μ N) ih).clm hO hJ' (-.id ℝ _)
              (h5 μ))).congr_eventuallyEq fun p hp => ?_)
    filter_upwards [hO.mem_nhds (hJ' hp)] with q hq using h1 q hq

end InstantonWeb.ProductEnd
