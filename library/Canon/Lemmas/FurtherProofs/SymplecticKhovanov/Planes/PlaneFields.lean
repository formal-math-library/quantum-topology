/-
The part in the planes of the sections along a strip, and of the linearised equation.
-/
import Canon.Lemmas.FloerAnalysis.TR.InjectivePoints
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.LinearisedMaps
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.FrameFields
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Shear

/-!
# Sections along a strip in a product with planes

The sections along a strip in the product of a manifold with `ℂ^N` have a part in `ℂ^N`, a function
on the strip.  For an almost complex structure that covers multiplication by `i` on `ℂ^N` this part
satisfies the Cauchy-Riemann equation, when the section satisfies the linearised equation.

## Main definitions and results

* `SymplecticKhovanov.planeProj`, `SymplecticKhovanov.planeIncl`: the part in the planes in a frame,
  and the inclusion of the vectors of the planes.
* `SymplecticKhovanov.hasBoundedDeriv_planeProj`: their derivatives are bounded.
* `SymplecticKhovanov.planeProj_operator`: the equation.
-/

open Set Filter Metric HeegaardFloer FarFloer.Signs FloerAnalysis SeidelSmith
open FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

/-- A field along a strip that is a smooth function of the frame in every chart and its inverse has
bounded derivatives. -/
theorem hasBoundedDeriv_of_frameInChart {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
    {φ : WhitneyClass Tα Tβ x y} {r : StripRep n X} (hr : r.IsOver φ) {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {T : ℝ × ℝ → G}
    {Φ : ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) × ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) → G}
    (hΦ : ContDiff ℝ ∞ Φ) (h : ∀ z, ∀ q ∈ strip,
      r.map q ∈ (extChartAt 𝓘(ℝ, Fin n → ℂ) z).source →
        T q = Φ (r.frameInChart z q, Ring.inverse (r.frameInChart z q))) :
    HasBoundedDeriv T strip := by
  have hend : ∀ z (σ : ℤˣ), r.HasEnd z σ → ∃ l, EndLimit T l σ := fun z σ he => by
    obtain ⟨R, l, hR, hl, -, hf, -⟩ := exists_rep_end hr he
    exact ⟨_, ((hf.prodMk (hf.inverse hl)).comp_contDiff hΦ).congr (T₀ := R) fun q hq ht =>
      h z q hq (hR q hq ht)⟩
  obtain ⟨l, hl⟩ := hend y 1 hr.2.2.2.2.2.2
  obtain ⟨m, hm⟩ := hend x (-1) hr.2.2.2.2.2.1
  refine hasBoundedDeriv_of_endLimits (fun p hp => ?_) hl hm
  have hz := mem_extChartAt_source (I := 𝓘(ℝ, Fin n → ℂ)) (r.map p)
  obtain ⟨h1, hev⟩ := contDiffWithinAt_frameInChart hr hp hz
  obtain ⟨u, hu⟩ := frameInChart_inverse (hr.2.1 p hp) hz
  have hi : ContDiffWithinAt ℝ ∞ (fun q => Ring.inverse (r.frameInChart (r.map p) q)) strip p :=
    (hu ▸ contDiffAt_ringInverse ℝ u :
      ContDiffAt ℝ ∞ Ring.inverse (r.frameInChart (r.map p) p)).comp_contDiffWithinAt p h1
  refine (hΦ.contDiffAt.comp_contDiffWithinAt p (h1.prodMk hi)).congr_of_eventuallyEq ?_
    (h _ p hp hz)
  filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs using h _ q hqs hq

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {Tα Tβ : Set (M × (Fin N → ℂ))} {x y : M × (Fin N → ℂ)}
  {φ : WhitneyClass Tα Tβ x y} {r : StripRep (d + N) (M × (Fin N → ℂ))}

/-- The part in the planes of the sections along a strip. -/
def planeProj (r : StripRep (d + N) (M × (Fin N → ℂ))) (q : ℝ × ℝ) :
    (Fin (d + N) → ℂ) →L[ℝ] (Fin N → ℂ) := (joinSplitting d N).snd.comp (r.frame q)

/-- The vectors of the planes along a strip, in a frame. -/
def planeIncl (r : StripRep (d + N) (M × (Fin N → ℂ))) (q : ℝ × ℝ) :
    (Fin N → ℂ) →L[ℝ] (Fin (d + N) → ℂ) := (r.coframe q).comp (joinSplitting d N).inr

/-- The charts of the planes have the identity as derivative. -/
theorem chartDeriv_planes {z p : M × (Fin N → ℂ)}
    (hp : p ∈ (extChartAt 𝓘(ℝ, Fin (d + N) → ℂ) z).source) :
    chartDeriv (d := d + N) z p = blockMap (joinSplitting d N) (chartDeriv (d := d) z.1 p.1) 1 := by
  have h : chartDeriv (d := N) z.2 p.2 = 1 := by
    rw [chartDeriv, extChartAt_model_space_eq_id]
    exact mfderiv_id
  rw [chartDeriv_join hp, h]

/-- **Both fields have bounded derivatives.** -/
theorem hasBoundedDeriv_planeProj (hr : r.IsOver φ) :
    HasBoundedDeriv (planeProj r) strip ∧ HasBoundedDeriv (planeIncl r) strip := by
  constructor
  · refine hasBoundedDeriv_of_frameInChart hr (Φ := fun A => (joinSplitting d N).snd.comp A.1)
      (contDiff_const.clm_comp contDiff_fst) fun z q hq hz => ContinuousLinearMap.ext fun v => ?_
    refine Eq.trans ?_ (congrArg (fun A : (Fin (d + N) → ℂ) →L[ℝ] Fin (d + N) → ℂ =>
      (joinSplitting d N).snd (A (r.frame q v))) (chartDeriv_planes hz).symm)
    exact (snd_blockMap (joinSplitting d N) _ 1 (r.frame q v)).symm
  · refine hasBoundedDeriv_of_frameInChart hr (Φ := fun A => A.2.comp (joinSplitting d N).inr)
      (contDiff_snd.clm_comp contDiff_const) fun z q hq hz => ContinuousLinearMap.ext fun w => ?_
    have h : r.frameInChart z q (planeIncl r q w) = (joinSplitting d N).inr w := by
      refine (congrArg (chartDeriv z (r.map q)) (DFunLike.congr_fun (hr.2.1 q hq).1 _)).trans ?_
      rw [chartDeriv_planes hz]
      exact blockMap_inr (joinSplitting d N) _ 1 w
    show planeIncl r q w = Ring.inverse (r.frameInChart z q) ((joinSplitting d N).inr w)
    rw [← h]
    exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _ (frameInChart_inverse (hr.2.1 q hq) hz))
      _).symm

/-- The inclusion is a right inverse of the projection. -/
theorem planeProj_planeIncl (hr : r.IsOver φ) {q : ℝ × ℝ} (hq : q ∈ strip) (w : Fin N → ℂ) :
    planeProj r q (planeIncl r q w) = w :=
  (congrArg (joinSplitting d N).snd (DFunLike.congr_fun (hr.2.1 q hq).1 _)).trans
    ((joinSplitting d N).snd_inr w)

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × (Fin N → ℂ))}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))}
  {u : C(closedBall (0 : ℂ) 1, M × (Fin N → ℂ))}

/-- A structure that covers multiplication by `i` on the planes. -/
theorem snd_shearedMap (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (b : (Fin N → ℂ) →L[ℝ] (Fin d → ℂ))
    (v : Fin (d + N) → ℂ) : (joinSplitting d N).snd (shearedMap B b v) =
      Complex.I • (joinSplitting d N).snd v := by
  obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d N).surjective v
  rw [shearedMap_joinEquiv]
  exact (congrArg Prod.snd ((joinEquiv d N).symm_apply_apply (B a + b t, Complex.I • t))).trans
    (congrArg (fun w : (Fin d → ℂ) × (Fin N → ℂ) => Complex.I • w.2)
      ((joinEquiv d N).symm_apply_apply (a, t)).symm)

/-- **The part in the planes of the linearised equation** is the Cauchy-Riemann equation. -/
theorem planeProj_operator (hA : IsSheared (fun _ => J) O A)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin (d + N) → ℂ) A u) (hr : r.IsOver φ)
    (hm : ∀ q ∈ strip, r.map q = diskExtension u (stripPoint q)) (hl : r.IsLinearization A)
    {ξ : ℝ × ℝ → Fin (d + N) → ℂ} (hξ : ξ ∈ stripSections (d + N)) {q : ℝ × ℝ}
    (hq : q ∈ openStrip) : planeProj r q (r.operator A ξ q) =
      fderiv ℝ (fun z => planeProj r z (ξ z)) q (1, 0) +
        Complex.I • fderiv ℝ (fun z => planeProj r z (ξ z)) q (0, 1) := by
  have hd : ∀ (p : M × (Fin N → ℂ)) (v : Fin (d + N) → ℂ),
      derivAt (fun p : M × (Fin N → ℂ) => p.2) p v = (joinSplitting d N).snd v := fun p v =>
    congrArg (fun L : (Fin (d + N) → ℂ) →L[ℝ] Fin N → ℂ => L v) (hasMFDerivAt_joinSnd p).mfderiv
  have hv : ∀ ξ, variation (fun p : M × (Fin N → ℂ) => p.2) r ξ = fun z => planeProj r z (ξ z) :=
    fun ξ => funext fun z => hd _ _
  have h := (variation_equation hA.isAlmostComplexPath hu hr hm hl isOpen_univ
    (f := fun p : M × (Fin N → ℂ) => p.2)
    (contMDiff_snd.comp (contMDiff_ofJoined (d := d) (n := N))).contMDiffOn
    (A := fun _ => (Complex.I • ContinuousLinearMap.id ℂ (Fin N → ℂ)).restrictScalars ℝ) hq
    (mem_univ _) (differentiableAt_const _) (fun p _ v => ?_) hξ).2
  · rw [hv, hv] at h
    simpa using h.symm
  · obtain ⟨b, hb⟩ := hA.exists_shear q.1 (Ioo_subset_Icc_self hq.1) p
    refine (hd _ _).trans ((congrArg (fun B : (Fin (d + N) → ℂ) →L[ℝ] Fin (d + N) → ℂ =>
      (joinSplitting d N).snd (B v)) hb).trans ((snd_shearedMap _ b v).trans ?_))
    exact congrArg (Complex.I • ·) (hd p v).symm

end SymplecticKhovanov
