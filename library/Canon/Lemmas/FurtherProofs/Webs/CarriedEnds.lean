/-
Instantons on the ends of cobordisms of webs under isomorphisms of marked bundles.
-/
import Canon.Lemmas.TopologicalTheories.Excision.EndOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Official.BoundedPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ConjugatedForms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.StaticIso

/-!
# Isomorphisms on the ends

Let an isomorphism of bundles over a cobordism of webs be one of marked bundles at each time on an
end.  Then it carries solutions of the equation on the end to solutions, and likewise for the
linearised equation.

## Main results

* `InstantonWeb.ProductEnd.SolvesEquation.of_carries`: the equation.
* `InstantonWeb.ProductEnd.SolvesLinearized.of_carries`: the linearised equation.
* `InstantonWeb.ProductEnd.isExpSmall_sub_of_carries`: connections which tend to limits.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis GaugeAnalysis.TwistedOrientation FurtherProofs.Orbifold.Official
open FarTopology.Excision.EndOperators (pderiv_succ pderiv_zero)
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)
open GaugeAnalysis.WebProductCylinder (IsSmoothPath isExpSmall_congr)

noncomputable section

namespace InstantonWeb.ProductEnd

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M} {S₄ U₄ w₄ : Set (ℝ × M)}
  {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄} {A₃ : BifoldAtlas 3 I M S}
  {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {T : Set ℝ} (e : ProductEnd g g₃ T)
  {c c' : MarkedConnection A U₄ w₄} {α α' : MarkedConnection A₃ U w} {τ : FrameZeroForm A}

/-- Slices of corresponding connections correspond. -/
private theorem carries_slice (hT : IsOpen T) (hτ : ∀ i, ContDiffOn ℝ ∞ (τ i) (A.domain i))
    {B B' : FrameOneForm A} (hc : Carries τ B B') {t : ℝ} (ht : t ∈ T) :
    Carries (fun i x => τ (e.index i) (timeCons t x)) (e.slice B t) (e.slice B' t) := by
  intro i x hx μ
  have hx' := (e.isPiece hT).timeCons_mem ht hx
  exact (hc _ _ hx' μ.succ).trans (congrArg _ (pderiv_succ (((hτ _).contDiffAt
    ((A.isOpen_domain _).mem_nhds hx')).differentiableAt (by simp)) μ))

section Equation

variable [IsManifold I ∞ M] [T2Space M] {e} (hT : IsOpen T) {π : Perturbation A₃ U w}
  {η : EndPerturbation A₃ U w} {dist : ℝ → ℝ} (hα : IsPullBack c.bundle α.bundle T e.index)
  (hα' : IsPullBack c'.bundle α'.bundle T e.index) (hτ : c.bundle.IsBundleIso c'.bundle τ)
  (hc : Carries τ c.form c'.form) (hs : ∀ t ∈ T,
    α.spin.IsCompatible α'.spin (U \ (S ∪ w)) fun i x => τ (e.index i) (timeCons t x))
include hT hα hα' hτ hc hs

/-- **Solutions on an end** under isomorphisms. -/
theorem SolvesEquation.of_carries (h : e.SolvesEquation π η dist c α) :
    e.SolvesEquation π η dist c' α' := by
  intro i t ht x hx μ
  have hp := e.isPiece hT
  have hx' := hp.timeCons_mem ht hx
  have h1 := hp.isBundleIso_slice hα hα' hτ ht
  have h2 := e.carries_slice hT hτ.1 hc ht
  have hB := (hp.isConnection_slicePart hα ht c.isConnection).2
  have hB' := (hp.isConnection_slicePart hα' ht c'.isConnection).2
  have h3 (π : Perturbation A₃ U w) :=
    (keeps_of_isCompatible (π := π) h1 (hs t ht)).gradient_eq_of_carries (g := g₃) h1 hB hB' h2
  have h4 : η.term g₃ π α'.spin (dist t) (e.slice c'.form t) i x μ = τ (e.index i) (timeCons t x) *
      η.term g₃ π α.spin (dist t) (e.slice c.form t) i x μ *
        star (τ (e.index i) (timeCons t x)) := by
    simp only [EndPerturbation.term, Pi.add_apply, Pi.smul_apply, mul_add, add_mul,
      mul_smul_end3, smul_mul_end3]
    exact congrArg₂ (· + ·) (congrArg (_ • ·) (congrFun (congrFun (congrFun (h3 _) i) x) μ))
      (congrArg (_ • ·) (congrFun (congrFun (congrFun (h3 _) i) x) μ))
  rw [curvature_eq_conj hτ hx' hc c.isConnection c'.isConnection, h4,
    starTwo_conj g₃ (curvature_eq_conj h1 hx h2 hB hB') μ, ← add_mul, ← mul_add, ← add_mul,
    ← mul_add, h i t ht x hx μ, mul_zero, zero_mul]

/-- **Solutions of the linearised equation on an end** under isomorphisms. -/
theorem SolvesLinearized.of_carries {u : FrameOneForm A} (hu : c.bundle.IsOneForm u)
    {v : FrameTwoForm A} (h : e.SolvesLinearized π η dist c α u v) :
    e.SolvesLinearized π η dist c' α' (conjForm τ u) (conjTwoForm τ v) := by
  intro i t ht x hx μ
  have hp := e.isPiece hT
  have hx' := hp.timeCons_mem ht hx
  have h1 := hp.isBundleIso_slice hα hα' hτ ht
  have h2 := e.carries_slice hT hτ.1 hc ht
  have hB := (hp.isConnection_slicePart hα ht c.isConnection).2
  have hB' := (hp.isConnection_slicePart hα' ht c'.isConnection).2
  have hu' := (hp.isOneForm_slicePart hα ht hu).2
  have h3 (π : Perturbation A₃ U w) := (keeps_of_isCompatible (π := π) h1
    (hs t ht)).gradientDeriv_eq (g := g₃) h1 hB hB' h2 hu' hx μ
  have h4 : η.termDeriv g₃ π α'.spin (dist t) (e.slice c'.form t) (e.slice (conjForm τ u) t) i x μ =
      τ (e.index i) (timeCons t x) *
        η.termDeriv g₃ π α.spin (dist t) (e.slice c.form t) (e.slice u t) i x μ *
          star (τ (e.index i) (timeCons t x)) := by
    simp only [EndPerturbation.termDeriv, Pi.add_apply, Pi.smul_apply, mul_add, add_mul,
      mul_smul_end3, smul_mul_end3]
    exact congrArg₂ (· + ·) (congrArg (_ • ·) (h3 _)) (congrArg (_ • ·) (h3 _))
  have h5 := starTwo_conj g₃ (β := covCurl (e.slice c.form t) (e.slice u t))
    (β' := covCurl (e.slice c'.form t) (e.slice (conjForm τ u) t))
    (covCurl_conjForm h1 hx h2 hu') μ
  rw [covCurl_conjForm hτ hx' hc hu, h4, h5, ← add_mul, ← mul_add, ← add_mul, ← mul_add,
    h i t ht x hx μ, mul_smul_end3, smul_mul_end3]
  rfl

end Equation

section Decay

variable (hT : IsOpen T) {J : Set ℝ}
include hT

/-- Smooth functions on the end as functions of the time. -/
private theorem contDiffOn_timeCons {i : A₃.Index} {f : Coord 4 → End3}
    (hf : ContDiffOn ℝ ∞ f (A.domain (e.index i))) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => f (timeCons p.1 p.2)) (T ×ˢ A₃.domain i) :=
  hf.comp timeEquiv.contDiff.contDiffOn fun _ hp => (e.isPiece hT).timeCons_mem hp.1 hp.2

section Isomorphism

variable {e} (hJ : J ⊆ T) (hτ : c.bundle.IsBundleIso c'.bundle τ) (hc : Carries τ c.form c'.form)
  (h : e.IsAsymptotic c α J) (h' : e.IsAsymptotic c' α' J)
include hJ hτ hc h h'

/-- Paths of pairs which decay on an end, under isomorphisms. -/
private theorem isExpSmall_slices {u : ℝ → FramePair A₃} (hu : IsSmoothPath T u)
    (h0 : IsExpSmall J u) :
    IsExpSmall J fun t => conjPair (fun i x => τ (e.index i) (timeCons t x)) (u t) :=
  (e.isBoundedPath_of_carries hT hJ hτ hc c.isConnection α.isConnection h.2.2.2 c'.isConnection
    α'.isConnection h'.2.2.2).isExpSmall_conjPair hT hJ (fun _ => e.contDiffOn_timeCons hT (hτ.1 _))
      hu h0

/-- **One-forms which decay on an end** under isomorphisms. -/
theorem isExpSmall_conjForm {u : FrameOneForm A}
    (hu : ∀ i μ, ContDiffOn ℝ ∞ (fun x => u i x μ) (A.domain i))
    (h0 : IsExpSmall J (e.oneFormPath u)) : IsExpSmall J (e.oneFormPath (conjForm τ u)) :=
  isExpSmall_slices (u := e.oneFormPath u) hT hJ hτ hc h h' (fun _ =>
    ⟨e.contDiffOn_timeCons hT (hu _ 0), fun μ => e.contDiffOn_timeCons hT (hu _ μ.succ)⟩) h0

/-- **Two-forms which decay on an end** under isomorphisms. -/
theorem isExpSmall_conjTwoForm {v : FrameZeroForm A × FrameTwoForm A}
    (hv : ∀ i, ContDiffOn ℝ ∞ (v.1 i) (A.domain i))
    (hv' : ∀ i μ ν, ContDiffOn ℝ ∞ (fun x => v.2 i x μ ν) (A.domain i))
    (h0 : IsExpSmall J (e.formPath v)) :
    IsExpSmall J (e.formPath (conjSection τ v.1, conjTwoForm τ v.2)) :=
  isExpSmall_slices (u := e.formPath v) hT hJ hτ hc h h' (fun _ =>
    ⟨e.contDiffOn_timeCons hT (hv _), fun μ => e.contDiffOn_timeCons hT (hv' _ 0 μ.succ)⟩) h0

end Isomorphism

/-- **Connections which tend to limits** under isomorphisms which do not depend on the time far
out. -/
theorem isExpSmall_sub_of_carries {σ : FrameZeroForm A₃}
    (hσ : ∀ i, ContDiffOn ℝ ∞ (σ i) (A₃.domain i)) {O : Set ℝ} (hO : IsOpen O) (hOT : O ⊆ T)
    (hJO : J ⊆ O) (h : ∀ t ∈ O, ∀ i, ∀ x ∈ A₃.domain i, τ (e.index i) (timeCons t x) = σ i x)
    (hτ : c.bundle.IsBundleIso c'.bundle τ) (hc : Carries τ c.form c'.form)
    (hα : Carries σ α.form α'.form)
    (h0 : IsExpSmall J fun t => e.oneFormPath c.form t - ((0 : FrameZeroForm A₃), α.form)) :
    IsExpSmall J fun t => e.oneFormPath c'.form t - ((0 : FrameZeroForm A₃), α'.form) := by
  refine isExpSmall_congr hO hJO (fun t ht i x hx => ?_)
    ((isBoundedPath_const hσ).isExpSmall_conjPair hT (hJO.trans hOT)
      (fun i => (hσ i).comp contDiffOn_snd fun _ hp => hp.2) (fun i =>
        ⟨(e.contDiffOn_timeCons hT (c.isConnection.1 _ 0)).sub contDiffOn_const, fun μ =>
          (e.contDiffOn_timeCons hT (c.isConnection.1 _ μ.succ)).sub
            ((α.isConnection.1 i μ).comp contDiffOn_snd fun _ hp => hp.2)⟩) h0)
  have hx' := (e.isPiece hT).timeCons_mem (hOT ht) hx
  have h1 : DifferentiableAt ℝ (τ (e.index i)) (timeCons t x) := ((hτ.1 _).contDiffAt
    ((A.isOpen_domain _).mem_nhds hx')).differentiableAt (by simp)
  have h2 := mul_star_of_isRotation (hτ.2.1 _ _ hx')
  rw [h t ht i x hx] at h2
  have h3 {a b : End3} (e : a * σ i x = σ i x * b) : σ i x * b * star (σ i x) = a := by
    rw [← e, mul_assoc, h2, mul_one]
  refine ⟨h3 ?_, fun μ => h3 ?_⟩
  · have h4 := hc _ _ hx' 0
    have h5 : (fun s => τ (e.index i) (timeCons s x)) =ᶠ[nhds t] fun _ => σ i x := by
      filter_upwards [hO.mem_nhds ht] with s hs using h s hs i x hx
    rw [pderiv_zero h1, h5.deriv_eq, deriv_const, sub_zero, h t ht i x hx] at h4
    simpa [oneFormPath] using h4
  · have h4 := hc _ _ hx' μ.succ
    have h5 : (fun y => τ (e.index i) (timeCons t y)) =ᶠ[nhds x] σ i := by
      filter_upwards [(A₃.isOpen_domain i).mem_nhds hx] with y hy using h t ht i y hy
    rw [pderiv_succ h1, h t ht i x hx, pderiv, h5.fderiv_eq] at h4
    have h6 := hα i x hx μ
    show (c'.form (e.index i) (timeCons t x) μ.succ - α'.form i x μ) * σ i x =
      σ i x * (c.form (e.index i) (timeCons t x) μ.succ - α.form i x μ)
    rw [sub_mul, h4, h6, mul_sub, pderiv]
    abel

end Decay

end InstantonWeb.ProductEnd
