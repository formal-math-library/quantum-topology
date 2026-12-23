import Canon.Lemmas.Links2.Proofs.SurfaceKnot.Member
import Canon.Lemmas.SurfaceKnot.DiscFamily
import Canon.Published2.FlatPair.Meridian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Norm

/-!
# Meridians of surfaces in four-space

The proof of the invariance of the state sum uses circles round a surface in four-space, in a plane
transverse to it (`SurfaceKnot.Family.meridian`). These are meridians in the official sense: near
every point of the surface there is a flat chart in whose complex coordinate they are the small
circles about the point, run counterclockwise.
-/

noncomputable section

open Set Filter Topology unitInterval
open scoped ContDiff

namespace Published2.Links.SurfaceKnot

open _root_.SurfaceKnot (Atlas Family E2 E4 linearIndependent_of_det₄_ne_zero)

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} (e : Family A) (t : ℝ) (a : M) (u : E4)

/-- The point of four-space with given normal and tangential coordinates at a point `a` of the
surface: the sum of a vector of the plane of the meridians and the point of the surface with these
coordinates in the chart at `a`, taken from `a`. -/
def tubePoint (q : ℂ × E2) : E4 :=
  e.toFun t ((A.chart a).symm (A.chart a a + q.2)) + (q.1.re • u + q.1.im • e.meridianPartner t a u)

variable {e t a u}

/-- The point with given coordinates depends smoothly on them, and its derivative is invertible. -/
theorem exists_hasFDerivAt_tubePoint (hu : e.IsTransverse t a u) :
    ContDiffAt ℝ ∞ (tubePoint e t a u) 0 ∧
      ∃ L : (ℂ × E2) ≃L[ℝ] E4, HasFDerivAt (tubePoint e t a u) (L : ℂ × E2 →L[ℝ] E4) 0 := by
  set v := e.meridianPartner t a u with hv
  set f := e.toFun t ∘ (A.chart a).symm with hf
  have hf0 : ContDiffAt ℝ ∞ f (A.chart a a + (0 : ℂ × E2).2) := by
    simpa using contDiffAt_comp_symm e t a
  have hsm : ContDiffAt ℝ ∞ (fun q : ℂ × E2 => f (A.chart a a + q.2)) 0 :=
    ContDiffAt.comp (g := f) (0 : ℂ × E2) hf0 (contDiffAt_const.add contDiffAt_snd)
  have hre : ContDiff ℝ ∞ fun q : ℂ × E2 => q.1.re • u + q.1.im • v :=
    ((Complex.reCLM.contDiff.comp contDiff_fst).smul contDiff_const).add
      ((Complex.imCLM.contDiff.comp contDiff_fst).smul contDiff_const)
  refine ⟨hsm.add hre.contDiffAt, ?_⟩
  set L₀ : ℂ × E2 →L[ℝ] E4 := (fderiv ℝ f (A.chart a a)).comp (ContinuousLinearMap.snd ℝ ℂ E2) +
    ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ E2)).smulRight u +
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ E2)).smulRight v) with hL₀
  have hL : HasFDerivAt (tubePoint e t a u) L₀ 0 := by
    have h1 : HasFDerivAt (fun q : ℂ × E2 => A.chart a a + q.2)
      (ContinuousLinearMap.snd ℝ ℂ E2) 0 := hasFDerivAt_snd.const_add _
    have h2 : HasFDerivAt f (fderiv ℝ f (A.chart a a)) (A.chart a a + (0 : ℂ × E2).2) := by
      simpa using ((contDiffAt_comp_symm e t a).differentiableAt (by simp)).hasFDerivAt
    exact (h2.comp (0 : ℂ × E2) h1).add
      (((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ E2)).hasFDerivAt.smul_const u).add
        ((Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ E2)).hasFDerivAt.smul_const v))
  have hinj : Function.Injective (L₀ : ℂ × E2 →ₗ[ℝ] E4) := by
    refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    have hT : fderiv ℝ f (A.chart a a) q.2 =
        q.2 0 • A.tangent (e.toFun t) a 0 + q.2 1 • A.tangent (e.toFun t) a 1 := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr q.2]
      simp [Atlas.tangent, Fin.sum_univ_two, hf]
    have hq' : fderiv ℝ f (A.chart a a) q.2 + (q.1.re • u + q.1.im • v) = 0 := hq
    have h := Fintype.linearIndependent_iff.1 (linearIndependent_of_det₄_ne_zero
      (Family.frameDet_meridianPartner_pos hu).ne') ![q.2 0, q.2 1, q.1.re, q.1.im] (by
        rw [← hq', hT]
        simp [Fin.sum_univ_four, add_assoc, hv])
    refine Prod.ext (Complex.ext (h 2) (h 3)) (PiLp.ext (Fin.forall_fin_two.2 ⟨h 0, h 1⟩))
  refine ⟨(LinearMap.linearEquivOfInjective (L₀ : ℂ × E2 →ₗ[ℝ] E4) hinj
    (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv, ?_⟩
  exact hL

/-- **Meridians of surfaces.** For every family of embeddings of a compact surface, every time,
every point `a` and every direction `u` transverse to the surface there, the circles of small radius
round `a` in the direction of `u` are the official meridians in one flat chart of the surface, which
is given by coordinates in the plane of the circles and on the surface. -/
theorem exists_meridian_eq [CompactSpace M] (hu : e.IsTransverse t a u) :
    ∃ (Φ : OpenPartialHomeomorph E4 (ℂ × E2)) (hΦ : FlatPair.IsFlatChart (e.surface t) Φ),
      (∀ q ∈ Φ.target, Φ.symm q = tubePoint e t a u q) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (hε : 0 < ε) (hp : ∀ z : ℂ, ‖z‖ ≤ ε → (z, (0 : E2)) ∈ Φ.target),
        ∀ s : I, e.meridian t a u ε s =
          FlatPair.meridian hΦ 0 hε hp (Circle.exp (2 * Real.pi * s)) := by
  obtain ⟨hsm, L, hL⟩ := exists_hasFDerivAt_tubePoint hu
  set Ψ := hsm.toOpenPartialHomeomorph _ hL (by simp) with hΨ
  have hΨc : (Ψ : ℂ × E2 → E4) = tubePoint e t a u := hsm.toOpenPartialHomeomorph_coe hL (by simp)
  have h0 : (0 : ℂ × E2) ∈ Ψ.source := hsm.mem_toOpenPartialHomeomorph_source hL (by simp)
  -- the points of the surface near `a`
  have hN : {b | b ∈ (A.chart a).source ∧
      ((0 : ℂ), A.chart a b - A.chart a a) ∈ Ψ.source} ∈ 𝓝 a := by
    refine inter_mem ((A.chart a).open_source.mem_nhds (A.mem_source a)) ?_
    have hc : ContinuousAt (fun b => ((0 : ℂ), A.chart a b - A.chart a a)) a :=
      continuousAt_const.prodMk (((A.chart a).continuousAt (A.mem_source a)).sub continuousAt_const)
    refine hc (Ψ.open_source.mem_nhds ?_)
    simp only [sub_self]
    exact h0
  have hemb : IsEmbedding (e.toFun t) :=
    ((e.continuous_toFun t).isClosedEmbedding (e.injective t)).isEmbedding
  obtain ⟨W, hWo, haW, hW⟩ : ∃ W : Set E4, IsOpen W ∧ e.toFun t a ∈ W ∧ ∀ b, e.toFun t b ∈ W →
      b ∈ (A.chart a).source ∧ ((0 : ℂ), A.chart a b - A.chart a a) ∈ Ψ.source := by
    rw [hemb.isInducing.nhds_eq_comap] at hN
    obtain ⟨V, hV, hVN⟩ := mem_comap.1 hN
    obtain ⟨W, hWV, hWo, haW⟩ := mem_nhds_iff.1 hV
    exact ⟨W, hWo, haW, fun b hb => hVN (hWV hb)⟩
  set Φ := Ψ.symm.restrOpen W hWo with hΦdef
  have hsymm : ∀ q ∈ Φ.target, Φ.symm q = tubePoint e t a u q := fun q _ => by
    rw [← hΨc]; rfl
  have hΦ : FlatPair.IsFlatChart (e.surface t) Φ := by
    intro y hy
    have hy' : y ∈ Ψ.target ∧ y ∈ W := by simpa [hΦdef] using hy
    constructor
    · intro h
      have h1 : (Φ y).1 = 0 := h.1
      refine ⟨(A.chart a).symm (A.chart a a + (Φ y).2), ?_⟩
      refine Eq.trans ?_ ((hsymm _ (Φ.map_source hy)).symm.trans (Φ.left_inv hy))
      rw [tubePoint, h1]
      simp
    · rintro ⟨b, rfl⟩
      obtain ⟨hb, hbs⟩ := hW b hy'.2
      have h1 : Ψ ((0 : ℂ), A.chart a b - A.chart a a) = e.toFun t b := by
        rw [hΨc, tubePoint]
        simp [(A.chart a).left_inv hb]
      have h2 : Φ (e.toFun t b) = ((0 : ℂ), A.chart a b - A.chart a a) := by
        rw [← h1]
        exact Ψ.left_inv hbs
      rw [h2]
      exact ⟨rfl, mem_univ _⟩
  refine ⟨Φ, hΦ, hsymm, ?_⟩
  have h0' : (0 : ℂ × E2) ∈ Φ.target := by
    have h1 : Ψ 0 = e.toFun t a := by
      rw [hΨc, tubePoint]
      simp [(A.chart a).left_inv (A.mem_source a)]
    have h2 : e.toFun t a ∈ Φ.source := by
      simp only [hΦdef, OpenPartialHomeomorph.restrOpen_source]
      exact ⟨h1 ▸ Ψ.map_source h0, haW⟩
    have h3 : Φ (e.toFun t a) = 0 := by
      rw [← h1]
      exact Ψ.left_inv h0
    exact h3 ▸ Φ.map_source h2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Φ.open_target _ h0'
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  have hp : ∀ z : ℂ, ‖z‖ ≤ ε → (z, (0 : E2)) ∈ Φ.target := fun z hz => hball (by
    rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg z)]
    exact hz.trans_lt hε.2)
  refine ⟨hε.1, hp, fun s => ?_⟩
  have h1 : (FlatPair.meridian hΦ 0 hε.1 hp (Circle.exp (2 * Real.pi * s)) : E4) =
      Φ.symm (ε * (Circle.exp (2 * Real.pi * s) : ℂ), 0) := rfl
  rw [h1, hsymm _ (hp _ (by rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hε.1])), tubePoint]
  have h2 : (Circle.exp (2 * Real.pi * s) : ℂ).re = Real.cos (2 * Real.pi * s) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have h3 : (Circle.exp (2 * Real.pi * s) : ℂ).im = Real.sin (2 * Real.pi * s) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, h2, h3, add_zero,
    (A.chart a).left_inv (A.mem_source a), mul_smul, ← smul_add]
  rfl

end Published2.Links.SurfaceKnot
