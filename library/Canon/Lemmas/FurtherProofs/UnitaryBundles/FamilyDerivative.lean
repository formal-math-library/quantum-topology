/-
Derivatives of smooth families of functions along curves of representations.
-/
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Families
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

/-!
# Derivatives along curves of representations

Along a curve of representations with differentiable coefficients a smooth family of functions on
the half-plane that are holomorphic off a set is differentiable, and its derivative is holomorphic
off the set.

## Main results

* `UnitaryBundles.differentiableAt_fderiv`: derivatives of families of holomorphic functions.
* `UnitaryBundles.exists_deriv_family`: derivatives of smooth families.
-/

noncomputable section

open Filter Topology UpperHalfPlane
open scoped ContDiff MatrixGroups

namespace UnitaryBundles

/-- The derivative of a family of holomorphic functions in the direction of a curve of parameters is
holomorphic. -/
theorem differentiableAt_fderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : V × ℂ → ℂ}
    {q : ℝ → V} {q' : V} {z : ℂ} (hq : HasDerivAt q q' 0) (hF : ContDiffAt ℝ 2 F (q 0, z))
    (h : ∀ᶠ t in 𝓝 0, DifferentiableAt ℂ (fun w => F (q t, w)) z) :
    DifferentiableAt ℂ (fun w => fderiv ℝ F (q 0, w) (q', 0)) z := by
  have h1 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (q 0, z)) (q 0, z) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hs : IsSymmSndFDerivAt ℝ F (q 0, z) := hF.isSymmSndFDerivAt (by simp)
  have h2 : ∀ᶠ t in 𝓝 0, fderiv ℝ F (q t, z) (0, Complex.I) =
      Complex.I * fderiv ℝ F (q t, z) (0, 1) := by
    have h3 : ∀ᶠ x in 𝓝 (q 0, z), DifferentiableAt ℝ F x :=
      (hF.eventually (by simp)).mono fun x hx => hx.differentiableAt two_ne_zero
    have h4 : Tendsto (fun t => (q t, z)) (𝓝 0) (𝓝 (q 0, z)) :=
      hq.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds
    filter_upwards [h, h4.eventually h3] with t ht hFt
    have h5 : HasFDerivAt (fun w => F (q t, w)) _ z :=
      hFt.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (q t) z)
    have h6 := (differentiableAt_complex_iff_differentiableAt_real.1 ht).2
    rwa [h5.fderiv] at h6
  have h6 : HasDerivAt (fun t => fderiv ℝ F (q t, z)) (fderiv ℝ (fderiv ℝ F) (q 0, z) (q', 0)) 0 :=
    h1.comp_hasDerivAt 0 (hq.prodMk (hasDerivAt_const 0 z))
  have h7 : fderiv ℝ (fderiv ℝ F) (q 0, z) (q', 0) (0, Complex.I) =
      Complex.I * fderiv ℝ (fderiv ℝ F) (q 0, z) (q', 0) (0, 1) := by
    have h8 := (h6.clm_apply (hasDerivAt_const 0 ((0 : V), Complex.I))).unique
      (((h6.clm_apply (hasDerivAt_const 0 ((0 : V), (1 : ℂ)))).const_mul
        Complex.I).congr_of_eventuallyEq h2)
    simpa using h8
  have h9 : HasFDerivAt (fun w => fderiv ℝ F (q 0, w) (q', 0))
      (((fderiv ℝ (fderiv ℝ F) (q 0, z)).comp (.inr ℝ V ℂ)).flip (q', 0)) z := by
    have h10 := (h1.comp z (hasFDerivAt_prodMk_right (q 0) z)).clm_apply
      (hasFDerivAt_const ((q', 0) : V × ℂ) z)
    simpa using h10
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h9.differentiableAt, ?_⟩
  rw [h9.fderiv]
  simpa [hs (0, Complex.I), hs (0, 1)] using h7

variable {Γ : Type} [Group Γ] {A : Type} [CommRing A] [HopfAlgebra ℂ A] {K : Type} [Group K]
  {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {ρ : Γ →* K} {c : ℝ → (Γ →* K)}

/-- The coefficients along a curve. -/
theorem exists_hasDerivAt_coefficients
    (hc : ∀ γ f, DifferentiableAt ℝ (fun t => (ι (c t γ)).ofConv f) 0) (s : Finset (Γ × A)) :
    ∃ q', HasDerivAt (fun t => coefficients ι s (c t)) q' 0 :=
  ⟨_, hasDerivAt_pi.2 fun x => (hc x.1.1 x.1.2).hasDerivAt⟩

/-- Smooth functions of representations are continuous along a curve. -/
theorem continuousAt_smoothAt (hc₀ : c 0 = ρ)
    (hc : ∀ γ f, DifferentiableAt ℝ (fun t => (ι (c t γ)).ofConv f) 0) (f : smoothAt ι ρ) :
    ContinuousAt (fun t => f.1 (c t)) 0 := by
  subst hc₀
  obtain ⟨s, F, hF, hf⟩ := f.2
  obtain ⟨q', hq⟩ := exists_hasDerivAt_coefficients hc s
  have h1 : ∀ᶠ t in 𝓝 0, f.1 (c t) = F (coefficients ι s (c t)) :=
    (tendsto_comap_iff.2 hq.continuousAt.tendsto).eventually hf
  exact (ContinuousAt.comp (f := fun t => coefficients ι s (c t)) hF.continuousAt
    hq.continuousAt).congr (h1.mono fun t ht => ht.symm)

/-- Off a closed set of the half-plane there is a neighbourhood in the plane. -/
theorem eventually_exists_notMem {D : Set ℍ} (hD : IsClosed D) {z : ℍ} (hz : z ∉ D) :
    ∀ᶠ w in 𝓝 (z : ℂ), ∃ z' : ℍ, z' ∉ D ∧ (z' : ℂ) = w :=
  isOpenEmbedding_coe.isOpenMap.image_mem_nhds (hD.isOpen_compl.mem_nhds hz)

/-- **The derivative of a smooth family along a curve** is holomorphic. -/
theorem exists_deriv_family {D : Set ℍ} (hD : IsClosed D) (hc₀ : c 0 = ρ)
    (hc : ∀ γ f, DifferentiableAt ℝ (fun t => (ι (c t γ)).ofConv f) 0) (F : smoothFamilies ι ρ D) :
    (∀ z, DifferentiableAt ℝ (fun t => F.1 (c t, z)) 0) ∧
      ∃ f : ℂ → ℂ, (∀ z, deriv (fun t => F.1 (c t, z)) 0 = f z.1) ∧
        ∀ z : ℍ, z ∉ D → DifferentiableAt ℂ f z := by
  subst hc₀
  -- near a point the family is a smooth function of the coefficients
  have key : ∀ z₀ : {z // z ∉ D}, ∃ (s : Finset (Γ × A)) (G : (s → ℂ) × ℂ → ℂ) (q' : s → ℂ),
      HasDerivAt (fun t => coefficients ι s (c t)) q' 0 ∧
        ContDiffAt ℝ 2 G (coefficients ι s (c 0), z₀.1) ∧
          ∀ᶠ x in 𝓝 (coefficients ι s (c 0), (z₀.1 : ℂ)), ∀ ρ z,
            pointCoefficients ι D s (ρ, z) = x → F.1 (ρ, z) = G x := fun z₀ => by
    obtain ⟨s, G, hG, hF⟩ := F.2.1 z₀
    obtain ⟨q', hq⟩ := exists_hasDerivAt_coefficients hc s
    refine ⟨s, G, q', hq, hG.of_le (WithTop.coe_le_coe.2 le_top), ?_⟩
    obtain ⟨U, hU, hUF⟩ := mem_comap.1 hF
    filter_upwards [hU] with x hx ρ z hρ
    subst hρ
    exact hUF hx
  -- the derivative at a fixed point
  have hder : ∀ z₀ : {z // z ∉ D}, ∃ (s : Finset (Γ × A)) (G : (s → ℂ) × ℂ → ℂ) (q' : s → ℂ),
      DifferentiableAt ℂ (fun w => fderiv ℝ G (coefficients ι s (c 0), w) (q', 0)) z₀.1 ∧
        ∀ᶠ w in 𝓝 (z₀.1 : ℂ), ∀ z : {z // z ∉ D}, (z.1 : ℂ) = w →
          HasDerivAt (fun t => F.1 (c t, z)) (fderiv ℝ G (coefficients ι s (c 0), w) (q', 0)) 0 :=
    fun z₀ => by
    obtain ⟨s, G, q', hq, hG, hF⟩ := key z₀
    obtain ⟨n, hn⟩ := F.2.2
    have h1 : Tendsto (fun w : ℂ => (coefficients ι s (c 0), w)) (𝓝 z₀.1)
        (𝓝 (coefficients ι s (c 0), (z₀.1 : ℂ))) := tendsto_const_nhds.prodMk_nhds tendsto_id
    have h2 : Tendsto (fun t => (coefficients ι s (c t), (z₀.1 : ℂ))) (𝓝 0)
        (𝓝 (coefficients ι s (c 0), (z₀.1 : ℂ))) :=
      hq.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds
    refine ⟨s, G, q', differentiableAt_fderiv hq hG ?_, ?_⟩
    · filter_upwards [h2.eventually (eventually_eventually_nhds.2 hF)] with t ht
      obtain ⟨f, hf, ha, -⟩ := hn (c t)
      refine (ha z₀ z₀.2).differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [eventually_exists_notMem hD z₀.2,
        (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually ht] with w hw hw'
      obtain ⟨z, hz, rfl⟩ := hw
      exact (hw' (c t) ⟨z, hz⟩ rfl).symm.trans (hf ⟨z, hz⟩)
    · filter_upwards [h1.eventually (eventually_eventually_nhds.2 hF),
        h1.eventually ((hG.eventually (by simp)).mono fun x hx => hx.differentiableAt two_ne_zero)]
        with w hw hw' z hz
      subst hz
      have h3 : HasDerivAt (fun t => G (coefficients ι s (c t), (z.1 : ℂ))) _ 0 :=
        hw'.hasFDerivAt.comp_hasDerivAt 0 (hq.prodMk (hasDerivAt_const 0 (z.1 : ℂ)))
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [(hq.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds).eventually hw]
        with t ht
      exact ht (c t) z rfl
  have hinj : Function.Injective fun z : {z // z ∉ D} => (z.1 : ℂ) :=
    UpperHalfPlane.coe_injective.comp Subtype.val_injective
  let u : {z // z ∉ D} → ℂ := fun z => deriv (fun t => F.1 (c t, z)) 0
  refine ⟨fun z => ?_, Function.extend (fun z : {z // z ∉ D} => (z.1 : ℂ)) u 0, fun z => ?_,
    fun z hz => ?_⟩
  · obtain ⟨s, G, q', -, h⟩ := hder z
    exact (h.self_of_nhds z rfl).differentiableAt
  · exact (hinj.extend_apply u 0 z).symm
  · obtain ⟨s, G, q', h, h'⟩ := hder ⟨z, hz⟩
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [h', eventually_exists_notMem hD hz] with w hw hw'
    obtain ⟨z', hz', rfl⟩ := hw'
    exact (hinj.extend_apply u 0 ⟨z', hz'⟩).trans (hw ⟨z', hz'⟩ rfl).deriv

end UnitaryBundles
