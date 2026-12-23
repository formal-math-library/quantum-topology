/-
A knot cobordism whose height has no critical point has genus zero.
-/
import Canon.Lemmas.Bordism.RegularLevelsCircles
import Canon.Lemmas.Knot.Cobordism.ChartOrientation
import Canon.Lemmas.Knot.Cobordism.SurfaceBordism
import Canon.Lemmas.Knot.SphereCobordismOffPoint
import Canon.Lemmas.Manifold.Morse
import Canon.Lemmas.Surface.BordismModel

/-!
# Cobordisms without critical points

The signed count of the critical points of a Morse height on a connected bordism from the circle
to the circle of genus `g` is `-2 g`.  So a knot cobordism of genus `g` on which the height has
no critical point has `g = 0`.

## Main results

* `Knot.LinkCobordism.genus_eq_zero_of_forall_fderiv_ne_zero`: the statement for link cobordisms
  of knots of `ℝ³`.
* `Knot.SphereCobordism.genus_eq_zero_of_forall_fderiv_ne_zero`: the statement for knot cobordisms
  in the sphere.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Knot

variable {k₀ k₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A critical point of the height on a bordism immersed in the surface of a link cobordism gives
a critical point of the height in a parametrization of the cobordism. -/
theorem LinkCobordism.exists_fderiv_eq_zero (S : LinkCobordism k₀ k₁)
    {M N : BordismB.ClosedOrientedManifold 1}
    {W : BordismB M N} {f : W.carrier → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) ∞ f) (hfS : ∀ x, f x ∈ S.carrier)
    {x : W.carrier}
    (hinj : Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) f x))
    (hx : Manifold.IsCriticalPoint (𝓡∂ 2) (fun y => (f y).2) x) :
    ∃ V φ, IsPositiveChart S.carrier S.coframe V φ ∧
      ∃ q ∈ V, fderiv ℝ (fun r => (φ r).2) q = 0 := by
  obtain ⟨V, χ, hχ, r, hr, hrx⟩ := S.exists_chart' _ (hfS x)
  obtain ⟨P, hP⟩ := (fderiv ℝ χ r).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (hχ.injective_fderiv hr))
  obtain ⟨Pc, hPc⟩ : ∃ Pc : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ × ℝ,
      Pc = LinearMap.toContinuousLinearMap P := ⟨_, rfl⟩
  have hcomp : Pc.comp (fderiv ℝ χ r) = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    ContinuousLinearMap.ext fun v => by rw [hPc]; exact LinearMap.congr_fun hP v
  have hd : HasFDerivAt (Pc ∘ χ)
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)) r := by
    have h1 := Pc.hasFDerivAt.comp r (hχ.differentiableAt hr).hasFDerivAt
    rwa [hcomp] at h1
  obtain ⟨e, hre, heV, hee, -, hesymm⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn
    hχ.isOpen hr (Pc.contDiff.comp_contDiffOn hχ.contDiffOn) hd
  obtain ⟨U, hU, hUeq⟩ := hχ.exists_isOpen_image heV e.open_source
  have hxU : f x ∈ U := by
    have h1 : χ r ∈ χ '' e.source := ⟨r, hre, rfl⟩
    rw [hUeq, hrx] at h1
    exact h1.2
  have hw : ∀ y, f y ∈ U → e.symm (Pc (f y)) ∈ e.source ∧ χ (e.symm (Pc (f y))) = f y := by
    intro y hy
    obtain ⟨v, hv, hvy⟩ : f y ∈ χ '' e.source := by
      rw [hUeq]
      exact ⟨hfS y, hy⟩
    have hev : e v = Pc (f y) := by rw [hee, Function.comp_apply, hvy]
    rw [← hev, e.left_inv hv]
    exact ⟨hv, hvy⟩
  obtain ⟨hws, hwx⟩ := hw x hxU
  have hwd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (fun y => e.symm (Pc (f y))) x := by
    have h1 : ContDiffAt ℝ ∞ (fun z => e.symm (Pc z)) (f x) := by
      refine (hesymm.contDiffAt (e.open_target.mem_nhds ?_)).comp _ Pc.contDiff.contDiffAt
      have := e.map_source hws
      rwa [hee, Function.comp_apply, hwx] at this
    exact (h1.contMDiffAt.comp x (hf x)).mdifferentiableAt (by simp)
  have heq : f =ᶠ[𝓝 x] χ ∘ fun y => e.symm (Pc (f y)) := by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)] with y hy
    exact (hw y hy).2.symm
  have hχd : DifferentiableAt ℝ χ (e.symm (Pc (f x))) := hχ.differentiableAt (heV hws)
  have hwinj : Function.Injective
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (fun y => e.symm (Pc (f y))) x) := by
    intro u v huv
    apply hinj
    rw [heq.mfderiv_eq, mfderiv_comp x hχd.mdifferentiableAt hwd]
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) χ _) huv
  have hsurj : Function.Surjective
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (fun y => e.symm (Pc (f y))) x) :=
    ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (fun y => e.symm (Pc (f y))) x).toLinearMap
      |>.injective_iff_surjective_of_finrank_eq_finrank (show Module.finrank ℝ
        (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ (ℝ × ℝ) by simp)).1 hwinj
  refine ⟨V, χ, hχ, _, heV hws, ?_⟩
  refine (Manifold.isCriticalPoint_comp_iff (g := fun r => (χ r).2) hwd hsurj hχd.snd).1 ?_
  have h2 : (fun y => (f y).2) =ᶠ[𝓝 x] (fun r => (χ r).2) ∘ fun y => e.symm (Pc (f y)) :=
    heq.fun_comp Prod.snd
  exact ⟨hx.1.congr_of_eventuallyEq h2.symm, h2.mfderiv_eq.symm.trans hx.2⟩

/-- A link cobordism of knots of genus `g` on which the height has no critical point has
`g = 0`. -/
theorem LinkCobordism.genus_eq_zero_of_forall_fderiv_ne_zero (S : LinkCobordism k₀ k₁) {g : ℕ}
    (hg : Surface.IsOfType S.surface g 2 0)
    (hS : ∀ V φ, IsPositiveChart S.carrier S.coframe V φ → ∀ q ∈ V,
      fderiv ℝ (fun r => (φ r).2) q ≠ 0) : g = 0 := by
  obtain ⟨W, e, δ, hδ, hW, -, -, hmorse⟩ := S.exists_bordism hg
  have hMo := hmorse fun V φ hφ q hq h => absurd h (hS V φ hφ q hq)
  have hno : ∀ x, x ∉ BordismB.criticalSet W
      (fun y => (e y : EuclideanSpace ℝ (Fin 3) × ℝ).2) := fun x hx => by
    obtain ⟨V, φ, hφ, q, hq, h⟩ :=
      S.exists_fderiv_eq_zero hW.contMDiff (fun y => (e y).2.1) (hW.injective_mfderiv x) hx
    exact hS V φ hφ q hq h
  have hconn : ConnectedSpace W.carrier := (hg.of_homeomorph e.symm).connectedSpace
  obtain ⟨x₀⟩ := hconn.toNonempty
  obtain ⟨n, t, z, η, -, -, -, -, -, -, -, -, hsum, -⟩ :=
    hMo.exists_regular_levels_of_circles (fun a ha => absurd ha (hno a)) x₀ one_pos
  rw [Finset.sum_eq_zero fun i _ => if_neg (hno _)] at hsum
  have := (BordismB.isOfType_carrier_of_connectedSpace W (ConnectedComponents.mk x₀)).genus_unique
    (hg.of_homeomorph e.symm)
  omega

/-- **A cobordism without critical points has genus zero.**  A knot cobordism of genus `g` in
whose positive parametrizations the height has no critical point has `g = 0`. -/
theorem SphereCobordism.genus_eq_zero_of_forall_fderiv_ne_zero
    {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (C : SphereCobordism K K') {g : ℕ} (hC : C.HasGenus g)
    (h : ∀ V φ, IsPositiveChart C.carrier C.coframe V φ → ∀ q ∈ V,
      fderiv ℝ (fun r => (φ r).2) q ≠ 0) : g = 0 := by
  obtain ⟨k, k', S, -, -, ⟨eS⟩, -, hno, -⟩ := C.exists_linkCobordism
  exact S.genus_eq_zero_of_forall_fderiv_ne_zero
    ((show Surface.IsOfType C.surface g 2 0 from hC).of_homeomorph eS.symm) (hno h)

end Knot
