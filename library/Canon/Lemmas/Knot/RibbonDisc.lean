/-
A criterion for ribbon discs by one parametrization of the interior.
-/
import Canon.Knot.SliceKnot
import Canon.Lemmas.Analysis.SecondDerivative
import Canon.Lemmas.Knot.SliceChart
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# Ribbon discs from a parametrization of the interior

A slice disc is checked to be a ribbon disc on a single parametrization of its interior, on which
the radial function is an increasing or decreasing function of a Morse function.

## Main statements

* `Knot.IsSlice.IsSurface.subset_closedBall`: a slice surface lies in the closed ball.
* `Knot.IsSlice.IsSurface.norm_lt_one_of_immersion`: an immersion of an open subset of the plane
  in a slice surface misses the sphere.
* `Knot.IsSlice.IsSurface.exists_deriv_norm_ne_zero`: at the boundary the radial function has no
  critical point.
* `Knot.hessian_injective_scalar_comp`: non-degeneracy under a change of values with non-zero
  derivative.
* `Knot.exists_local_leftInverse`: an immersion of the plane has a smooth local left inverse.
* `Knot.radial_nondegenerate_of_param`, `Knot.not_isLocalMaxOn_of_param`: the criteria for the
  two conditions on the radial function, stated without the definition of ribbon discs.
-/

open scoped Manifold ContDiff Topology
open Metric Set

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {S : Set (EuclideanSpace ℝ (Fin 4))} {g : ℕ}

/-- A slice surface lies in the closed unit ball. -/
theorem IsSlice.IsSurface.subset_closedBall (h : IsSlice.IsSurface K S g) :
    S ⊆ closedBall 0 1 := by
  intro p hp
  obtain ⟨φ, hps, -, -, hB, hS⟩ := h.1 p hp
  have h1 : φ p ∈ φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := hS ▸ mem_image_of_mem φ ⟨hps, hp⟩
  have h2 : φ p ∈ φ '' (φ.source ∩ closedBall 0 1) := hB.symm ▸ ⟨h1.1, h1.2.1⟩
  obtain ⟨x, ⟨hxs, hx⟩, hxp⟩ := h2
  rwa [← φ.injOn hxs hps hxp]

/-- An immersion of an open subset of the plane in a slice surface has its values in the open
ball: near a point of the sphere the surface is a half-plane, and the first coordinate would have
a minimum there. -/
theorem IsSlice.IsSurface.norm_lt_one_of_immersion (h : IsSlice.IsSurface K S g)
    {V : Set (ℝ × ℝ)} {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)} (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f V) (hmaps : MapsTo f V S) {q : ℝ × ℝ} (hq : q ∈ V)
    (hinj : Function.Injective (fderiv ℝ f q)) : ‖f q‖ < 1 := by
  have hle : ‖f q‖ ≤ 1 := mem_closedBall_zero_iff.1 (h.subset_closedBall (hmaps hq))
  refine hle.lt_of_ne fun h1 => ?_
  obtain ⟨φ, hps, hφ, hφ', hB, hS⟩ := h.1 (f q) (hmaps hq)
  have hfd : DifferentiableAt ℝ f q :=
    (hf.contDiffAt (hV.mem_nhds hq)).differentiableAt (by simp)
  have hφd : DifferentiableAt ℝ φ (f q) :=
    (hφ.contDiffAt (φ.open_source.mem_nhds hps)).differentiableAt (by simp)
  -- near `q` the composite lies in the half-plane
  have hev : ∀ᶠ r in 𝓝 q, 0 ≤ φ (f r) 0 ∧ φ (f r) 2 = 0 ∧ φ (f r) 3 = 0 := by
    filter_upwards [hV.mem_nhds hq,
      hfd.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hps)] with r hr hrs
    have hm : φ (f r) ∈ φ '' (φ.source ∩ S) := mem_image_of_mem φ ⟨hrs, hmaps hr⟩
    rw [hS] at hm
    exact hm.2
  have h0 : φ (f q) 0 = 0 := chart_apply_zero_eq_zero_of_mem_sphere hps
    (mem_sphere_zero_iff_norm.2 h1) hB
  set C := fun r => φ (f r) with hC
  have hCd : HasFDerivAt C ((fderiv ℝ φ (f q)).comp (fderiv ℝ f q)) q :=
    hφd.hasFDerivAt.comp q hfd.hasFDerivAt
  set L := (fderiv ℝ φ (f q)).comp (fderiv ℝ f q) with hL
  have hzero : ∀ i : Fin 4, (∀ᶠ r in 𝓝 q, C q i ≤ C r i) → ∀ v, L v i = 0 := by
    intro i hi v
    have hd : HasFDerivAt (fun r => C r i) ((EuclideanSpace.proj i).comp L) q :=
      HasFDerivAt.comp (g := fun x : EuclideanSpace ℝ (Fin 4) => x i) q
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt (x := C q)) hCd
    have hmin : IsLocalMin (fun r => C r i) q := hi
    have := hmin.hasFDerivAt_eq_zero hd
    exact congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A v) this
  have e0 := hzero 0 (hev.mono fun r hr => by rw [show C q 0 = 0 from h0]; exact hr.1)
  have e2 := hzero 2 (hev.mono fun r hr => by
    rw [show C q 2 = 0 from hev.self_of_nhds.2.1, show C r 2 = 0 from hr.2.1])
  have e3 := hzero 3 (hev.mono fun r hr => by
    rw [show C q 3 = 0 from hev.self_of_nhds.2.2, show C r 3 = 0 from hr.2.2])
  -- the derivative of the chart is injective
  have hφinj : Function.Injective (fderiv ℝ φ (f q)) := by
    have hψd : DifferentiableAt ℝ φ.symm (φ (f q)) :=
      (hφ'.contDiffAt (φ.open_target.mem_nhds (φ.map_source hps))).differentiableAt (by simp)
    have hid : (fun x => φ.symm (φ x)) =ᶠ[𝓝 (f q)] id := by
      filter_upwards [φ.open_source.mem_nhds hps] with x hx
      exact φ.left_inv hx
    have := hid.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_id, fderiv_fun_comp _ hψd hφd] at this
    intro u v huv
    have hu := congrArg (fun A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => A u) this
    have hv := congrArg (fun A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => A v) this
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
    rw [← hu, ← hv, huv]
  have hLinj : Function.Injective L := hφinj.comp hinj
  -- two vectors with images on one line
  set u : ℝ × ℝ := (1, 0)
  set v : ℝ × ℝ := (0, 1)
  have hcomb : L (L v 1 • u - L u 1 • v) = 0 := by
    ext i
    fin_cases i <;>
      simp [map_sub, map_smul, e0 u, e0 v, e2 u, e2 v, e3 u, e3 v] <;> ring
  have hz := hLinj (hcomb.trans (map_zero L).symm)
  have hu1 : L u 1 = 0 := by
    have := congrArg Prod.snd hz
    simpa [u, v] using this
  have hLu : L u = 0 := by
    ext i
    fin_cases i <;> simp [e0 u, e2 u, e3 u, hu1]
  have := hLinj (hLu.trans (map_zero L).symm)
  simp [u] at this

/-- **The radial function has no critical point at the boundary.**  At a point of a slice surface
on the sphere some curve in the surface leaves the sphere with a non-zero rate of change of the
distance from the centre. -/
theorem IsSlice.IsSurface.exists_deriv_norm_ne_zero (h : IsSlice.IsSurface K S g)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ S) (hp1 : ‖p‖ = 1) :
    ∃ c : ℝ → EuclideanSpace ℝ (Fin 4), c 0 = p ∧ (∀ᶠ t in 𝓝[≥] (0 : ℝ), c t ∈ S) ∧
      DifferentiableAt ℝ c 0 ∧ deriv (fun t => ‖c t‖) 0 ≠ 0 := by
  obtain ⟨φ, hps, hφ, hφ', hB, hS⟩ := h.1 p hp
  have hpt : φ p ∈ φ.target := φ.map_source hps
  have hm : φ p ∈ φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} :=
    hS ▸ mem_image_of_mem φ ⟨hps, hp⟩
  have h0 : φ p 0 = 0 := chart_apply_zero_eq_zero_of_mem_sphere hps
    (mem_sphere_zero_iff_norm.2 hp1) hB
  set e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  set ℓ : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => φ p + t • e
  have hℓ : HasDerivAt ℓ e 0 := by
    simpa [ℓ] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (φ p)
  have hℓ0 : ℓ 0 = φ p := by simp [ℓ]
  have hψd : DifferentiableAt ℝ φ.symm (φ p) :=
    (hφ'.contDiffAt (φ.open_target.mem_nhds hpt)).differentiableAt (by simp)
  set c : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => φ.symm (ℓ t) with hcdef
  have hc0 : c 0 = p := by simp [c, hℓ0, φ.left_inv hps]
  have hcd : HasDerivAt c (fderiv ℝ φ.symm (φ p) e) 0 := by
    have := hψd.hasFDerivAt
    rw [← hℓ0] at this
    have := this.comp_hasDerivAt (0 : ℝ) hℓ
    rwa [hℓ0] at this
  have htgt : ∀ᶠ t in 𝓝 (0 : ℝ), ℓ t ∈ φ.target :=
    hℓ.continuousAt.preimage_mem_nhds (by rw [hℓ0]; exact φ.open_target.mem_nhds hpt)
  refine ⟨c, hc0, ?_, hcd.differentiableAt, ?_⟩
  · filter_upwards [nhdsWithin_le_nhds htgt, self_mem_nhdsWithin] with t ht ht0
    have ht' : ℓ t ∈ φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
      refine ⟨ht, ?_, ?_, ?_⟩ <;> simp [ℓ, e, h0, hm.2.2.1, hm.2.2.2]
      exact ht0
    rw [← hS] at ht'
    obtain ⟨x, ⟨hxs, hxS⟩, hxe⟩ := ht'
    show φ.symm (ℓ t) ∈ S
    rw [← hxe, φ.left_inv hxs]
    exact hxS
  · intro hz
    -- the velocity of the curve would be tangent to the sphere
    have hne : p ≠ 0 := by
      rintro rfl
      simp at hp1
    set w := fderiv ℝ φ.symm (φ p) e with hw
    have hinner : inner ℝ p w = 0 := by
      have h2 := hcd.norm_sq
      have h3 : HasDerivAt (fun t => ‖c t‖ ^ 2) ((2 : ℕ) * ‖c 0‖ ^ 1 * deriv (fun t => ‖c t‖) 0) 0 :=
        (hcd.differentiableAt.norm ℝ (by rw [hc0]; exact hne)).hasDerivAt.pow 2
      rw [hz, mul_zero] at h3
      have := h2.unique h3
      rw [hc0] at this
      linarith
    have h1 := fderiv_chart_apply_zero_eq_zero_of_inner_eq_zero hps (mem_sphere_zero_iff_norm.2 hp1)
      ((hφ.contDiffAt (φ.open_source.mem_nhds hps)).differentiableAt (by simp)) hB hinner
    have hid : (fun y => φ (φ.symm y)) =ᶠ[𝓝 (φ p)] id := by
      filter_upwards [φ.open_target.mem_nhds hpt] with y hy
      exact φ.right_inv hy
    have h2 := hid.fderiv_eq (𝕜 := ℝ)
    have hφd : DifferentiableAt ℝ φ (φ.symm (φ p)) := by
      rw [φ.left_inv hps]
      exact (hφ.contDiffAt (φ.open_source.mem_nhds hps)).differentiableAt (by simp)
    rw [fderiv_id, fderiv_fun_comp _ hφd hψd, φ.left_inv hps] at h2
    have h3 := congrArg
      (fun A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => A e 0) h2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h3
    rw [← hw, h1] at h3
    simp [e] at h3

/-- At a critical point of `f`, a change of values with non-zero derivative keeps the second
derivative non-degenerate, and the point critical. -/
theorem hessian_injective_scalar_comp {f : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ} {z : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f z) (hψ : ContDiffAt ℝ 2 ψ (f z)) (hψ0 : deriv ψ (f z) ≠ 0)
    (hnd : fderiv ℝ f z = 0 → Function.Injective (fderiv ℝ (fderiv ℝ f) z))
    (hcrit : fderiv ℝ (ψ ∘ f) z = 0) :
    Function.Injective (fderiv ℝ (fderiv ℝ (ψ ∘ f)) z) := by
  have hfd : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hψd : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ ψ (f y) :=
    hf.continuousAt.eventually
      ((hψ.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num))
  have heq : fderiv ℝ (ψ ∘ f) =ᶠ[𝓝 z] fun y => deriv ψ (f y) • fderiv ℝ f y := by
    filter_upwards [hfd, hψd] with y h1 h2
    exact (h2.hasDerivAt.comp_hasFDerivAt y h1.hasFDerivAt).fderiv
  have h0 : fderiv ℝ f z = 0 := by
    have := heq.self_of_nhds
    rw [hcrit] at this
    exact (smul_eq_zero.1 this.symm).resolve_left hψ0
  have hc : DifferentiableAt ℝ (fun y => deriv ψ (f y)) z :=
    ((hψ.derivWithin (m := 1) (by norm_num)).comp z (hf.of_le (by norm_num))).differentiableAt
      (by norm_num)
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  rw [heq.fderiv_eq, (hc.hasFDerivAt.fun_smul hD).fderiv, h0]
  intro u v huv
  apply hnd h0
  simpa [hψ0] using huv

/-- An immersion of the plane has a smooth left inverse near each point. -/
theorem exists_local_leftInverse {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) {z : ℝ × ℝ} (hz : z ∈ U)
    (hinj : Function.Injective (fderiv ℝ G z)) :
    ∃ (L : EuclideanSpace ℝ (Fin 4) → ℝ × ℝ) (N : Set (ℝ × ℝ)), N ∈ 𝓝 z ∧ N ⊆ U ∧
      ContDiffAt ℝ ∞ L (G z) ∧ ∀ z' ∈ N, L (G z') = z' := by
  obtain ⟨T, hT⟩ := LinearMap.exists_leftInverse_of_injective
    ((fderiv ℝ G z : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
      ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
    (LinearMap.ker_eq_bot.2 hinj)
  set T' : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × ℝ := LinearMap.toContinuousLinearMap T
  have hA : HasFDerivAt (fun z => T' (G z))
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ) z := by
    refine (T'.hasFDerivAt.comp z
      ((hG.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun u => congrArg (fun A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ => A u) hT
  obtain ⟨Γ, hzΓ, hΓU, hΓeq, -, hΓ'⟩ :=
    Manifold.exists_openPartialHomeomorph_contDiffOn hU hz (T'.contDiff.comp_contDiffOn hG) hA
  refine ⟨fun x => Γ.symm (T' x), Γ.source, Γ.open_source.mem_nhds hzΓ, hΓU, ?_, ?_⟩
  · have hmem : T' (G z) ∈ Γ.target := by
      rw [← show Γ z = T' (G z) from hΓeq z]
      exact Γ.map_source hzΓ
    exact (hΓ'.contDiffAt (Γ.open_target.mem_nhds hmem)).comp (G z) T'.contDiff.contDiffAt
  · intro z' hz'
    show Γ.symm (T' (G z')) = z'
    rw [← show Γ z' = T' (G z') from hΓeq z']
    exact Γ.left_inv hz'

/-- **The criterion for non-degeneracy.**  The critical points of the radial function on a slice
disc are non-degenerate if the interior is embedded by an immersion `G` of an open subset `U` of
the plane, the radial function along `G` is `ψ ∘ F` with `ψ' ≠ 0` at the values of `F`, and the
critical points of `F` are non-degenerate. -/
theorem radial_nondegenerate_of_param (hS : IsSlice.IsSurface K S 0)
    {U : Set (ℝ × ℝ)} {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (himm : ∀ z ∈ U, Function.Injective (fderiv ℝ G z))
    (hsurj : S ∩ ball 0 1 ⊆ G '' U) (hemb : ∀ z ∈ U, ∀ N ∈ 𝓝 z, G '' N ∈ 𝓝[S] (G z))
    {F : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ} (hF : ∀ z ∈ U, ContDiffAt ℝ 2 F z)
    (hψ : ∀ z ∈ U, ContDiffAt ℝ 2 ψ (F z)) (hψ' : ∀ z ∈ U, deriv ψ (F z) ≠ 0)
    (hnorm : ∀ z ∈ U, ‖G z‖ = ψ (F z))
    (hnd : ∀ z ∈ U, fderiv ℝ F z = 0 → Function.Injective (fderiv ℝ (fderiv ℝ F) z))
    (V : Set (ℝ × ℝ)) (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)) :
    IsOpen V → ContDiffOn ℝ ∞ φ V → MapsTo φ V S → ∀ q ∈ V,
      Function.Injective (fderiv ℝ φ q) → fderiv ℝ (fun r => ‖φ r‖) q = 0 →
        Function.Injective (fderiv ℝ (fderiv ℝ fun r => ‖φ r‖) q) := by
  intro hV hφ hφS q hq hinj hcrit
  have hlt := hS.norm_lt_one_of_immersion hV hφ hφS hq hinj
  obtain ⟨z, hz, hzq⟩ := hsurj ⟨hφS hq, mem_ball_zero_iff.2 hlt⟩
  obtain ⟨L, N, hN, hNU, hL, hLG⟩ := exists_local_leftInverse hU hG hz (himm z hz)
  have hφat : ContDiffAt ℝ ∞ φ q := hφ.contDiffAt (hV.mem_nhds hq)
  set w : ℝ × ℝ → ℝ × ℝ := fun r => L (φ r) with hw
  have hwq : w q = z := by
    rw [hw]
    show L (φ q) = z
    rw [← hzq, hLG z (mem_of_mem_nhds hN)]
  have hwc : ContDiffAt ℝ ∞ w q := by
    refine ContDiffAt.comp q ?_ hφat
    rwa [← hzq]
  have hev : ∀ᶠ r in 𝓝 q, G (w r) = φ r ∧ w r ∈ U := by
    have ht : Filter.Tendsto φ (𝓝 q) (𝓝[S] (φ q)) :=
      tendsto_nhdsWithin_iff.2 ⟨hφat.continuousAt, Filter.eventually_of_mem (hV.mem_nhds hq) hφS⟩
    filter_upwards [ht.eventually (hzq ▸ hemb z hz N hN)] with r hr
    obtain ⟨z', hz', hr'⟩ := hr
    have : w r = z' := by
      show L (φ r) = z'
      rw [← hr', hLG z' hz']
    exact ⟨by rw [this, hr'], this ▸ hNU hz'⟩
  -- the derivative of the change of parameters
  have hwinj : Function.Injective (fderiv ℝ w q) := by
    have he : (fun r => G (w r)) =ᶠ[𝓝 q] φ := hev.mono fun r hr => hr.1
    have hd := he.fderiv_eq (𝕜 := ℝ)
    have hGd : DifferentiableAt ℝ G (w q) := by
      rw [hwq]
      exact (hG.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    rw [fderiv_fun_comp _ hGd (hwc.differentiableAt (by simp))] at hd
    rw [← hd, ContinuousLinearMap.coe_comp] at hinj
    exact hinj.of_comp
  have hsurjw : Function.Surjective (fderiv ℝ w q) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ w q).toLinearMap)).1 hwinj
  have heq : (fun r => ‖φ r‖) =ᶠ[𝓝 q] ((ψ ∘ F) ∘ w) := by
    filter_upwards [hev] with r hr
    rw [← hr.1, hnorm _ hr.2]
    rfl
  have hg2 : ContDiffAt ℝ 2 (ψ ∘ F) (w q) := by
    rw [hwq]
    exact (hψ z hz).comp z (hF z hz)
  have hw2 : ContDiffAt ℝ 2 w q := hwc.of_le (WithTop.coe_le_coe.2 le_top)
  have hcrit' : fderiv ℝ (ψ ∘ F) (w q) = 0 := by
    rw [heq.fderiv_eq, fderiv_comp q (hg2.differentiableAt (by norm_num))
      (hw2.differentiableAt (by norm_num))] at hcrit
    refine ContinuousLinearMap.ext fun u => ?_
    obtain ⟨u', rfl⟩ := hsurjw u
    exact congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A u') hcrit
  have hH := hessian_injective_scalar_comp (hF z hz) (hψ z hz) (hψ' z hz) (hnd z hz)
    (hwq ▸ hcrit')
  rw [heq.fderiv.fderiv_eq]
  intro a b hab
  apply hwinj
  apply hH
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨v', rfl⟩ := hsurjw v
  have := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A v') hab
  simp only [SecondDerivative.fderiv_fderiv_comp hw2 hg2 hcrit', hwq] at this
  exact this

/-- **The criterion for maxima.**  The radial function has no local maximum on a surface inside
the open ball if it has none along a map `G` that covers this part of the surface. -/
theorem not_isLocalMaxOn_of_param
    {U : Set (ℝ × ℝ)} {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hmaps : MapsTo G U S) (hsurj : S ∩ ball 0 1 ⊆ G '' U)
    (hmax : ∀ z ∈ U, ¬ IsLocalMax (fun r => ‖G r‖) z) :
    ∀ p ∈ S, ‖p‖ < 1 → ¬ IsLocalMaxOn (fun x => ‖x‖) S p := by
  intro p hp hlt hloc
  obtain ⟨z, hz, rfl⟩ := hsurj ⟨hp, mem_ball_zero_iff.2 hlt⟩
  refine hmax z hz ?_
  have ht : Filter.Tendsto G (𝓝 z) (𝓝[S] (G z)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hG.contDiffAt (hU.mem_nhds hz)).continuousAt,
      Filter.eventually_of_mem (hU.mem_nhds hz) hmaps⟩
  exact ht.eventually hloc


end Knot
