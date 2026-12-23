/-
The disks across the strands of a link.
-/
import Canon.InstantonFloer.Meridian
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.StrandChart
import Canon.Lemmas.Skein.BallSign

/-!
# The disks across the strands of a link

In a chart of space in which a link is the second axis, the plane across the axis carries a meridian
disk of the link.

## Main results

* `FurtherProofs.SingularCube.IsStrandChart.exists_meridianDisk`: the disk across the axis.
* `FurtherProofs.SingularCube.carrier_arcLink`: the points of the link of a meridian disk.
-/

open Filter Metric Set SingularInstanton Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

/-- The plane across the second axis, as a linear map. -/
private def across : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => !₂[w.im, 0, w.re]
      map_add' := fun w w' => by ext i; fin_cases i <;> simp
      map_smul' := fun c w => by ext i; fin_cases i <;> simp }

private theorem across_apply (w : ℂ) : across w = !₂[w.im, 0, w.re] := rfl

private theorem injective_across : Function.Injective across := by
  intro w w' h
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simp only [across_apply] at h0 h2
  exact Complex.ext (by simpa using h2) (by simpa using h0)

variable {n m : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A curve along the axis of a chart is not tangent to the plane across the axis. -/
private theorem fderiv_across_ne (hψ : IsStrandChart K ψ) {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    {c' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hc : HasDerivAt c c' t) (hc' : c' ≠ 0)
    (ht : c t = ψ 0) (hK : ∀ᶠ s in 𝓝 t, c s ∈ K.carrier) (w : ℂ) :
    fderiv ℝ ψ 0 (across w) ≠ c' := by
  intro hw
  have hs := hψ.isOrientedBall.contDiff
  let A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ ψ 0 : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (hψ.isOrientedBall.injective_fderiv 0)).toContinuousLinearEquiv
  have hA : HasStrictFDerivAt ψ (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) 0 :=
    hs.contDiffAt.hasStrictFDerivAt (by simp)
  have hg := hA.to_localInverse
  have hr := hA.eventually_right_inverse
  rw [← ht] at hg hr
  have hd : HasDerivAt (fun s => hA.localInverse ψ A 0 (c s)) (across w) t := by
    have h1 := hg.hasFDerivAt.comp_hasDerivAt t hc
    have h2 : A.symm c' = across w := by
      rw [← hw]
      exact A.symm_apply_apply (across w)
    rw [← h2]
    exact h1
  have haxis : ∀ᶠ s in 𝓝 t, hA.localInverse ψ A 0 (c s) 0 = 0 ∧
      hA.localInverse ψ A 0 (c s) 2 = 0 := by
    filter_upwards [hc.continuousAt.eventually hr, hK] with s h1 h2
    rw [← hψ.mem_iff, h1]
    exact h2
  have h0 : across w 0 = 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (haxis.mono fun s h => h.1))
  have h2 : across w 2 = 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (haxis.mono fun s h => h.2))
  have hw0 : across w = 0 := by
    ext i
    fin_cases i
    · exact h0
    · rfl
    · exact h2
  rw [hw0, map_zero] at hw
  exact hc' hw.symm

/-- The inverse stereographic projection is an immersion. -/
private theorem eq_of_mfderiv_stereoInv_eq {x y a b u : EuclideanSpace ℝ (Fin 3)} (h : x = y)
    (ha : mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv x a = u)
    (hb : mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv y b = u) : a = b := by
  subst h
  exact Knot.mfderiv_stereoInv_injective x (ha.trans hb.symm)

/-- A map of the plane that embeds the unit disk across a link gives a meridian disk. -/
private theorem exists_meridianDisk_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {L : Knot.Link (𝓡 3) M m} {i : Fin m} {t : ℝ}
    {f : ℂ → M} (hf : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ f)
    (hf' : ∀ w, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f w)) (hinj : Function.Injective f)
    (h0 : f 0 = L i t) (hL : ∀ w : ℂ, ‖w‖ ≤ 1 → ∀ j s, f w = L j s → w = 0)
    (hne : ∀ (w : ℂ) (u : EuclideanSpace ℝ (Fin 3)), mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f 0 w = u →
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ) ≠ u) :
    ∃ (v : _) (D : MeridianDisk L i t v), ∀ w, D w = f w :=
  ⟨mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f 0 (1 : ℂ),
    ⟨f, hf, fun w _ => hf' w, hinj.injOn, h0, hL, fun w h => hne w _ rfl h.symm, rfl⟩, fun _ => rfl⟩

/-- The disk across the axis of a chart is a meridian disk, also of a link that is the axis near the
centre only. -/
theorem IsStrandChart.exists_meridianDisk (hψ : IsStrandChart K ψ)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : ∀ᶠ x in 𝓝 (ψ 0), x ∈ L.carrier ↔ x ∈ K.carrier)
    (h0 : ∀ w : ℂ, ‖w‖ ≤ 1 → crossDisk ψ w ∈ L.carrier → w = 0) {i : Fin m} {t : ℝ}
    (hi : L i t = ψ 0) : ∃ (v : _) (D : MeridianDisk L.toSphere i t v), ∀ w,
      D w = Knot.stereoInv (crossDisk ψ w) := by
  have hs := hψ.isOrientedBall.contDiff
  have hσ (x) : MDifferentiableAt (𝓡 3) (𝓡 3) Knot.stereoInv x :=
    Knot.contMDiff_stereoInv.mdifferentiableAt (by simp)
  have hD (w) : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => Knot.stereoInv (crossDisk ψ w)) w =
      (mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (crossDisk ψ w)).comp
        ((fderiv ℝ ψ (across w)).comp across) :=
    Knot.Link.mfderiv_comp_map_of_hasFDerivAt (hσ _)
      ((hs.differentiable (by simp) _).hasFDerivAt.comp w across.hasFDerivAt)
  have hzero : crossDisk ψ 0 = L i t := (congrArg ψ (map_zero across)).trans hi.symm
  refine exists_meridianDisk_eq
    (Knot.contMDiff_stereoInv.comp (hs.comp across.contDiff).contMDiff) (fun w => ?_)
    (Knot.stereoInv_injective.comp (hψ.injective.comp injective_across))
    (congrArg Knot.stereoInv hzero) (fun w hw j s h =>
      h0 w hw (mem_iUnion.2 ⟨j, s, (Knot.stereoInv_injective h).symm⟩)) fun w u hu h => ?_
  · rw [hD]
    exact (Knot.mfderiv_stereoInv_injective _).comp
      ((hψ.isOrientedBall.injective_fderiv _).comp injective_across)
  · have hLd : ContDiff ℝ ∞ (L i) := contMDiff_iff_contDiff.1 (L.contMDiff i)
    have hc : HasDerivAt (L i) (deriv (L i) t) t := (hLd.differentiable (by simp) t).hasDerivAt
    have hc0 : deriv (L i) t ≠ 0 := by
      have := L.mfderiv_ne_zero i t
      rw [mfderiv_eq_fderiv] at this
      exact fun h => this (ContinuousLinearMap.ext_ring h)
    refine fderiv_across_ne hψ hc hc0 hi ?_ w ?_
    · have := hc.continuousAt
      rw [ContinuousAt, hi] at this
      filter_upwards [this.eventually hL] with s hs
      exact hs.1 (mem_iUnion.2 ⟨i, s, rfl⟩)
    · rw [hD, map_zero across] at hu
      exact eq_of_mfderiv_stereoInv_eq hzero hu
        ((Knot.Link.mfderiv_comp_curve_apply_one (hσ (L i t)) hc).symm.trans h)

/-- The points of the link of a meridian disk. -/
theorem carrier_arcLink {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {n : ℕ} {K : Knot.Link (𝓡 3) M n} {i : Fin n} {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)}
    (D : MeridianDisk K i t v) :
    D.arcLink.link.carrier = K.carrier ∪ D '' sphere 0 1 := by
  ext x
  simp only [Knot.Link.carrier, mem_iUnion, mem_union, Fin.exists_fin_succ', D.arcLink_link_last,
    D.arcLink_link_castSucc]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨_, by simp, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w.arg, congrArg D ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I w
    rw [mem_sphere_zero_iff_norm.1 hw, Complex.ofReal_one, one_mul] at this
    exact this

end FurtherProofs.SingularCube
