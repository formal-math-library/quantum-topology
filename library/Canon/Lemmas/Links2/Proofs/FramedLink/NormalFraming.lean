/-
Curves with a vector field of the proofs, and the links and framings of the library.
-/
import Canon.Lemmas.Links2.Proofs.FramedLink.Basic
import Canon.Lemmas.Port.Notions.Skein.FramedLink
import Canon.Published2.FramedLinks.NormalFraming
import Canon.Skein.Framing

/-!
# Framed links of the proofs, normal framings and framed subsets

The proofs give a framed link by maps of period one to the tangent bundle, with the curve as the
base point and the framing as the vector (`Canon.IsFramedLinkBand` and its copy
`Port.IsFramedLinkBand`). In a Hausdorff manifold these are the links of the library with an
official normal framing, run through with period `2π`. The union of the curves, `image`, is the
subset that is framed by the annuli around the curves.

## Main statements

* `Published2.Links.FramedLink.isFramedLinkBand_iff`,
  `Published2.Links.FramedLink.portIsFramedLinkBand_iff`
* `Published2.Links.FramedLink.isFramingOf_iff`, `Published2.Links.FramedLink.isFramingOf_iff_port`
-/

open Function
open scoped Manifold ContDiff Real

namespace Published2.Links.FramedLink

open Published2.FramedLinks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A curve run through at `c` times its speed has `c` times its velocity. -/
theorem mfderiv_comp_mul {γ : ℝ → M} (c t : ℝ) (hγ : MDifferentiableAt 𝓘(ℝ) I γ (c * t)) :
    (mfderiv 𝓘(ℝ) I (fun s => γ (c * s)) t (1 : ℝ) : E) =
      c • (mfderiv 𝓘(ℝ) I γ (c * t) (1 : ℝ) : E) := by
  have h : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s => c * s) t (c • ContinuousLinearMap.id ℝ ℝ) :=
    ((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.const_mul c).hasMFDerivAt
  have h2 := (hγ.hasMFDerivAt.comp t h).mfderiv
  refine (congrArg (fun A : ℝ →L[ℝ] E => A 1) h2).trans ?_
  exact map_smul (mfderiv 𝓘(ℝ) I γ (c * t) : ℝ →L[ℝ] E) c 1

/-- Two vectors are independent exactly when they are after the first is multiplied by a nonzero
number. -/
theorem linearIndependent_smul_left_iff {c : ℝ} (hc : c ≠ 0) {x y : E} :
    LinearIndependent ℝ ![c • x, y] ↔ LinearIndependent ℝ ![x, y] := by
  simp only [LinearIndependent.pair_iff]
  refine ⟨fun h s t hst => ?_, fun h s t hst => ?_⟩
  · have := h (s * c⁻¹) t (by rwa [smul_smul, inv_mul_cancel_right₀ hc])
    exact ⟨(mul_eq_zero.1 this.1).resolve_right (inv_ne_zero hc), this.2⟩
  · have := h (s * c) t (by rwa [← smul_smul])
    exact ⟨(mul_eq_zero.1 this.1).resolve_right hc, this.2⟩

/-- Running through a curve at `c` times its speed, with `c` not zero, does not change whether a
vector is independent of the velocity. -/
theorem linearIndependent_comp_mul_iff {γ : ℝ → M} {c : ℝ} (hc : c ≠ 0) (t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ (c * t)) (v : E) :
    LinearIndependent ℝ ![(mfderiv 𝓘(ℝ) I (fun s => γ (c * s)) t (1 : ℝ) : E), v] ↔
      LinearIndependent ℝ ![(mfderiv 𝓘(ℝ) I γ (c * t) (1 : ℝ) : E), v] :=
  (congrArg (fun x : E => LinearIndependent ℝ ![x, v]) (mfderiv_comp_mul c t hγ)).to_iff.trans
    (linearIndependent_smul_left_iff hc)

variable [IsManifold I ∞ M]

/-- In a Hausdorff manifold, maps to the tangent bundle form a framed link in the sense of the
proofs exactly when they are, after the period is changed from `1` to `2π`, an official normal
framing of a link. -/
theorem isFramedLinkBand_iff [T2Space M] {n : ℕ} {u : Fin n → ℝ → TangentBundle I M} :
    Canon.IsFramedLinkBand u ↔
      ∃ K : Knot.Link I M n, IsNormalFraming K fun i t => u i ((2 * π)⁻¹ * t) := by
  have h0 : (2 * π)⁻¹ ≠ 0 := inv_ne_zero Real.two_pi_pos.ne'
  have h1 (s : ℝ) : (2 * π)⁻¹ * (2 * π * s) = s := inv_mul_cancel_left₀ Real.two_pi_pos.ne' s
  have h2 (s : ℝ) : 2 * π * ((2 * π)⁻¹ * s) = s := mul_inv_cancel_left₀ Real.two_pi_pos.ne' s
  constructor
  · intro h
    have hs (i) : ContMDiff 𝓘(ℝ) I.tangent ∞ fun t => u i ((2 * π)⁻¹ * t) :=
      (h.smooth i).comp (contDiff_const.mul contDiff_id).contMDiff
    have hc (i) : ContMDiff 𝓘(ℝ) I ∞ fun t => (u i t).proj :=
      (Bundle.contMDiff_proj _).comp (h.smooth i)
    have hp (i) : Periodic (fun t => u i ((2 * π)⁻¹ * t)) (2 * π) := fun t => by
      simp only [mul_add, inv_mul_cancel₀ Real.two_pi_pos.ne', h.periodic i _]
    have hi (i t) := (linearIndependent_comp_mul_iff h0 t ((hc i).mdifferentiable (by simp) _)
      (u i ((2 * π)⁻¹ * t)).2).2 (h.independent i _)
    exact ⟨{ toFun := fun i t => (u i ((2 * π)⁻¹ * t)).proj
             contMDiff' := fun i => (Bundle.contMDiff_proj _).comp (hs i)
             periodic' := fun i t => congrArg Bundle.TotalSpace.proj (hp i t)
             mfderiv_ne_zero' := fun i t he =>
              (hi i t).ne_zero 0 (congrArg (fun A : ℝ →L[ℝ] E => A 1) he)
             injective' := fun i j s t hst => by
              obtain ⟨hij, k, hk⟩ := h.injective i j _ _ hst
              refine ⟨hij, -k, ?_⟩
              rw [← h2 s, ← h2 t, hk]
              push_cast
              ring },
      fun i => ⟨hp i, hs i, fun _ => rfl, hi i⟩⟩
  · rintro ⟨K, hK⟩
    have hu (i s) : (u i s).proj = K i (2 * π * s) :=
      (congrArg (fun s => (u i s).proj) (h1 s)).symm.trans ((hK i).2.2.1 (2 * π * s))
    have hs (i) : ContMDiff 𝓘(ℝ) I.tangent ∞ (u i) := by
      have := (hK i).2.1.comp (contDiff_const.mul contDiff_id :
        ContDiff ℝ ∞ fun s => 2 * π * s).contMDiff
      simpa only [comp_def, h1] using this
    refine ⟨hs, fun i s => ?_, fun i j s t hst => ?_, fun i t => ?_⟩
    · have := (hK i).1 (2 * π * s)
      simp only [mul_add, inv_mul_cancel₀ Real.two_pi_pos.ne', h1] at this
      exact this
    · rw [hu, hu] at hst
      obtain ⟨hij, k, hk⟩ := K.injective' i j _ _ hst
      refine ⟨hij, -k, ?_⟩
      have : 2 * π * (s - t - k) = 0 := by linear_combination hk
      have := (mul_eq_zero.1 this).resolve_left Real.two_pi_pos.ne'
      push_cast
      linear_combination -this
    · have hK' : K i = fun s => (u i ((2 * π)⁻¹ * s)).proj := funext fun s => ((hK i).2.2.1 s).symm
      have h3 := (hK i).2.2.2 (2 * π * t)
      rw [hK'] at h3
      have hc : ContMDiff 𝓘(ℝ) I ∞ fun t => (u i t).proj := (Bundle.contMDiff_proj _).comp (hs i)
      have h4 := (linearIndependent_comp_mul_iff h0 _ (hc.mdifferentiable (by simp) _) _).1 h3
      exact (congrArg (fun s => LinearIndependent ℝ
        ![(mfderiv 𝓘(ℝ) I (fun t => (u i t).proj) s (1 : ℝ) : E), ((u i s).2 : E)]) (h1 t)).mp h4

/-- The same for the other copy of the notion of the proofs. -/
theorem portIsFramedLinkBand_iff [T2Space M] {n : ℕ} {u : Fin n → ℝ → TangentBundle I M} :
    Port.IsFramedLinkBand u ↔
      ∃ K : Knot.Link I M n, IsNormalFraming K fun i t => u i ((2 * π)⁻¹ * t) :=
  Iff.trans ⟨fun h => ⟨h.smooth, h.periodic, h.injective, h.independent⟩,
    fun h => ⟨h.smooth, h.periodic, h.injective, h.independent⟩⟩ isFramedLinkBand_iff

/-- The two copies of the framed links of the proofs correspond, with the same maps. -/
def portEquiv : Port.FramedLink I M ≃ Canon.FramedLink I M where
  toFun L := ⟨L.numComponents, L.band, L.isFramedLinkBand.smooth, L.isFramedLinkBand.periodic,
    L.isFramedLinkBand.injective, L.isFramedLinkBand.independent⟩
  invFun L := ⟨L.numComponents, L.band, L.isFramedLinkBand.smooth, L.isFramedLinkBand.periodic,
    L.isFramedLinkBand.injective, L.isFramedLinkBand.independent⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- In a Hausdorff manifold, the subsets that are framed by a union of annuli are the unions of the
curves of the framed links that the annuli thicken. -/
theorem isFramingOf_iff [T2Space M] {K : _root_.Skein.FramedLink I M} {S : Set M} :
    K.IsFramingOf S ↔ ∃ L : Canon.FramedLink I M, Thickens K L ∧ L.image = S := by
  constructor
  · rintro ⟨-, -, n, b, hb, hK, rfl⟩
    refine ⟨_root_.Skein.OtherBridge.bandLink hb.isBandGerm, ⟨b, hb, hK, fun _ _ => rfl⟩, ?_⟩
    ext x
    rw [Canon.FramedLink.mem_image]
    rfl
  · rintro ⟨L, ⟨b, hb, hK, hL⟩, rfl⟩
    refine ⟨inferInstance, inferInstance, _, b, hb, hK, ?_⟩
    ext x
    rw [Canon.FramedLink.mem_image]
    simp only [← hL]
    rfl

/-- The same for the other copy of the notion of the proofs. -/
theorem isFramingOf_iff_port [T2Space M] {K : _root_.Skein.FramedLink I M} {S : Set M} :
    K.IsFramingOf S ↔ ∃ L : Port.FramedLink I M, Thickens K (portEquiv L) ∧ L.image = S :=
  isFramingOf_iff.trans portEquiv.symm.exists_congr_left

end Published2.Links.FramedLink
