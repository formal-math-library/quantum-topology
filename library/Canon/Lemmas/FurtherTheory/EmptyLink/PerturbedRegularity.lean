/-
Critical connections of Sobolev class are gauge equivalent to smooth ones.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Perturbation
import Canon.Lemmas.FurtherTheory.EmptyLink.SobolevGauge
import Canon.Lemmas.FurtherTheory.EmptyLink.TwistedGauge

/-!
# Regularity of the critical points of the perturbed Chern-Simons functional

On a closed framed three-manifold let `V` be a gauge equivariant vector field on the connections of
the trivial bundle that preserves the Sobolev classes.  Then every zero of class `L²_k`, `4 ≤ k`, of
the vector field `∗F + V` is gauge equivalent to a smooth one.

* `FurtherTheory.EmptyLink.exists_smooth_of_hasVanishingGradient`: the smooth zero.
-/

open Set MeasureTheory Module Manifold InstantonFloer.Closed
open InstantonFloer (HasVanishingGradient IsSingularGaugeTransform singularConnections)
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherTheory.EmptyLink

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {B₀ B : Form M} {k : ℕ}

/-- **Critical connections of Sobolev class have smooth representatives**: for a vector field `V` on
imaginary forms that preserves the classes `L²_m`, `k ≤ m`, and is equivariant under the gauge
transformations of class `L²_{k+1}`, a zero of `∗F + V` is gauge equivalent to a smooth zero. -/
theorem exists_smooth_of_hasVanishingGradient (hk : 4 ≤ k) (hB₀ : IsConnection B₀)
    {V : Form M → Form M}
    (hVm : ∀ m, k ≤ m → ∀ B : Form M, (∀ a, ∀ᵐ x ∂frameVolume e.toFun, (B a x).re = 0) →
      (∀ a, MemFrameL2Sobolev e.isFrame m (B a)) → ∀ a, MemFrameL2Sobolev e.isFrame m (V B a))
    (hVg : ∀ (B B' : Form M) (g : M → ℍ[ℝ]) (D : Form M),
      (∀ a, ∀ᵐ x ∂frameVolume e.toFun, (B a x).re = 0) →
      (∀ a, MemFrameL2Sobolev e.isFrame k (B a)) → (∀ᵐ x ∂frameVolume e.toFun, ‖g x‖ = 1) →
      (∀ a, IsWeakFrameDeriv e.isFrame a g (D a)) → (∀ a, MemFrameL2Sobolev e.isFrame k (D a)) →
      (∀ a, B' a =ᵐ[frameVolume e.toFun] fun x => (g x)⁻¹ * B a x * g x + (g x)⁻¹ * D a x) →
      ∀ a, V B' a =ᵐ[frameVolume e.toFun] fun x => (g x)⁻¹ * V B a x * g x)
    (hB : B ∈ singularConnections e.isFrame B₀ k) (h0 : HasVanishingGradient e.isFrame V B) :
    ∃ A : Form M, IsConnection A ∧ IsSingularGaugeTransform e.isFrame B₀ k B A ∧
      HasVanishingGradient e.isFrame V A := by
  obtain ⟨hBre, hBk⟩ := hB
  obtain ⟨D, hD, hF⟩ := h0
  have := isOpenPosMeasure_frameVolume e.isFrame
  have hBs : ∀ a, MemFrameL2Sobolev e.isFrame k (B a) := fun a =>
    (((memCovariantL2Sobolev_iff (fun c => (hB₀ c).1) k).1 hBk fun _ => a).add
      (memFrameL2Sobolev_of_contMDiff e.isFrame k (hB₀ a).1)).congr_ae
      (ae_of_all _ fun x => by simp)
  choose b hb hbe using fun a => exists_contMDiff_ae_eq_of_memFrameL2Sobolev
    e.isFrame 1 (memFrameL2Sobolev_mono (by simpa using hk) (hBs a))
  have hb1 : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 (b a) := hb
  have hwd : ∀ {A : Form M}, (∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 (A a)) →
      ∀ a c, IsWeakFrameDeriv e.isFrame a (A c) (e.deriv a (A c)) := fun hA a c =>
    isWeakFrameDeriv_frameDeriv e.isFrame a (hA c)
  have hre : ∀ a x, (b a x).re = 0 := fun a => congrFun
    (((Quaternion.continuous_re.comp (hb1 a).continuous).ae_eq_iff_eq (frameVolume e.toFun)
      continuous_const).1 (by filter_upwards [hBre a, hbe a] with x hx hbx; simpa [← hbx] using hx))
  obtain ⟨g, hg, hg1, hgk, hsm⟩ :=
    exists_gauge (e := e) hk hb1 hre fun a => (hBs a).congr_ae (hbe a)
  have hg1' := hg.of_le (m := 1) (by norm_num)
  have hg0 : ∀ x, g x ≠ 0 := fun x => norm_ne_zero_iff.1 (by simp [hg1 x])
  set A := gaugeTransform e g b
  have hgd : ∀ a, IsWeakFrameDeriv e.isFrame a g (e.deriv a g) := fun a =>
    isWeakFrameDeriv_frameDeriv e.isFrame a hg1'
  have hgdk : ∀ a, MemFrameL2Sobolev e.isFrame k (e.deriv a g) := fun a =>
    hgk.of_isWeakFrameDeriv (hgd a)
  have hAe : ∀ a, A a =ᵐ[frameVolume e.toFun]
      fun x => (g x)⁻¹ * B a x * g x + (g x)⁻¹ * e.deriv a g x := fun a => by
    filter_upwards [hbe a] with x hx
    rw [hx]
    rfl
  have hAre : ∀ a x, (A a x).re = 0 := re_gaugeTransform hg1' hg1 hre
  -- the curvature of the transform is the transform of the curvature
  have hcurv : ∀ i, ∀ᵐ x ∂frameVolume e.toFun, starCurvature e A i x + V A i x = 0 := fun i => by
    have hDe : ∀ a c, D a c =ᵐ[frameVolume e.toFun] e.deriv a (b c) := fun a c =>
      ((hD a c).congr (hbe c) (ae_eq_refl _)).ae_eq (hwd hb1 a c)
    filter_upwards [hF i, hDe (i + 1) (i + 2), hDe (i + 2) (i + 1), ae_all_iff.2 hbe,
      hVg B A g _ hBre hBs (ae_of_all _ hg1) hgd hgdk hAe i] with x hx h1 h2 h3 h4
    simp only [InstantonFloer.starCurvature, h1, h2, h3] at hx
    rw [h4, starCurvature_gaugeTransform_of_ne_zero hg hg0 hb1, ← add_mul, ← mul_add]
    exact (congrArg (fun q => (g x)⁻¹ * q * g x) hx).trans (by simp)
  have hA := hsm fun m hm hAm i =>
    ((hVm m hm A (fun a => ae_of_all _ (hAre a)) hAm i).const_smul (-1)).congr_ae (by
      filter_upwards [hcurv i] with x hx
      rw [neg_one_smul, eq_comm, ← add_eq_zero_iff_eq_neg, hx])
  exact ⟨A, fun a => ⟨hA a, hAre a⟩, (isSingularGaugeTransform_iff fun a => (hB₀ a).1).2
    ⟨g, fun a => e.deriv a g, ae_of_all _ hg1, hgd, hgdk, hAe⟩, _,
    hwd fun a => (hA a).of_le (by simp), hcurv⟩

end FurtherTheory.EmptyLink
