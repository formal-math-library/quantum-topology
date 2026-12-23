/-
Framed surfaces and framed links with rescaled framing fields.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Manifold.FieldAlongMap

/-!
# Rescaled framings

A framing field of a surface or of a link, multiplied by a smooth function without zeros, is a
framing field again.

## Main definitions

* `Lasagna.Surface.rescale`: the surface with the multiplied field.
* `Lasagna.OrientedFramedLink.rescale`: the link with the multiplied field.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- A tangent vector multiplied by the value of a function at its base point. -/
def rescaleVector (φ : W → ℝ) (v : TangentBundle I W) : TangentBundle I W :=
  ⟨v.proj, φ v.proj • v.snd⟩

/-- A multiple of a vector is a given vector only if the vector is the inverse multiple of it. -/
theorem eq_of_rescaleVector_eq {φ : W → ℝ} {v : TangentBundle I W} {x : W} {w : TangentSpace I x}
    (h0 : φ x ≠ 0) (h : rescaleVector φ v = ⟨x, w⟩) : v = ⟨x, (φ x)⁻¹ • w⟩ := by
  obtain ⟨y, v⟩ := v
  obtain rfl : y = x := congrArg Bundle.TotalSpace.proj h
  rw [← eq_of_heq (Bundle.TotalSpace.mk.inj h).2, inv_smul_smul₀ h0]

variable [IsManifold I ∞ W]

/-- A smooth field along a map, multiplied by a smooth function, is smooth. -/
theorem contMDiff_rescaleVector_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {S : Type*}
    [TopologicalSpace S] [ChartedSpace H' S] {φ : W → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    {ν : S → TangentBundle I W} (hν : ContMDiff J I.tangent ∞ ν) :
    ContMDiff J I.tangent ∞ fun s => rescaleVector φ (ν s) := fun s =>
  Manifold.contMDiffAt_smul_along (f := fun s => (ν s).proj) (v := fun s => (ν s).snd)
    (hφ.contMDiffAt.comp s ((Bundle.contMDiff_proj (TangentSpace I)).contMDiffAt.comp s (hν s)))
    (hν s)

/-- The surface `S` with its framing field multiplied by the function `φ`. -/
def Surface.rescale [T2Space W] (S : Surface I W) {φ : W → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (h0 : ∀ x, φ x ≠ 0) : Surface I W where
  carrier := S.carrier
  boundary := S.boundary
  frames := S.frames
  normal := rescaleVector φ '' S.normal
  exists_parametrization' := by
    obtain ⟨T, i₁, i₂, i₃, i₄, i₅, oT, ι, ν, hι, hinj, himm, hν, hproj, hnt, hc, hb, hf, hn⟩ :=
      S.exists_parametrization'
    refine ⟨T, i₁, i₂, i₃, i₄, i₅, oT, ι, _, hι, hinj, himm, contMDiff_rescaleVector_comp hφ hν,
      hproj, fun s w h => ?_, hc, hb, hf, by rw [hn, ← Set.range_comp]; rfl⟩
    exact hnt s ((φ (ι s))⁻¹ • w) (by rw [map_smul]; exact eq_of_rescaleVector_eq (h0 _) h)

/-- The link `K` with its framing field multiplied by the function `φ`. -/
def OrientedFramedLink.rescale (K : OrientedFramedLink I W) {φ : W → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (h0 : ∀ x, φ x ≠ 0) : OrientedFramedLink I W where
  tangents := K.tangents
  framing := rescaleVector φ '' K.framing
  exists_parametrization' := by
    obtain ⟨n, L, ν, hν, hper, hproj, hnt, ht, hf⟩ := K.exists_parametrization'
    refine ⟨n, L, fun i t => rescaleVector φ (ν i t),
      fun i => contMDiff_rescaleVector_comp hφ (hν i),
      fun i t => congrArg (rescaleVector φ) (hper i t), hproj, fun i t c h => ?_, ht, ?_⟩
    · exact hnt i t ((φ (L i t))⁻¹ * c) (by rw [mul_smul]; exact eq_of_rescaleVector_eq (h0 _) h)
    · rw [hf]
      refine Set.ext fun v => ⟨?_, ?_⟩
      · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
        exact ⟨i, t, rfl⟩
      · rintro ⟨i, t, rfl⟩
        exact ⟨_, ⟨i, t, rfl⟩, rfl⟩

end Lasagna

end
