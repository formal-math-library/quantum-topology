import Canon.Lemmas.Links3.Proofs.MarkedDiagram.Corners
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Family
import Canon.Published3.Knot.LinkFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth families of links over a surface

`Canon.SurfaceFamily` is a smooth family of links in an interval bundle `p : M → F` over a surface,
with components of period one that lie over interior points of the surface. These are the official
families of links (`Published3.LinkFamily`) over interior points whose curves are closed at all
times, for Hausdorff smooth manifolds `M`. The curves of other official families are closed only
between the times `0` and `1`; when such a family is run so that it rests before the time `0` and
after the time `1`, its curves are closed at all times.

## Main results

* `Published3.Links.SurfaceLinkFamilies.existsUnique_linkFamily`: every family of the proofs is an
  official one.
* `Published3.Links.SurfaceLinkFamilies.exists_surfaceFamily`: every official family over interior
  points of closed curves is one of the proofs.
* `Published3.Links.SurfaceLinkFamilies.exists_surfaceFamily_smoothTransition`: so is every other
  one that rests outside the time interval.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Published3.Links.SurfaceLinkFamilies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]
  {hM : Module.finrank ℝ E' = 3} {o : Canon.ManifoldOrientation J M} {p : M → F}
  {A : Canon.FibreAtlas I J hM o p}

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ M] [T2Space M] in
/-- The velocity of a closed curve vanishes for one period exactly when it does for the other. -/
theorem curveVelocity_eq_zero_iff {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) J ∞ γ) (t : ℝ) :
    Canon.curveVelocity J (fun u => γ (2 * π * u)) t = 0 ↔ mfderiv 𝓘(ℝ) J γ (2 * π * t) = 0 := by
  have h := MarkedDiagram.curveVelocity_comp_angle hγ t
  refine ⟨fun h0 => ContinuousLinearMap.ext_ring ?_, fun h0 => ?_⟩
  · exact (smul_eq_zero.1 (h.symm.trans h0)).resolve_left (by positivity)
  · refine h.trans ?_
    rw [MarkedDiagram.angle, h0]
    exact smul_zero (2 * π)

/-- A family of links of the proofs as an official family. -/
def linkFamily (G : Canon.SurfaceFamily A) : LinkFamily J M G.numComponents where
  toFun τ i s := G.curve i (τ, (2 * π)⁻¹ * s)
  contMDiff' i := by
    have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ fun p : ℝ × ℝ => G.curve i (p.1, (2 * π)⁻¹ * p.2) :=
      (G.contMDiff i).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contMDiff
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h
  exists_link' τ hτ := by
    have hp : 2 * π ≠ 0 := by positivity
    have hc : ∀ i, ContMDiff 𝓘(ℝ) J ∞ fun s => G.curve i (τ, (2 * π)⁻¹ * s) := fun i =>
      (G.contMDiff i).comp (contDiff_const.prodMk (contDiff_const.mul contDiff_id)).contMDiff
    refine ⟨⟨fun i s => G.curve i (τ, (2 * π)⁻¹ * s), hc, fun i s => ?_, fun i s hs => ?_,
      fun i j s t h => ?_⟩, rfl⟩
    · simp only [mul_add, inv_mul_cancel₀ hp, G.periodic]
    · have h := (curveVelocity_eq_zero_iff (hc i) ((2 * π)⁻¹ * s)).2
        (by rwa [mul_inv_cancel_left₀ hp])
      have e : (fun u => G.curve i (τ, (2 * π)⁻¹ * (2 * π * u))) = fun u => G.curve i (τ, u) := by
        simp only [inv_mul_cancel_left₀ hp]
      rw [e] at h
      exact G.immersed τ hτ i _ h
    · obtain ⟨hij, k, hk⟩ := G.injective τ hτ i j _ _ h
      refine ⟨hij, -k, ?_⟩
      field_simp at hk
      push_cast
      linear_combination -hk

/-- **Families of links of the proofs are official families**: each one is a `LinkFamily` with the
same positions, for components of period `2π` in place of one, and the `LinkFamily` is unique. -/
theorem existsUnique_linkFamily (G : Canon.SurfaceFamily A) :
    ∃! L : LinkFamily J M G.numComponents, ∀ τ i s,
      L.toFun τ i (2 * π * s) = G.curve i (τ, s) := by
  have hp : 2 * π ≠ 0 := by positivity
  refine ⟨linkFamily G, fun τ i s => ?_, fun L hL => ?_⟩
  · simp only [linkFamily, inv_mul_cancel_left₀ hp]
  · have h : L.toFun = (linkFamily G).toFun := by
      funext τ i s
      have h1 := hL τ i ((2 * π)⁻¹ * s)
      rwa [mul_inv_cancel_left₀ hp] at h1
    cases L
    cases h
    rfl

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ M] [T2Space M] in
/-- The positions of a family of links are a smooth function on the plane. -/
theorem contMDiff_toFun {n : ℕ} (L : LinkFamily J M n) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ fun q : ℝ × ℝ => L.toFun q.1 i q.2 := by
  have h := L.contMDiff' i
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h

variable {n : ℕ} (L : LinkFamily J M n)
  (hL : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i s, I.IsInteriorPoint (p (L.toFun τ i s)))

omit [T2Space M] in
include hL in
/-- **Official families of links are families of the proofs**, with the same positions, when they
lie over interior points of the surface and their curves are closed at all times. -/
theorem exists_surfaceFamily (hper : ∀ τ i, Function.Periodic (L.toFun τ i) (2 * π)) :
    ∃ (G : Canon.SurfaceFamily A) (e : Fin n ≃ Fin G.numComponents), ∀ τ i s,
      L.toFun τ i (2 * π * s) = G.curve (e i) (τ, s) := by
  have hp : 2 * π ≠ 0 := by positivity
  refine ⟨⟨n, fun i q => L.toFun q.1 i (2 * π * q.2), fun i => ?_, fun i τ t => ?_,
    fun τ hτ i t => hL τ hτ i _, fun τ hτ i j s t h => ?_, fun τ hτ i t h => ?_⟩, Equiv.refl _,
    fun τ i s => rfl⟩
  · exact (contMDiff_toFun L i).comp
      (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contMDiff
  · simp only [mul_add, mul_one]
    exact hper τ i _
  · obtain ⟨K, hK⟩ := L.exists_link' τ hτ
    simp only [← hK] at h
    obtain ⟨hij, k, hk⟩ := K.injective h
    refine ⟨hij, -k, mul_left_cancel₀ hp ?_⟩
    push_cast
    linear_combination -hk
  · obtain ⟨K, hK⟩ := L.exists_link' τ hτ
    have key : ∀ f : Fin n → ℝ → M, ⇑K = f →
        Canon.curveVelocity J (fun u => f i (2 * π * u)) t ≠ 0 := by
      rintro _ rfl h0
      exact K.mfderiv_ne_zero i _ ((curveVelocity_eq_zero_iff (K.contMDiff i) t).1 h0)
    exact key _ hK h

omit [T2Space M] in
include hL in
/-- **Every official family of links over interior points is a family of the proofs** when it is run
so that it rests before the time `0` and after the time `1`. -/
theorem exists_surfaceFamily_smoothTransition :
    ∃ (G : Canon.SurfaceFamily A) (e : Fin n ≃ Fin G.numComponents), ∀ τ i s,
      L.toFun (smoothTransition τ) i (2 * π * s) = G.curve (e i) (τ, s) := by
  have hσ : ∀ τ, smoothTransition τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨smoothTransition.nonneg τ, smoothTransition.le_one τ⟩
  let L' : LinkFamily J M n :=
    { toFun := fun τ => L.toFun (smoothTransition τ)
      contMDiff' := fun i => by
        have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ fun q : ℝ × ℝ => L.toFun (smoothTransition q.1) i q.2 :=
          (contMDiff_toFun L i).comp
            ((smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact h
      exists_link' := fun τ _ => L.exists_link' _ (hσ τ) }
  refine exists_surfaceFamily L' (fun τ _ => hL _ (hσ τ)) fun τ i => ?_
  obtain ⟨K, hK⟩ := L.exists_link' _ (hσ τ)
  change Function.Periodic (L.toFun (smoothTransition τ) i) (2 * π)
  rw [← hK]
  exact K.periodic i

end Published3.Links.SurfaceLinkFamilies
