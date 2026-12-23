/-
The value of an arc with curls.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.Curling.ArcLift
import Canon.Lemmas.FurtherTheory.RogerYang.Curling.Termination
import Canon.Lemmas.Links2.Teichmuller.ArcLifts
import Canon.Lemmas.Skein.RogerYang.Classical.ArcPositive
import Canon.Published2.RogerYang.LambdaLength

/-!
# The value of an arc with curls

The value of an arc in general position, with vertical framing, is its lambda length up to sign,
and each curl that can be taken off changes the sign.

## Main result

* `FurtherTheory.RogerYang.IsGeneric.arcBandValue_eq`
-/

open Filter Set Skein Skein.FrameSign Skein.KRel Skein.RogerYang Skein.RogerYang.Classical
open Teichmuller Topology UpperHalfPlane
open scoped Manifold ContDiff MatrixGroups

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {S : Type*} [TopologicalSpace S] {ι : S → Sbar}
  {genus n' n m : ℕ} {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S} {Γ : Subgroup SL(2, ℝ)}
  {K : Fin n ⊕ Fin m → ℝ → Sbar} {β : ℝ × ℝ → Sbar × ℝ}

/-- **The value of an arc in general position**, with vertical framing, is its lambda length with
the sign `-1` for each curl that can be taken off. -/
theorem IsGeneric.arcBandValue_eq (hgen : IsGeneric (range ι)ᶜ K) (hK : IsShadow (range ι)ᶜ K)
    (hS : Surface.IsPuncturedSurface ι genus n') (hΓ : IsSpinGroup ι j N p Γ)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    {x : DecoratedSpace ι} {hpA : IsFiniteAreaUniformization p}
    (hx : FiniteAreaSpace.mk p hpA = x.forget)
    {E : ∀ v, EndModel ι j N p Γ v (x.horocycleLength v : ℝ)} (hE : AreSigned E)
    (hβ : IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β)) {i : Fin m}
    (hβK : ∀ q ∈ bandRect, (β q).1 = K (.inr i) q.1) {r : ℝ}
    (hr : Published2.RogerYang.HasLambdaLength x (K (.inr i)) r) :
    arcBandValue E β = (-1) ^ maxMoves (arcCurl ι) (K (.inr i)) * r := by
  have hι := hS.2.1.isEmbedding
  have hU := hΓ.isUniformization
  have hk : ∀ t ∈ Icc (0 : ℝ) 1, (β (t, 0)).1 = K (.inr i) t := fun t ht =>
    hβK _ (core_mem_bandRect ht)
  obtain ⟨u, hu⟩ := exists_isArcData (E := E) hι hS.2.2.1 hΓ hβ
  obtain ⟨α, v₀, v₁, g₀, g₁, -, -, hα, hp, hg₀, hg₁, hu₀, hu₁, h₀, h₁⟩ :=
    hu.exists_cuspCoordinates hU <|
      (continuous_fst.comp_continuousOn (hβ.isArcParam 0).contMDiffOn.continuousOn).comp
        (continuous_id.prodMk continuous_const).continuousOn fun t ht => core_mem_bandRect ht
  have hpK : ∀ t ∈ Ioo (0 : ℝ) 1, ι (p (α t)) = K (.inr i) t := fun t ht =>
    (hp t ht).trans (hk t (Ioo_subset_Icc_self ht))
  -- the size
  have hnorm : ‖arcBandValue E β‖ = |vecDet (cuspVec g₀ (x.horocycleLength v₀ : ℝ))
      (cuspVec g₁ (x.horocycleLength v₁ : ℝ))| := by
    rw [Skein.RogerYang.Classical.arcBandValue_eq hΓ hι.injective hinj htr hu, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_intCast, ← Int.cast_abs,
      Int.isUnit_iff_abs_eq.1 (Units.isUnit _), Int.cast_one, one_mul]
    rcases hu₀ with e | e <;> rcases hu₁ with e' | e' <;> rw [e, e'] <;>
      simp [vecDet, neg_add_eq_sub, abs_sub_comm]
  replace hr : r = ‖arcBandValue E β‖ := by
    obtain ⟨p', hp', l, q₀, q₁, c₀, c₁, hx', hl, hlk, hc₀, hc₁, hl₀, hl₁, rfl⟩ := hr
    rw [hnorm]
    refine (Published2.ArcLifts.abs_det_eq_of_lifts hS (hx'.trans hx.symm) hl hα
      (fun t ht => hι.injective ((hlk t ht).trans (hpK t ht).symm)) hc₀ hc₁ hg₀ hg₁ hl₀ hl₁ h₀ h₁
      fun v => x.horocycleLength v).trans ?_
    simp [Published2.Penner.cuspVector, cuspVec, mobVec, vecDet, Matrix.det_fin_two]
  -- the sign
  by_cases hA : (g₀⁻¹ * g₁) 1 0 = 0
  · rw [vecDet_cuspVec, hA, mul_zero, abs_zero] at hnorm
    rw [hr, hnorm, norm_eq_zero.1 hnorm, Complex.ofReal_zero, mul_zero]
  · have hcov : IsCoveringMap p := isCoveringMap_of_orbits Γ p hU.2.1 hU.2.2.1 hU.2.2.2
    have hc := hgen.isCrossingArc hK hS.2.1 hcov.isLocalHomeomorph hα hpK h₀ h₁
    obtain ⟨q, rfl, hq, hmax⟩ := exists_longest_arcCuts hι.injective hcov hc hpK
      (hgen.bddAbove_arcCurl hK ι i)
    obtain ⟨s, hs, h⟩ := hE β hβ (fun q hq => (hβK q hq).trans
      (hk q.1 hq.1).symm) _ hα hp g₀ g₁ h₀ h₁ _ (hc.isArcSign_of_longest q hA hmax)
    rw [hr, h, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs, hq]
    simp

end FurtherTheory.RogerYang
