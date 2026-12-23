/-
The analysis on halves of twisted spaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ProductExtension
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TranslationVolume
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.QuietHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Translations

/-!
# The analysis on halves

The hypotheses which the theorems on the equation of anti-self-duality make on a framed
four-manifold hold for halves of twisted spaces.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_structureFunction_le`: bounds for the frame.
* `FurtherProofs.PropertyP.TwistedHalf.exists_isSobolevPiece_univ`: the inequality of Sobolev.
* `FurtherProofs.PropertyP.TwistedHalf.exists_isSlowCutoff`: cut-offs with small derivatives.
* `FurtherProofs.PropertyP.TwistedHalf.hasOuterExtension`: extension from small holes.
-/

open scoped Manifold ContDiff NNReal Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- Exhaustions with a later time. -/
theorem IsExhaustion.sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}
    {e : ι → (x : M) → TangentSpace I x} {τ : M → ℝ} (h : IsExhaustion e τ) (c : ℝ) :
    IsExhaustion e fun x => τ x - c where
  contMDiff := h.contMDiff.sub contMDiff_const
  isCompact_le r := by simpa only [sub_le_iff_le_add] using h.isCompact_le (r + c)
  exists_bound := by
    obtain ⟨B, hB⟩ := h.exists_bound
    refine ⟨B, fun x i => ?_⟩
    rw [h.frameDeriv_comp (ψ := fun t => t - c) (by fun_prop), deriv_sub_const_fun, deriv_id'',
      one_mul]
    exact hB x i

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  (L : TwistedHalf f A c)

theorem endTime_smul (g : Fin 2 → ℤˣ) (x : L.toPiece) : L.endTime (g • x) = L.endTime x := by
  rw [endTime, endTime, L.time_smul, L.isNeckTimeFunction.smul]

/-- The structure functions of the frame are bounded. -/
theorem exists_structureFunction_le :
    ∃ K, ∀ x i j k, |structureFunction L.toPiece.isLocalFrameOn i j k x| ≤ K :=
  L.hasTranslations.exists_structureFunction_le L.toPiece.isLocalFrameOn
    ((L.isExhaustion.sub_const 1).isCompact_le 1)

/-- **Unit functions extend from small holes** at all points of a half if all its components meet an
end. -/
theorem hasOuterExtension [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ N] [T2Space N]
    (hL : ∀ U : Set L.toPiece, IsClopen U → U.Nonempty → ∃ x ∈ U, 1 < L.endTime x)
    (x : L.toPiece) : HasOuterExtension (𝓡 4) pairTwist x := by
  have ht := L.toPiece.isTwist
  by_contra hx
  have hU := (isClopen_hasOuterExtension (I := 𝓡 4) ht).compl
  obtain ⟨z, hz, hz1⟩ := hL _ hU ⟨x, hx⟩
  rcases L.isTimeUnion.pos_or_pos z hz1 with h1 | h1
  · obtain ⟨k, y, hy⟩ := L.exists_toFun_eq z h1
    obtain ⟨j, hj, hj0⟩ := exists_isTube L.toPiece.isLocalFrameOn ht L.isTorusTime k
    have h2 : (L.ends k).toFun '' (Ioi 0 ×ˢ univ) ⊆ {a | HasOuterExtension (𝓡 4) pairTwist a}ᶜ :=
      ((isPreconnected_Ioi.prod isPreconnected_univ).image _
        ((L.ends k).contMDiffOn_toFun.continuousOn.mono fun p hp => hp.1)).subset_isClopen hU
        ⟨z, ⟨(L.time z, y), ⟨h1, trivial⟩, hy⟩, hz⟩
    exact h2 ⟨(2, 0), ⟨two_pos (α := ℝ), trivial⟩, hj0.symm⟩ (hj.hasOuterExtension ht)
  · obtain ⟨y, hy⟩ := L.isProductEnd.exists_eq h1
    have hray : ∀ {s t : ℝ} {y : N}, 0 < s → 0 < t →
        ¬HasOuterExtension (𝓡 4) pairTwist (L.neck (s, y)) →
          ¬HasOuterExtension (𝓡 4) pairTwist (L.neck (t, y)) := fun {s t y} hs ht h2 => by
      have h3 : IsPreconnected ((fun t => L.neck (t, y)) '' Ioi 0) := isPreconnected_Ioi.image _
        (L.neck.continuousOn.comp (by fun_prop) fun t (ht : 0 < t) =>
          L.isProductEnd.mem_source (p := (t, y)) ht)
      exact h3.subset_isClopen hU ⟨_, ⟨s, hs, rfl⟩, h2⟩ ⟨t, ht, rfl⟩
    have h2 : {y | ¬HasOuterExtension (𝓡 4) pairTwist (L.neck (1, y))} ∈ 𝓝 y :=
      ContinuousAt.comp (f := fun y => ((1 : ℝ), y)) (L.neck.continuousAt
        (L.isProductEnd.mem_source (p := (1, y)) one_pos)) (by fun_prop)
        (hU.2.mem_nhds (hray h1 one_pos (by rwa [hy])))
    obtain ⟨j, hj, t, ht0, y', hy', hj0⟩ := L.isProductEnd.exists_isTube L.continuous_neckTime ht h2
    exact hray one_pos ht0 hy' (hj0 ▸ hj.hasOuterExtension ht)

variable [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]

/-- The inequality of Sobolev. -/
theorem exists_isSobolevPiece_univ :
    ∃ C : ℝ≥0, IsSobolevPiece (𝓡 4) L.toPiece.frame univ C :=
  L.hasTranslations.exists_isSobolevPiece_univ L.toPiece.isLocalFrameOn (by simp)
    (L.isExhaustion.sub_const 1)

/-- Cut-offs with small derivatives. -/
theorem exists_isSlowCutoff :
    ∃ χ : ℕ → L.toPiece → ℝ, IsSlowCutoff L.toPiece.frame (Fin 2 → ℤˣ) χ :=
  L.hasTranslations.exists_isSlowCutoff L.toPiece.isLocalFrameOn (L.isExhaustion.sub_const 1)
    fun g x => by rw [L.endTime_smul]

end TwistedHalf

end FurtherProofs.PropertyP
