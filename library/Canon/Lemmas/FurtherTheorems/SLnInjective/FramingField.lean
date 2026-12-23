/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.FramingTurn

/-!
# Turning the framing of a web towards a field

The framing of a web is moved along straight lines towards a field of tangent vectors.  The web is
deformed if the framing never becomes tangent to the web.

## Main results

* `FurtherTheorems.SLnInjective.exists_deformation_turnFraming`: the deformation.
-/

open Set Filter Topology Bundle Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {Y : ∀ p : S × ℝ, TangentSpace (I.prod 𝓘(ℝ, ℝ)) p}

/-- On the set `s` of times the framing of `F` and the field `Y` are on one side of the velocity
wherever the fraction `η` is not zero: no vector between them is tangent to the curve. -/
def IsTurnable (η : S × ℝ → ℝ) (Y : ∀ p : S × ℝ, TangentSpace (I.prod 𝓘(ℝ, ℝ)) p)
    (F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, η (F t).proj ≠ 0 → ∀ r ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![curveVelocity F s t, (1 - r) • (F t).2 + r • Y (F t).proj]

omit [FiniteDimensional ℝ E] in
/-- A framed curve stays one when its framing is turned. -/
theorem isFramedCurve_turnFraming {η : S × ℝ → ℝ} {V₀ : Set (S × ℝ)} (hV₀ : IsOpen V₀)
    (hY : ContinuousOn (fun p => TotalSpace.mk' (E × ℝ) p (Y p)) V₀) (hη : Continuous η)
    (hη1 : ∀ p, η p ∈ Icc (0 : ℝ) 1) (hsupp : tsupport η ⊆ V₀)
    {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set ℝ} (hF : IsFramedCurve F s)
    (h : IsTurnable η Y F s) : IsFramedCurve (fun t => turnFraming η Y (F t)) s := by
  refine ⟨hF.1, ?_, fun t ht => ?_⟩
  · simpa only [one_mul] using
      continuousOn_turnFraming (r := fun _ => (1 : ℝ)) hV₀ hY hη hsupp continuous_const hF.2.1
  by_cases h0 : η (F t).proj = 0
  · show LinearIndependent ℝ ![curveVelocity F s t, (turnFraming η Y (F t)).2]
    rw [turnFraming_of_eq_zero h0]
    exact hF.2.2 t ht
  · exact h t ht h0 _ (hη1 _)

omit [FiniteDimensional ℝ E] in
/-- A web stays a web when its framing is turned. -/
theorem isWebParam_turnFraming (h : IsWebParam n c e) {η : S × ℝ → ℝ} {V₀ : Set (S × ℝ)}
    (hV₀ : IsOpen V₀) (hY : ContinuousOn (fun p => TotalSpace.mk' (E × ℝ) p (Y p)) V₀)
    (hη : Continuous η) (hη1 : ∀ p, η p ∈ Icc (0 : ℝ) 1) (hsupp : tsupport η ⊆ V₀)
    (hends : ∀ x, η (endFrame e x).proj = 0) (hc : ∀ i, IsTurnable η Y (c i) univ)
    (he : ∀ j, IsTurnable η Y (e j) (Icc 0 1)) :
    IsWebParam n (fun i t => turnFraming η Y (c i t)) fun j t => turnFraming η Y (e j t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hef : ∀ x, endFrame (fun j t => turnFraming η Y (e j t)) x = endFrame e x :=
    fun x => turnFraming_of_eq_zero (hends x)
  have hfrm : ∀ x, @Eq (E × ℝ) (endFraming (fun j t => turnFraming η Y (e j t)) x)
      (endFraming e x) := fun x =>
    congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ)) (hef x)
  refine ⟨fun i => ⟨isFramedCurve_turnFraming hV₀ hY hη hη1 hsupp (h1 i).1 (hc i),
      fun t => by simp only [(h1 i).2.1 t], (h1 i).2.2⟩,
    fun j => ⟨isFramedCurve_turnFraming hV₀ hY hη hη1 hsupp (h2 j).1 (he j), (h2 j).2⟩,
    h3, h4, h5, fun x hx => ?_, h7, fun x hx => ?_⟩
  · rw [hfrm]
    exact h6 x hx
  · obtain ⟨k1, k2⟩ := h8 x hx
    refine ⟨k1, fun y hy => ?_⟩
    obtain ⟨m1, m2, m3⟩ := k2 y hy
    refine ⟨m1, by rw [hef, hef]; exact m2, ?_⟩
    rw [hfrm]
    exact m3

omit [FiniteDimensional ℝ E] in
/-- **Turning the framing towards a field deforms the web**, if the framing never becomes
tangent. -/
theorem exists_deformation_turnFraming {W : FramedWeb I S n}
    {s : Fin nE → Bool → Fin n} (h : IsWebParam n c e) (hfr : W.frames = webFrames c e)
    (hvx : W.vertices = webVertices e) (hst : W.states = webStates e s) {η : S × ℝ → ℝ}
    {V₀ : Set (S × ℝ)} (hV₀ : IsOpen V₀)
    (hY : ContinuousOn (fun p => TotalSpace.mk' (E × ℝ) p (Y p)) V₀)
    (hη : Continuous η) (hη1 : ∀ p, η p ∈ Icc (0 : ℝ) 1) (hsupp : tsupport η ⊆ V₀)
    (hends : ∀ x, η (endFrame e x).proj = 0) (hc : ∀ i, IsTurnable η Y (c i) univ)
    (he : ∀ j, IsTurnable η Y (e j) (Icc 0 1)) :
    ∃ W' : FramedWeb I S n,
      W'.frames = webFrames (fun i t => turnFraming η Y (c i t))
        (fun j t => turnFraming η Y (e j t)) ∧
      W'.vertices = W.vertices ∧ W'.states = W.states ∧ W.Deformation W' := by
  have hturn : ∀ {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set ℝ} (u : ℝ),
      IsTurnable η Y F s → IsTurnable (fun p => u * η p) Y F s := fun u h t ht h0 =>
    h t ht (right_ne_zero_of_mul h0)
  have hparam : ∀ u ∈ Icc (0 : ℝ) 1,
      IsWebParam n (fun i t => turnFraming (fun p => u * η p) Y (c i t))
        (fun j t => turnFraming (fun p => u * η p) Y (e j t)) := fun u hu =>
    isWebParam_turnFraming h hV₀ hY (continuous_const.mul hη)
      (fun p => ⟨mul_nonneg hu.1 (hη1 p).1, mul_le_one₀ hu.2 (hη1 p).1 (hη1 p).2⟩)
      (tsupport_mul_subset_right.trans hsupp)
      (fun x => by rw [hends, mul_zero]) (fun i => hturn u (hc i)) fun j => hturn u (he j)
  have hv : webVertices (fun j t => turnFraming η Y (e j t)) = W.vertices := hvx.symm
  have hs : webStates (fun j t => turnFraming η Y (e j t)) s = W.states := hst.symm
  refine ⟨⟨_, W.vertices, W.states, nC, nE, _, _, s,
      isWebParam_turnFraming h hV₀ hY hη hη1 hsupp hends hc he, rfl, hv.symm, hs.symm⟩,
    rfl, rfl, rfl, nC, nE, fun u i t => turnFraming (fun p => u * η p) Y (c i t),
    fun u j t => turnFraming (fun p => u * η p) Y (e j t), s,
    fun i => ⟨(contMDiffOn_univ.1 (h.1 i).1.1).comp contDiff_snd.contMDiff, ?_⟩,
    fun j => ⟨?_, continuousOn_turnFraming hV₀ hY hη hsupp continuous_fst
      ((h.2.1 j).1.2.1.comp continuous_snd.continuousOn fun q hq => hq.2)⟩,
    hparam, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_univ.1 (continuousOn_turnFraming hV₀ hY hη hsupp continuous_fst
      ((h.1 i).1.2.1.comp continuous_snd.continuousOn fun q _ => trivial))
  · exact (h.2.1 j).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
  all_goals
    simp only [zero_mul, one_mul, turnFraming_of_eq_zero, hfr, hvx, hst]
  all_goals rfl

end FurtherTheorems.SLnInjective
