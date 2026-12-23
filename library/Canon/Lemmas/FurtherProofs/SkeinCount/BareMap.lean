/-
Bare maps that are close to a given one.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.BareMap
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicRestrict
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicUpTo
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Bare maps that are close to a given one

## Main results

* `SkeinCount.BareMap.exists_tube`: a neighbourhood of the graph of a bare map contains a tube.
* `SkeinCount.BareMap.eventually_isCloseOff`: bare maps that tend to `u` are close to it at last.
* `SkeinCount.BareMap.pure_le_approach`: isomorphic bare maps tend to each other.
-/

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount.BareMap

/-- A neighbourhood of the graph of a bare map contains a tube. -/
theorem exists_tube {X : Type} [NormedAddCommGroup X] {L : Set X} (u : BareMap L)
    {U : Set (u.carrier × X)} (hU : IsOpen U) (hu : ∀ p, (p, u.toFun p) ∈ U) :
    ∃ ε > 0, ∀ p x, ‖x - u.toFun p‖ < ε → (p, x) ∈ U := by
  have h : ∀ᶠ d in 𝓝 (0 : X), ∀ p ∈ (univ : Set u.carrier), (p, u.toFun p + d) ∈ U := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun p _ => ?_
    have hc : Continuous fun q : X × u.carrier => (q.2, u.toFun q.2 + q.1) :=
      continuous_snd.prodMk ((u.continuous_toFun.comp continuous_snd).add continuous_fst)
    exact hc.continuousAt.eventually (hU.mem_nhds (by simpa using hu p))
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ε, hε, fun p x hx => ?_⟩
  have := h (y := x - u.toFun p) (by simpa using hx) p trivial
  simpa using this

/-- Convergence need only be checked off smaller sets. -/
theorem IsCloseOff.mono {X : Type} [TopologicalSpace X] {L : Set X} {u v : BareMap L}
    {W W' : Set u.carrier} {U : Set (u.carrier × X)} {δ : ℝ} {ψ : u.carrier → v.carrier}
    (h : IsCloseOff W' U δ ψ) (hW : W' ⊆ W) : IsCloseOff W U δ ψ := by
  obtain ⟨⟨O, hO, he, hh⟩, h1, h2⟩ := h
  refine ⟨⟨O, (compl_subset_compl.2 hW).trans hO, he, hh⟩, fun p hp => h1 p fun hp' => hp (hW hp'),
    fun q hq => ?_⟩
  by_cases hq' : q ∈ ψ '' W'ᶜ
  · obtain ⟨p, hp, rfl⟩ := hq'
    exact ⟨p, by_contra fun hp' => hq ⟨p, hp', rfl⟩, h1 p hp⟩
  · obtain ⟨p, hp, hpU⟩ := h2 q hq'
    exact ⟨p, hW hp, hpU⟩

/-- Bare maps that tend to `u` are at last as close to it as wished. -/
theorem eventually_isCloseOff {X : Type} [TopologicalSpace X] {L : Set X} {u : BareMap L}
    {P : Finset u.carrier} {W : Set u.carrier} (hW : IsOpen W) (hPW : ↑P ⊆ W)
    {U : Set (u.carrier × X)} (hU : IsOpen U) (hu : ∀ p, (p, u.toFun p) ∈ U) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q in u.approach P, IsCloseOff W U δ q.2 :=
  le_principal_iff.1 <| (iInf₂_le W ⟨hW, hPW⟩).trans <| (iInf₂_le U ⟨hU, hu⟩).trans (iInf₂_le δ hδ)

/-- Isomorphic bare maps tend to each other off every finite set. -/
theorem pure_le_approach {X : Type} [TopologicalSpace X] {L : Set X} {u v : BareMap L}
    {e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier} (he : BorderedRiemannSurface.IsBiholomorphism e)
    (h : v.toFun ∘ e = u.toFun) (P : Finset u.carrier) :
    pure (⟨v, e⟩ : Σ v : BareMap L, u.carrier → v.carrier) ≤ u.approach P := by
  simp only [approach, le_iInf_iff, le_principal_iff, mem_pure]
  rintro W ⟨-, -⟩ U ⟨-, hU⟩ δ hδ
  have hg : ∀ p, (p, v.toFun (e p)) ∈ U := fun p => by
    rw [show v.toFun (e p) = u.toFun p from congrFun h p]
    exact hU p
  refine ⟨⟨⊤, fun _ _ => trivial, ?_,
    isHolomorphicUpTo_of_isHolomorphic (isHolomorphic_comp_coe he.1 _) hδ.le⟩, fun p _ => hg p,
    fun q hq => ⟨e.symm q, by_contra fun hW => hq ⟨_, hW, e.apply_symm_apply q⟩, ?_⟩⟩
  · exact e.toHomeomorph.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  · have := hg (e.symm q)
    rwa [e.apply_symm_apply] at this

/-- The bare map has no isolated point in its domain. -/
theorem neBot_punctured {X : Type} [TopologicalSpace X] {L : Set X} (u : BareMap L)
    (p : u.carrier) : (𝓝[≠] p).NeBot := by
  rw [neBot_iff, Ne, ← isOpen_singleton_iff_punctured_nhds]
  intro h
  obtain ⟨q, hq, hne⟩ := u.isBare p
  have := IsClopen.connectedComponent_subset ⟨isClosed_singleton, h⟩ (mem_singleton p) hq
  exact hne (congrArg u.toFun (mem_singleton_iff.1 this))

end SkeinCount.BareMap
