/-
A system of circles that bound discs on one side of a surface kills the loops that die there.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Bridge.Proofs.Sutured.Moves.Slides.PlaneTransfer
import Canon.Lemmas.FurtherTheory.DiscRims
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.SlideKills
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PointSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.CoreCocycles
import Canon.Lemmas.FurtherProofs.LightFloer.FloerTheory.BorderedSides.Exact
import Canon.Lemmas.FurtherProofs.SmallFacts.Proofs.FlowMovable

/-!
# Systems of discs on one side

On the frontier of a side a system of as many circles as the genus, which bound discs in the closed
side, is joined to the cores of the saddles of a flow by isotopies and handleslides. These keep the
local cocycles with potentials on the circles. So each of these cocycles extends to the side.

## Main results

* `FurtherProofs.FloerNaturality.extendsKilled_of_boundsDiscIn`: the extension.
-/

noncomputable section

open Set Function Filter Metric Topology Canon FloerAnalysis FloerAnalysis.MOV
  FloerTheory.BorderedSides
open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.FloerNaturality

section Moves

variable {X : Type*} [TopologicalSpace X] [T2Space X] [RegularSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℝ, ℂ) ∞ X] {avoid : Set X} {n : ℕ} {γ δ : Fin n → Circle → X} {G : Type*} [Group G]
  {φ : X → X → G}

/-- A local cocycle with potentials on the circles of a system has potentials on those of every
system joined to it. -/
theorem killed_of_systemsJoined (h : SystemsJoined avoid γ δ) (hφ : IsLocalCocycle φ)
    (hk : ∀ i, Killed φ (range (γ i))) : ∀ i, Killed φ (range (δ i)) := by
  induction h with
  | refl => exact hk
  | @tail γ' δ' _ hs ih =>
    intro l
    rcases hs.2.2 with ⟨F, hF, h0, h1, ht⟩ |
      ⟨τ, i, j, -, hl, U, P, hU, hsub, hinj, hP, hd, -, -, hb⟩
    · obtain ⟨m, hm⟩ := h1.symm.subset ⟨l, rfl⟩
      obtain ⟨i, hi⟩ := h0.subset ⟨m, rfl⟩
      have := Killed.of_homotopy hφ (K := fun q : I × Circle => F m (q.1, q.2))
        ((hF m).continuous.comp (by fun_prop))
        (((ht 1 ⟨zero_le_one, le_rfl⟩).1 m).1.isEmbedding) (by
          convert ih i using 1
          exact hi.symm)
      convert this using 1
      exact hm.symm
    · obtain ⟨l, rfl⟩ := τ.surjective l
      by_cases hlj : l = j
      · subst hlj
        refine Sutured.Slides.killed_pants_boundary hφ hU hsub hinj hP.continuousOn
          (fun O hOU hO => Sutured.Slides.isOpen_image_of_injective_mfderiv hU hP hd hOU hO)
          (hb.symm.subset (by simp)) fun A hA hne => ?_
        rcases hb.subset hA with rfl | rfl | rfl
        exacts [ih _, ih _, absurd rfl hne]
      · rw [hl l hlj]
        exact ih l

end Moves

/-- Circles that are a cut system of a diffeomorphic surface are a system. -/
theorem isSystem_of_isCutSystem {S F : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] (d : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F)
    {n : ℕ} {c : Fin n → Circle → S}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    {a : Fin n → SimpleClosedCurve (𝓡 2) F} (ha : IsCutSystem a)
    (hca : ∀ i, d '' range (c i) = (a i).range) : IsSystem ∅ c := by
  obtain ⟨h1, h2⟩ := ha
  refine ⟨hc, fun i j hij => (disjoint_image_iff (f := d) d.injective).1 (by
    rw [hca, hca]
    exact h1 hij), fun i => disjoint_empty _, ?_⟩
  have : (⋃ i, range (c i))ᶜ = d.symm '' (⋃ i, (a i).range)ᶜ := by
    simp only [← hca, ← image_iUnion]
    rw [← image_compl_eq (f := d) d.bijective, image_image]
    simp
  exact this ▸ h2.isPreconnected.image _ d.symm.continuous.continuousOn

section Node

variable {M : Canon.ClosedOrientedManifold 3} {S : Type} [TopologicalSpace S] [CompactSpace S]
  [ConnectedSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ} {e : S → M.carrier}
  {γ : Fin g → Circle → S}

/-- The cores of the saddles of index one bound discs in the closed side below. -/
theorem boundsDiscIn_core {N : SplittingNode M} (B : N.middle.SaddleBands) (q : N.flow.zeros 1)
    {c : Circle → M.carrier} (hc : IsEmbedding c)
    (hcq : range c = (fun p => N.middle.collar (p, 0)) '' (B.core q).range) :
    BoundsDiscIn (closure N.middle.lowSide) c := by
  obtain ⟨D, hD, -, hDi, hDs, hDb⟩ := B.boundsSmoothDiscIn_unstable q
  obtain ⟨F, hF, hFr, -, hFc⟩ := FurtherTheory.exists_embedding_eqOn_circle
    hD.continuous.continuousOn hDi hc.continuous hc.injective (hcq.trans hDs.symm)
  refine ⟨⟨F, hF.continuous⟩, ?_, hFc⟩
  show range F ⊆ _
  rw [hFr, ← closure_ball (0 : ℂ) one_ne_zero]
  exact (image_closure_subset_closure_image hD.continuous).trans
    (closure_mono (hDb.trans inter_subset_left))

/-- **At a node** the local cocycles that die on a system of discs below extend below. -/
theorem extendsKilled_of_boundsDiscIn_lowSide (N : SplittingNode M) (hg : 0 < g)
    (hS : Surface.IsOfType S g 0 0) (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e)
    (hrange : range e = frontier N.middle.lowSide) (hγ : IsSystem ∅ γ)
    (hnull : ∀ i, BoundsDiscIn (closure N.middle.lowSide) (e ∘ γ i)) :
    ExtendsKilled' e (closure N.middle.lowSide) fun i => range (γ i) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  set m := N.middle
  obtain ⟨d, hd⟩ := exists_diffeomorph_level he hrange
  have hcard : g = (N.flow.zeros 1).card := by
    obtain ⟨w₀⟩ : Nonempty S := inferInstance
    have := m.connectedSpace
    have hn := m.isSurfaceOfType.of_homeomorph d.toHomeomorph.symm
    obtain ⟨a⟩ := hS.nonempty_addEquiv_abelianization_of_closed w₀
    obtain ⟨b⟩ := hn.firstHomology w₀
    have := (a.symm.trans b).toIntLinearEquiv.finrank_eq
    simp only [Module.finrank_fin_fun] at this
    omega
  obtain ⟨B⟩ := m.nonempty_saddleBands
  let q : Fin g ≃ N.flow.zeros 1 := (finCongr hcard).trans (N.flow.zeros 1).equivFin.symm
  choose c hc hcq using fun i => Sutured.Slides.exists_circle_of_curve d (B.core (q i))
  have hcs := isSystem_of_isCutSystem d hc (B.isCutSystem_core q q.injective) hcq
  -- a point off the circles
  have hdense : ∀ {δ : Fin g → Circle → S}, IsSystem ∅ δ →
      Dense (⋃ i, range (δ i))ᶜ ∧ IsOpen (⋃ i, range (δ i))ᶜ := fun hδ =>
    ⟨dense_compl_iUnion_range
      (Diag.isCurveFamily_of_isSmoothEmbedding hδ.isSmoothEmbedding hδ.disjoint),
      (isClosed_iUnion_of_finite fun i =>
        (isCompact_range (hδ.isSmoothEmbedding i).isEmbedding.continuous).isClosed).isOpen_compl⟩
  obtain ⟨w₀, hw, hw'⟩ :=
    ((hdense hcs).1.inter_of_isOpen_right (hdense hγ).1 (hdense hγ).2).nonempty
  have hoff : ∀ {δ : Fin g → Circle → S}, IsSystem ∅ δ → w₀ ∈ (⋃ i, range (δ i))ᶜ →
      IsSystem {w₀} δ := fun hδ h => ⟨hδ.isSmoothEmbedding, hδ.disjoint, fun i =>
    disjoint_singleton_right.2 fun h' => h (mem_iUnion.2 ⟨i, h'⟩), hδ.isPreconnected_compl⟩
  have hj := systemsJoined_of_boundsDiscIn_lowSide N hS he hrange (hoff hcs hw) (hoff hγ hw')
    (fun i => boundsDiscIn_core B (q i) (he.isEmbedding.comp (hc i).isEmbedding) (by
      rw [range_comp, ← hcq, image_image]
      exact image_congr fun x _ => (hd x).symm)) hnull
  have hcore := extendsKilled_core B hg q hS d hcs hcq
  rw [show (fun x => m.collar (d x, 0)) = e from funext hd] at hcore
  exact ⟨hcore.1, fun G _ φ hφ hk => hcore.2 G φ hφ
    (killed_of_systemsJoined hj.symm hφ hk)⟩

/-- **At a side** the local cocycles that die on a system of discs in it extend to it. -/
theorem extendsKilled_of_boundsDiscIn {U : Set M.carrier} (hU : IsSide U) (hg : 0 < g)
    (hS : Surface.IsOfType S g 0 0) (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e)
    (hrange : range e = frontier U) (hγ : IsSystem ∅ γ)
    (hnull : ∀ i, BoundsDiscIn (closure U) (e ∘ γ i)) :
    ExtendsKilled' e (closure U) fun i => range (γ i) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  obtain ⟨N, hN⟩ := hU
  obtain ⟨Φ, -, rfl⟩ := FurtherProofs.SmallFacts.exists_diffeomorph_of_isFlowMovable hN
  have hcl : closure (Φ '' N.middle.lowSide) = Φ '' closure N.middle.lowSide :=
    (Φ.toHomeomorph.image_closure _).symm
  have hmaps : MapsTo Φ.symm (closure (Φ '' N.middle.lowSide)) (closure N.middle.lowSide) := by
    rw [hcl]
    rintro _ ⟨y, hy, rfl⟩
    rwa [Φ.symm_apply_apply]
  have h : ExtendsKilled' (Φ ∘ Φ.symm ∘ e) (Φ '' closure N.middle.lowSide) fun i => range (γ i) :=
    (extendsKilled_of_boundsDiscIn_lowSide N hg hS (he.diffeomorph_comp Φ.symm) (by
      rw [range_comp, hrange, show frontier (Φ '' N.middle.lowSide) =
        Φ '' frontier N.middle.lowSide from (Φ.toHomeomorph.image_frontier _).symm, image_image]
      simp) hγ fun i => (hnull i).map Φ.symm.continuous hmaps).comp Φ.toHomeomorph
  rwa [show Φ ∘ Φ.symm ∘ e = e from funext fun x => Φ.apply_symm_apply (e x), ← hcl] at h

end Node

end FurtherProofs.FloerNaturality

end
