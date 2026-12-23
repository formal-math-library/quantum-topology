/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Goldman.LiouvilleMeasure
import Canon.Lemmas.Gauge.FlatHolonomy.Continuity
import Canon.Lemmas.Gauge.FlatHolonomy.Holonomy

/-!
# The holonomy map of the moduli space of flat connections

The conjugacy class of the holonomy is a continuous function on the moduli space of flat
connections of a manifold, injective if the manifold is connected.

## Main result

* `FlatConnection.GaugeModuli.exists_continuous_holonomy`
-/

open MulOpposite Set PrincipalBundle Topology
open CharacterVariety (HomConj)
open scoped Manifold ContDiff

universe w

noncomputable section

namespace FlatConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.NoCorners]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- On the flat connections of one bundle the conjugacy class of the holonomy is continuous for the
smooth topology. -/
theorem FlatBundle.continuous_of_hasHolonomy (P : PrincipalBundle.{w} G M)
    [ChartedSpace (ModelProd HM H) P.E] [IsManifold (IM.prod I) ∞ P.E]
    (hP : P.IsSmooth IM I (IM.prod I)) (x : M)
    {f : P.flatConnections I (IM.prod I) hP → HomConj (FundamentalGroup.Concat M x) G}
    (hf : ∀ Θ φ, FlatBundle.HasHolonomy ⟨P, hP, Θ.1, Θ.2⟩ x φ → f Θ = HomConj.mk φ) :
    Continuous[.induced (fun Θ p =>
        .ofSubsingleton ℝ (TangentSpace (IM.prod I) p) E (0 : Fin 1) (Θ.1 p))
        (Manifold.smoothFormTopology (IM.prod I) P.E E 1),
      Goldman.homConjTopology (FundamentalGroup.Concat M x) G] f := by
  have hsurj : ∀ x, ∃ p, P.proj p = x := fun x => by
    obtain ⟨e, hx, -⟩ := P.exists_trivialization x
    exact ⟨e.toOpenPartialHomeomorph.symm (x, 1), e.proj_symm_apply' hx⟩
  choose q hq using hsurj
  have hloc := fun Θ : P.flatConnections I (IM.prod I) hP =>
    FlatBundle.exists_isHorizontalSection ⟨P, hP, Θ.1, Θ.2⟩ hq
  choose τ hτ using fun Θ : P.flatConnections I (IM.prod I) hP =>
    exists_isFlatTransport Θ.2.1 hq (hloc Θ)
  have hfτ : f = HomConj.mk ∘ fun Θ => (τ Θ).loopHom x := funext fun Θ =>
    hf Θ _ ((FlatBundle.hasHolonomy_iff_homConj_eq (X := ⟨P, hP, Θ.1, Θ.2⟩) hq (hτ Θ)).2 rfl)
  rw [hfτ]
  let _ := Goldman.homTopology (FundamentalGroup.Concat M x) G
  let _ := Goldman.homConjTopology (FundamentalGroup.Concat M x) G
  let _ : TopologicalSpace (P.flatConnections I (IM.prod I) hP) := .induced (fun Θ p =>
      .ofSubsingleton ℝ (TangentSpace (IM.prod I) p) E (0 : Fin 1) (Θ.1 p))
      (Manifold.smoothFormTopology (IM.prod I) P.E E 1)
  refine continuous_coinduced_rng.comp (continuous_induced_rng.2 (continuous_pi fun z => ?_))
  obtain ⟨δ, hδ, hδz⟩ := Manifold.exists_contMDiffOn_loop_homotopic (I := IM) z.unop
  obtain rfl : FundamentalGroup.Concat.mk δ = z := congrArg op hδz
  refine continuous_iff_continuousAt.2 fun Θ₀ W hW => ?_
  have h := (hτ Θ₀).eventually_mem Θ₀.2.1 hq (hloc Θ₀) δ hδ hW
  have h1 := (@Continuous.tendsto _ _ _ (Manifold.smoothFormTopology (IM.prod I) P.E E 1) _
    continuous_induced_dom Θ₀).eventually h
  exact h1.mono fun Θ hΘ => hΘ Θ.1 rfl Θ.2.1 (hloc Θ) (τ Θ) (hτ Θ)

/-- **The holonomy map.**  The class of the holonomy at `x` is a continuous function on the moduli
space, and over a connected manifold it is injective. -/
theorem GaugeModuli.exists_continuous_holonomy (x : M) :
    ∃ f : GaugeModuli.{w} IM I G M → HomConj (FundamentalGroup.Concat M x) G,
      Continuous[_, Goldman.homConjTopology (FundamentalGroup.Concat M x) G] f ∧
      (∀ A φ, A.HasHolonomy x φ ↔ f A = HomConj.mk φ) ∧
      (ConnectedSpace M → Function.Injective f) := by
  choose φ hφ using fun X : FlatBundle.{w} IM I G M => X.exists_hasHolonomy x
  let f : GaugeModuli.{w} IM I G M → HomConj (FundamentalGroup.Concat M x) G :=
    Quot.lift (fun X => HomConj.mk (φ X)) fun X Y h =>
      (hφ Y).iff_homConj_eq.1 (h.hasHolonomy_iff.1 (hφ X))
  have hf : ∀ (X : FlatBundle.{w} IM I G M) (ψ : FundamentalGroup.Concat M x →* G),
      X.HasHolonomy x ψ ↔ f (Quot.mk _ X) = HomConj.mk ψ := fun X ψ =>
    (hφ X).iff_homConj_eq.trans eq_comm
  refine ⟨f, ?_, fun A ψ => ⟨?_, fun h => ?_⟩, fun _ A B h => ?_⟩
  · refine continuous_iSup_dom.2 fun P => continuous_iSup_dom.2 fun _ =>
      continuous_iSup_dom.2 fun _ => continuous_iSup_dom.2 fun hP => continuous_coinduced_dom.2 ?_
    exact FlatBundle.continuous_of_hasHolonomy P hP x fun Θ ψ h => (hf _ _).1 h
  · rintro ⟨X, rfl, hX⟩
    exact (hf X ψ).1 hX
  · obtain ⟨X, rfl⟩ := Quot.exists_rep A
    exact ⟨X, rfl, (hf X ψ).2 h⟩
  · obtain ⟨X, rfl⟩ := Quot.exists_rep A
    obtain ⟨Y, rfl⟩ := Quot.exists_rep B
    exact Quot.sound (FlatBundle.isGaugeEquivalent_of_hasHolonomy (hφ X)
      ((hf Y _).2 h.symm))

/-- The holonomy map of a manifold with boundary. -/
theorem GaugeModuli.exists_holonomyMap {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] (x : M) :
    ∃ f : GaugeModuli.{w} (𝓡∂ n) I G M → HomConj (FundamentalGroup.Concat M x) G,
      Continuous[_, Goldman.homConjTopology (FundamentalGroup.Concat M x) G] f ∧
      (∀ A φ, A.HasHolonomy x φ ↔ f A = HomConj.mk φ) ∧
      (ConnectedSpace M → Function.Injective f) :=
  exists_continuous_holonomy x

end FlatConnection
