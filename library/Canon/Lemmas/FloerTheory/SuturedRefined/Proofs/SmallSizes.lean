/-
Lemmas only: groups of outer generators of diagrams with at most one circle.
-/
import Canon.Lemmas.FloerApplications.Sutured.SplitStabilisation
import Canon.Lemmas.FloerTheory.SuturedFamily.Proofs.CappedMoves
import Canon.Lemmas.FloerTheory.SuturedRefined.OuterSelection
import Canon.Lemmas.FloerTheory.SuturedRefined.Split.Proofs.OuterSplit

/-!
# Diagrams without circles

A diagram without circles has one generator.  Diagrams without circles whose generators have one
structure have the same outer group.  When such a diagram is stabilised, all regions are outer,
and the outer group stays the integers or trivial as the generator is outer or not.

## Main results

* `FarFloer.Sutured.hasCappedOuterGroup_iff_of_size_eq_zero`: two diagrams without circles.
* `FarFloer.Sutured.hasCappedOuterGroup_iff_of_split_size_eq_zero`: the stabilisation.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace
open FarFloer.Based (AnalyticData Systems cappedDiagram nonempty_analyticData nonempty_systems)

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} {D D' : BalancedDiagram γ}

/-- A diagram without circles has one generator, whose crossings are none. -/
theorem existsUnique_generator_of_size_eq_zero (h : D.size = 0) :
    ∃ x : D.Generator, (∀ y, y = x) ∧ points (x : D.SymProduct) = 0 := by
  have : IsEmpty (Fin D.size) := by rw [h]; infer_instance
  have hz : ∀ p : Fin D.size → D.Surface, points (SymmetricProductSpace.mk p) = 0 := fun p => by
    refine Multiset.eq_zero_of_forall_notMem fun a ha => ?_
    obtain ⟨k, -⟩ := mem_points_mk.1 ha
    exact isEmptyElim k
  exact ⟨⟨SymmetricProductSpace.mk isEmptyElim, ⟨isEmptyElim, fun i => isEmptyElim i, rfl⟩,
    ⟨isEmptyElim, fun i => isEmptyElim i, rfl⟩⟩, fun y => Subtype.ext (Sym.coe_injective (by
      obtain ⟨p, -, hp⟩ := y.2.1
      exact ((congrArg points hp).symm.trans (hz p)).trans (hz _).symm)), hz _⟩

/-- **Without circles** the outer groups agree when the generators are outer together. -/
theorem hasCappedOuterGroup_iff_of_size_eq_zero {G : Type} [AddCommGroup G] (h : D.size = 0)
    (h' : D'.size = 0)
    (hiff : ∀ x y, x ∈ outerGenerators S D ↔ y ∈ outerGenerators S D') :
    HasCappedOuterGroup S G D ↔ HasCappedOuterGroup S G D' := by
  obtain ⟨x₀, hx₀, -⟩ := existsUnique_generator_of_size_eq_zero h
  obtain ⟨y₀, hy₀, -⟩ := existsUnique_generator_of_size_eq_zero h'
  let e : ↥(outerGenerators S D) ≃ ↥(outerGenerators S D') :=
    { toFun := fun x => ⟨y₀, (hiff x.1 y₀).1 x.2⟩
      invFun := fun y => ⟨x₀, (hiff x₀ y.1).2 y.2⟩
      left_inv := fun x => Subtype.ext (hx₀ x.1).symm
      right_inv := fun y => Subtype.ext (hy₀ y.1).symm }
  exact ⟨fun hG => ⟨fun _ => (hG.1 h).map fun f => f.trans (Finsupp.domCongr e),
      fun h0 => absurd h' h0.ne'⟩,
    fun hG => ⟨fun _ => (hG.1 h').map fun f => f.trans (Finsupp.domCongr e).symm,
      fun h0 => absurd h h0.ne'⟩⟩

open Based in
omit [T2Space M] [CompactSpace M] in
/-- The group of an empty set of generators is trivial. -/
theorem subsingleton_hatGroupOn_of_isEmpty {B : Based.BasedDiagram} {A : AnalyticData B}
    (o : Systems A) (J : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d))
    (U : Set B.Generator) [IsEmpty ↥U] : Subsingleton (hatGroupOn o J U) := by
  unfold hatGroupOn CoherentOrientation.signedHomology
  exact Submodule.Quotient.instSubsingletonQuotient

variable {e : OpenPartialHomeomorph D.Surface D'.Surface} {W : Set D'.Surface}
  {σ τ : Option (Fin D.size) ≃ Fin D'.size} {c : D'.Surface}

/-- **Stabilised without circles** the outer group stays. -/
theorem hasCappedOuterGroup_iff_of_split_size_eq_zero {G : Type} [AddCommGroup G]
    (hsplit : IsSplitStabilisation D D' e W σ τ c) (hW : IsCompact (closure W))
    (hclass : KeepsOuterAcrossSplit S D D' e c) (hD' : D'.IsAdmissible) (h : D.size = 0) :
    HasCappedOuterGroup S G D ↔ HasCappedOuterGroup S G D' := by
  have : Nonempty D'.Surface := ⟨c⟩
  have : IsEmpty (Fin D.size) := by rw [h]; infer_instance
  have : Subsingleton (Fin D'.size) := ⟨fun a b => σ.symm.injective (Subsingleton.elim _ _)⟩
  have hs' : 0 < D'.size := (σ none).pos
  obtain ⟨x₀, hx₀, hpx₀⟩ := existsUnique_generator_of_size_eq_zero h
  have hy : ∀ y : D'.Generator, points (y : D'.SymProduct) = {c} := fun y => by
    obtain ⟨p, hp, hpy⟩ := y.2.1
    obtain ⟨q, hq, hqy⟩ := y.2.2
    have hsize : D'.size = 1 := by simpa [h] using (Fintype.card_congr σ).symm
    obtain ⟨a, ha⟩ : ∃ a, points (y : D'.SymProduct) = {a} :=
      Multiset.card_eq_one.1 (Sym.card_coe.trans hsize)
    have hmem : ∀ {r : Fin D'.size → D'.Surface},
        SymmetricProductSpace.mk r = (y : D'.SymProduct) → ∀ k, r k = a := fun {r} hr k =>
      Multiset.mem_singleton.1 (ha ▸ hr ▸ mem_points_mk.2 ⟨k, rfl⟩)
    have hac : a ∈ range (D'.lower (σ none)) ∩ range (D'.upper (τ none)) :=
      ⟨hmem hpy (σ none) ▸ hp (σ none), hmem hqy (τ none) ▸ hq (τ none)⟩
    rw [ha, mem_singleton_iff.1 (hsplit.inter_eq.subset hac)]
  have hout : ∀ y, x₀ ∈ outerGenerators S D ↔ y ∈ outerGenerators S D' := fun y =>
    hclass x₀ y (by rw [hy y, hpx₀, Multiset.map_zero]; rfl)
  by_cases hx : x₀ ∈ outerGenerators S D
  · -- all generators are outer
    have hall : outerGenerators S D = univ :=
      eq_univ_iff_forall.2 fun x => (hx₀ x).symm ▸ hx
    have hall' : ∀ {K : Set D'.Surface} (C : D'.Capping K), cappedOuter S C hs' = univ :=
      fun C => eq_univ_iff_forall.2 fun y =>
        ⟨C.generatorEquiv.symm y, (hout _).1 hx, C.generatorEquiv.apply_symm_apply y⟩
    have hint : HasCappedOuterGroup S G D ↔ Nonempty (G ≃+ ℤ) := by
      have : Unique ↥(outerGenerators S D) :=
        ⟨⟨⟨x₀, hx⟩⟩, fun x => Subtype.ext (hx₀ x.1)⟩
      let u : (↥(outerGenerators S D) →₀ ℤ) ≃+ ℤ :=
        (Finsupp.uniqueLinearEquiv ℤ ℤ (default : ↥(outerGenerators S D))).toAddEquiv
      exact ⟨fun hG => (hG.1 h).map fun f => f.trans u, fun hG =>
        ⟨fun _ => hG.map fun f => f.trans u.symm, fun h0 => absurd h h0.ne'⟩⟩
    rw [hint, ← hasCappedGroup_iff_int_of_forall_outer (G := G) hD' hs' (a := c) (fun k => by
      rw [Subsingleton.elim k (σ none)]
      nth_rw 2 [Subsingleton.elim (σ none) (τ none)]
      exact hsplit.inter_eq) fun _ hp => hsplit.mem_outerRegions_of_size_eq_zero hW h hp]
    refine ⟨fun hG => ⟨fun h0 => absurd h0 hs'.ne', fun {_} _ => ?_⟩,
      fun hG => ⟨fun h0 => absurd h0 hs'.ne', fun {_} _ => ?_⟩⟩
    all_goals
      obtain ⟨K₀, hK₀, hgroup⟩ := hG.2 hs'
      refine ⟨K₀, hK₀, fun {K} C hK hsub A => ?_⟩
      obtain ⟨oC, hoC⟩ := hgroup C hK hsub A
      refine ⟨oC, ?_⟩
      first
        | (rw [hall' C]; exact hoC)
        | (rw [hall' C] at hoC; exact hoC)
  · -- no generator is outer
    have hnone : ∀ {K : Set D'.Surface} (C : D'.Capping K), IsEmpty ↥(cappedOuter S C hs') :=
      fun C => ⟨fun ⟨_, y, hy', _⟩ => hx ((hout y).2 hy')⟩
    have hnone₀ : IsEmpty ↥(outerGenerators S D) := ⟨fun x => hx (hx₀ x.1 ▸ x.2)⟩
    refine ⟨fun hG => ⟨fun h0 => absurd h0 hs'.ne', fun {_} _ => ?_⟩,
      fun hG => ⟨fun _ => ?_, fun h0 => absurd h h0.ne'⟩⟩
    · obtain ⟨f⟩ := hG.1 h
      have : Subsingleton G := f.toEquiv.subsingleton
      refine ⟨∅, isCompact_empty, fun {K} C _ _ A => ?_⟩
      obtain ⟨oC⟩ := nonempty_systems A
      have := hnone C
      refine ⟨oC, Based.NearlySymmetricData.HoldsForGenericPath.mono
        (holdsForGenericPath_isPath_finite A (Based.isAdmissible_cappedDiagram C hs' hD'))
        fun J _ => ?_⟩
      have : Subsingleton (hatGroupOn oC J (cappedOuter S C hs')) :=
        subsingleton_hatGroupOn_of_isEmpty oC J _
      exact ⟨AddEquiv.ofBijective (0 : _ →+ G)
        ⟨fun a b _ => Subsingleton.elim a b, fun g => ⟨0, Subsingleton.elim _ g⟩⟩⟩
    · obtain ⟨K₀, hK₀, hgroup⟩ := hG.2 hs'
      obtain ⟨C⟩ := D'.exists_capping hK₀
      obtain ⟨A⟩ := nonempty_analyticData (cappedDiagram C hs')
      obtain ⟨oC, hoC⟩ := hgroup C hK₀ Subset.rfl A
      obtain ⟨J, -, ⟨f⟩⟩ := A.exists_of_holdsForGenericPath hoC hoC
      have := hnone C
      have : Subsingleton (hatGroupOn oC J (cappedOuter S C hs')) :=
        subsingleton_hatGroupOn_of_isEmpty oC J _
      have : Subsingleton G := f.symm.toEquiv.subsingleton
      exact ⟨AddEquiv.ofBijective (0 : G →+ ↥(outerGenerators S D) →₀ ℤ)
        ⟨fun a b _ => Subsingleton.elim a b, fun g => ⟨0, Subsingleton.elim _ g⟩⟩⟩

end FarFloer.Sutured

end
