/-
Naturality of Heegaard Floer homology from a system that contains the maps of all moves.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Assembly.SumMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.StabilisationInverse
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.Perturbation
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceEdges.Proofs.StepMaps
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerTheory.Naturality.ContinuationEdge
import Canon.Lemmas.StatementNotions.MoveMaps.StepMap

/-!
# Naturality from the canonical system

If the isomorphisms between the Floer groups of each based manifold form a transitive system that
contains the maps of all moves, and moves join any two vertices, then Heegaard Floer homology is
natural: every move has exactly one map, and diffeomorphisms act.

## Main results

* `FurtherProofs.FloerNaturality.naturality_of_isJoinedSystem`: naturality.
-/

open scoped Manifold ContDiff Polynomial DirectSum
open HeegaardFloer FloerAnalysis StatementNotions

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **A stabilisation map of complexes induces the map of the stabilisation.** -/
theorem isStabilisationEdgeMap_of_inducesOnHomology {X : BasedThreeManifold} {f : Flavour}
    {s : X.SpinClass} {n k : FloerVertex X f s} {K : StabilisationDatum n.diagram n.path} {ε : ℝ}
    {J' : k.diagram.StructurePath} (long : IsLongNeck K ε s J')
    {φ : n.Chains →ₗ[ZMod 2] k.Chains} (hφ : IsStabilisationChainMap n k K ε J' φ)
    {m : n.floerGroup →ₗ[(ZMod 2)[X]] k.floerGroup} (hm : InducesOnHomology φ m) :
    IsStabilisationEdgeMap n k K ε J' m := by
  obtain ⟨hε, h, _, σ, hp, rfl, hσ, T, L, hL, hreg, hhom⟩ := hφ
  obtain ⟨c, hc, -⟩ := exists_bijective_continuationChainMap long hL hreg
  exact ⟨σ, c, ⟨long.1.1, hε, h, hp, hσ⟩, ⟨T, L, hL, hreg, hc⟩,
    (inducesOnHomology_of_areHomotopic hm hhom).unique (hc.comp hσ)⟩

namespace IsJoinedSystem

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {Φ : ∀ n k : FloerVertex X f s, n.floerGroup ≃ₗ[(ZMod 2)[X]] k.floerGroup}
  (hΦ : IsJoinedSystem Φ) {n k : FloerVertex X f s}
include hΦ

/-- Changes of the upper circles have their isomorphism as triangle map. -/
theorem isMap_upper (σ : UpperTriangleStep f s n.diagram n.path k.diagram k.path) :
    σ.IsMap (Φ n k).toLinearMap := by
  obtain ⟨m, hm⟩ := exists_isMap_upper σ
  obtain rfl := hΦ.eq_of_isStepMap n k m (.upper σ m hm)
  exact hm

/-- Changes of the lower circles have their isomorphism as triangle map. -/
theorem isMap_lower (σ : LowerTriangleStep f s n.diagram n.path k.diagram k.path) :
    σ.IsMap (Φ n k).toLinearMap := by
  obtain ⟨m, hm⟩ := exists_isMap_lower σ
  obtain rfl := hΦ.eq_of_isStepMap n k m (.lower σ m hm)
  exact hm

/-- Changes through regular choices have their isomorphism as the map `[x, i] ↦ [x, i]`. -/
theorem inducesOnHomology_sameGenerators
    (hs : AreJoinedByRegularChoices s n.diagram n.path k.diagram k.path)
    {h : n.diagram.Surface ≃ₜ k.diagram.Surface}
    (hh : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram k.diagram h) :
    InducesOnHomology (sameGenerators f s h) (Φ n k).toLinearMap := by
  obtain ⟨i, hi, m, hm, -⟩ := exists_bijective_sameGenerators f hs
  obtain rfl : i = h := Homeomorph.ext fun p =>
    k.diagram.isDiagram.complexStructure.isEmbedding.injective
      ((congrFun hi.2.2.2.1 p).trans (congrFun hh.2.2.2.1 p).symm)
  obtain rfl := hΦ.eq_of_isStepMap n k m (.perturbation hs i hi m hm)
  exact hm

/-- Changes of the path have their isomorphism as continuation map. -/
theorem isContinuationMap {J : n.diagram.StructurePath} (hJ : J ∈ GenericPaths n.diagram) :
    IsContinuationMap n.diagram Set.univ f s n.path J
      (Φ n { n with path := J, mem_generic := hJ }).toLinearMap := by
  obtain ⟨m, hm, -⟩ := FloerTheory.ContinuationEdge.exists_bijective_of_mem_genericPaths'
    n.isAdmissible n.mem_generic hJ
  obtain rfl := hΦ.eq_of_isStepMap n { n with path := J, mem_generic := hJ } m
    (.continuation (n := n) (J := J) (hJ := hJ) m hm)
  exact hm

/-- **Every move has exactly one map**, the isomorphism of the system. -/
theorem eq_singleton_of_isMoveMaps {M : Set (n.floerGroup →ₗ[(ZMod 2)[X]] k.floerGroup)}
    (h : IsMoveMaps n k M) : M = {(Φ n k).toLinearMap} := by
  have key : ∀ {n k : FloerVertex X f s} {M : Set (n.floerGroup →ₗ[(ZMod 2)[X]] k.floerGroup)},
      (Φ n k).toLinearMap ∈ M → (∀ m ∈ M, IsStepMap n k m) → M = {(Φ n k).toLinearMap} :=
    fun h₁ h₂ => Set.eq_singleton_iff_unique_mem.2
      ⟨h₁, fun m hm => hΦ.eq_of_isStepMap _ _ m (h₂ m hm)⟩
  induction h with
  | diffeomorphism d hd image =>
    exact key (hΦ.isTautologicalMap_self hd image) (.diffeomorphism d hd)
  | continuation hJ => exact key (hΦ.isContinuationMap hJ) .continuation
  | perturbation hs h hh =>
    exact key (hΦ.inducesOnHomology_sameGenerators hs hh) (.perturbation hs h hh)
  | upper σ => exact key (hΦ.isMap_upper σ) (.upper σ)
  | lower σ => exact key (hΦ.isMap_lower σ) (.lower σ)
  | stabilisation K hs hK ε J' stretched long φ hφ =>
    have hst := fun m hm => IsStepMap.stabilisation K hs hK ε J' stretched long m
      (isStabilisationEdgeMap_of_inducesOnHomology long hφ hm)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hhom⟩ := id hφ
    obtain ⟨m, hm⟩ := exists_inducesOnHomology hhom.1.2 hhom.1.1
    exact key (hΦ.eq_of_isStepMap _ _ m (hst m hm) ▸ hm) hst
  | @symm n k _ _ ih =>
    have hs : Φ k n = (Φ n k).symm := LinearEquiv.ext fun x =>
      ((Φ n k).symm_apply_eq.2 (hΦ.apply_apply k n x).symm).symm
    refine hs ▸ Set.eq_singleton_iff_unique_mem.2 ⟨⟨Φ n k, ih ▸ rfl, rfl⟩, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    rw [ih] at he
    rw [LinearEquiv.toLinearMap_injective he]

end IsJoinedSystem

/-- **Naturality from the canonical systems.** -/
theorem naturality_of_isJoinedSystem (f : HeegaardFloer.Flavour)
    (hsys : ∀ (X : BasedThreeManifold) (s : X.SpinClass),
      ∃ Φ : ∀ n k : FloerVertex X f s, n.floerGroup ≃ₗ[(ZMod 2)[X]] k.floerGroup,
        IsJoinedSystem Φ) :
    ∃ (Φ : ∀ (X : BasedThreeManifold) (s : X.SpinClass) (n k : FloerVertex X f s),
          n.floerGroup ≃ₗ[(ZMod 2)[X]] k.floerGroup)
      (T : ∀ {X Y : BasedThreeManifold}, BasedDiffeomorphism X Y →
          ((⨁ s : X.SpinClass, compatibleFamilies (Φ X s)) ≃ₗ[(ZMod 2)[X]]
            ⨁ s : Y.SpinClass, compatibleFamilies (Φ Y s))),
      (∀ (X : BasedThreeManifold) (s : X.SpinClass),
        Nonempty (FloerVertex X f s) ∧
        (∀ n k : FloerVertex X f s,
          Relation.ReflTransGen (fun a b => ∃ M, IsMoveMaps a b M) n k ∧
          ∀ M, IsMoveMaps n k M → M = {(Φ X s n k).toLinearMap}) ∧
        IsTransitiveSystem (Φ X s) ∧
        ∀ n, Function.Bijective fun x : compatibleFamilies (Φ X s) => x.1 n) ∧
      (∀ (X Y : BasedThreeManifold) (d : BasedDiffeomorphism X Y) (s : X.SpinClass),
        (∃! t : Y.SpinClass, d.PushesForward s t) ∧
        ∀ t : Y.SpinClass, d.PushesForward s t → ∀ n : FloerVertex X f s,
          (∀ D h, IsImageDiagram d.toDiffeomorph n.diagram D h → D.IsAdmissibleFor f t) ∧
          (∃ k : FloerVertex Y f t, n.IsImage d k) ∧
          ∀ k : FloerVertex Y f t, n.IsImage d k →
            (∃ m : n.floerGroup ≃ₗ[(ZMod 2)[X]] k.floerGroup,
              IsTautologicalMap d f s t n.diagram n.path k.diagram k.path m.toLinearMap) ∧
            ∀ m, IsTautologicalMap d f s t n.diagram n.path k.diagram k.path m →
              ∀ x, (T d x t).1 k = m ((x s).1 n)) ∧
      (∀ (X : BasedThreeManifold) (d : BasedDiffeomorphism X X), (∀ p, d p = p) →
        T d = LinearEquiv.refl _ _) ∧
      (∀ (X Y Z : BasedThreeManifold) (d : BasedDiffeomorphism X Y)
          (e : BasedDiffeomorphism Y Z) (c : BasedDiffeomorphism X Z),
        (∀ p, c p = e (d p)) → T c = (T d).trans (T e)) ∧
      (∀ (X Y : BasedThreeManifold) (d e : BasedDiffeomorphism X Y), d.AreIsotopic e → T d = T e) ∧
      ∀ X : BasedThreeManifold,
        ∃ (A : Representation (ZMod 2)[X] (Surface.Mod X.orientation {X.basepoint})
            (⨁ s : X.SpinClass, compatibleFamilies (Φ X s)))
          (S : X.SpinClass → Subgroup (Surface.Mod X.orientation {X.basepoint}))
          (B : ∀ s, Representation (ZMod 2)[X] (S s) (compatibleFamilies (Φ X s))),
          ∀ (g : Surface.diffeoGroup X.orientation {X.basepoint}) (d : BasedDiffeomorphism X X),
            (∀ p, d p = g.1 p) → A (QuotientGroup.mk g) = T d ∧
              ∀ s, (QuotientGroup.mk g ∈ S s ↔ d.PushesForward s s) ∧
                ∀ hg x, T d x s = B s ⟨QuotientGroup.mk g, hg⟩ (x s) := by
  choose Φ hΦ using hsys
  choose T hT hu using fun (X Y : BasedThreeManifold) =>
    existsUnique_isInducedSum hΦ (X := X) (X' := Y)
  refine ⟨Φ, fun {X Y} d => T X Y d, fun X s => ⟨(hΦ X s).nonempty, fun n k =>
    ⟨Relation.ReflTransGen.mono (fun _ _ h => h.exists_isMoveMaps.imp fun _ h => h.1) _ _
        ((hΦ X s).joined n k),
      fun _ => (hΦ X s).eq_singleton_of_isMoveMaps⟩,
      (hΦ X s).isTransitiveSystem, (hΦ X s).bijective_eval⟩,
    fun X Y d s => ⟨d.existsUnique_pushesForward s, fun t ht n =>
      ⟨fun D h hh => hh.isAdmissibleFor ht n.isAdmissible, ⟨n.push d ht, n.isImage_push ht⟩,
        fun k hk => ⟨⟨_, (hΦ Y t).exists_tautological ht hk⟩, fun m hm x => ?_⟩⟩⟩,
    fun X d hd => (hu X X d _ (isInducedSum_refl hΦ hd)).symm,
    fun X Y Z d e c hc => (hu X Z c _ (isInducedSum_trans hΦ hc (hT _ _ d) (hT _ _ e))).symm,
    fun X Y d e hde => hu X Y e _ (isInducedSum_of_areIsotopic hΦ hde (hT _ _ d)),
    fun X => ?_⟩
  · obtain ⟨F, hF, -⟩ := (hΦ X s).existsUnique_isInduced (hΦ Y t) ht
    rw [hT X Y d s t F hF x]
    exact hF.2 (x s) n k m hm
  · obtain ⟨A, S, B, h⟩ := exists_representation hΦ X
    exact ⟨A, S, B, fun g d hd => h g d _ hd (hT X X d)⟩

end FurtherProofs.FloerNaturality

end
