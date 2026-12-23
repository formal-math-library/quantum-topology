/-
Connected bordisms are joined by changes of a solid torus.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Pairs.Topology.Zigzag
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Topology.Chain
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Topology.SurgeryTubes
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Topology.TubeCut

/-!
# Surgery in the bordism category

A bordism `M → N` with a tube is a solid torus beside `M`, followed by a bordism `T ⊔ M → N`; after
surgery along the tube it is the turned solid torus beside `M`, followed by the same bordism.  All
connected bordisms `M → N` are joined by such changes.

## Main results

* `BordismB.IsTubeSurgery.exists_hom`: surgery along a tube in the bordism category.
* `BordismB.hom_of_connected`: connected bordisms are joined by changes of a solid torus.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

open scoped Manifold ContDiff in
/-- Coordinates in `S¹ × S¹` of a surface. -/
abbrev TorusCoordinates (T : ClosedOrientedManifold 2) : Type :=
  T.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ circle.carrier × Circle

variable {T M N : ClosedOrientedManifold 2}

namespace IsTubeSurgery

variable {V V' : BordismB M N} {τ : Circle × ℂ → V.carrier} {σ : Circle × ℂ → V'.carrier}
  {ψ : V.carrier → V'.carrier}

/-- A surgery along a tube is one of the bordisms with the incoming end bent. -/
theorem bendIn (h : IsTubeSurgery V V' τ σ ψ) : IsTubeSurgery V.bendIn V'.bendIn τ σ ψ where
  isLocalDiffeomorph_tube := h.isLocalDiffeomorph_tube
  injective_tube := h.injective_tube
  preserves_tube := h.preserves_tube
  isLocalDiffeomorph_newTube := h.isLocalDiffeomorph_newTube
  injective_newTube := h.injective_newTube
  isLocalDiffeomorphAt_map := h.isLocalDiffeomorphAt_map
  preservesAt_map := h.preservesAt_map
  injOn_map := h.injOn_map
  image_map := h.image_map
  map_tube := h.map_tube
  map_inCollar := ⟨1, one_pos, fun p => isEmptyElim p.2⟩
  map_outCollar := by
    obtain ⟨ε, hε, h1⟩ := h.map_outCollar
    obtain ⟨δ, hδ, h2⟩ := h.map_inCollar
    refine ⟨min ε δ, lt_min hε hδ, ?_⟩
    rintro ⟨t, y | x⟩ hp
    · exact h1 (t, y) (hp.trans_le (min_le_left _ _))
    · exact h2 (t, x) (hp.trans_le (min_le_right _ _))

/-- **Surgery along a tube puts in another solid torus.** -/
theorem exists_hom (h : IsTubeSurgery V V' τ σ ψ) (e : TorusCoordinates T)
    (he : T.orientation.Preserves (circle.orientation.prod Surface.circleOrientation) e) :
    ∃ E : T ⊗ M ⟶ N,
      (Hom.mk V : M ⟶ N) = (λ_ M).inv ≫ (Hom.mk (solidTorus e he) : 𝟙_ _ ⟶ T) ▷ M ≫ E ∧
      (Hom.mk V' : M ⟶ N) = (λ_ M).inv ≫ (Hom.mk (turnedSolidTorus e he) : 𝟙_ _ ⟶ T) ▷ M ≫ E := by
  obtain ⟨C, hC, hC'⟩ := h.bendIn.exists_isGluing e he
  have key : ∀ {W : BordismB M N} {A : BordismB (ClosedOrientedManifold.empty 2) T},
      (∃ j₁ j₂, IsGluing A C W.bendIn j₁ j₂) → (Hom.mk W : M ⟶ N) =
        (λ_ M).inv ≫ (Hom.mk A : 𝟙_ _ ⟶ T) ▷ M ≫ (Hom.mk C : T ⟶ N ⊗ M.reverse) ▷ M ≫
          (α_ N M.reverse M).hom ≫ N ◁ ε_ M M.reverse ≫ (ρ_ N).hom := fun {W A} g => by
    have h1 : CategoryStruct.comp (X := 𝟙_ (ClosedOrientedManifold 2)) (Y := T)
        (Z := N ⊗ M.reverse) (Hom.mk A) (Hom.mk C) = Hom.mk W.bendIn :=
      Hom.mk_comp_mk_eq_mk_iff.2 g
    rw [← comp_whiskerRight_assoc]
    refine ((Iso.inv_comp_eq (λ_ M)).2 ?_).symm
    refine .trans ?_ (Hom.mk_bendIn_comp W)
    exact congrArg (fun f : 𝟙_ (ClosedOrientedManifold 2) ⟶ N ⊗ M.reverse => f ▷ M ≫
      (α_ N M.reverse M).hom ≫ N ◁ ε_ M M.reverse ≫ (ρ_ N).hom) h1
  exact ⟨_, key hC, key hC'⟩

end IsTubeSurgery

/-- **Connected bordisms are joined by changes of a solid torus.** -/
theorem hom_of_connected (e : TorusCoordinates T)
    (he : T.orientation.Preserves (circle.orientation.prod Surface.circleOrientation) e)
    {Q : (M ⟶ N) → Prop}
    (hQ : ∀ E : T ⊗ M ⟶ N,
      Q ((λ_ M).inv ≫ (Hom.mk (solidTorus e he) : 𝟙_ _ ⟶ T) ▷ M ≫ E) →
        Q ((λ_ M).inv ≫ (Hom.mk (turnedSolidTorus e he) : 𝟙_ _ ⟶ T) ▷ M ≫ E))
    {W W' : BordismB M N} [ConnectedSpace W.carrier] [ConnectedSpace W'.carrier]
    (hW : Q (Hom.mk W)) : Q (Hom.mk W') := by
  have hP : FurtherTheorems.GeneralisedOrbifolds.IsSurgeryInvariant
      fun V : BordismB M N => Q (Hom.mk V) := by
    refine ⟨fun {V V' ψ} _ _ h hV => ?_, fun {V V' τ σ f} _ _ h hV => ?_⟩
    · rwa [← Hom.mk_eq_mk ⟨ψ, h⟩]
    · rw [show τ = fun _ => τ 0 from funext fun i => by rw [Subsingleton.elim i 0],
        show σ = fun _ => σ 0 from funext fun i => by rw [Subsingleton.elim i 0]] at h
      obtain ⟨E, h1, h2⟩ :=
        (FurtherTheorems.GeneralisedOrbifolds.isTubeSurgery_surgeryMap h).exists_hom e he
      rw [h2]
      exact hQ E (h1 ▸ hV)
  exact hP.of_connected hW

end BordismB
