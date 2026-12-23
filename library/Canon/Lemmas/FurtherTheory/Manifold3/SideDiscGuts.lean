/-
The characteristic submanifold of the thickened one-holed torus with a disc on its side.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.CollaredProduct
import Canon.Lemmas.FurtherTheory.Manifold3.HoledTorusEuler
import Canon.Lemmas.FurtherTheory.Manifold3.SideDisc

/-!
# An interval bundle beside a solid torus

With its two ends and a disc on its side for `P`, the thickened one-holed torus has for
characteristic submanifold a smaller thickened one-holed torus, an interval bundle which is not
Seifert fibred and has one annulus for frontier.  The rest is a solid torus around the hole.

## Main results

* `FurtherTheory.isCharacteristicSubmanifold_sideDisc`.
* `FurtherTheory.pieces_sideDisc`.
* `FurtherTheory.closure_compl_sideDisc`.
-/

open Set Metric Topology TopManifold Manifold3 Manifold3.CharacteristicPairExamples
open scoped unitInterval

namespace FurtherTheory

/-- The part of the thickened one-holed torus away from its side. -/
def awayFromSide : Set TorusBlock := {p | 1 / 2 ≤ (p.1.1.1 : ℂ).re ∨ 1 / 2 ≤ (p.1.1.2 : ℂ).re}

/-- The part away from the side lies beside the outer half of the collar. -/
theorem awayFromSide_eq {κ : Circle × I → HoledTorus.Surface} (h : κ '' {q | (q.2 : ℝ) < 1 / 2} =
    {x | (x.1.1 : ℂ).re < 1 / 2 ∧ (x.1.2 : ℂ).re < 1 / 2}) :
    (κ '' {q | (q.2 : ℝ) < 1 / 2})ᶜ ×ˢ univ = awayFromSide := by
  rw [h]
  ext p
  simp only [mem_prod, mem_compl_iff, mem_ofPred_eq, mem_univ, and_true, awayFromSide, not_and_or,
    not_lt]

/-- **The part away from the side is the characteristic submanifold**, and there are no product
regions. -/
theorem isCharacteristicSubmanifold_sideDisc :
    IsCharacteristicSubmanifold (ends HoledTorus.Surface ∪ sideDisc) awayFromSide ∧
      ∀ R, ¬ IsProductRegion (ends HoledTorus.Surface ∪ sideDisc) awayFromSide R := by
  have := HoledTorus.compactSpace_surface
  have := connectedSpace_holedTorus
  obtain ⟨κ, hκ, hinj, hopen, hhalf, -, hD, hdisc⟩ := exists_side_collar
  obtain ⟨e⟩ := nonempty_homeomorph_sideDisc
  exact awayFromSide_eq hhalf ▸ isCharacteristicSubmanifold_beside sideDisc_pair
    HoledTorus.isTopologicalManifold_surface hκ hinj hopen hdisc disjoint_ends_sideDisc hD e

/-- It is an interval bundle and no Seifert fibred piece, and its frontier is one essential
annulus. -/
theorem pieces_sideDisc :
    IsIntervalBundlePiece (ends HoledTorus.Surface ∪ sideDisc) awayFromSide ∧
      ¬ IsSeifertPiece (ends HoledTorus.Surface ∪ sideDisc) awayFromSide ∧
      IsEssentialAnnulus (ends HoledTorus.Surface ∪ sideDisc) (frontier awayFromSide) := by
  have := HoledTorus.compactSpace_surface
  have := connectedSpace_holedTorus
  obtain ⟨κ, hκ, hinj, hopen, hhalf, -, hD, hdisc⟩ := exists_side_collar
  obtain ⟨e⟩ := nonempty_homeomorph_sideDisc
  have : CompactSpace ↥sideDisc := e.symm.compactSpace
  have h := isFibredSubmanifold_beside HoledTorus.isTopologicalManifold_surface hκ hinj hopen hdisc
    (isCompact_iff_compactSpace.2 this).isClosed disjoint_ends_sideDisc hD
  rw [awayFromSide_eq hhalf] at h
  refine ⟨h.2.2.1, ?_, h.2.2.2⟩
  rintro ⟨S, -⟩
  obtain ⟨G, hG, hGi, hGr, -⟩ := exists_injective_compl_collar hκ hinj hopen
  let f : TorusBlock → TorusBlock := Prod.map G id
  have hf : Continuous f := hG.prodMap continuous_id
  have hr : range f = awayFromSide := by
    rw [← awayFromSide_eq hhalf, ← hGr, range_prodMap, range_id]
  let g := (hf.isClosedEmbedding (hGi.prodMap Function.injective_id)).isEmbedding.toHomeomorph
  exact isEmpty_seifertFibration_holedTorus.false (S.map (g.trans (Homeomorph.setCongr hr)).symm)

/-- The rest is a solid torus. -/
theorem closure_compl_sideDisc :
    closure awayFromSideᶜ = {p | (p.1.1.1 : ℂ).re ≤ 1 / 2 ∧ (p.1.1.2 : ℂ).re ≤ 1 / 2} ∧
      Nonempty (↥(closure awayFromSideᶜ) ≃ₜ (Circle × I) × I) := by
  have := HoledTorus.compactSpace_surface
  obtain ⟨κ, hκ, hinj, -, hhalf, hhalf', -⟩ := exists_side_collar
  have h := closure_compl_beside hκ hinj
  rw [awayFromSide_eq hhalf] at h
  refine ⟨?_, ?_⟩
  · rw [h, hhalf', prod_univ]
    rfl
  · have hmem : ∀ r : I, (r : ℝ) / 2 ∈ Icc (0 : ℝ) 1 := fun r =>
      ⟨by linarith [r.2.1], by linarith [r.2.2]⟩
    let f : (Circle × I) × I → TorusBlock := fun q => (κ (q.1.1, ⟨_, hmem q.1.2⟩), q.2)
    have hf : Continuous f := by fun_prop
    have hfi : Function.Injective f := fun p q hpq => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj hpq
      obtain ⟨h3, h4⟩ := Prod.mk.inj (hinj h1)
      have h5 : (p.1.2 : ℝ) / 2 = q.1.2 / 2 := congrArg Subtype.val h4
      exact Prod.ext (Prod.ext h3 (Subtype.ext (by linarith))) h2
    have hr : range f = closure awayFromSideᶜ := by
      rw [h]
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨⟨_, show (q.1.2 : ℝ) / 2 ≤ 1 / 2 by linarith [q.1.2.2.2], rfl⟩, trivial⟩
      · rintro ⟨⟨q, hq, hqp⟩, -⟩
        have hq' : (q.2 : ℝ) ≤ 1 / 2 := hq
        refine ⟨((q.1, ⟨2 * q.2, by linarith [q.2.2.1], by linarith⟩), p.2), Prod.ext ?_ rfl⟩
        rw [← hqp]
        refine congrArg κ (Prod.ext rfl (Subtype.ext ?_))
        show 2 * (q.2 : ℝ) / 2 = q.2
        ring
    let g := (hf.isClosedEmbedding hfi).isEmbedding.toHomeomorph
    exact ⟨(g.trans (Homeomorph.setCongr hr)).symm⟩

end FurtherTheory
