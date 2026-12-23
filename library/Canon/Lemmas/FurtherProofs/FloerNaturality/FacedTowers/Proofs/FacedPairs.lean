/-
The pairs at the ends of towers on the two faces of a double.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.CrossedDuals
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.FaceTowers
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.LowerBodies
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.TurnedPairs

/-!
# Pairs on the two faces

A pair of handlebodies and the same pair on the other side of the surface, where the two
handlebodies are exchanged, are read on the double of the surface: a tower on the one face, for the
second handlebody, and a tower on the other face, for the first one, lead to the same pair.

## Main results

* `FurtherProofs.FloerNaturality.HasFaces.towerPair_eq`: the pair on the double.
-/

noncomputable section

open CategoryTheory Set Canon FloerAnalysis
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' D : BasedSurface} {σ : F' → F} {O : Set F} {u : F → D} {v : F' → D}
  {p q : FundamentalGroup D D.point →* FundamentalGroup F F.point}
  {p' q' : FundamentalGroup D D.point →* FundamentalGroup F' F'.point} {U : Body D}
  {C : Type u} [Category.{v} C] (M : ModelTheory bodyPairs C)

/-- **The pair on the double** is reached from both faces. -/
theorem HasFaces.towerPair_eq (hF : HasFaces σ O u v p q p' q' U) {s : Diffeo F.reverse F'}
    (hs : ∀ x, σ (s x) = x) {P : BodyPair F} (hP : P.IsTorsion) {X : Body F} [X.Normal]
    (hX : P.upper = X) {X' : Body F'} [X'.Normal] (hX' : (P.turn.move s).upper = X') {t : Tower F D}
    (ht : t.IsOnFace O u p q U X) {t' : Tower F' D} (ht' : t'.IsOnFace (σ ⁻¹' O) v p' q' U X') :
    M.toBendTheory.towerPair t P = M.toBendTheory.towerPair t' (P.turn.move s) := by
  obtain ⟨n, a, ha, haO, ht⟩ := ht
  obtain ⟨n', a', ha', haO', ht'⟩ := ht'
  have hc := hF.upper.isCircleSystem (c := circleSet a) (IsSystem.isCircleSystem
    ⟨ha.isOfSystem.1, ha.isOfSystem.2.1, ha.isOfSystem.2.2.1⟩) (forall_mem_range.2 haO)
  have hc' := hF.lower.isCircleSystem (c := circleSet a') (IsSystem.isCircleSystem
    ⟨ha'.isOfSystem.1, ha'.isOfSystem.2.1, ha'.isOfSystem.2.2.1⟩) (forall_mem_range.2 haO')
  have hP' : P.turn.IsTorsion := hP
  refine ht.towerPair_eq M hc (α := MonoidHom.fst _ _) rfl hP hX ((hP'.move s).towerPair M t')
    (ht'.upper_towerPair M hX') ?_ ?_
  · rintro γ ⟨_, ⟨i, rfl⟩, hγ⟩
    obtain ⟨δ, hδ, hr⟩ := hF.upper.exists_range_eq (haO i)
    refine Body.Bounds.of_range_eq (γ := δ) ?_ (hr.trans hγ)
    refine ht'.bounds_lower_of_disjoint M hc' (α := MonoidHom.fst _ _) rfl ?_ ?_
    · rw [hr, ← image_sUnion]
      exact hF.disjoint.mono (image_mono (haO i)) (image_mono (sUnion_subset
        (forall_mem_range.2 haO')))
    · refine (hF.bounds_upper (X := (P.turn.move s).lower) (BodyPair.normal_lower _)
        (γ' := (a i).mapDiffeomorph s.toDiffeomorph) ?_ (fun t => (hs _).symm) hδ).2 ?_
      · rintro _ ⟨t, rfl⟩
        show σ (s (a i t)) ∈ O
        rw [hs]
        exact haO i ⟨t, rfl⟩
      · exact (Body.bounds_map_iff (F := F.reverse) P.normal_upper s
          ((a i).range_mapDiffeomorph s.toDiffeomorph).symm).2 (hX ▸ ha.isOfSystem.2.2.2.2.1 i)
  · intro W hW h
    have h1 : X' ≤ W.map s.loops := by
      refine ha'.isOfSystem.2.2.2.2.2 _ (hW.map _ s.loops_surjective) fun i => ?_
      obtain ⟨δ, hδ, hr⟩ := hF.lower.exists_range_eq (haO' i)
      have h2 := (hF.bounds_lower hW (haO' i)
        (γ := (a' i).mapDiffeomorph s.symm.toDiffeomorph) (fun t => ?_) hδ).1
          (h δ ?_ (ht'.bounds_lower M hc' _ ⟨_, ⟨i, rfl⟩, hr.symm⟩))
      · refine (Body.bounds_map_iff (F := F.reverse) hW s ?_).2 h2
        rw [SimpleClosedCurve.range_mapDiffeomorph, image_image]
        exact (image_congr fun x _ => s.toDiffeomorph.apply_symm_apply x).trans (image_id' _)
      · exact (hs _).symm.trans (congrArg σ (s.toDiffeomorph.apply_symm_apply _))
      · rw [hr, ← image_sUnion]
        exact hF.disjoint.symm.mono (image_mono (haO' i)) (image_mono (sUnion_subset
          (forall_mem_range.2 haO)))
    rw [← hX'] at h1
    exact (Subgroup.map_le_map_iff_of_injective s.loops_injective).1 h1

end FurtherProofs.FloerNaturality

end
