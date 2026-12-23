/-
Two towers of handles with the same ends have the same discs when one has the discs of the other.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.TowersAgree
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.KilledSystems

/-!
# Discs of towers

The circles of a tower are a system, and the number of them is the difference of the genera of the
two ends. So towers with the same ends have systems of the same size, and if the first system kills
the second one, then the second one kills the first.

## Main results

* `FurtherProofs.FloerNaturality.Tower.exists_isCircleSystem`: the circles of a tower.
* `FurtherProofs.FloerNaturality.Tower.sameDiscs_of_extends`: inclusion of discs is equality.
-/

noncomputable section

open Set Function Canon FloerAnalysis
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F₀ F : BasedSurface}

/-- **The circles of a tower**: a local cocycle off the basepoint extends over the tower if and only
if it has a potential on each of them, and each circle raises the genus by one. -/
theorem Tower.exists_isCircleSystem {g : ℕ} (hF₀ : Surface.IsOfType F₀ g 0 0) (t : Tower F₀ F) :
    ∃ c, F.IsCircleSystem c ∧ Surface.IsOfType F (g + c.ncard) 0 0 ∧
      ∀ {G : Type} [Group G] {φ : F → F → G}, F.IsCocycle φ →
        (t.Extends φ ↔ ∀ S ∈ c, Killed φ S) := by
  induction t with
  | refl =>
    refine ⟨∅, ⟨finite_empty, by simp, by simp, by simp, ?_⟩, by rwa [ncard_empty], fun _ => ?_⟩
    · rw [sUnion_empty, compl_empty]
      exact isConnected_univ
    · simp [Tower.Extends]
  | @move F F' f t ih =>
    obtain ⟨c, hc, hF, hφ⟩ := ih
    refine ⟨_, hc.image f, ?_, fun {G} _ φ hψ => ?_⟩
    · rw [ncard_image_of_injective c (show Injective (f '' ·) from
        f.toDiffeomorph.injective.image_injective)]
      exact hF.of_homeomorph f.toDiffeomorph.toHomeomorph
    have h1 : F.IsCocycle fun x y => φ (f x) (f y) := isLocalCocycle_comap hψ
      (g := fun x : ({F.point}ᶜ : Set F) => (⟨f x, fun h => x.2 (f.toDiffeomorph.injective
        (h.trans f.map_point.symm))⟩ : ({F'.point}ᶜ : Set F')))
          ((f.toDiffeomorph.continuous.comp continuous_subtype_val).subtype_mk _)
    refine (hφ h1).trans (Iff.trans ?_ forall_mem_image.symm)
    exact forall₂_congr fun S _ => ⟨fun h => h.map_homeomorph f.toDiffeomorph.toHomeomorph,
      fun h => h.comap f.toDiffeomorph.continuous⟩
  | @handle F K e t ih =>
    obtain ⟨c', hc', hF, hφ⟩ := ih
    obtain ⟨f, hf, hfc⟩ := hc'.exists_isTrivial
      (SimpleClosedCurve.CutAndCap.finite_centres (c := K.cap)) (K.cap.mapsTo_toFun K.notMem)
    obtain ⟨c, hc, hK, hcc⟩ := K.exists_after_eq (hc'.image f) (by
      rintro z hz _ ⟨S, hS, rfl⟩
      exact hfc z hz S hS)
    refine ⟨c, hc, ?_, fun {G} _ φ hψ => ?_⟩
    · have h1 : (K.after c).ncard = (c \ {K.curve.range}).ncard :=
        ncard_image_of_injOn fun S hS S' hS' h =>
          (K.cap.leftInvOn.injOn.image_eq_image_iff (hc.subset_compl hK hS)
            (hc.subset_compl hK hS')).1 h
      rw [← ncard_sdiff_singleton_add_one hK hc.finite, ← h1, hcc,
        ncard_image_of_injective c' (show Injective (f '' ·) from
          f.toDiffeomorph.injective.image_injective)]
      exact K.isOfType_succ hF
    · rw [← Cut.exists_cocycle_iff hc hK hψ]
      refine exists₂_congr fun φ' u => and_congr_right fun h => and_congr_right fun _ => ?_
      rw [hφ h, hcc, forall_mem_image]
      exact forall₂_congr fun S hS => (h.killed_image_iff hf (hc'.notMem S hS)).symm

/-- **Discs of towers.** Two towers with the same ends have the same discs when the cocycles that
extend over the one extend over the other. -/
theorem Tower.sameDiscs_of_extends {t t' : Tower F₀ F}
    (h : ∀ {G : Type} [Group G] {φ : F → F → G}, F.IsCocycle φ → t.Extends φ → t'.Extends φ) :
    t.SameDiscs t' := by
  obtain ⟨g, e, -⟩ := StandardSurface.exists_diffeomorph_standardSurface F₀.surface
  have hF₀ : Surface.IsOfType F₀ g 0 0 :=
    (StableMappingClass.isOfType_closedModel g).of_homeomorph e.toHomeomorph.symm
  obtain ⟨c, hc, hF, hφ⟩ := t.exists_isCircleSystem hF₀
  obtain ⟨c', hc', hF', hφ'⟩ := t'.exists_isCircleSystem hF₀
  obtain ⟨n, a, ha, rfl⟩ := hc.exists_isSystem
  obtain ⟨m, b, hb, rfl⟩ := hc'.exists_isSystem
  have hnm : n ≤ m := by
    have h1 := hF.genus_unique hF'
    rw [circleSet, circleSet, ← image_univ, ← image_univ, ncard_image_of_injective _ ha.injective,
      ncard_image_of_injective _ hb.injective] at h1
    simpa using h1.le
  have hk := ha.isKilledBy_of_le hb hnm fun j => isKilledBy_of_killed ha.notMem (hb.notMem j)
    fun {G} _ φ h1 h2 => (hφ' h1).1 (h h1 ((hφ h1).2 (forall_mem_range.2 h2))) _ ⟨j, rfl⟩
  refine fun {G} _ φ h1 => ⟨h h1, fun h2 => (hφ h1).2 (forall_mem_range.2 fun i => ?_)⟩
  rw [← killed_preimage_val_iff (subset_compl_singleton_iff.2 (ha.notMem i))]
  refine hk i G _ h1 fun j => (killed_preimage_val_iff (subset_compl_singleton_iff.2
    (hb.notMem j))).2 ((hφ' h1).1 h2 _ ⟨j, rfl⟩)

end FurtherProofs.FloerNaturality

end
