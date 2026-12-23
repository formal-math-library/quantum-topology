/-
Faces of a double are carried by diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ExchangeSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.SideExtension
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.DoubleFaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.Faces

/-!
# Faces under diffeomorphisms

A diffeomorphism of two doubles carries the faces of the one to faces of the other.

## Main results

* `FurtherProofs.FloerNaturality.IsFace.symm_comp`
-/

noncomputable section

open Set Canon FloerAnalysis
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F D D' : BasedSurface} {O : Set F} {u : F → D'}
  {p q : FundamentalGroup D' D'.point →* FundamentalGroup F F.point} {U : Body D}

/-- Potentials on an image under the inverse of a diffeomorphism. -/
private theorem killed_symm_image_iff (g : Diffeo D D') {G : Type} [Group G] {ψ : D → D → G}
    {u : F → D'} {A : Set F} : Killed ψ (g.symm ∘ u '' A) ↔
      Killed (fun x y => ψ (g.symm x) (g.symm y)) (u '' A) := by
  rw [image_comp]
  exact ⟨Killed.comap g.symm.toDiffeomorph.continuous,
    Killed.map_homeomorph g.symm.toDiffeomorph.toHomeomorph⟩

/-- **Faces are carried along** by diffeomorphisms of the double. -/
theorem IsFace.symm_comp (g : Diffeo D D') (hU : U.Normal) (h : IsFace O u p q (U.map g.loops)) :
    IsFace O (g.symm ∘ u) (p.comp g.loops) (q.comp g.loops) U where
  injOn := g.symm.toDiffeomorph.injective.comp_injOn h.injOn
  point_notMem := by
    rintro ⟨x, hx, hxw⟩
    refine h.point_notMem ⟨x, hx, g.symm.toDiffeomorph.injective (hxw.trans g.symm.map_point.symm)⟩
  exists_copy γ hγ := by
    obtain ⟨γ', hγ'⟩ := h.exists_copy γ hγ
    exact ⟨γ'.mapDiffeomorph g.symm.toDiffeomorph, fun t => congrArg g.symm (hγ' t)⟩
  isTransverse {γ δ γ' δ'} hγO hδO hγ hδ ht := by
    have h1 := h.isTransverse (γ' := γ'.mapDiffeomorph g.toDiffeomorph)
      (δ' := δ'.mapDiffeomorph g.toDiffeomorph) hγO hδO
      (fun t => (congrArg g (hγ t)).trans (g.toDiffeomorph.apply_symm_apply _))
      (fun t => (congrArg g (hδ t)).trans (g.toDiffeomorph.apply_symm_apply _)) ht
    exact isTransverse_image (u := g.symm) (fun x _ => g.symm.toDiffeomorph.isLocalDiffeomorph x)
      g.symm.toDiffeomorph.injective.injOn (fun t => (g.toDiffeomorph.symm_apply_apply _).symm)
      (fun t => (g.toDiffeomorph.symm_apply_apply _).symm) h1
  isConnected_compl {S} hS hSO hc := by
    have h1 : (g.symm ∘ u '' S)ᶜ = g.symm '' (u '' S)ᶜ := by
      rw [image_comp]
      exact (image_compl_eq g.symm.toDiffeomorph.bijective).symm
    rw [h1]
    exact (h.isConnected_compl hS hSO hc).image _ g.symm.toDiffeomorph.continuous.continuousOn
  lens_le x hx := h.lens_le (Subgroup.mem_map_of_mem _ hx)
  exists_dual {S} hS hSO hc {γ} hγ {γ'} hγ' {s} hs := by
    obtain ⟨δ, hδw, hδ, hδt, hδS⟩ := h.exists_dual hS hSO hc hγ
      (γ' := γ'.mapDiffeomorph g.toDiffeomorph)
      (fun t => (congrArg g (hγ' t)).trans (g.toDiffeomorph.apply_symm_apply _)) hs
    have hr := δ.range_mapDiffeomorph g.symm.toDiffeomorph
    refine ⟨δ.mapDiffeomorph g.symm.toDiffeomorph, ?_, ?_, ?_, ?_⟩
    · rw [hr, ← g.symm.map_point]
      exact fun h1 => hδw ((g.symm.toDiffeomorph.injective.mem_set_image).1 h1)
    · refine (Body.bounds_map_iff hU g ?_).1 hδ
      rw [hr, ← image_comp]
      exact (image_congr fun x _ => g.toDiffeomorph.apply_symm_apply x).trans (image_id _)
    · exact isTransverse_image (u := g.symm)
        (fun x _ => g.symm.toDiffeomorph.isLocalDiffeomorph x)
        g.symm.toDiffeomorph.injective.injOn (fun t => (g.toDiffeomorph.symm_apply_apply _).symm)
        (fun t => rfl) hδt
    · rw [hr, image_comp]
      refine (image_inter g.symm.toDiffeomorph.injective).symm.trans ?_
      rw [hδS, image_singleton]
      exact congrArg _ (g.toDiffeomorph.symm_apply_apply _)
  killed {X n a} ha haO {G _ ψ} hψ hk {γ} hγ hX := by
    simp only [killed_symm_image_iff] at hk ⊢
    exact h.killed ha haO (hψ.comp g.symm) hk hγ hX
  exists_tower {X _ n a} ha haO := by
    obtain ⟨t, ht, htk⟩ := h.exists_tower ha haO
    refine ⟨.move g.symm t, ?_, fun {G _ ψ} hψ => ?_⟩
    · show t.IsOver _ _ ((foldHom (p.comp g.loops) (q.comp g.loops) X).comp g.symm.loops)
      rw [show foldHom (p.comp g.loops) (q.comp g.loops) X = (foldHom p q X).comp g.loops from rfl,
        MonoidHom.comp_assoc, g.loops_comp_symm, MonoidHom.comp_id]
      exact ht
    · simp only [killed_symm_image_iff]
      exact htk (hψ.comp g.symm)

end FurtherProofs.FloerNaturality

end
