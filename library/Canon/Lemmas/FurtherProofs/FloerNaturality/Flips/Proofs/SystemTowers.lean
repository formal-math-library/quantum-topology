/-
Surgery on the circles of a system gives a tower of handles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BirthsAlong
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CarriedDuals
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutCocycles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutSquares
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ExchangeSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SurgeryLifts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.TowerComposites

/-!
# Towers from systems of circles

Let the circles of a system die under a homomorphism of the fundamental group of a based surface,
and let each of them have a dual circle off the others that dies in a further space. Surgery on the
circles, one after another, is a tower of handles, and off the circles it is an embedding.

## Main definitions

* `FurtherProofs.FloerNaturality.IsSurgeryMap`: the map of a surgery, off the circles.

## Main results

* `FurtherProofs.FloerNaturality.BasedSurface.IsCircleSystem.exists_tower`: the tower.
-/

noncomputable section

open Set Function Canon Canon.SimpleClosedCurve FloerAnalysis
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' F'' : BasedSurface} {G H : Type*} [Group G] [Group H]

/-- Off the set `A` the map `m` embeds the based surface `F` in `F'`, and keeps the orientation. -/
structure IsSurgeryMap (A : Set F) (m : F → F') : Prop where
  map_point : m F.point = F'.point
  injOn : InjOn m Aᶜ
  isLocalDiffeomorphAt : ∀ x ∉ A, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ m x
  preserves : ∀ x ∉ A,
    PreservesOrientationAt F.surface.orientation F'.surface.orientation m x

/-- The identity embeds a surface. -/
theorem isSurgeryMap_id : IsSurgeryMap (∅ : Set F) (id : F → F) where
  map_point := rfl
  injOn := injOn_id _
  isLocalDiffeomorphAt x _ := (Diffeomorph.refl (𝓡 2) F ∞).isLocalDiffeomorph x
  preserves x _ := preservesOrientationAt_id x

/-- One surgery after another. -/
theorem IsSurgeryMap.comp {A B : Set F} {A' : Set F'} {m : F → F'} {m' : F' → F''}
    (h' : IsSurgeryMap A' m') (h : IsSurgeryMap A m) (hAB : A ⊆ B) (hB : ∀ x ∉ B, m x ∉ A') :
    IsSurgeryMap B (m' ∘ m) where
  map_point := (congrArg m' h.map_point).trans h'.map_point
  injOn x hx y hy hxy := h.injOn (fun h => hx (hAB h)) (fun h => hy (hAB h))
    (h'.injOn (hB x hx) (hB y hy) hxy)
  isLocalDiffeomorphAt x hx :=
    (h.isLocalDiffeomorphAt x fun h => hx (hAB h)).comp _ _ (h'.isLocalDiffeomorphAt _ (hB x hx))
  preserves x hx := (h'.preserves _ (hB x hx)).comp (h.preserves x fun h => hx (hAB h))
    ((h'.isLocalDiffeomorphAt _ (hB x hx)).mdifferentiableAt (by simp))
    ((h.isLocalDiffeomorphAt x fun h => hx (hAB h)).mdifferentiableAt (by simp))

/-- The map of the surgery on one circle. -/
theorem Cut.isSurgeryMap (K : Cut F) :
    IsSurgeryMap (F' := K.base) K.curve.range K.cap.toFun where
  map_point := rfl
  injOn := K.cap.leftInvOn.injOn
  isLocalDiffeomorphAt _ hx := K.isLocalDiffeomorphAt_toFun hx
  preserves _ hx := K.cap.preservesOrientationAt _ hx

/-- **The tower of a system of circles.** -/
theorem BasedSurface.IsCircleSystem.exists_tower {c : Set (Set F)} (hc : F.IsCircleSystem c)
    {κ : G →* H} {ρ : FundamentalGroup F F.point →* G}
    (hρ : ∀ γ : SimpleClosedCurve (𝓡 2) F, γ.range ∈ c → Body.Bounds ρ.ker γ)
    (he : ∀ K : Cut F, K.curve.range ∈ c → ∃ e : K.Dual,
      (∀ S ∈ c, S ≠ K.curve.range → Disjoint e.curve.range S) ∧
        Body.Bounds (κ.comp ρ).ker e.curve) :
    ∃ (F₀ : BasedSurface) (m : F → F₀) (ρ₀ : FundamentalGroup F₀ F₀.point →* G) (t : Tower F₀ F),
      IsSurgeryMap (⋃₀ c) m ∧ t.IsOver ρ₀ κ ρ ∧
      (∀ (p : Path F.point F.point) (q : Path F₀.point F₀.point), (∀ s, p s ∉ ⋃₀ c) →
        (∀ s, q s = m (p s)) → ρ (FundamentalGroup.fromPath (.mk p)) =
          ρ₀ (FundamentalGroup.fromPath (.mk q))) ∧
      (∀ g, Surface.IsOfType F₀ g 0 0 → Surface.IsOfType F (g + c.ncard) 0 0) ∧
      ∀ {A : Type} [Group A] {φ : F → F → A}, F.IsCocycle φ →
        (t.Extends φ ↔ ∀ S ∈ c, Killed φ S) := by
  induction hn : c.ncard generalizing F with
  | zero =>
    obtain rfl : c = ∅ := (ncard_eq_zero hc.finite).1 hn
    refine ⟨F, id, ρ, .refl, ?_, rfl, fun p q _ hq => ?_, fun g hg => hg, fun _ => ?_⟩
    · rw [sUnion_empty]
      exact isSurgeryMap_id
    · rw [show p = q from Path.ext (funext fun s => (hq s).symm)]
    · simp [Tower.Extends]
  | succ n ih =>
    obtain ⟨S, hS⟩ : c.Nonempty := nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨K, rfl⟩ := hc.exists_cut hS
    obtain ⟨ρ', hρ'⟩ := K.exists_lifts (hρ K.curve hS)
    obtain ⟨e, hec, heb⟩ := he K hS
    have hinj := K.cap.leftInvOn.injOn
    have hcard : (K.after c).ncard = n := by
      have h1 : (K.after c).ncard = (c \ {K.curve.range}).ncard :=
        InjOn.ncard_image fun S hS' S' hS'' h =>
          (hinj.image_eq_image_iff (hc.subset_compl hS hS') (hc.subset_compl hS hS'')).1 h
      rw [h1, ncard_sdiff_singleton_of_mem hS, hn, Nat.add_sub_cancel]
    have h₁ : ∀ γ : SimpleClosedCurve (𝓡 2) K.base, γ.range ∈ K.after c → Body.Bounds ρ'.ker γ := by
      rintro γ' ⟨S, hS', hγ'⟩
      obtain ⟨γ, rfl⟩ := hc.exists_curve S hS'.1
      exact (hρ'.bounds_iff (disjoint_left.2 (hc.subset_compl hS hS')) hγ').2 (hρ γ hS'.1)
    have h₂ : ∀ L : Cut K.base, L.curve.range ∈ K.after c → ∃ d : L.Dual,
        (∀ S ∈ K.after c, S ≠ L.curve.range → Disjoint d.curve.range S) ∧
          Body.Bounds (κ.comp ρ').ker d.curve := by
      rintro L ⟨S, hS', hL⟩
      obtain ⟨K', rfl⟩ := hc.exists_cut hS'.1
      obtain ⟨e', he', hb⟩ := he K' hS'.1
      have heK := he' _ hS fun h => hS'.2 h.symm
      obtain ⟨d, hd⟩ := e'.exists_isCarried (K' := K) heK
        (disjoint_left.2 (hc.subset_compl hS hS')) hL.symm
      refine ⟨d, ?_, ((hρ'.comp κ).bounds_iff heK hd.image_curve).2 hb⟩
      rintro _ ⟨S, hS₁, rfl⟩ hne
      rw [← hd.image_curve]
      refine disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      have h1 := hinj (hc.subset_compl hS hS₁ hy) (disjoint_left.1 heK hx) hxy
      refine disjoint_left.1 (he' S hS₁.1 fun h => hne ?_) hx (h1 ▸ hy)
      rw [h]
      exact hL
    obtain ⟨F₀, m, ρ₀, t, hm, ht, hl, hg, hk⟩ := ih (hc.after hS) h₁ h₂ hcard
    refine ⟨F₀, m ∘ K.cap.toFun, ρ₀, .handle K e t, hm.comp K.isSurgeryMap ?_ ?_,
      ⟨ρ', ht, hρ', heb⟩, fun p q hp hq => ?_, fun g h0 => ?_, fun hφ => ?_⟩
    · exact subset_sUnion_of_mem hS
    · rintro x hx ⟨_, ⟨S, hS', rfl⟩, y, hy, hxy⟩
      exact hx ⟨S, hS'.1, hinj (hc.subset_compl hS hS' hy) (fun h => hx ⟨_, hS, h⟩) hxy ▸ hy⟩
    · have hpK : ∀ s, p s ∉ K.curve.range := fun s h => hp s ⟨_, hS, h⟩
      rw [hρ'.apply_eq p (K.loop p hpK) hpK fun s => rfl]
      refine hl _ _ (fun s => ?_) hq
      rintro ⟨_, ⟨S, hS', rfl⟩, y, hy, hxy⟩
      exact hp s ⟨S, hS'.1, hinj (hc.subset_compl hS hS' hy) (hpK s) hxy ▸ hy⟩
    · rw [← add_assoc]
      exact K.isOfType_succ (hcard ▸ hg g h0)
    · rw [← Cut.exists_cocycle_iff hc hS hφ]
      exact exists₂_congr fun φ' u => and_congr_right fun h => and_congr_right fun _ => hk h

end FurtherProofs.FloerNaturality

end
