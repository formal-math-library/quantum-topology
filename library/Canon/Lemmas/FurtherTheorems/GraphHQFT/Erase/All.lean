/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Descend
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Comp
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Cut
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Refl

/-!
# Several coupons erased at once

Let some coupons of an upright graph have one input and one output, such that no two of them are
neighbours.  Then the graph refines one without these coupons, with every colouring for which they
carry isomorphisms.

## Main results

* `FurtherTheorems.GraphHQFT.UprightGraph.IsTied.exists_erased`: the graph without these coupons.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightGraph

variable {V W : HQFT.Cobordism.{0} 2} {Γ : UprightGraph W}

/-- An upright graph each of whose arcs meets a coupon refines its graph with cut arcs. -/
def IsTied.coarsening (h : Γ.IsTied) : Γ.Refinement Γ.toCut.toUpright id where
  continuous := continuous_id
  injective := injective_id
  mapsTo_boundary := mapsTo_id _
  mapsTo_support := by
    rintro _ (hv | hv)
    · obtain ⟨c, hv⟩ := mem_iUnion.1 hv
      exact .inl (mem_iUnion.2 ⟨Γ.couponEquiv c, hv⟩)
    · obtain ⟨r, hv⟩ := mem_iUnion.1 hv
      exact .inr (mem_iUnion.2 ⟨Γ.strandArc r, hv⟩)
  arc := (Equiv.ofBijective _ h.bijective_strandArc).symm
  coupon := Γ.couponEquiv
  injective_coupon := Γ.couponEquiv.injective
  size_eq _ := rfl
  arc_leg top c i := (Equiv.symm_apply_eq _).2 (Γ.strandArc_legStrand top ⟨c, i⟩).symm
  coupon_eq _ _ _ := rfl
  arc_eq r q hq := ⟨q.2.1, hq.2.1, congrArg (fun r => Γ.arc r q)
    ((Equiv.ofBijective _ h.bijective_strandArc).apply_symm_apply r).symm⟩
  size_inserted c hc := (hc (Γ.couponEquiv.surjective c)).elim
  arc_inserted c hc := (hc (Γ.couponEquiv.surjective c)).elim
  coupon_inserted c hc := (hc (Γ.couponEquiv.surjective c)).elim

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

theorem Refinement.ColouringIso.isIso_hom {Γ' : UprightGraph W} {Γ : UprightGraph V} {j : V.W → W.W}
    {E : Γ'.Refinement Γ j} {g' : C(↥Γ'.supportᶜ, X)} {g : C(↥Γ.supportᶜ, X)} {hg : Agree j g' g}
    {u' : Γ'.Colouring φ g' S} {u : Γ.Colouring φ g S} (Φ : E.ColouringIso hg u' u) {c : Γ.Coupon}
    (h : IsIso (u'.hom (E.coupon c))) : IsIso (u.hom c) := by
  have h' := Φ.hom_comp c
  rw [← Iso.inv_comp_eq] at h'
  let F := S.action.F (E.couponElem hg φ (u'.couponTrack (E.coupon c)) (u.couponTrack c))
  have : IsIso (F.map (u.hom c)) := by
    rw [← h']
    infer_instance
  exact isIso_of_reflects_iso _ F

theorem Refinement.exists_between {Γ' Δ : UprightGraph W} (F : Γ'.Refinement Δ id)
    {g' : C(↥Γ.supportᶜ, X)} {g : C(↥Δ.supportᶜ, X)} (hg : Agree id g' g) :
    ∃ g₁ : C(↥Γ'.supportᶜ, X), Agree id g' g₁ ∧ Agree id g₁ g :=
  ⟨g.comp (.inclusion fun _ hw h => hw (F.mapsTo_support h)), fun w' w h => hg w' ⟨w, _⟩ h,
    fun _ _ h => congrArg g (Subtype.ext h)⟩

/-- A coupon below which there is another one can be erased. -/
theorem isErasable_toCut {c : Γ.Coupon} (hc : Γ.size c = 1)
    (h : ∀ i, ∃ a : Γ.Slot, a.1 ≠ c ∧ Γ.leg true a = Γ.leg false ⟨c, i⟩) :
    Γ.toCut.IsErasable (Γ.couponEquiv.symm c) false := by
  obtain ⟨c, rfl⟩ := Γ.couponEquiv.surjective c
  rw [Equiv.symm_apply_apply]
  obtain ⟨⟨d, i⟩, hd, hi⟩ := h ⟨0, Γ.size_pos _⟩
  obtain ⟨d, rfl⟩ := Γ.couponEquiv.surjective d
  have hp : Γ.toCut.perm (Γ.toCut.first c) = ⟨d, i⟩ :=
    Γ.perm_eq (a := Γ.toCut.first c) (b := ⟨d, i⟩) hi
  refine ⟨hc, fun h' => hd ?_, not_not.2 ?_⟩
  · have h'' := (Γ.toCut.perm_above c).symm.trans ((congrArg _ h').trans hp)
    exact congrArg (fun a => Γ.couponEquiv a.1) h''.symm
  · exact (congrArg (Γ.slotArc true) hp).trans hi

/-- **Coupons that are no neighbours are erased.** -/
theorem IsTied.exists_erased (ht : Γ.IsTied) (J : Set Γ.Coupon) (hs : ∀ c ∈ J, Γ.size c = 1)
    (hJ : ∀ c ∈ J, ∀ i, ∃ c' ∉ J, ∃ i', Γ.leg true ⟨c', i'⟩ = Γ.leg false ⟨c, i⟩) :
    ∃ (Δ : UprightGraph W) (E : Γ.Refinement Δ id), Δ.IsTied ∧ range E.coupon = Jᶜ ∧
      ∀ {g' : C(↥Γ.supportᶜ, X)} {g : C(↥Δ.supportᶜ, X)} (hg : Refinement.Agree id g' g)
        (u' : Γ.Colouring φ g' S), (∀ c ∈ J, IsIso (u'.hom c)) →
          ∃ u : Δ.Colouring φ g S, Nonempty (E.ColouringIso hg u' u) := by
  induction hn : J.ncard generalizing Γ with
  | zero =>
    obtain rfl := (ncard_eq_zero J.toFinite).1 hn
    exact ⟨Γ, .refl Γ, ht, by simp [Refinement.refl], fun hg u' _ =>
      Refinement.exists_colouring_of_bijective _ hg bijective_id surjective_id u'⟩
  | succ n ih =>
    obtain ⟨D, hD⟩ : J.Nonempty := nonempty_of_ncard_ne_zero (by omega)
    have h := isErasable_toCut (hs D hD) fun i => by
      obtain ⟨c', hc', i', h⟩ := hJ D hD i
      exact ⟨⟨c', i'⟩, fun h : c' = D => hc' (h.symm ▸ hD), h⟩
    let E : Γ.Refinement h.erase.toUpright id := ht.coarsening.comp h.refinement
    have hE : range E.coupon = {D}ᶜ := by
      ext c
      obtain ⟨c, rfl⟩ := Γ.couponEquiv.surjective c
      refine ⟨?_, fun hc => ?_⟩
      · rintro ⟨c', hc'⟩ hc
        exact (Γ.toCut.keep _ c').2 (Γ.couponEquiv.injective (hc'.trans
          (hc.trans (Γ.couponEquiv.apply_symm_apply D).symm)))
      · exact ⟨(Γ.toCut.keep _).symm ⟨c, fun h' => hc (h' ▸ Γ.couponEquiv.apply_symm_apply D)⟩,
          congrArg (fun c : {c // c ≠ _} => Γ.couponEquiv c.1)
            ((Γ.toCut.keep _).apply_symm_apply _)⟩
    have hJD : Jᶜ ⊆ range E.coupon := hE ▸ compl_subset_compl.2 (singleton_subset_iff.2 hD)
    obtain ⟨Δ, F, hΔ, hF, H⟩ := ih h.erase.isTied_toUpright (E.coupon ⁻¹' J)
      (fun c hc => (E.size_eq c).symm.trans (hs _ hc)) (fun c hc i => by
        obtain ⟨c', hc', i', e⟩ := hJ _ hc (i.cast (E.size_eq c).symm)
        obtain ⟨c', rfl⟩ := hJD hc'
        exact ⟨c', hc', i'.cast (E.size_eq c'), (E.arc_leg true c' i').symm.trans
          ((congrArg E.arc e).trans (E.arc_leg false c _))⟩)
      (by
        rw [← ncard_image_of_injective _ E.injective_coupon, image_preimage_eq_inter_range, hE,
          ← Set.sdiff_eq, ncard_sdiff_singleton_of_mem hD, hn, Nat.add_sub_cancel])
    refine ⟨Δ, E.comp F, hΔ, ?_, fun {g' g} hg u' hi => ?_⟩
    · refine (range_comp E.coupon F.coupon).trans ?_
      rw [hF, ← preimage_compl, image_preimage_eq_inter_range, inter_eq_left.2 hJD]
    · obtain ⟨g₁, hg₁, hg₂⟩ := F.exists_between hg
      obtain ⟨g₀, hg₀, hg₀₁⟩ := h.refinement.exists_between hg₁
      obtain ⟨u₀, ⟨Φ₀⟩⟩ := ht.coarsening.exists_colouring_of_bijective hg₀ (Equiv.bijective _)
        Γ.couponEquiv.surjective u'
      obtain ⟨u₁, ⟨Φ₁⟩⟩ := h.exists_colouring hg₀₁ u₀ (Φ₀.isIso_hom (hi _ (by
        rwa [← Γ.couponEquiv.apply_symm_apply D] at hD)))
      have Φ : E.ColouringIso hg₁ u' u₁ := Φ₀.comp hg₀ hg₀₁ hg₁ Φ₁
      obtain ⟨u, ⟨Φ₂⟩⟩ := H hg₂ u₁ fun c hc => Φ.isIso_hom (hi _ hc)
      exact ⟨u, ⟨Φ.comp hg₁ hg₂ hg Φ₂⟩⟩

end FurtherTheorems.GraphHQFT.UprightGraph

end
