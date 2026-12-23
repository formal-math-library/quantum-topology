/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushPull.Theory.Components

/-!
# The surfaces whose restriction to the outgoing circles is representable

Flat `G`-connections with their gauge transformations are the functors from the fundamental groupoid
to `G`, and a map of groupoids is representable if it is faithful.

## Main results

* `FundamentalGroupoid.faithful_whiskeringLeft_map_iff`: restriction along a continuous map is
  faithful if and only if every path component meets the image.
* `KTheory.ConjugationTwisting.SurfaceType.exists_isTypeOf_iff_faithful`: restriction to the
  outgoing circles of a surface is faithful if and only if the surface has a type.
-/

open BordismB CategoryTheory

namespace FundamentalGroupoid

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The restriction of flat connections along a continuous map is faithful if and only if every path
component of the space contains a point of the image. -/
theorem faithful_whiskeringLeft_map_iff (f : C(X, Y)) (G : Type*) [Group G] [Nontrivial G] :
    ((Functor.whiskeringLeft _ _ (SingleObj G)).obj (map f)).Faithful ↔
      ∀ y, ∃ x, Joined (f x) y := by
  classical
  constructor
  · intro h y
    by_contra! hy
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    let F : FundamentalGroupoid Y ⥤ SingleObj G := (Functor.const _).obj (SingleObj.star G)
    let α : F ⟶ F :=
      { app := fun z => if Joined y z.as then g else 1
        naturality := fun z w p => by
          have hzw : Joined z.as w.as := p.exists_rep.elim fun q _ => ⟨q⟩
          have : Joined y z.as ↔ Joined y w.as := ⟨fun h => h.trans hzw, fun h => h.trans hzw.symm⟩
          simp only [this]
          exact (Category.id_comp _).trans (Category.comp_id _).symm }
    have hα : α = 𝟙 F := h.map_injective (by
      ext x
      exact if_neg fun hx => hy x.as hx.symm)
    exact hg ((if_pos (Joined.refl y)).symm.trans (congrArg (fun a : F ⟶ F => a.app ⟨y⟩) hα))
  · intro h
    refine ⟨fun {F F'} α β hαβ => ?_⟩
    ext y
    obtain ⟨x, ⟨p⟩⟩ := h y.as
    let q : (⟨f x⟩ : FundamentalGroupoid Y) ⟶ y := Quotient.mk _ p
    refine (cancel_epi (F.map q)).1 ?_
    rw [α.naturality, β.naturality]
    exact congrArg (fun a => NatTrans.app a ⟨x⟩ ≫ F'.map q) hαβ

end FundamentalGroupoid

namespace KTheory.ConjugationTwisting.SurfaceType

variable {p q : ℕ} (W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle q))

/-- A surface has a type if and only if each of its components has an outgoing circle. -/
theorem exists_isTypeOf_iff_surjective :
    (∃ T : SurfaceType p q, T.IsTypeOf W) ↔ Function.Surjective W.compOut := by
  classical
  constructor
  · rintro ⟨T, hT⟩ c
    obtain ⟨β, -, -, ho⟩ := hT.exists_equiv
    refine ⟨(circlesEquiv q).symm (T.outCircle ⟨β c, 0⟩), β.injective ?_⟩
    rw [ho, Equiv.symm_apply_apply]
  · intro h
    let e := Fintype.equivFin (ConnectedComponents W.carrier)
    let a : Fin p → Fin _ := fun j => e (W.compIn ((circlesEquiv p).symm j))
    let b : Fin q → Fin _ := fun k => e (W.compOut ((circlesEquiv q).symm k))
    have hb : ∀ i, Fintype.card {k // b k = i} - 1 + 1 = Fintype.card {k // b k = i} := fun i => by
      obtain ⟨c, hc⟩ := h (e.symm i)
      refine Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨circlesEquiv q c, ?_⟩)
      simp only [b, Equiv.symm_apply_apply, hc, Equiv.apply_symm_apply]
    have hf : ∀ i, (fun x => e (ConnectedComponents.mk x)) ⁻¹' {i} =
        (ConnectedComponents.mk ⁻¹' {e.symm i} : Set W.carrier) := fun i =>
      Set.ext fun x => e.eq_symm_apply.symm
    have hn : ∀ i, W.endCount (e.symm i) =
        Fintype.card {j // a j = i} + Fintype.card {k // b k = i} := fun i => by
      refine (Nat.card_congr (Equiv.subtypeSum.trans (Equiv.sumCongr
        ((circlesEquiv p).subtypeEquiv fun j => ?_)
          ((circlesEquiv q).subtypeEquiv fun j => ?_)))).trans
            (Nat.card_eq_fintype_card.trans Fintype.card_sum)
      · rw [mk_endCircles_inl, e.eq_symm_apply]
        simp only [a, Equiv.symm_apply_apply]
      · rw [mk_endCircles_inr, e.eq_symm_apply]
        simp only [b, Equiv.symm_apply_apply]
    have h0 : (0 : EuclideanHalfSpace 1) = Manifold.halfLineMk 0 :=
      (Manifold.val_zero_eq_zero_iff 0).1 rfl
    refine ⟨{ components := _
              genus i := W.genus (e.symm i)
              incoming i := Fintype.card {j // a j = i}
              outgoing i := Fintype.card {k // b k = i} - 1
              inCircle := (Equiv.sigmaCongrRight fun i =>
                (Fintype.equivFin {j // a j = i}).symm).trans (Equiv.sigmaFiberEquiv a)
              outCircle := (Equiv.sigmaCongrRight fun i =>
                (Fintype.equivFinOfCardEq (hb i).symm).symm).trans (Equiv.sigmaFiberEquiv b) },
      ⟨fun x => e (ConnectedComponents.mk x), (IsLocallyConstant.iff_isOpen_fiber.2
        fun i => (hf i).symm ▸ W.isOpen_fibre _).continuous⟩, fun i => ?_, fun x => ?_, fun x => ?_⟩
    · rw [hb, ← hn]
      exact (hf i).symm ▸ isTyped W (e.symm i)
    · rw [h0, ← circlesEquiv_mk]
      exact congrArg (fun c => e (W.compIn c))
        ((circlesEquiv p).symm_apply_apply (ConnectedComponents.mk x)).symm
    · rw [h0, ← circlesEquiv_mk]
      exact congrArg (fun c => e (W.compOut c))
        ((circlesEquiv q).symm_apply_apply (ConnectedComponents.mk x)).symm

/-- **The restriction `π₊` of flat connections to the outgoing circles is representable exactly for
the surfaces that have a type**, those with an outgoing circle on each component. -/
theorem exists_isTypeOf_iff_faithful (G : Type*) [Group G] [Nontrivial G] :
    (∃ T : SurfaceType p q, T.IsTypeOf W) ↔ ((Functor.whiskeringLeft _ _ (SingleObj G)).obj
      (FundamentalGroupoid.map (Colouring.outMap W))).Faithful := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) W.carrier
  rw [FundamentalGroupoid.faithful_whiskeringLeft_map_iff, exists_isTypeOf_iff_surjective]
  constructor
  · intro h y
    obtain ⟨c, hc⟩ := h (ConnectedComponents.mk y)
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have := ConnectedComponents.coe_eq_coe'.1 hc
    rw [← pathComponent_eq_connectedComponent] at this
    exact ⟨x, Joined.symm this⟩
  · intro h c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨x, hx⟩ := h y
    refine ⟨ConnectedComponents.mk x, ConnectedComponents.coe_eq_coe'.2 ?_⟩
    rw [← pathComponent_eq_connectedComponent]
    exact hx.symm

end KTheory.ConjugationTwisting.SurfaceType
