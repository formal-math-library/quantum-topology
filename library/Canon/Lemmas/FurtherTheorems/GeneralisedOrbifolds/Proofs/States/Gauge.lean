/-
Automorphisms of the colours of a system of tetrahedra.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.OwnerWeights.SystemGauge

/-!
# Automorphisms of the colours of a system

An automorphism of the colour of a glued face may be put at the coupon on either side of the face.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.isGraphMap_gauge`: automorphisms at all glued faces.
-/

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open DGGPR RibbonGraphB DefectTQFT DefectTQFT.TetraSystem DefectTQFT.RT
open FieldTheoryResults.Orbifold FieldTheoryResults.Orbifold.Gauge

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

/-- Automorphisms that agree as arrows give one triple. -/
theorem triple_eq_of_arrow {C : Type u} [Category.{v} C] {X Y : C} {f : X ≅ X} {g : Y ≅ Y}
    (h : Arrow.mk f.hom = Arrow.mk g.hom) : (⟨X, X, f⟩ : IsoGraph (𝟭 C)) = ⟨Y, Y, g⟩ := by
  obtain rfl : X = Y := congrArg (fun a => a.left) h
  exact triple_ext (Arrow.mk_injective _ _ h)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [BraidedCategory C]
  [RigidCategory C] {k : Type v} [Field k] [Linear k C] [IsAlgClosed k] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- **Automorphisms of the colours at glued faces keep the map.** -/
theorem isGraphMap_gauge (hθ : TensorCat.IsModular k θ) (hr : r ^ 2 = TensorCat.premodularDim k θ)
    (Z : RTTheory k θ r) {d d' : T.DualData C} (φ : ∀ a, d.obj a ≅ d.obj a)
    (hmate : ∀ a b, T.mate a = some b → Arrow.mk (φ a).hom = Arrow.mk (φ b).hom)
    (hfree : ∀ a, T.mate a = none → φ a = Iso.refl _) (hobj : d'.obj = d.obj)
    (hc : ∀ t, Arrow.mk (d'.coupon t) =
      Arrow.mk (((φ (t, T.port t false 0)).inv ⊗ₘ (φ (t, T.port t false 1)).inv) ≫ d.coupon t ≫
        ((φ (t, T.port t true 0)).hom ⊗ₘ (φ (t, T.port t true 1)).hom)))
    {n : ℤ} {m : Z.obj S ⟶ Z.obj S'} (h : d.IsGraphMap Z.map n m) :
    d'.IsGraphMap Z.map n m := by
  obtain ⟨X, hX, f⟩ := d'
  obtain rfl : X = d.obj := hobj
  obtain ⟨e, hB, q, q', hT, hd, G, hq, hq', hin, hout, hG, rfl⟩ := h
  let R := (d.map e hB).ribbons hT hd
  have hd' : ((⟨d.obj, hX, f⟩ : T.DualData C).map e hB).MarksMatch := ⟨hd.free, hd.bottom, hd.top⟩
  let R' := ((⟨d.obj, hX, f⟩ : T.DualData C).map e hB).ribbons hT hd'
  obtain ⟨F⟩ := R.exists_reading
  let F' : R'.Reading :=
    { map := F.map, dom := F.dom, isOpen_dom := F.isOpen_dom, points_subset := F.points_subset
      contMDiffOn := F.contMDiffOn, injOn := F.injOn, bijective := F.bijective
      preserves := F.preserves, upward := F.upward, mem_openCube := F.mem_openCube
      bottom := F.bottom, top := F.top, bottom_injective := F.bottom_injective
      top_injective := F.top_injective, bottom_mem := F.bottom_mem, top_mem := F.top_mem
      scale := F.scale, scale_pos := F.scale_pos, width := F.width, width_pos := F.width_pos
      scale_width := F.scale_width, bottomMap := F.bottomMap, bottomSet := F.bottomSet
      topMap := F.topMap, topSet := F.topSet, bottomMap_spec := F.bottomMap_spec
      bottom_product := F.bottom_product, topMap_spec := F.topMap_spec
      top_product := F.top_product }
  let M : DecoratedCobordism S S' := ⟨V, F.cobordismGraph, n⟩
  let ψ : ∀ r : Fin (T.map e hB).dualGraph.ribbons, d.obj (T.arcEquiv.symm r).1 ≅
    d.obj (T.arcEquiv.symm r).1 := fun r => φ (T.arcEquiv.symm r).1
  have key := map_recolour_eq hθ hr Z M ψ (fun b hb => ?_)
    (fun t => R'.colouring.coupon t) (fun t g hg => ?_)
  · refine ⟨e, hB, q, q', hT, hd', F'.cobordismGraph, hq, hq', hin, hout,
      F'.figure_cobordismGraph, ?_⟩
    refine (Z.isGraphTQFT.1.map_congr ⟨V, G, n⟩ M ⟨Diffeomorph.refl _ _ _,
      CGP.isBordismEquiv_refl _, (BordismFigure.map_id_eq _).trans
        (hG.trans F.figure_cobordismGraph.symm), rfl⟩).trans (key.symm.trans ?_)
    rfl
  · obtain ⟨a, ha, rfl⟩ := (T.map e hB).isFree_iff.1 hb
    refine hfree _ ?_
    show T.mate (T.arcEquiv.symm (T.arcEquiv (T.arcOf a))).1 = none
    rw [Equiv.symm_apply_apply, T.arcOf_of_isArc (Or.inr ha)]
    exact ha
  · let col : Fin T.dualGraph.ribbons → IsoGraph (𝟭 C) := fun r => ⟨_, _, ψ r⟩
    have harc : ∀ a, Arrow.mk (φ (T.arcOf a).1).hom = Arrow.mk (φ a).hom := fun a => by
      by_cases h : T.IsArc a
      · rw [T.arcOf_of_isArc h]
      · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (not_or.1 h).2
        rw [T.arcOf_val_of_not h hb, hmate a b hb]
    have eb : ∀ top, T.dualGraph.baseColour col t top =
        (⟨_, _, φ (t, T.port t top 0)⟩ : IsoGraph (𝟭 C)) ⊗ ⟨_, _, φ (t, T.port t top 1)⟩ :=
      fun top => by
        refine (baseColour_dualGraph col t top).trans (congrArg₂ _ ?_ ?_) <;>
          refine triple_eq_of_arrow (Eq.trans ?_ (harc _)) <;>
          exact congrArg (fun a : T.Arc => Arrow.mk (φ a.1).hom) (by simp [baseAt])
    have h₁ := arrow_mk_map_eqToHom (IsoGraph.fst (F := 𝟭 C)) (eb false) (eb true) g
    have h₂ := arrow_mk_map_eqToHom (IsoGraph.snd (F := 𝟭 C)) (eb false) (eb true) g
    refine h₂.symm.trans
      ((congrArg Arrow.mk (snd_map_pair _ _ _ _ _ (f := d.coupon t) ?_)).trans ?_)
    · exact Arrow.mk_injective _ _ (h₁.trans (hg.trans (Assembly.arrow_mk_eqToHom _ _ _)))
    · exact (hc t).symm.trans (Assembly.arrow_mk_eqToHom _ _ _).symm

end FurtherTheorems.GeneralisedOrbifolds

end
