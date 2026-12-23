/-
Composites of births along a system of circles under diffeomorphisms.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Resolution
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BirthsAlong
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutInduces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.LiftedHoms

/-!
# Births along a system of circles under diffeomorphisms

A diffeomorphism carries a composite of births along a system of circles to one along the images of
the circles.

## Main results

* `FurtherProofs.FloerNaturality.BendTheory.Arrow.IsAlong.map`.
-/

noncomputable section

open CategoryTheory Set Function Canon
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F₀ F F' : BasedSurface} {G H : Type*} [Group G] [Group H] {c : Set (Set F)}

namespace Cut.Induces

variable {K : Cut F} {K' : Cut F'} {g : Diffeo F F'} {h : Diffeo K.base K'.base}
  (hK : K.Induces K' g h)
include hK

/-- Dual circles are carried to dual circles. -/
theorem exists_dual (e : K.Dual) : ∃ e' : K'.Dual, g '' e.curve.range = e'.curve.range := by
  have hr := e.curve.range_mapDiffeomorph g.toDiffeomorph
  refine ⟨⟨e.curve.mapDiffeomorph g.toDiffeomorph, ?_, SimpleClosedCurve.IsTransverse.of_range_eq
    (e.isTransverse.mapDiffeomorph g.toDiffeomorph)
    (((K.curve.range_mapDiffeomorph g.toDiffeomorph).trans hK.image_curve).symm) rfl, ?_⟩, hr.symm⟩
  · rw [hr]
    rintro ⟨x, hx, h⟩
    exact e.notMem (g.toDiffeomorph.injective (h.trans g.map_point.symm) ▸ hx)
  · obtain ⟨x, hx⟩ := e.crossing
    refine ⟨g x, ?_⟩
    rw [hr, ← hK.image_curve]
    exact (image_inter g.toDiffeomorph.injective).symm.trans
      ((congrArg (g '' ·) hx).trans image_singleton)

/-- The other circles of a system are carried to the other circles. -/
theorem image_after (hc : F.IsCircleSystem c) (hKc : K.curve.range ∈ c) :
    (h '' ·) '' K.after c = K'.after ((g '' ·) '' c) := by
  have h1 : (g '' ·) '' c \ {K'.curve.range} = (g '' ·) '' (c \ {K.curve.range}) := by
    rw [← hK.image_curve, image_sdiff (f := (g '' ·))
      (image_injective.2 g.toDiffeomorph.injective), image_singleton]
  rw [after, after, h1, image_image, image_image]
  refine image_congr fun S hS => ?_
  refine (image_image _ _ _).trans (Eq.trans ?_ (image_image _ _ _).symm)
  exact image_congr fun x hx => hK.apply_toFun x (hc.subset_compl hKc hS hx)

end Cut.Induces

namespace BendTheory.Arrow

variable {C : Type u} [Category.{v} C] {T : BendTheory C} {P : T.Pair F₀}
  {ι : FundamentalGroup F₀ F₀.point →* G} {κ : G →* H} {ρ : FundamentalGroup F F.point →* G}
  {x : T.Arrow P F}

/-- **Births along circles are carried to births along the images of the circles.** -/
theorem IsAlong.map (h : IsAlong ι κ P ρ c x) (hc : F.IsCircleSystem c) (g : Diffeo F F')
    {ρ₂ : FundamentalGroup F' F'.point →* G} (hρ₂ : ρ₂.comp g.loops = ρ) :
    IsAlong ι κ P ρ₂ ((g '' ·) '' c) (x.move g) := by
  induction h generalizing F' with
  | @move F ρ g₀ h =>
    rw [image_empty, ← move_trans]
    refine .move _ ?_
    rw [Diffeo.loops_trans, ← MonoidHom.comp_assoc, hρ₂, h]
  | @handle F ρ c K e ρ' x hK hρ he hx ih =>
    have hc' := hc.image g
    obtain ⟨K', hK'⟩ := hc'.exists_cut (mem_image_of_mem _ hK)
    have hmem : K'.curve.range ∈ (g '' ·) '' c := hK' ▸ mem_image_of_mem _ hK
    obtain ⟨k, h, hk, hkU, hkh⟩ := Cut.exists_induces (K := K) (K' := K') g hK'.symm
      (hc'.isOpen_others K') (hc'.subset_others hmem)
    obtain ⟨e', he'⟩ := hkh.exists_dual e
    have h1 : (((g.trans k) '' ·) '' c) = (g '' ·) '' c := image_congr fun S hS => by
      by_cases h : S = K.curve.range
      · rw [h, hkh.image_curve, hK']
      · refine image_congr fun y hy => hkU (g y) fun h' => h' ⟨_, ⟨mem_image_of_mem _ hS, fun h' =>
          h (image_injective.2 g.toDiffeomorph.injective ?_)⟩, mem_image_of_mem _ hy⟩
        exact (mem_singleton_iff.1 h').trans hK'
    have h2 : (x.handle K e).move g = (x.move h).handle K' e' := by
      rw [← move_handle hkh he', move_trans, move_of_isTrivial hk]
    have h3 : ρ₂.comp (g.trans k).loops = ρ := by
      rw [Diffeo.loops_trans, Diffeo.loops_of_isTrivial hk, MonoidHom.id_comp, hρ₂]
    have h4 : (ρ'.comp h.symm.loops).comp h.loops = ρ' := by
      rw [MonoidHom.comp_assoc, h.loops_symm_comp, MonoidHom.comp_id]
    rw [h2]
    refine .handle K' e' hmem (ρ' := ρ'.comp h.symm.loops) (hkh.lifts (by rwa [h3, h4])) ?_ ?_
    · refine (Body.bounds_comap_iff inferInstance (g.trans k) he').1 ?_
      rwa [MonoidHom.comap_ker, MonoidHom.comp_assoc, h3]
    · rw [← h1, ← hkh.image_after hc hK]
      exact ih (hc.after hK) h h4

end BendTheory.Arrow

end FurtherProofs.FloerNaturality

end
