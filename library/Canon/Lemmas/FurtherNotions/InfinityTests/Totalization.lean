import Canon.Lemmas.InfinityCat.DeltaCocones
import Canon.Lemmas.InfinityCat.PreservedColimitNerve
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# A functor with the right value at a totalisation and the wrong projections

The limit of the inclusion of `Δ` in the category with an initial object adjoined is that object.
The functor to types that is `ℕ` everywhere and sends the maps from the adjoined object to the
successor does not preserve this limit, although its value at the adjoined object is a limit of the
image of the inclusion: the projections are the identities.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The limit of a functor of categories is the apex of a limit cone over its nerve. -/
theorem exists_isLimitOfDiagram_of_isLimit {J D : Type u} [Category.{v} J] [Category.{v} D]
    {F : J ⥤ D} (c : Cone F) (hc : IsLimit c) :
    ∃ d : ConeOver (nerveMap F), IsLimitOfDiagram (nerveMap F) d ∧
      coneApex d = nerveEquiv.symm c.pt := by
  have h := ((isColimitCocone_nerveCocone_iff c.op).2 ⟨hc.op⟩).comp_iso (SSet.nerveOppositeIso D)
  have h' := h.iso_comp (SSet.nerveOppositeIso J).symm
  obtain ⟨c', hc', ha⟩ := exists_coconeCylinder_eq (p := opFunctor.map (nerveMap F)) _ _
    ((ι₀_comp_assoc _ _).trans (by
      rw [← Category.assoc ι₀, ι₀_nerveCocone, Iso.symm_hom, Iso.inv_comp_eq]
      rfl)) h'.1
  obtain ⟨d, rfl⟩ := exists_cone_coneOpIso _ c'
  refine ⟨d, (isLimitCone_iff_isColimitCocone_coneOpIso _ _ d).2
    (IsColimitCocone.sset (by rwa [hc', ha])), ?_⟩
  have e := congrArg (fun t => t.app (op ⦋0⦌) (opObjEquiv.symm d))
    (coneOpIso_hom_snd _ (nerveMap F))
  exact opObjEquiv.symm.injective (e.symm.trans ha)

/-- The functor that is `ℕ` everywhere and sends the maps from the adjoined object to the
successor and all others to the identity. -/
abbrev succToNat : WithInitial (DeltaN.{1} 1) ⥤ Type :=
  WithInitial.lift ((Functor.const _).obj ℕ) (fun _ => ↾Nat.succ) fun _ _ _ => rfl

/-- The cone over the constant functor `ℕ` with identities as projections. -/
def succToNatCone : Cone (WithInitial.incl ⋙ succToNat) where
  pt := ℕ
  π := { app := fun _ => 𝟙 ℕ }

/-- It does not preserve the limit of the inclusion of `Δ`. -/
theorem not_mapsToLimit_succToNat {c : ConeOver (nerveMap (WithInitial.incl (C := DeltaN.{1} 1)))}
    (hc : IsLimitOfDiagram _ c) : ¬ MapsToLimit (nerveMap succToNat) c := by
  intro h
  obtain ⟨⟨pt, π⟩, -, ⟨hF⟩⟩ := (exists_preservedLimit_nerve_iff succToNat _).1 ⟨c, hc, h⟩
  obtain rfl : pt = .star := DeltaN.cone_pt_eq_star ⟨pt, π⟩
  have e := ConcreteCategory.congr_hom (hF.fac succToNatCone (DeltaN.of fun _ => ⦋0⦌)) (0 : ℕ)
  exact absurd e (Nat.succ_ne_zero _)

/-- The value at the limit is nevertheless a limit of the image, for other projections. -/
theorem exists_isLimitOfDiagram_succToNat :
    ∃ c : ConeOver (nerveMap (WithInitial.incl (C := DeltaN.{1} 1))),
      IsLimitOfDiagram _ c ∧ ∃ c' : ConeOver (nerveMap WithInitial.incl ≫ nerveMap succToNat),
        coneApex c' = (nerveMap succToNat).app _ (coneApex c) ∧ IsLimitOfDiagram _ c' := by
  obtain ⟨c, hc, ha⟩ := exists_isLimitOfDiagram_of_isLimit _ DeltaN.isLimitStarCone
  let X : DeltaN.{1} 1 := DeltaN.of fun _ => ⦋0⦌
  have h : IsLimit succToNatCone :=
    { lift := fun s => s.π.app X
      fac := fun s Y => s.w (show X ⟶ Y from fun _ => SimplexCategory.const _ _ 0)
      uniq := fun s m hm => hm X }
  obtain ⟨c', hc', ha'⟩ := exists_isLimitOfDiagram_of_isLimit _ h
  exact ⟨c, hc, c', ha'.trans (by rw [ha]; rfl), hc'⟩

end InfinityCat
