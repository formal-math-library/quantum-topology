import Canon.Bridge.Proofs.InfinityCat.PointwiseColimit.Arrows
import Canon.Lemmas.InfinityCat.CommaCylinder

/-!
# The arrows between two maps and their comma object

For maps `j : C ⟶ P` and `t : T ⟶ P` of simplicial sets, `SSet.arrowsInto j t` has as simplices the
triples of a simplex of `C`, a simplex of `T` and a cylinder in `P` between their images. It is
isomorphic to the comma object `SSet.comma j t`, and the isomorphism respects the two projections
and the cylinder.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial

namespace Published3.Links

/-- `SSet.arrowsInto j t` is the comma object of `j` and `t`. -/
theorem exists_arrowsInto_iso_comma {C P T : SSet.{u}} (j : C ⟶ P) (t : T ⟶ P) :
    ∃ e : (arrowsInto j t : SSet.{u}) ≅ comma j t,
      e.hom ≫ comma.toProd j t = lift (arrowsInto.src j t) (arrowsInto.tgt j t) ∧
        commaCylinder e.hom = arrowsInto.cyl j t := by
  obtain ⟨d, hd, hd'⟩ := exists_commaCylinder_eq (p := j) (q := t)
    (lift (arrowsInto.src j t) (arrowsInto.tgt j t)) (arrowsInto.cyl j t)
    (by rw [lift_fst_assoc, arrowsInto.ι₀_cyl]) (by rw [lift_snd_assoc, arrowsInto.ι₁_cyl])
  let L : comma j t ⟶ (arrowsInto j t : SSet.{u}) :=
    arrowsInto.ofCyl (comma.toProd j t ≫ fst _ _) (comma.toProd j t ≫ snd _ _)
      (commaCylinder (𝟙 _))
      (by rw [ι₀_commaCylinder, Category.id_comp, Category.assoc])
      (by rw [ι₁_commaCylinder, Category.id_comp, Category.assoc])
  have h₁ : L ≫ arrowsInto.src j t = comma.toProd j t ≫ fst _ _ := arrowsInto.ofCyl_src _ _ _ _ _
  have h₂ : L ≫ arrowsInto.tgt j t = comma.toProd j t ≫ snd _ _ := arrowsInto.ofCyl_tgt _ _ _ _ _
  have h₃ : L ▷ Δ[1] ≫ arrowsInto.cyl j t = commaCylinder (𝟙 _) := arrowsInto.ofCyl_cyl _ _ _ _ _
  refine ⟨⟨d, L, arrowsInto.hom_ext ?_ ?_ ?_, comma_hom_ext ?_ ?_⟩, hd', hd⟩
  · rw [Category.assoc, h₁, reassoc_of% hd', lift_fst, Category.id_comp]
  · rw [Category.assoc, h₂, reassoc_of% hd', lift_snd, Category.id_comp]
  · rw [comp_whiskerRight, Category.assoc, h₃, ← commaCylinder_comp, Category.comp_id, hd,
      id_whiskerRight, Category.id_comp]
  · rw [commaCylinder_comp, hd, h₃]
  · rw [Category.assoc, hd', comp_lift, h₁, h₂, Category.id_comp]
    exact (lift_comp_fst_snd _)

end Published3.Links
