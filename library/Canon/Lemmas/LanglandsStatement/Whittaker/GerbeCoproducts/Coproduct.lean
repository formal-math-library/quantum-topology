import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Isom

/-!
# Coproducts of points of the gerbe of square roots

Two points of the gerbe whose images in the prestack have a coproduct have one themselves: the
isomorphisms of their roots over that coproduct, over an algebra finite over its algebra.

## Main results

* `LanglandsStatement.SquareRootPoint.exists_coproduct`: the coproduct.
-/

noncomputable section

universe u

open CategoryTheory

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **Coproducts in the gerbe.** If the images of two points have a coproduct, so do the points,
over an algebra finite over that of the coproduct of the images. -/
theorem SquareRootPoint.exists_coproduct (Qa Qb : SquareRootPoint L) {c : X.obj}
    (m : Qa.point ⟶ c) (n : Qb.point ⟶ c)
    (hc : ∀ {z : X.obj} (f : Qa.point ⟶ z) (g : Qb.point ⟶ z), ∃! t : c ⟶ z,
      m ≫ t = f ∧ n ≫ t = g) :
    ∃ (C : SquareRootPoint L) (M : Qa ⟶ C) (N : Qb ⟶ C),
      (∀ {Y : SquareRootPoint L} (f : Qa ⟶ Y) (g : Qb ⟶ Y), ∃! t : C ⟶ Y,
        M ≫ t = f ∧ N ≫ t = g) ∧
      ∃ π : c ⟶ C.point, (X.p.map π).hom.toRingHom.Finite ∧ m ≫ π = M.point ∧
        n ≫ π = N.point := by
  obtain ⟨Q₂, ν, e, hν⟩ := Qb.exists_lift_iso (X.p.map n)
  obtain ⟨θ, hθ, hθn⟩ := X.exists_factor n ν.point e.hom hν
  obtain ⟨C, M, μ, hM, hfin, huniv⟩ := Qa.exists_isom Q₂ (m ≫ θ)
  refine ⟨C, M, ν ≫ μ, fun {Y} f g => ?_, θ ≫ μ.point, ?_,
    by rw [hM, Category.assoc], by rw [comp_point, reassoc_of% hθn]⟩
  swap
  · rw [Functor.map_comp, hθ]
    exact hfin.comp (RingHom.Finite.of_surjective e.hom.hom.toRingHom
      (CommAlgCat.algEquivOfIso e).surjective)
  obtain ⟨t, ⟨htm, htn⟩, htu⟩ := hc f.point g.point
  obtain ⟨g₂, hg₂, hνg₂⟩ := (squareRootGerbe L).exists_factor ν g (e.inv ≫ X.p.map t) (by
    change X.p.map g.point = X.p.map ν.point ≫ e.inv ≫ X.p.map t
    rw [hν, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, htn])
  replace hg₂ : X.p.map g₂.point = e.inv ≫ X.p.map t := hg₂
  have hθg : θ ≫ g₂.point = t := by
    have hn : n ≫ θ ≫ g₂.point = n ≫ t := by
      rw [htn, ← Category.assoc, hθn]
      exact congrArg Hom.point hνg₂
    have hp : X.p.map (θ ≫ g₂.point) = X.p.map t := by
      rw [Functor.map_comp, hθ, hg₂, Iso.hom_inv_id_assoc]
    exact X.hom_ext_of_factor n hp hn
  obtain ⟨χ, ⟨hχM, hχμ⟩, hχu⟩ := huniv f g₂ (by rw [Category.assoc, hθg, htm])
  refine ⟨χ, ⟨hχM, ?_⟩, fun t' ⟨ht₁, ht₂⟩ => hχu t' ⟨ht₁, ?_⟩⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (ν ≫ ·) hχμ).trans hνg₂)
  have ht : θ ≫ μ.point ≫ t'.point = t := htu _ ⟨by
      rw [← ht₁, comp_point, hM]
      simp only [Category.assoc], by
      rw [← ht₂, comp_point, comp_point, reassoc_of% hθn]
      simp only [Category.assoc]⟩
  refine (squareRootGerbe L).hom_ext_of_factor ν ?_
    ((Category.assoc _ _ _).symm.trans (ht₂.trans hνg₂.symm))
  change X.p.map (μ ≫ t').point = X.p.map g₂.point
  rw [hg₂, ← ht, comp_point, Functor.map_comp, Functor.map_comp X.p θ, hθ,
    Iso.inv_hom_id_assoc, Functor.map_comp]

end LanglandsStatement

end
