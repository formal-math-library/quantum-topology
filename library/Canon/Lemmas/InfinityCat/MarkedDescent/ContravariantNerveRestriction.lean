import Canon.Lemmas.InfinityCat.MarkedDescent.ContravariantNerve

/-!
# Restriction of the index of a contravariant relative nerve

The relative nerve of a diagram restricted along a functor is the pullback of the relative nerve
along the nerve of the functor.  So a section restricts to a section.

## Main results

* `InfinityCat.relativeContravariantNerve.vertex_ext`: simplices of the restriction are determined
  by their chain and their image.
* `InfinityCat.relativeContravariantNerve.exists_section_restrict`: restriction of sections.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat.relativeContravariantNerve

variable {I J : Type u} [SmallCategory I] [SmallCategory J] {P : Jᵒᵖ ⥤ SSet.{u}} (F : I ⥤ J)

/-- A simplex of the restriction is determined by its chain and its image. -/
theorem vertex_ext {n : SimplexCategoryᵒᵖ} {x y : (relativeContravariantNerve (F.op ⋙ P)).obj n}
    (hp : (proj (F.op ⋙ P)).app n x = (proj (F.op ⋙ P)).app n y)
    (hm : (map F (𝟙 (F.op ⋙ P))).app n x = (map F (𝟙 (F.op ⋙ P))).app n y) : x = y := by
  obtain ⟨c, a, ha⟩ := x
  obtain ⟨d, b, hb⟩ := y
  obtain rfl : c = d := hp
  obtain ⟨-, h⟩ := ContravariantNerveSimplex.mk.inj hm
  obtain rfl : a = b := eq_of_heq h
  rfl

/-- The included values go to the included values. -/
theorem map_inclusion (i : I) {n : SimplexCategoryᵒᵖ} (x : (P.obj (op (F.obj i))).obj n) :
    (map F (𝟙 (F.op ⋙ P))).app n ((inclusion (F.op ⋙ P) i).app n x) =
      (inclusion P (F.obj i)).app n x :=
  simplex_ext (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      (F.map_id i).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)
    fun _ _ => eq_of_heq (map_eqToHom_heq P rfl _)

/-- **A section restricts along a functor.** -/
theorem exists_section_restrict {φ : nerve J ⟶ relativeContravariantNerve P}
    (hφ : φ ≫ proj P = 𝟙 _) :
    ∃ ψ : nerve I ⟶ relativeContravariantNerve (F.op ⋙ P),
      ψ ≫ proj _ = 𝟙 _ ∧ ψ ≫ map F (𝟙 _) = nerveMap F ≫ φ := by
  have hex : ∀ n (c : (nerve I).obj n), ∃ x : (relativeContravariantNerve (F.op ⋙ P)).obj n,
      (proj (F.op ⋙ P)).app n x = c ∧
        (map F (𝟙 (F.op ⋙ P))).app n x = φ.app n ((nerveMap F).app n c) := fun n c => by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hφ n) ((nerveMap F).app n c)
    revert h
    show (proj P).app n (φ.app n ((nerveMap F).app n c)) = _ → _
    generalize φ.app n ((nerveMap F).app n c) = s
    intro h
    obtain ⟨d, b, hb⟩ := s
    obtain rfl : d = (show ComposableArrows I n.unop.len from c) ⋙ F := h
    exact ⟨⟨c, b, hb⟩, rfl, rfl⟩
  choose x hp hm using hex
  refine ⟨{ app := fun n => ↾(x n), naturality := fun n m θ => ?_ }, ?_, ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun c => vertex_ext F ?_ ?_
    · exact (hp m _).trans ((congrArg ((nerve I).map θ) (hp n c)).symm.trans
        (NatTrans.naturality_apply (proj _) θ _).symm)
    · refine (hm m _).trans (Eq.trans ?_ (NatTrans.naturality_apply (map F _) θ _).symm)
      refine Eq.trans ?_ (congrArg ((relativeContravariantNerve P).map θ) (hm n c)).symm
      exact (congrArg (φ.app m) (NatTrans.naturality_apply (nerveMap F) θ c)).trans
        (NatTrans.naturality_apply φ θ _)
  · ext n c
    exact hp n c
  · ext n c
    exact hm n c

end InfinityCat.relativeContravariantNerve

end
