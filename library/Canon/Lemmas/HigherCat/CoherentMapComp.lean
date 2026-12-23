import Canon.Lemmas.HigherCat.ArrowFunctor
import Canon.Lemmas.HigherCat.CoherentReindex

/-!
# Composing the maps of spaces of coherent transformations

The map induced on the n-uple simplicial spaces of coherent transformations by a functor of shapes
and two natural transformations is functorial in these data.

## Main results

* `HigherCat.coherentHom.map_map`: composites.
* `HigherCat.coherentHom.map_congr`: equal data give equal maps.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

variable {n : ℕ} {D D' D'' : Type} [SmallCategory D] [SmallCategory D'] [SmallCategory D'']
  {P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ} {P' : D' ⥤ (Fin n → SimplexCategory)ᵒᵖ}
  {P'' : D'' ⥤ (Fin n → SimplexCategory)ᵒᵖ} {F G : D ⥤ SSet.{u}} {F' G' : D' ⥤ SSet.{u}}
  {F'' G'' : D'' ⥤ SSet.{u}}

/-- The maps of spaces of coherent transformations compose. -/
theorem coherentHom.map_map (Φ : D' ⥤ D) (h : Φ ⋙ P = P') (α : F' ⟶ Φ ⋙ F) (β : Φ ⋙ G ⟶ G')
    (Ψ : D'' ⥤ D') (h' : Ψ ⋙ P' = P'') (α' : F'' ⟶ Ψ ⋙ F') (β' : Ψ ⋙ G' ⟶ G'') :
    coherentHom.map Φ h α β ≫ coherentHom.map Ψ h' α' β' =
      coherentHom.map (Ψ ⋙ Φ) ((congrArg (Ψ ⋙ ·) h).trans h' : (Ψ ⋙ Φ) ⋙ P = P'')
        (α' ≫ Functor.whiskerLeft Ψ α) (Functor.whiskerLeft Ψ β ≫ β') := by
  subst h h'
  refine NatTrans.ext (funext fun k => SSet.hom_ext fun q =>
    ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext ?_)
  funext m σ
  ext p ⟨⟨x, c⟩, t⟩
  obtain ⟨⟨g⟩⟩ := c
  rfl

/-- Equal functors of shapes with matching transformations give equal maps. -/
theorem coherentHom.map_congr {Φ Φ' : D' ⥤ D} (e : Φ = Φ') (h : Φ ⋙ P = P')
    (α : F' ⟶ Φ ⋙ F) (β : Φ ⋙ G ⟶ G') :
    coherentHom.map Φ h α β =
      coherentHom.map Φ' (e ▸ h : Φ' ⋙ P = P')
        (α ≫ eqToHom (congrArg (· ⋙ F) e)) (eqToHom (congrArg (· ⋙ G) e).symm ≫ β) := by
  subst e
  simp

/-- The functor of a transformation that is the identity in the second component, followed by the
second projection, is the second projection followed by that component. -/
theorem arrowFunctor_comp_eq_snd {E : Type} [SmallCategory E] {J : Type} [SmallCategory J]
    {T : D ⥤ J} {A B : D ⥤ E} (η : A ⟶ B) (Q : E ⥤ J) (hA : A ⋙ Q = T) (hB : B ⋙ Q = T)
    (hη : ∀ d, Q.map (η.app d) = eqToHom ((Functor.congr_obj hA d).trans
      (Functor.congr_obj hB d).symm)) :
    arrowFunctor η ⋙ Q = CategoryTheory.Prod.snd (Fin 2) D ⋙ T := by
  refine CategoryTheory.Functor.hext (fun X => ?_) fun X Y f => ?_
  · obtain ⟨i, d⟩ := X
    fin_cases i
    · exact Functor.congr_obj hA d
    · exact Functor.congr_obj hB d
  · obtain ⟨i, d⟩ := X
    obtain ⟨j, d'⟩ := Y
    obtain ⟨f, g⟩ := f
    fin_cases i <;> fin_cases j
    · exact HEq.trans (heq_of_eq ((congrArg Q.map (Category.id_comp _)).trans rfl))
        (Functor.hcongr_hom hA g)
    · refine HEq.trans (heq_of_eq (Q.map_comp _ _)) ?_
      subst hA
      change Q.map (η.app d) ≫ (B ⋙ Q).map g ≍ (A ⋙ Q).map g
      rw [hη d]
      exact (eqToHom_comp_heq _ _).trans (Functor.hcongr_hom hB g)
    · exact absurd (leOfHom f) (Fin.not_le.2 Nat.one_pos)
    · exact HEq.trans (heq_of_eq ((congrArg Q.map (Category.id_comp _)).trans rfl))
        (Functor.hcongr_hom hB g)

end HigherCat
