import Canon.Lemmas.InfinityCat.CoherentExtension
import Canon.Lemmas.InfinityCat.CoherentRetract

/-!
# Strictly coCartesian morphisms and isomorphisms

In a simplicial category, a strictly coCartesian morphism followed by an isomorphism is
strictly coCartesian: composition with an isomorphism is a bijection on the simplices of the
mapping objects.

* `CoherentNerve.IsStrictlyCoCartesian.comp_iso`
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {D : Type w} [Category D]

/-- A strictly coCartesian morphism followed by an isomorphism is strictly coCartesian. -/
theorem IsStrictlyCoCartesian.comp_iso {G : C ⥤ D} {X Y Y' : C} {e : X ⟶ Y}
    (he : IsStrictlyCoCartesian G e) (g : Y ≅ Y') : IsStrictlyCoCartesian G (e ≫ g.hom) := by
  intro Z β d x hx
  have hx' : Over G (G.map e ≫ (G.map g.hom ≫ β)) x := by
    rwa [G.map_comp, Category.assoc] at hx
  obtain ⟨y', ⟨hy'o, hy'c⟩, hy'u⟩ := he Z (G.map g.hom ≫ β) d x hx'
  refine ⟨sComp (constSimplex g.inv d) y', ⟨?_, ?_⟩, ?_⟩
  · have h := (over_constSimplex G g.inv d).sComp hy'o
    rwa [← Category.assoc, ← G.map_comp, g.inv_hom_id, G.map_id, Category.id_comp] at h
  · rw [← sComp_constSimplex, sComp_assoc, ← sComp_assoc (constSimplex g.hom d),
      sComp_constSimplex, g.hom_inv_id, constSimplex_id, sId_comp, hy'c]
  · rintro y₁ ⟨hy₁o, hy₁c⟩
    have h1 : sComp (constSimplex g.hom d) y₁ = y' :=
      hy'u _ ⟨(over_constSimplex G g.hom d).sComp hy₁o, by
        rw [← sComp_assoc, sComp_constSimplex, hy₁c]⟩
    rw [← h1, ← sComp_assoc, sComp_constSimplex, g.inv_hom_id, constSimplex_id, sId_comp]

end CoherentNerve
