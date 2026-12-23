/-
From webs modulo the printed relations to the G2 spider.
-/
import Canon.Lemmas.WebCategory.MoreRelations
import Canon.Skein.Spider.G2Spider

/-!
# The two smallest faces with double legs

The source's printed list of relations between G2 webs gives no value to a face with double legs.
Both `Skein.G2.relations` and the G2 spider on both kinds of strands impose the values of the two
smallest such faces, so their relations are the same.

* `FurtherTheory.G2Spider.toSpider v`: the functor from the webs modulo `Skein.G2.relations` to the
  G2 spider.
-/

universe u

namespace FurtherTheory.G2Spider

open CategoryTheory PresentedBicategory Skein Skein.G2 Skein.PlanarWebSignature

variable {K : Type u} [CommRing K] (v : Kˣ)

/-- The relations between webs hold in the G2 spider. -/
theorem relations_le_faceRelations : relations v ≤ faceRelations v :=
  fun _ _ _ => .relation

/-- The G2 spider imposes no others. -/
theorem faceRelations_eq_relations : faceRelations v = relations v :=
  le_antisymm (fun _ _ _ h => match h with
    | .relation h => h
    | .doubleMonogon => .doubleMonogon
    | .doubleBigon => .doubleBigon) (relations_le_faceRelations v)

/-- The functor from webs modulo the relations to the G2 spider. -/
abbrev toSpider : PlanarWebCategory signature (relations v) ⥤ G2.Spider v :=
  PlanarWebCategory.moreRelations (relations_le_faceRelations v)

instance : (toSpider v).Faithful where
  map_injective {s t f g} e := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    obtain ⟨n, hn, rfl⟩ := Hom₂.exists_mk g
    exact Hom₂.mk_eq_mk_iff.2 (PlanarWebCategory.relSpan_mono
      (faceRelations_eq_relations v).le _ _ (Hom₂.mk_eq_mk_iff.1 e))

end FurtherTheory.G2Spider
