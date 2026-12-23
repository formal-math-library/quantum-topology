/-
Restriction of G2 spider functors to single strands.
-/
import Canon.Lemmas.FurtherTheory.G2Spider.Subcategory
import Canon.Skein.Spider.G2Functor

/-!
# Restriction to single strands

The inclusion of the spider on single strands into that on both kinds of strands is a linear
monoidal functor, and a functor on the latter restricts to one on the former.

* `FurtherNotions.G2Spider.inclusionCoreMonoidal`: the monoidal structure of the inclusion.
* `FurtherNotions.G2Spider.restrict`: the restriction.
-/

open CategoryTheory MonoidalCategory PresentedBicategory QuantumGroup

namespace FurtherNotions.G2Spider

open Skein Skein.G2 Skein.PlanarWebSignature
open FurtherTheory.G2Spider (inclusion singleWord_append embedSingle_whisk)

noncomputable section

universe u

variable {K : Type u} [CommRing K] (v : Kˣ)

/-- The monoidal structure of the inclusion: a word of single strands is a word of strands. -/
def inclusionCoreMonoidal : (inclusion v).CoreMonoidal where
  εIso := Iso.refl _
  μIso X Y := eqToIso (congrArg PlanarWebCategory.mk (singleWord_append X.word Y.word).symm)
  μIso_hom_natural_left {X Y} f Z := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    change _ ≫ eqToHom (congrArg PlanarWebCategory.mk (singleWord_append Y.word Z.word).symm) =
      eqToHom (congrArg PlanarWebCategory.mk (singleWord_append X.word Z.word).symm) ≫ _
    rw [PlanarWebCategory.eqToHom_eq_homMk, PlanarWebCategory.eqToHom_eq_homMk]
    exact Hom₂.mk_congr ((mul_one _).trans
      ((embedSingle_whisk [] Z.word m).symm.trans (one_mul _).symm))
  μIso_hom_natural_right {Y Y'} X f := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    change _ ≫ eqToHom (congrArg PlanarWebCategory.mk (singleWord_append X.word Y'.word).symm) =
      eqToHom (congrArg PlanarWebCategory.mk (singleWord_append X.word Y.word).symm) ≫ _
    rw [PlanarWebCategory.eqToHom_eq_homMk, PlanarWebCategory.eqToHom_eq_homMk]
    exact Hom₂.mk_congr ((mul_one _).trans
      ((embedSingle_whisk X.word [] m).symm.trans (one_mul _).symm))
  associativity X Y Z := by
    change eqToHom (congrArg PlanarWebCategory.mk (singleWord_append X.word Y.word).symm) ▷ _ ≫
        eqToHom (congrArg PlanarWebCategory.mk
          (singleWord_append (X.word ++ Y.word) Z.word).symm) ≫
          (inclusion v).map (eqToHom (congrArg PlanarWebCategory.mk
            (List.append_assoc X.word Y.word Z.word))) =
      eqToHom (congrArg PlanarWebCategory.mk (List.append_assoc (singleWord X.word)
        (singleWord Y.word) (singleWord Z.word))) ≫
        _ ◁ eqToHom (congrArg PlanarWebCategory.mk (singleWord_append Y.word Z.word).symm) ≫
          eqToHom (congrArg PlanarWebCategory.mk
            (singleWord_append X.word (Y.word ++ Z.word)).symm)
    simp only [PlanarWebCategory.eqToHom_eq_homMk]
    exact Hom₂.mk_congr (by simp)
  left_unitality X := by
    change eqToHom (congrArg PlanarWebCategory.mk (List.nil_append (singleWord X.word))) =
      𝟙 _ ▷ _ ≫ eqToHom (congrArg PlanarWebCategory.mk (singleWord_append [] X.word).symm) ≫
        (inclusion v).map (eqToHom (congrArg PlanarWebCategory.mk (List.nil_append X.word)))
    simp only [PlanarWebCategory.eqToHom_eq_homMk]
    exact Hom₂.mk_congr (by simp)
  right_unitality X := by
    change eqToHom (congrArg PlanarWebCategory.mk (List.append_nil (singleWord X.word))) =
      _ ◁ 𝟙 _ ≫ eqToHom (congrArg PlanarWebCategory.mk (singleWord_append X.word []).symm) ≫
        (inclusion v).map (eqToHom (congrArg PlanarWebCategory.mk (List.append_nil X.word)))
    simp only [PlanarWebCategory.eqToHom_eq_homMk]
    exact Hom₂.mk_congr (by simp)

instance : (inclusion v).Monoidal :=
  (inclusionCoreMonoidal v).toMonoidal

instance : (inclusion v).Additive where
  map_add {X Y f g} := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    obtain ⟨n, hn, rfl⟩ := Hom₂.exists_mk g
    exact Hom₂.mk_congr (map_add _ _ _)

instance : (inclusion v).Linear K where
  map_smul {X Y} f r := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    exact Hom₂.mk_congr (map_smul _ _ _)

/-- A vertex of single strands is a vertex. -/
theorem inclusion_map_vertex : (inclusion v).map (PlanarWebCategory.vertex (singleRelations v) ()) =
    PlanarWebCategory.vertex (relations v) none := by
  rw [PlanarWebCategory.vertex, PlanarWebCategory.vertex, PlanarWebCategory.eqToHom_eq_homMk,
    PlanarWebCategory.eqToHom_eq_homMk]
  exact Hom₂.mk_congr (by simp [embedSingle, layer, singlePiece])

/-- The restriction of an interpretation to webs of single strands. -/
def restrict {K : Type} [Field K] {q : Kˣ} [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]
    (Φ : SpiderFunctor q signature) : SpiderFunctor q singleSignature :=
  let F : PlanarWebCategory signature (relations q) ⥤
      Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2)) := Φ.functor
  have : F.Additive := Φ.additive
  have : F.Linear K := Φ.linear
  letI : F.Monoidal := Φ.monoidal
  { functor := inclusion q ⋙ F
    strandIso := fun _ => Φ.strandIso Strand.single
    map_vertex_ne_zero := fun h => Φ.map_vertex_ne_zero (i := none)
      ((congrArg F.map (inclusion_map_vertex q)).symm.trans h) }

end

end FurtherNotions.G2Spider
