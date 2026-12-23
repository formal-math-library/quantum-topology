import Canon.Lemmas.StatementNotions.InducedBundle.TrivialFamily
import Canon.StatementNotions.InducedBundle

/-!
# Automorphisms under extension of the structure group

Extension of the structure group along a monomorphism loses no morphism. On the trivial family an
automorphism given by a function `σ` becomes trivial exactly when the homomorphism kills `σ`.

## Main results

* `FurtherNotions.BorelBundle.faithful_inducedBundle`
* `FurtherNotions.BorelBundle.map_translation_eq_id_iff`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  AlgebraicGeometry.SchemeTorsor LanglandsTheory.BunPicard
open scoped MonObj

namespace FurtherNotions.BorelBundle

variable {B : Scheme.{u}} {C G G' : Over B} [GrpObj G] [GrpObj G'] [IsAffineHom G'.hom]
  [Flat G'.hom] [LocallyOfFinitePresentation G'.hom] (φ : G ⟶ G') [IsMonHom φ]

/-- Two points of a torsor over one point of the base agree if their images in the torsor induced
along a monomorphism do. -/
theorem eq_of_toInducedAlong_eq [Mono φ] {Y D : Over B} {E : SchemeTorsor G Y} {x y : D ⟶ E.tot}
    (hp : x ≫ E.proj = y ≫ E.proj) (h : x ≫ toInducedAlong φ E = y ≫ toInducedAlong φ E) :
    x = y := by
  obtain ⟨g, hg, -⟩ := E.existsUnique_translation x y hp
  have h₁ : lift (x ≫ toInducedAlong φ E) (g ≫ φ) ≫ (inducedAlong φ E).act =
      x ≫ toInducedAlong φ E := by
    have := lift x g ≫= act_toInducedAlong φ E
    rw [reassoc_of% hg, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, ← h] at this
    exact this.symm
  have h₂ : g ≫ φ = 1 := by
    refine ((inducedAlong φ E).existsUnique_translation (x ≫ toInducedAlong φ E)
      (x ≫ toInducedAlong φ E) rfl).unique h₁ ?_
    exact (inducedAlong φ E).action.act_one_point _
  have h₃ : g = 1 := (cancel_mono φ).1 (h₂.trans (MonObj.one_comp φ).symm)
  rw [← hg, h₃]
  exact (E.action.act_one_point x).symm

/-- Extension of the structure group along a monomorphism is faithful. -/
theorem faithful_inducedBundle [Mono φ] : (StatementNotions.inducedBundle C φ).Faithful where
  map_injective {a b} f g h := by
    let Φ := StatementNotions.inducedBundle C φ
    have hb : f.base = g.base := congrArg (fun m : Φ.obj a ⟶ Φ.obj b => Bun.Hom.base m) h
    have hm : (inducedMapOver φ f.map).hom = (inducedMapOver φ g.map).hom :=
      congrArg (fun m : Φ.obj a ⟶ Φ.obj b => (Bun.Hom.map m).hom) h
    refine Bun.Hom.ext' hb (eq_of_toInducedAlong_eq φ ?_ ?_)
    · rw [f.map.isPullback.w, g.map.isPullback.w, hb]
    · rw [← toInducedAlong_inducedMapOver, hm, toInducedAlong_inducedMapOver]

/-- The automorphism of the trivial family given by a function `σ` induces the identity exactly when
the homomorphism kills `σ`. -/
theorem map_translation_eq_id_iff [Flat G.hom] [LocallyOfFinitePresentation G.hom] {S : Over B}
    (σ : C ⊗ S ⟶ G) :
    (StatementNotions.inducedBundle C φ).map (Bun.translation (𝟙 S) σ) = 𝟙 _ ↔ σ ≫ φ = 1 := by
  obtain ⟨e, -, h⟩ := StatementNotions.exists_iso_inducedAlong_trivial (C := C) φ
  have hσ := h (𝟙 S) σ
  constructor
  · intro h'
    have h₁ : Bun.translation (𝟙 S) (σ ≫ φ) = 𝟙 _ := by
      rw [← cancel_epi (e S).hom, ← hσ, Category.comp_id]
      exact (congrArg (· ≫ (e S).hom) h').trans (Category.id_comp _)
    exact (Bun.existsUnique_translation (𝟙 _)).unique (h₁.symm : _ = Bun.translation (𝟙 S) _)
      (Bun.translation_one S).symm
  · intro h'
    rw [h', Bun.translation_one, Category.comp_id] at hσ
    exact (cancel_mono (e S).hom).1 (hσ.trans (Category.id_comp _).symm)

end FurtherNotions.BorelBundle
