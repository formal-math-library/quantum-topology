import Canon.ClassicalLanglands.ConnectionFamily
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant

/-!
# Translations of torsors under commutative groups

For a commutative group the translation of a torsor by a point of the base is a map of torsors
over the identity. Translations by points of `S` commute with every connection along `X` on a
torsor on `X × S`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_act_eq`: two points over one point differ by a point of
  the group.
* `AlgebraicGeometry.SchemeTorsor.exists_translation`: translations.
* `AlgebraicGeometry.SchemeTorsor.commutes_translation`: they commute with connections.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Z : Over B}

/-- Two points of a torsor over one point of the base differ by a point of the group. -/
theorem exists_act_eq (P : SchemeTorsor G Y) {p q : Z ⟶ P.tot}
    (h : p ≫ P.proj = q ≫ P.proj) : ∃ g : Z ⟶ G, lift p g ≫ P.act = q := by
  refine ⟨P.isPullback.lift q p h.symm ≫ snd P.tot G, ?_⟩
  have e : lift p (P.isPullback.lift q p h.symm ≫ snd P.tot G) =
      P.isPullback.lift q p h.symm := by
    ext1
    · rw [lift_fst, IsPullback.lift_snd]
    · rw [lift_snd]
  rw [e, IsPullback.lift_fst]

variable [IsCommMonObj G]

/-- **The translation of a torsor by a point of the base.** -/
theorem exists_translation (Q : SchemeTorsor G Y) (g : Y ⟶ G) {f : Y ⟶ Y} (hf : f = 𝟙 Y) :
    ∃ a : MapOver f Q Q, a.hom = lift (𝟙 Q.tot) (Q.proj ≫ g) ≫ Q.act := by
  subst hf
  have hp : (lift (𝟙 Q.tot) (Q.proj ≫ g) ≫ Q.act) ≫ Q.proj = Q.proj ≫ 𝟙 Y := by
    rw [Category.assoc, Q.act_proj, lift_fst_assoc, Category.id_comp, Category.comp_id]
  have ha : Q.act ≫ lift (𝟙 Q.tot) (Q.proj ≫ g) ≫ Q.act =
      lift (fst _ _ ≫ lift (𝟙 Q.tot) (Q.proj ≫ g) ≫ Q.act) (snd _ _) ≫ Q.act := by
    simp only [comp_lift_assoc, Category.comp_id, reassoc_of% Q.act_proj]
    have e : lift (fst Q.tot G) (snd Q.tot G) = 𝟙 _ := lift_fst_snd
    rw [← Q.action.act_mul, mul_comm, Q.action.act_mul, e, Category.id_comp]
  exact ⟨⟨_, isPullback_of_equivariant _ hp ha, ha⟩, rfl⟩

omit [IsCommMonObj G] in
/-- The inverse image of a translation is the translation by the inverse image. -/
theorem pulledBack_translation {Q : SchemeTorsor G Y} {g : Y ⟶ G} {f : Y ⟶ Y} (hf : f = 𝟙 Y)
    {a : MapOver f Q Q} (ha : a.hom = lift (𝟙 Q.tot) (Q.proj ≫ g) ≫ Q.act) (p : Z ⟶ Y)
    {g' : Z ⟶ Z} (hg : g' = 𝟙 Z) (w : g' ≫ p = p ≫ f) :
    (a.pulledBack p p g' w).hom =
      lift (𝟙 (Q.pullback p).tot) ((Q.pullback p).proj ≫ p ≫ g) ≫ (Q.pullback p).act := by
  subst hg hf
  refine (Q.isPullback_pullbackFst p).hom_ext ?_ ?_
  · rw [MapOver.pulledBack_fst, ha, Category.assoc, act_pullbackFst, comp_lift_assoc,
      comp_lift_assoc, lift_fst_assoc, lift_snd, Category.comp_id, Category.id_comp,
      reassoc_of% pullbackFst_proj]
  · rw [MapOver.pulledBack_proj, Category.assoc, (Q.pullback p).act_proj, lift_fst_assoc,
      Category.id_comp, Category.comp_id]

variable {X T : Over B} [IsSeparated X.hom]

omit [IsCommMonObj G] in
/-- **Translations by points of the base commute with connections.** -/
theorem commutes_translation {Q : SchemeTorsor G (X ⊗ T)} (g : T ⟶ G)
    {a : MapOver (X ◁ 𝟙 T) Q Q}
    (ha : a.hom = lift (𝟙 Q.tot) (Q.proj ≫ snd X T ≫ g) ≫ Q.act) (c : Q.ConnectionAlongFst) :
    a.Commutes (firstOver X ◁ 𝟙 T) (whisker_exchange (firstSnd X) (𝟙 T))
      (whisker_exchange (firstFst X) (𝟙 T)) c.iso c.iso := by
  rw [MapOver.Commutes, pulledBack_translation (whiskerLeft_id X T) ha _ (whiskerLeft_id _ T),
    pulledBack_translation (whiskerLeft_id X T) ha _ (whiskerLeft_id _ T), Category.assoc,
    c.iso.hom.act_hom, comp_lift_assoc, comp_lift_assoc, lift_fst_assoc, lift_snd,
    Category.comp_id, Category.id_comp, reassoc_of% c.iso.hom.hom_proj,
    whiskerRight_snd_assoc, whiskerRight_snd_assoc]

end AlgebraicGeometry.SchemeTorsor

end
