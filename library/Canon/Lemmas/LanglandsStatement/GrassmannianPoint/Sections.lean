import Canon.Lemmas.LanglandsTheory.CartanPosition.Torsor
import Canon.Lemmas.MainEquivalence.Hecke.GluedClass

/-!
# Trivialised torsors with a section

A torsor with a section is trivial, so its trivialisation over a part is the section moved by a
point `c` of the group there.  Moved by a further point `d` it extends to a section if and only if
`c * d` is the restriction of a point of the group.

## Main results

* `LanglandsStatement.GrassmannianPoint.exists_toClass_eq_ofSection`
* `LanglandsStatement.GrassmannianPoint.exists_section_iff_mul`
* `LanglandsStatement.GrassmannianPoint.exists_section_iff`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.TrivialisedTorsor (ofSection toClass_eq_iff exists_section_of_toClass_eq)
open scoped MonObj

namespace LanglandsStatement.GrassmannianPoint

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {U Y : Over B} {j : U ⟶ Y}

/-- Two points of the group move a section one after the other. -/
theorem lift_lift_act (Q : SchemeTorsor G Y) {T : Over B} (x : T ⟶ Q.tot) (g h : T ⟶ G) :
    lift (lift x g ≫ Q.act) h ≫ Q.act = lift x (g * h) ≫ Q.act :=
  (Q.action.act_mul x g h).symm

/-- Inverse images of products. -/
theorem inv_comp_eq {U' Y' : Over B} {j' : U' ⟶ Y'} {d : Y' ⟶ Y} {e : U' ⟶ U} (w : e ≫ j = j' ≫ d)
    {c m : U ⟶ G} {a b : Y ⟶ G} (h : c⁻¹ = (j ≫ a) * m * (j ≫ b)) :
    (e ≫ c)⁻¹ = (j' ≫ d ≫ a) * (e ≫ m) * (j' ≫ d ≫ b) := by
  rw [← GrpObj.comp_inv, h, MonObj.comp_mul, MonObj.comp_mul, reassoc_of% w, reassoc_of% w]

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- A trivialised torsor with a section on the whole base is the trivial one with the point of the
group that moves the section to the trivialisation. -/
theorem exists_toClass_eq_ofSection (E : TrivialisedTorsor G j) {s : Y ⟶ E.torsor.tot}
    (hs : s ≫ E.torsor.proj = 𝟙 Y) :
    ∃ c : U ⟶ G, E.toClass = (ofSection j c).toClass := by
  obtain ⟨c, hc, -⟩ := LanglandsTheory.existsUnique_lift_act E.torsor (j ≫ s) E.triv
    (by rw [Category.assoc, hs, Category.comp_id, E.triv_proj])
  refine ⟨c, (toClass_eq_iff.2 ⟨(E.torsor.ofPoint s hs).toIso rfl, ?_⟩).symm⟩
  rw [SchemeTorsor.MapOver.toIso_hom_hom]
  refine Eq.trans ?_ hc
  show lift j c ≫ lift (fst Y G ≫ s) (snd Y G) ≫ E.torsor.act = _
  rw [comp_lift_assoc, lift_fst_assoc, lift_snd]

/-- The trivialisation of the trivial torsor by `c`, moved by `d`, extends to a section exactly if
`c * d` is the restriction of a point of the group. -/
theorem exists_section_iff_mul {c d : U ⟶ G} :
    (∃ (E : TrivialisedTorsor G j) (s : Y ⟶ E.torsor.tot),
        E.toClass = (ofSection j c).toClass ∧ s ≫ E.torsor.proj = 𝟙 Y ∧
          j ≫ s = lift E.triv d ≫ E.torsor.act) ↔ ∃ b : Y ⟶ G, j ≫ b = c * d := by
  constructor
  · rintro ⟨E, s, hE, hs, h⟩
    obtain ⟨s₀, hs₀, hc⟩ := exists_section_of_toClass_eq hE
    obtain ⟨b, rfl, -⟩ := LanglandsTheory.existsUnique_lift_act E.torsor s₀ s (hs₀.trans hs.symm)
    refine ⟨b, (LanglandsTheory.existsUnique_lift_act E.torsor (j ≫ s₀) _ (by
      rw [Category.assoc _ E.torsor.act, SchemeTorsor.act, E.torsor.act_proj,
        lift_fst_assoc])).unique (y₂ := c * d) ?_ rfl⟩
    rw [← comp_lift_assoc, h, ← hc, lift_lift_act]
  · rintro ⟨b, h⟩
    refine ⟨ofSection j c, lift (𝟙 Y) b, rfl, lift_fst _ _, ?_⟩
    show j ≫ lift (𝟙 Y) b =
      lift (lift j c) d ≫ lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G)
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, h]

/-- The trivialisation of the trivial torsor by `c`, moved by a point on the whole base and by `d`,
extends to a section exactly if `c⁻¹` is `d` between two points on the whole base. -/
theorem exists_section_iff {c : U ⟶ G} (d : U ⟶ G) :
    (∃ (E : TrivialisedTorsor G j) (s : Y ⟶ E.torsor.tot) (a : Y ⟶ G),
        E.toClass = (ofSection j c).toClass ∧ s ≫ E.torsor.proj = 𝟙 Y ∧
          j ≫ s = lift (lift E.triv (j ≫ a) ≫ E.torsor.act) d ≫ E.torsor.act) ↔
      ∃ a b : Y ⟶ G, c⁻¹ = (j ≫ a) * d * (j ≫ b) := by
  constructor
  · rintro ⟨E, s, a, hE, hs, h⟩
    obtain ⟨b, hb⟩ := exists_section_iff_mul.1 ⟨E, s, hE, hs, h.trans (lift_lift_act _ _ _ _)⟩
    refine ⟨a, b⁻¹, ?_⟩
    rw [GrpObj.comp_inv, hb]
    group
  · rintro ⟨a, b, h⟩
    have h' : j ≫ b⁻¹ = c * ((j ≫ a) * d) := by
      rw [GrpObj.comp_inv, eq_comm, ← mul_eq_one_iff_eq_inv, mul_assoc, ← h, mul_inv_cancel]
    obtain ⟨E, s, hE, hs, he⟩ := exists_section_iff_mul.2 ⟨b⁻¹, h'⟩
    exact ⟨E, s, a, hE, hs, he.trans (lift_lift_act _ _ _ _).symm⟩

end LanglandsStatement.GrassmannianPoint
