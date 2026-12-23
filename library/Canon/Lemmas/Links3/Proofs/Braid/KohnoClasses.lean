import Canon.Lemmas.Braid.Magnus.LowerCentralGraded
import Canon.Published3.Braid.KohnoIsomorphism

/-!
# Classes of pure braids in the Drinfeld–Kohno Lie algebra

The official class of a pure braid in the Drinfeld–Kohno Lie algebra is its image under Kohno's
isomorphism from the graded Lie algebra of the lower central series.  The Magnus expansion gives the
class `Braid.infinitesimalClass` and the linear map `Braid.gradedClass` on the graded Lie algebra.
This linear map is Kohno's isomorphism, and so the classes are the same.

## Main results

* `Published3.Links.KohnoClasses.isKohnoIsomorphism_iff`
* `Published3.Links.KohnoClasses.infinitesimalClass_eq`
-/

open Braid ChordDiagram Group Group.LowerCentralGraded

namespace Published3.Links.KohnoClasses

variable {F : Type*} [Field F] [CharZero F] {n : ℕ}

/-- The linear map of the Magnus expansion respects brackets. -/
theorem gradedClass_lie (x y : LowerCentralGraded F (PureBraidGroup n)) :
    gradedClass F ⁅x, y⁆ = ⁅gradedClass F x, gradedClass F y⁆ := by
  have h : (bracketHom F (PureBraidGroup n)).compr₂ (gradedClass F) =
      LinearMap.mk₂ F (fun x y => ⁅gradedClass F x, gradedClass F y⁆) (by simp) (by simp) (by simp)
        (by simp) := by
    refine hom_ext F fun p g => hom_ext F fun q h => ?_
    change gradedClass F (bracketHom F _ (cls F p g) (cls F q h)) =
      ⁅gradedClass F (cls F p g), gradedClass F (cls F q h)⁆
    have hm := commutator_mem g.2 h.2 (natPred_add p q).le
    have e := natPred_add p q
    rw [bracketHom_cls, gradedClass_cls, gradedClass_cls, gradedClass_cls]
    simp only [e] at hm ⊢
    exact infinitesimalClass_commutator g.2 h.2 hm
  exact LinearMap.congr_fun₂ h x y

/-- **Kohno's isomorphism**: an isomorphism of the graded Lie algebra of the lower central series of
the pure braid group with the Drinfeld–Kohno Lie algebra is Kohno's exactly when it is the linear
map of the Magnus expansion. -/
theorem isKohnoIsomorphism_iff
    (φ : LowerCentralGraded F (PureBraidGroup n) ≃ₗ⁅F⁆ DrinfeldKohnoLieAlgebra F n) :
    IsKohnoIsomorphism φ ↔ ∀ x, φ x = gradedClass F x := by
  have h1 (i j : Fin n) (h : i ≠ j) : gradedClass F (classOf F 1
      ⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩ (Subgroup.mem_top _)) =
        DrinfeldKohnoLieAlgebra.gen F i j h :=
    (gradedClass_cls F 1 _).trans (infinitesimalClass_pureA h)
  refine ⟨fun hφ x => ?_, fun hφ i j h => (hφ _).trans (h1 i j h)⟩
  let ψ : LowerCentralGraded F (PureBraidGroup n) →ₗ⁅F⁆ DrinfeldKohnoLieAlgebra F n :=
    { gradedClass F with map_lie' := fun {x y} => gradedClass_lie x y }
  have h : ψ.comp φ.symm.toLieHom = LieHom.id :=
    DrinfeldKohnoLieAlgebra.lieHom_ext F fun i j h => by
      change gradedClass F (φ.symm (DrinfeldKohnoLieAlgebra.gen F i j h)) =
        DrinfeldKohnoLieAlgebra.gen F i j h
      rw [← h1 i j h, ← (hφ i j h).trans (h1 i j h).symm, φ.symm_apply_apply]
      exact (h1 i j h).trans (hφ i j h).symm
  have h2 := LieHom.congr_fun h (φ x)
  change gradedClass F (φ.symm (φ x)) = φ x at h2
  rw [← h2, φ.symm_apply_apply]

/-- There is Kohno's isomorphism, so the linear map of the Magnus expansion is one. -/
theorem exists_isKohnoIsomorphism (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    ∃ φ : LowerCentralGraded F (PureBraidGroup n) ≃ₗ⁅F⁆ DrinfeldKohnoLieAlgebra F n,
      IsKohnoIsomorphism φ ∧ ∀ x, φ x = gradedClass F x := by
  obtain ⟨e, -, h⟩ := exists_lieEquiv_lowerCentralGradedAux F (n := n)
  have he : IsKohnoIsomorphism e.symm := fun i j hij =>
    (congrArg e.symm (h i j hij)).symm.trans (e.symm_apply_apply _)
  exact ⟨e.symm, he, (isKohnoIsomorphism_iff _).1 he⟩

/-- **Classes of pure braids**: on the term of the lower central series the class of the Magnus
expansion is the image of the class under Kohno's isomorphism. -/
theorem infinitesimalClass_eq
    {φ : LowerCentralGraded F (PureBraidGroup n) ≃ₗ⁅F⁆ DrinfeldKohnoLieAlgebra F n}
    (hφ : IsKohnoIsomorphism φ) (k : ℕ) {g : PureBraidGroup n}
    (hg : g ∈ (⊤ : Subgroup (PureBraidGroup n)).lowerCentralSeries k) :
    infinitesimalClass F k g = φ (classOf F k.succPNat g hg) :=
  ((isKohnoIsomorphism_iff φ).1 hφ _).trans (gradedClass_cls F k.succPNat ⟨g, hg⟩) |>.symm

end Published3.Links.KohnoClasses
