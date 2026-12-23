/-
Homology of a complex of abelian groups embedded degree by degree into one group.
-/
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Canon.Lemmas.Homology.Subquotient

/-!
# Complexes inside one abelian group

If the terms of a cochain complex of abelian groups embed onto subgroups of one group, so that an
endomorphism restricts to the differentials, then the homology is the subquotient of cycles by
boundaries there.

## Main results

* `CochainComplex.nonempty_homology_addEquiv_subquotient`: the homology in one degree.
-/

open CategoryTheory

universe u

namespace CochainComplex

variable {X : CochainComplex AddCommGrpCat.{u} ℤ} {C : Type*} [AddCommGroup C]

/-- **The homology of an embedded complex.** -/
theorem nonempty_homology_addEquiv_subquotient (d : C →ₗ[ℤ] C) (P : ℤ → Submodule ℤ C)
    (J : ∀ n, X.X n →+ C) (hinj : ∀ n, Function.Injective (J n))
    (hrange : ∀ n c, c ∈ P n ↔ c ∈ Set.range (J n))
    (hcomm : ∀ n x, J (n + 1) (X.d n (n + 1) x) = d (J n x)) (i : ℤ) :
    Nonempty (X.homology i ≃+
      Submodule.subquotient (LinearMap.ker d ⊓ P i) ((P (i - 1)).map d)) := by
  let S := X.sc' (i - 1) i (i + 1)
  have hmem : ∀ x : AddMonoidHom.ker S.g.hom, J i x.1 ∈ LinearMap.ker d ⊓ P i := fun x => by
    refine ⟨?_, (hrange i _).2 ⟨x.1, rfl⟩⟩
    show d (J i x.1) = 0
    exact (hcomm i x.1).symm.trans
      ((congrArg _ (show X.d i (i + 1) x.1 = 0 from x.2)).trans (map_zero _))
  let f : AddMonoidHom.ker S.g.hom →+ ↥(LinearMap.ker d ⊓ P i) :=
    AddMonoidHom.mk' (fun x => ⟨J i x.1, hmem x⟩) fun x y => Subtype.ext (map_add (J i) x.1 y.1)
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (hinj i (congrArg Subtype.val h)), fun c => ?_⟩
    obtain ⟨x, hx⟩ := (hrange i _).1 c.2.2
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    show X.d i (i + 1) x = 0
    refine hinj _ ?_
    rw [hcomm, hx, show d c.1 = 0 from c.2.1, map_zero]
  have key : ∀ n, i = n + 1 → ∀ y, J i (X.d n i y) = d (J n y) := fun n hn y => by
    subst hn
    exact hcomm n y
  refine ⟨(X.homologyIsoSc' (i - 1) i (i + 1) (by simp) (by simp) ≪≫
    S.abHomologyIso).addCommGroupIsoToAddEquiv.trans ((QuotientAddGroup.congr _
      (((P (i - 1)).map d).comap (LinearMap.ker d ⊓ P i).subtype).toAddSubgroup
      (AddEquiv.ofBijective f hf) ?_))⟩
  ext ⟨c, hc⟩
  constructor
  · rintro ⟨x, ⟨y, rfl⟩, hx⟩
    refine ⟨J (i - 1) y, (hrange _ _).2 ⟨y, rfl⟩, ?_⟩
    exact (key (i - 1) (by omega) y).symm.trans (congrArg Subtype.val hx)
  · rintro ⟨_, hb, rfl⟩
    obtain ⟨y, rfl⟩ := (hrange _ _).1 hb
    exact ⟨_, ⟨y, rfl⟩, Subtype.ext (key (i - 1) (by omega) y)⟩

end CochainComplex
