/-
The ∞-category of a class of manifolds and that of the finitary manifolds.
-/
import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Class
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant

/-!
# The symmetric monoidal ∞-category of a class of manifolds

For every class `P` of manifolds of dimension `n` the proofs have the symmetric monoidal
∞-category `FurtherTheory.GluedHomology.MfldOp P` of the members of the class, with its structure
map `MfldOp.proj P` to the nerve of pointed finite sets.  The official
`FurtherTheory.GluedMfldOp n` is that of the finitary manifolds, the manifolds glued from disks.
It is the special case of the class of finitary manifolds, and of no other class.

## Main statements

* `gluedMfldOp_eq`: the official ∞-category is that of the class of finitary manifolds.
* `exists_iso_gluedMfldOp_iff`: it is that of a class only if the members are the finitary
  manifolds.
-/

universe u

open CategoryTheory Simplicial InfinityCat
open FurtherTheory FurtherTheory.GluedHomology

noncomputable section

namespace Published2.Links.FactorizationHomology

/-- The official ∞-category `GluedMfldOp n` of finitary manifolds, with its structure map, is that
of the class of finitary manifolds in the proofs. -/
theorem gluedMfldOp_eq (n : ℕ) :
    GluedMfldOp.{u} n =
      ⟨GluedHomology.MfldOp (gluedClass.{u} n), MfldOp.proj (gluedClass.{u} n)⟩ :=
  rfl

variable {n : ℕ} (P : ManifoldClass.{u} n)

/-- A family of members of the class `P` and a family of finitary manifolds have as many members,
and their members are homeomorphic in order. -/
def SameMembers (v : (GluedHomology.MfldOp P) _⦋0⦌) (w : (GluedMfldOp.{u} n).1 _⦋0⦌) : Prop :=
  ∃ h : (OperadicNerve.family v).1 = (OperadicNerve.family w).1,
    ∀ i, Nonempty ((OperadicNerve.family v).2 i ≃ₜ (OperadicNerve.family w).2 (Fin.cast h i))

/-- The structure map `MfldOp.proj P` of the proofs, for a class `P` of manifolds of dimension `n`,
is the official ∞-category `GluedMfldOp n` of finitary manifolds exactly when the members of `P`
are the finitary manifolds: only then there is an isomorphism over the nerve of pointed finite sets
that keeps the members of every family up to homeomorphism. -/
theorem exists_iso_gluedMfldOp_iff :
    (∃ e : GluedHomology.MfldOp P ≅ (GluedMfldOp.{u} n).1,
      e.hom ≫ (GluedMfldOp.{u} n).2 = MfldOp.proj P ∧
        ∀ v, SameMembers P v (e.hom.app _ v)) ↔
      ∀ (M : Type u) [TopologicalSpace M], P.Mem M ↔ IsGluedManifold n M := by
  constructor
  · rintro ⟨e, -, he⟩ M hM
    constructor
    · intro h
      obtain ⟨_, he⟩ := he (MfldOp.pt ⟨TopCat.of M, h⟩)
      obtain ⟨g⟩ := he (0 : Fin 1)
      refine (gluedClass n).of_homeomorph ?_ g.symm
      exact ((OperadicNerve.family (e.hom.app _ (MfldOp.pt ⟨TopCat.of M, h⟩))).2 _).2
    · intro h
      let w : (GluedMfldOp.{u} n).1 _⦋0⦌ := MfldOp.pt (P := gluedClass n) ⟨TopCat.of M, h⟩
      have he := he (e.inv.app _ w)
      rw [show e.hom.app _ (e.inv.app _ w) = w by simp] at he
      obtain ⟨h', he⟩ := he
      obtain ⟨g⟩ := he (Fin.cast h'.symm (0 : Fin 1))
      exact P.of_homeomorph ((OperadicNerve.family (e.inv.app _ w)).2 _).2 g
  · intro h
    obtain rfl : P = gluedClass n := by
      have hm : P.Mem = (gluedClass n).Mem := by
        funext M hM
        exact propext (h M)
      cases P
      cases hm
      rfl
    exact ⟨Iso.refl _, rfl, fun v => ⟨rfl, fun i => ⟨Homeomorph.refl _⟩⟩⟩

end Published2.Links.FactorizationHomology
