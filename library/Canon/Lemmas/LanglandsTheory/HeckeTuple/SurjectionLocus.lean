/-
The tuples at a colour form the open locus of a surjection of the labels.
-/
import Canon.Lemmas.LanglandsTheory.HeckeTuple.DistinctPoints

/-!
# The locus of a surjection

For a surjection `φ` of a finite set `J` onto another let `X(φ)` be the open subset of `X^J` of the
families of points whose graphs are disjoint if `φ` takes them to different values.  The colours of
base and of Hecke kind of the factorisation operad are the surjections of their labels, up to a
bijection of the values, and the tuples at a colour are the points of `X(φ)`.

## Main results

* `LanglandsTheory.HeckeTuples.exists_surjective_tuple_iff`: the surjection of a colour.
* `LanglandsTheory.HeckeTuples.existsUnique_colour`: the colour of a surjection.
-/

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement

noncomputable section

namespace LanglandsTheory.HeckeTuples

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- **The tuples at a colour are the points of the locus `X(φ)` of a surjection `φ`** of its labels:
the families of points whose graphs in `X × S` are disjoint where the values of `φ` differ. -/
theorem exists_surjective_tuple_iff (c : FactorisationColour.{u + 1}) :
    ∃ (m : ℕ) (φ : c.Label → Fin m), Function.Surjective φ ∧
      ∀ (R : CommAlgCat.{u} k) (x : c.Label → (testScheme R ⟶ X)),
        (∃ y : HeckeTuple X (colourOperation.{u} c, R), y.1 = x) ↔ ∀ i j, φ i ≠ φ j →
          Disjoint
            (Set.range (pullback.lift (x i).left (𝟙 _)
                ((Over.w (x i)).trans (Category.id_comp _).symm) :
              (testScheme R).left ⟶ pullback X.hom (testScheme R).hom))
            (Set.range (pullback.lift (x j).left (𝟙 _)
                ((Over.w (x j)).trans (Category.id_comp _).symm) :
              (testScheme R).left ⟶ pullback X.hom (testScheme R).hom)) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient c.cluster)
  refine ⟨m, fun i => e (Quotient.mk c.cluster i), e.surjective.comp Quotient.mk_surjective,
    fun R x => (exists_colourTuple_iff X c x).trans
      (forall_congr' fun i => forall_congr' fun j => ?_)⟩
  rw [ne_eq, e.injective.eq_iff, Quotient.eq]
  exact imp_congr_right fun _ => liesOffGraphs_iff_disjoint_range _ _

/-- **Every surjection of labels has one colour** of base and one of Hecke kind: the clusters are
its fibres. -/
theorem existsUnique_colour {n : ℕ} {V : Type*} (φ : Fin (n + 1) → V) (b : Bool) :
    ∃! c : FactorisationColour.{w}, c.isHecke = b ∧ ∃ h : c.size = n,
      ∀ i j, c.cluster i j ↔ φ (Fin.cast (congrArg (· + 1) h) i) =
        φ (Fin.cast (congrArg (· + 1) h) j) := by
  refine ⟨⟨n, Setoid.ker φ, b⟩, ⟨rfl, rfl, fun _ _ => Iff.rfl⟩, ?_⟩
  rintro ⟨_, s, _⟩ ⟨rfl, rfl, h⟩
  exact congrArg (FactorisationColour.mk _ · _) (Setoid.ext fun i j => h i j)

end LanglandsTheory.HeckeTuples

end
