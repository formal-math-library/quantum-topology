/-
The simplices of the nerve of a group.
-/
import Canon.TensorCat.Picard.CategoricalGroupNerve

/-!
# The nerve of a group

A group `G` is a categorical group whose only morphisms are identities.  The simplices of its nerve
are fixed by their edges, and these by the consecutive ones.

* `FurtherTheory.FourthInvariant.isCategoricalGroup_discrete`: the categorical group.
* `FurtherTheory.FourthInvariant.simplex_discrete_ext`: a simplex is fixed by its edges.
* `FurtherTheory.FourthInvariant.barEquiv`: an `n`-simplex is a sequence of `n` elements.
-/

namespace FurtherTheory.FourthInvariant

open CategoryTheory MonoidalCategory Simplicial

universe u

/-- A group is a categorical group with no morphisms but identities. -/
theorem isCategoricalGroup_discrete (G : Type u) [Group G] : IsCategoricalGroup (Discrete G) where
  all_isIso f := ⟨⟨Discrete.eqToHom (Discrete.eq_of_hom f).symm, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩⟩
  isUnit_skeleton x := by
    induction x using Quotient.inductionOn with
    | h g =>
      refine isUnit_iff_exists.2 ⟨toSkeleton (Discrete.mk g.as⁻¹), ?_, ?_⟩
      · exact (Skeleton.toSkeleton_tensorObj g (Discrete.mk g.as⁻¹)).symm.trans
          (congrArg toSkeleton (Discrete.ext (mul_inv_cancel g.as)))
      · exact (Skeleton.toSkeleton_tensorObj (Discrete.mk g.as⁻¹) g).symm.trans
          (congrArg toSkeleton (Discrete.ext (inv_mul_cancel g.as)))

attribute [local instance] isCategoricalGroup_discrete

variable {G : Type u} [Group G]

/-- A simplex of the nerve of `G` is fixed by its edges. -/
theorem simplex_discrete_ext {ι : Type} [Preorder ι] {x y : Simplex (Discrete G) ι}
    (h : ∀ i j p, (x.edge i j p).as = (y.edge i j p).as) : x = y := by
  obtain ⟨e, t, _, _⟩ := x
  obtain ⟨e', t', _, _⟩ := y
  obtain rfl : e = e' := funext fun i => funext fun j => funext fun p => Discrete.ext (h i j p)
  congr
  exact Subsingleton.elim _ _

/-- The edges of a simplex from its first vertex are the partial products of the consecutive
ones, and each edge is the quotient of two of them. -/
theorem edge_eq_partialProd {n : ℕ} (x : Simplex (Discrete G) (Fin (n + 1))) {i j : Fin (n + 1)}
    (p : i ≤ j) :
    (x.edge i j p).as =
      (Fin.partialProd
        (fun i : Fin n => (x.edge i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).le).as) i)⁻¹ *
      Fin.partialProd
        (fun i : Fin n => (x.edge i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).le).as) j := by
  have hmul {i j l : Fin (n + 1)} (p : i ≤ j) (q : j ≤ l) :
      (x.edge i j p).as * (x.edge j l q).as = (x.edge i l (p.trans q)).as :=
    Discrete.eq_of_hom (x.triangle p q)
  have key (j : Fin (n + 1)) : (x.edge 0 j (Fin.zero_le j)).as = Fin.partialProd
      (fun i : Fin n => (x.edge i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).le).as) j := by
    induction j using Fin.induction with
    | zero => rw [Fin.partialProd_zero]; exact mul_eq_left.1 (hmul (le_refl 0) (le_refl 0))
    | succ j ih =>
      rw [Fin.partialProd_succ, ← ih]
      exact (hmul (Fin.zero_le _) (Fin.castSucc_lt_succ (i := j)).le).symm
  rw [← key, ← key]
  exact eq_inv_mul_of_mul_eq (hmul (Fin.zero_le i) p)

/-- An `n`-simplex of the nerve of `G` is a sequence of `n` elements, its consecutive edges. -/
noncomputable def barEquiv (n : ℕ) : (classifyingSSet (Discrete G)) _⦋n⦌ ≃ (Fin n → G) where
  toFun x i := (Simplex.edge x i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).le).as
  invFun g := Simplex.ofVertices { toFunctor := 𝟭 (Discrete G) } (Fin.partialProd g)
  left_inv x := simplex_discrete_ext fun _ _ p => (edge_eq_partialProd x p).symm
  right_inv g := funext fun i => Fin.partialProd_right_inv g i

end FurtherTheory.FourthInvariant
