/-
Classes of singular simplices in the relative homology of pairs of spaces.
-/
import Canon.Lemmas.Links2.SingularHomology.PairNaturality
import Canon.Lemmas.SingularHomology.Reflection

/-!
# Classes of singular simplices in relative homology

A singular simplex of a space `X` that maps the boundary of the standard simplex into a subspace `A`
has a class in the relative singular homology `TopCat.relativeSingularHomologyFunctor` of the pair
`(X, A)`.  In a real normed space of dimension `n` the class of an affine `n`-simplex around a point
`x` generates the local homology at `x` freely.

## Main definitions

* `Published2.PairHomotopy.simplexClass R A s`: the class of the singular simplex `s` modulo `A`.

## Main results

* `Published2.PairHomotopy.map_simplexClass`: maps of pairs act on classes by composition.
* `Published2.PairHomotopy.bijective_smul_simplexClass`: the affine simplex with barycentre `x`
  spanned by a basis generates the local homology at `x` freely.
* `Published2.PairHomotopy.simplexClass_affine_swap`: exchanging two vertices changes the sign.
-/

universe u

open CategoryTheory TopCat AlgebraicTopology Module

namespace Published2.PairHomotopy

variable (R : Type u) [CommRing R]

section Class

variable {X Y : TopCat.{u}} (A : Set X) {n : ℕ} (s : C(stdSimplex ℝ (Fin (n + 1)), X))

/-- The class in `H_n(X, A; R)` of a singular `n`-simplex `s` of `X` that maps the boundary of the
standard simplex into `A`: the homology class of the relative cycle `1 · s`. -/
noncomputable def simplexClass : (relativeSingularHomologyFunctor R (n : ℤ)).obj (pair X A) :=
  (relativeSingularHomologyPairIso R X A n).inv.hom
    (relativeHomology.ofSimplex R Set.univ A (Set.subset_univ A) n s)

variable {A s} in
/-- A map of pairs with the underlying map `f` sends the class of a singular simplex `s` to the
class of `f ∘ s`. -/
theorem map_simplexClass {B : Set Y} (φ : pair X A ⟶ pair Y B) (f : X ⟶ Y) (hf : φ.right = f)
    (hs : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, t i = 0) → s t ∈ A)
    {s' : C(stdSimplex ℝ (Fin (n + 1)), Y)} (hs' : ∀ t, s' t = f.hom (s t)) :
    ((relativeSingularHomologyFunctor R (n : ℤ)).map φ).hom (simplexClass R A s) =
      simplexClass R B s' := by
  have w : φ.left ≫ (pair Y B).hom = (pair X A).hom ≫ f := (Arrow.w φ).trans (congrArg (_ ≫ ·) hf)
  have h : Set.MapsTo f.hom A B := fun x hx => by
    have h1 := congrArg (fun k => k.hom (⟨x, hx⟩ : A)) w
    exact (show (φ.left.hom (⟨x, hx⟩ : A)).1 = f.hom x from h1) ▸ (φ.left.hom ⟨x, hx⟩).2
  obtain rfl : f.hom.comp s = s' := ContinuousMap.ext fun t => (hs' t).symm
  have h1 := relativeSingularHomologyPairIso_hom_naturality R f h φ.left w n
  rw [hom_ext (φ := (Arrow.homMk φ.left f w : pair X A ⟶ pair Y B)) (ψ := φ) hf.symm] at h1
  have h2 := relativeHomology.map_ofSimplex R (Set.subset_univ A) n f.hom (Set.subset_univ B)
    (Set.mapsTo_univ _ _) h s (fun _ => Set.mem_univ _)
    (isCycle_toRelativeChainComplex_ofSimplex_of_boundary R _ n s (fun _ => Set.mem_univ _) hs)
  have h3 : (relativeSingularHomologyPairIso R X A n).inv ≫
      (relativeSingularHomologyFunctor R (n : ℤ)).map φ =
      relativeHomology.map R f.hom (Set.subset_univ A) (Set.subset_univ B) (Set.mapsTo_univ _ _) h n
        ≫ (relativeSingularHomologyPairIso R Y B n).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (congrArg (fun k => k.hom (relativeHomology.ofSimplex R Set.univ A _ n s)) h3).trans
    (congrArg (relativeSingularHomologyPairIso R Y B n).inv.hom h2)

end Class

section Basis

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (b : Basis (Fin n) ℝ F)
  (x : F)

/-- In a real normed space with the basis `b`, the local homology at `x` is free of rank one on the
class of the affine simplex with barycentre `x` whose edge vectors are those of `b`. -/
theorem bijective_smul_simplexClass :
    Function.Bijective fun r : R =>
      r • simplexClass R (X := of F) {x}ᶜ (SingularSimplex.affine (frameSimplex b x)) := by
  have key : Function.Bijective fun r : R => r • relativeHomology.ofSimplex R Set.univ {x}ᶜ
      (Set.subset_univ _) n (SingularSimplex.affine (frameSimplex b x)) := by
    cases n with
    | zero =>
      have : Subsingleton F := b.repr.toEquiv.subsingleton
      have h : ∀ (A B : Set F) (h : B ⊆ A), A = Set.univ → B = {x}ᶜ →
          (Function.Bijective fun r : R => r • relativeHomology.ofSimplex R A B h 0
            (SingularSimplex.affine (frameSimplex b x))) →
          Function.Bijective fun r : R => r • relativeHomology.ofSimplex R Set.univ {x}ᶜ
            (Set.subset_univ _) 0 (SingularSimplex.affine (frameSimplex b x)) := by
        rintro _ _ _ rfl rfl h
        exact h
      refine h _ _ _ ?_ ?_ (relativeHomology.simplex_zero R _).2
      · exact Set.eq_univ_of_forall fun y => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩
      · rw [stdSimplex_zero_boundary_eq_empty, Set.image_empty]
        exact (Set.eq_empty_of_forall_notMem (s := ({x}ᶜ : Set F)) fun y hy =>
          hy (Subsingleton.elim y x)).symm
    | succ n =>
      have : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
      refine relativeHomology.bijective_smul_ofSimplex_affine R (frameSimplex b x) b
        (fun i => (frameSimplex_succ_sub_zero b x i).symm) ?_
      refine ⟨stdSimplexCentre n, fun k => ?_, ?_⟩
      · rw [stdSimplexCentre_apply]
        positivity
      · rw [affine_frameSimplex]
        refine add_eq_left.2 (Finset.sum_eq_zero fun i _ => ?_)
        rw [stdSimplexCentre_apply, Nat.cast_succ, add_assoc, one_add_one_eq_two, sub_self, zero_smul]
  exact (bijective_smul_apply_iff _ (ConcreteCategory.bijective_of_isIso
    (relativeSingularHomologyPairIso R (of F) {x}ᶜ n).inv) _).2 key

/-- If `-1 ≠ 1` in the ring of coefficients, the class of the affine simplex around `x` spanned by a
basis differs from its negative. -/
theorem neg_simplexClass_ne (hR : (-1 : R) ≠ 1) :
    -simplexClass R (X := of F) {x}ᶜ (SingularSimplex.affine (frameSimplex b x)) ≠
      simplexClass R (X := of F) {x}ᶜ (SingularSimplex.affine (frameSimplex b x)) := fun h =>
  hR ((bijective_smul_simplexClass R b x).1
    ((neg_one_smul R _).trans (h.trans (one_smul R _).symm)))

end Basis

/-- Exchanging the first two vertices of an affine simplex whose edge vectors form a basis changes
the sign of its class modulo the complement of a subset of its open interior. -/
theorem simplexClass_affine_swap {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (a : Fin (n + 2) → F) (b : Basis (Fin (n + 1)) ℝ F) (hb : ∀ i, b i = a i.succ - a 0)
    {K : Set F} (hK : K ⊆ openSimplex a) :
    simplexClass R (X := of F) Kᶜ (SingularSimplex.affine (a ∘ Equiv.swap 0 1)) =
      -simplexClass R (X := of F) Kᶜ (SingularSimplex.affine a) :=
  (congrArg (relativeSingularHomologyPairIso R (of F) Kᶜ (n + 1)).inv.hom
    (relativeHomology.ofSimplex_affine_swap R a fun j v hv t ht =>
      affine_notMem_openSimplex_of_forall_ne a b hb j v hv t (hK ht))).trans (map_neg _ _)

end Published2.PairHomotopy
