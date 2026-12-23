import Canon.AlgebraicTopology.SingularHomology.Excision
import Canon.Lemmas.Links2.SplitSquare

/-!
# Singular chains subordinate to a cover

For a family `U` of subsets of a space `X` the library has the complex
`TopCat.smallChainComplex R X U` of the singular chains of `X` that are small for `U`, and for two
subsets `A` and `B` the maps `C(A ∩ B) → C(A) ⊕ C(B) → C(A + B)` into the complex
`TopCat.smallChainComplexPair R X A B` of sums of a chain in `A` and a chain in `B`.

* `Published2.SmallChains.homotopyEquiv`: if the interiors of the members of `U` cover `X`, the
  inclusion of the small chains in all chains is a homotopy equivalence.
* `Published2.SmallChains.shortExact`: the sequence `0 → C(A ∩ B) → C(A) ⊕ C(B) → C(A + B) → 0` is
  exact.
-/

universe u

open CategoryTheory Limits Simplicial Opposite Set SingularHomology

namespace Published2.SmallChains

section Family

variable (R : Type u) [CommRing R] (X : TopCat.{u}) {ι : Type*} (U : ι → Set X)

/-- If the interiors of the members of a family cover the space, the inclusion of the small chains
in all chains is a homotopy equivalence. -/
noncomputable def homotopyEquiv (hU : ⋃ j, interior (U j) = univ) :
    HomotopyEquiv (TopCat.smallChainComplex R X U)
      ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)) :=
  have h𝒰 : ⋃ V ∈ range U, interior V = univ := by rw [biUnion_range, hU]
  have h := SingularSubdivision.exists_homotopy_operator (range U) h𝒰
  homotopyEquivOfIntOperator (TopCat.toSSet.obj X) (TopCat.smallSimplices X U)
    (ModuleCat.of R R) (Classical.choose h)
    (fun n σ hσ => (Classical.choose_spec h).1 n σ (by
      obtain ⟨j, hj⟩ := hσ
      exact ⟨U j, mem_range_self j, hj⟩))
    (fun n => by
      have key (m : ℕ) (τ : (TopCat.toSSet.obj X) _⦋m⦌)
          (hτ : ∃ V ∈ range U, range (TopCat.toSSetObjEquiv X (op ⦋m⦌) τ) ⊆ V) :
          τ ∈ (TopCat.smallSimplices X U).obj (op ⦋m⦌) := by
        obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hτ
        exact ⟨j, hj⟩
      cases n with
      | zero => exact fun σ τ hτ => key 0 τ ((Classical.choose_spec h).2.1 σ τ hτ)
      | succ n => exact fun σ τ hτ => key (n + 1) τ ((Classical.choose_spec h).2.2 n σ τ hτ))

/-- The homotopy equivalence between the small chains and all chains is the inclusion. -/
theorem homotopyEquiv_hom (hU : ⋃ j, interior (U j) = univ) :
    (homotopyEquiv R X U hU).hom = TopCat.smallChainComplexι R X U := rfl

end Family

section Pair

variable {X : TopCat.{u}} (A B : Set X)

/-- If the interiors of two sets cover the space, then so do the interiors of the members of the
family of the two sets. -/
theorem iUnion_interior_pair (h : interior A ∪ interior B = univ) :
    ⋃ j, interior (![A, B] j) = univ := by
  refine eq_univ_of_univ_subset (h ▸ union_subset ?_ ?_)
  · exact subset_iUnion_of_subset 0 subset_rfl
  · exact subset_iUnion_of_subset 1 subset_rfl

/-- The singular simplices of `A`, as singular simplices that lie in `A` or in `B`. -/
noncomputable def inl :
    TopCat.toSSet.obj (TopCat.of A) ⟶ (TopCat.smallSimplices X ![A, B]).toSSet :=
  SSet.Subcomplex.lift (TopCat.toSSet.map (subspaceι A)) (by
    rintro n _ ⟨σ, rfl⟩
    exact ⟨0, by rintro _ ⟨t, rfl⟩; exact ((TopCat.of A).toSSetObjEquiv n σ t).2⟩)

/-- The singular simplices of `B`, as singular simplices that lie in `A` or in `B`. -/
noncomputable def inr :
    TopCat.toSSet.obj (TopCat.of B) ⟶ (TopCat.smallSimplices X ![A, B]).toSSet :=
  SSet.Subcomplex.lift (TopCat.toSSet.map (subspaceι B)) (by
    rintro n _ ⟨σ, rfl⟩
    exact ⟨1, by rintro _ ⟨t, rfl⟩; exact ((TopCat.of B).toSSetObjEquiv n σ t).2⟩)

/-- The singular simplex of the ambient space that underlies a small one. -/
def val {n : ℕ} (s : (TopCat.smallSimplices X ![A, B]).toSSet _⦋n⦌) :
    (TopCat.toSSet.obj X) _⦋n⦌ := s.1

/-- The singular simplices that lie in `A` or in `B` are the union of those of `A` and those of
`B`, and those of `A ∩ B` are the intersection. -/
theorem isUnionSquare : IsUnionSquare
    (TopCat.toSSet.map (subspaceInclusion (inter_subset_left : A ∩ B ⊆ A)))
    (TopCat.toSSet.map (subspaceInclusion (inter_subset_right : A ∩ B ⊆ B)))
    (inl A B) (inr A B) := by
  have h := isUnionSquare_cover (X := X) A B
  exact {
    comm := by
      rw [← cancel_mono (TopCat.smallSimplices X ![A, B]).ι]
      exact congrArg (· ≫ (smallSubcomplex (TopCat.of X) {A, B}).ι) h.comm
    injective_iB := h.injective_iB
    injective_jA := fun n a a' e => h.injective_jA n (Subtype.ext (congrArg (val A B) e))
    injective_jB := fun n b b' e => h.injective_jB n (Subtype.ext (congrArg (val A B) e))
    exists_of_eq := fun n a b e => h.exists_of_eq n a b (Subtype.ext (congrArg (val A B) e))
    exists_or := fun n t => by
      obtain ⟨σ, j, hσ⟩ := t
      have hσ' : σ ∈ (smallSubcomplex (TopCat.of X) {A, B}).obj (op ⦋n⦌) := by
        refine ⟨![A, B] j, ?_, hσ⟩
        fin_cases j
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases h.exists_or n ⟨σ, hσ'⟩ with ⟨a, ha⟩ | ⟨b, hb⟩
      · exact Or.inl ⟨a, Subtype.ext (congrArg Subtype.val ha :)⟩
      · exact Or.inr ⟨b, Subtype.ext (congrArg Subtype.val hb :)⟩ }

variable (R : Type u) [CommRing R]

/-- In each degree the square of the chains of `A ∩ B`, `A`, `B` and `A + B` is split. -/
noncomputable def splitting (n : ℕ) : SplitSquare.Splitting
    (SSet.chainComplexMap (TopCat.toSSet.map
      (subspaceInclusion (inter_subset_left : A ∩ B ⊆ A))) (ModuleCat.of R R))
    (SSet.chainComplexMap (TopCat.toSSet.map
      (subspaceInclusion (inter_subset_right : A ∩ B ⊆ B))) (ModuleCat.of R R))
    (TopCat.smallChainComplexPairInl R X A B) (TopCat.smallChainComplexPairInr R X A B) n where
  ρ := ofPartialInv (ModuleCat.of R R)
    (TopCat.toSSet.map (subspaceInclusion (inter_subset_right : A ∩ B ⊆ B))) n
  σ := ofPartialInv (ModuleCat.of R R) (inl A B) n
  τ := IsUnionSquare.ofPartialInvOutside (ModuleCat.of R R) (inl A B) (inr A B) n
  b_ρ := chainComplexMap_f_comp_ofPartialInv _ _ n ((isUnionSquare A B).injective_iB n)
  d_σ := (isUnionSquare A B).chainComplexMap_jB_comp_ofPartialInv_jA _ n
  c_σ := chainComplexMap_f_comp_ofPartialInv _ _ n ((isUnionSquare A B).injective_jA n)
  c_τ := IsUnionSquare.chainComplexMap_jA_comp_ofPartialInvOutside _ n
  d_τ := (isUnionSquare A B).chainComplexMap_jB_comp_ofPartialInvOutside _ n
  total := (isUnionSquare A B).ofPartialInv_comp_add_ofPartialInvOutside_comp _ n

/-- The composite `C(A ∩ B) → C(A) ⊕ C(B) → C(A + B)` is zero. -/
theorem φ_comp_ψ :
    TopCat.smallChainComplexPairφ R X A B ≫ TopCat.smallChainComplexPairψ R X A B = 0 := by
  rw [TopCat.smallChainComplexPairφ, TopCat.smallChainComplexPairψ, biprod.lift_desc,
    Preadditive.neg_comp, ← sub_eq_add_neg, sub_eq_zero]
  simp only [TopCat.smallChainComplexPairInl, TopCat.smallChainComplexPairInr,
    SSet.chainComplexMap, ← Functor.map_comp]
  rfl

/-- The sequence `0 → C(A ∩ B) → C(A) ⊕ C(B) → C(A + B) → 0` of chain complexes is exact. -/
theorem shortExact : (ShortComplex.mk _ _ (φ_comp_ψ A B R)).ShortExact :=
  SplitSquare.shortExact (φ_comp_ψ A B R) (splitting A B R)

end Pair

end Published2.SmallChains
