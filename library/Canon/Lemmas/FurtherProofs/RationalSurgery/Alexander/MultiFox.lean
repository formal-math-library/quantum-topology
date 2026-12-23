/-
The free differential in several variables and the Alexander module of a presented group.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Alexander.FoxCalculus
import Canon.Lemmas.FurtherProofs.RationalSurgery.Alexander.Multivariable

/-!
# The free differential in several variables

Let `χ` be a homomorphism from the free group `F` on generators `x j` to a commutative group
`A`, written additively, and let `Λ = ℤ[A]`.  The free differential of `w`, read in `Λ` along
`χ`, is the vector `multiRow χ w` of the images of the Fox derivatives `∂w/∂x_j`.
-/

namespace FurtherProofs.RationalSurgery.Alexander

open _root_.Alexander
open _root_.AddMonoidAlgebra

variable {α : Type*} [DecidableEq α] {A : Type*} [AddCommGroup A]

/-- The ring homomorphism `ℤ[F] → ℤ[A]` induced by a homomorphism `χ` from a group `F` to the
commutative group `A`: a group element `g` goes to the basis element `χ g`. -/
noncomputable def multiHom {F : Type*} [Group F] (χ : F →* Multiplicative A) :
    MonoidAlgebra ℤ F →+* AddMonoidAlgebra ℤ A :=
  (MonoidAlgebra.lift ℤ (AddMonoidAlgebra ℤ A) F ((AddMonoidAlgebra.of ℤ A).comp χ)).toRingHom

/-- The induced ring homomorphism sends a group element `g` to the basis element `χ g`. -/
theorem multiHom_of {F : Type*} [Group F] (χ : F →* Multiplicative A) (g : F) :
    multiHom χ (MonoidAlgebra.of ℤ F g) = single (χ g).toAdd (1 : ℤ) := by
  change MonoidAlgebra.lift ℤ (AddMonoidAlgebra ℤ A) F ((AddMonoidAlgebra.of ℤ A).comp χ)
    (MonoidAlgebra.of ℤ F g) = _
  rw [MonoidAlgebra.lift_of, MonoidHom.comp_apply, AddMonoidAlgebra.of_apply]

/-- The free differential of an element `w` of the free group `F`, read in the group ring `ℤ[A]`
of a commutative group along a homomorphism `χ : F → A`: the vector whose `j`-th entry is the
image of the Fox derivative `∂w/∂x_j` under the ring homomorphism `ℤ[F] → ℤ[A]` induced by
`χ`. -/
noncomputable def multiRow (χ : FreeGroup α →* Multiplicative A) (w : FreeGroup α) :
    α → AddMonoidAlgebra ℤ A := fun j =>
  multiHom χ (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) w))

variable (χ : FreeGroup α →* Multiplicative A)

/-- The free differential of the identity is zero. -/
theorem multiRow_one : multiRow χ 1 = 0 := by
  funext j
  change multiHom χ (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) 1)) = 0
  rw [map_one, FreeGroup.foxDerivative_one, map_zero]

/-- The free differential is a crossed homomorphism: `d(u v) = d u + χ u • d v`. -/
theorem multiRow_mul (u v : FreeGroup α) :
    multiRow χ (u * v) = multiRow χ u + single (χ u).toAdd (1 : ℤ) • multiRow χ v := by
  funext j
  change multiHom χ (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (u * v))) =
    multiHom χ (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) u)) +
      single (χ u).toAdd (1 : ℤ) *
        multiHom χ (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) v))
  rw [FreeGroup.foxDerivative_of_mul, map_add, map_mul, multiHom_of]

/-- The free differential of a generator is a standard basis vector. -/
theorem multiRow_of (a : α) : multiRow χ (FreeGroup.of a) = Pi.single a 1 := by
  funext j
  change multiHom χ (FreeGroup.foxDerivativeB j
    (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of a))) = _
  rw [FreeGroup.foxDerivative_of_of, Pi.single_apply]
  by_cases h : a = j
  · rw [if_pos h, if_pos h.symm, map_one]
  · have h' : ¬ j = a := fun e => h e.symm
    rw [if_neg h, if_neg h', map_zero]

/-- The free differential of an inverse: `d(u⁻¹) = -(χ u⁻¹ • d u)`. -/
theorem multiRow_inv (u : FreeGroup α) :
    multiRow χ u⁻¹ = -(single (χ u⁻¹).toAdd (1 : ℤ) • multiRow χ u) := by
  have h := multiRow_mul χ u⁻¹ u
  rw [inv_mul_cancel, multiRow_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Conjugation by `g` multiplies the free differential of an element of the kernel of `χ` by the
basis element `χ g`. -/
theorem multiRow_conj (g u : FreeGroup α) (hu : χ u = 1) :
    multiRow χ (g * u * g⁻¹) = single (χ g).toAdd (1 : ℤ) • multiRow χ u := by
  rw [multiRow_mul, multiRow_mul, multiRow_inv, map_mul, hu, mul_one, map_inv, toAdd_inv,
    smul_neg, smul_smul, single_mul_single, add_neg_cancel, mul_one, ← one_def, one_smul]
  abel

/-- The free differential of a commutator:
`d(g x g⁻¹ x⁻¹) = (χ g - 1) • d x - (χ x - 1) • d g`. -/
theorem multiRow_commutator (g x : FreeGroup α) :
    multiRow χ (g * x * g⁻¹ * x⁻¹) =
      (single (χ g).toAdd (1 : ℤ) - 1) • multiRow χ x -
        (single (χ x).toAdd (1 : ℤ) - 1) • multiRow χ g := by
  have e1 : χ (g * x) = χ g * χ x := map_mul χ g x
  have e2 : χ (g * x * g⁻¹) = χ x := by
    rw [map_mul, map_mul, map_inv, mul_comm (χ g), mul_assoc, mul_inv_cancel, mul_one]
  have e3 : χ g⁻¹ = (χ g)⁻¹ := map_inv χ g
  have e4 : χ x⁻¹ = (χ x)⁻¹ := map_inv χ x
  rw [multiRow_mul, multiRow_mul, multiRow_mul, multiRow_inv, multiRow_inv, e2, e1, e3, e4,
    toAdd_mul, toAdd_inv, toAdd_inv, smul_neg, smul_neg, smul_smul, smul_smul,
    single_mul_single, single_mul_single, mul_one]
  have h1 : (χ g).toAdd + (χ x).toAdd + -(χ g).toAdd = (χ x).toAdd := by abel
  rw [h1, add_neg_cancel, ← one_def, one_smul, sub_smul, sub_smul, one_smul, one_smul]
  abel

/-- The fundamental formula read in `ℤ[A]`: `∑_j (d w)_j (χ x_j - 1) = χ w - 1`. -/
theorem sum_multiRow_mul [Fintype α] (w : FreeGroup α) :
    ∑ j, multiRow χ w j * (single (χ (FreeGroup.of j)).toAdd (1 : ℤ) - 1) =
      single (χ w).toAdd (1 : ℤ) - 1 := by
  have h := congrArg (multiHom χ) (FreeGroup.of_sub_one_eq_sum_foxDerivative w)
  rw [map_sub, map_one, multiHom_of, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_sub, map_one, multiHom_of]
  rfl

variable {ι : Type*}

/-- The matrix of the Fox derivatives of a family of relators `r i`, read in the group ring
`ℤ[A]` along a homomorphism `χ` from the free group to the commutative group `A`: its `(i, j)`
entry is the image of `∂(r i)/∂x_j`.  Rows are relators, columns are generators. -/
noncomputable def multiMatrix (r : ι → FreeGroup α) (χ : FreeGroup α →* Multiplicative A) :
    Matrix ι α (AddMonoidAlgebra ℤ A) :=
  Matrix.of (multiRow χ ∘ r)

/-- The vector of the elements `χ x_j - 1` of `ℤ[A]`. -/
noncomputable def augVec : α → AddMonoidAlgebra ℤ A := fun j =>
  single (χ (FreeGroup.of j)).toAdd (1 : ℤ) - 1

/-- The fundamental formula as a scalar product: `d w ⬝ (χ x_j - 1)_j = χ w - 1`. -/
theorem multiRow_dotProduct_augVec [Fintype α] (w : FreeGroup α) :
    multiRow χ w ⬝ᵥ augVec χ = single (χ w).toAdd (1 : ℤ) - 1 :=
  sum_multiRow_mul χ w

/-- The matrix of the relators annihilates the vector of the `χ x_j - 1`, if `χ` is trivial on
the relators. -/
theorem multiMatrix_mulVec_augVec [Fintype α] (r : ι → FreeGroup α) (hr : ∀ i, χ (r i) = 1) :
    (multiMatrix r χ).mulVec (augVec χ) = 0 := by
  funext i
  change multiRow χ (r i) ⬝ᵥ augVec χ = 0
  rw [multiRow_dotProduct_augVec, hr i, toAdd_one, ← one_def, sub_self]

section Kernel

variable (N : Submodule (AddMonoidAlgebra ℤ A) (α → AddMonoidAlgebra ℤ A))

/-- The elements `w` of the kernel of `χ` whose free differential lies in a given submodule `N`
form a subgroup. -/
noncomputable def multiFoxKernel : Subgroup (FreeGroup α) where
  carrier := {w | χ w = 1 ∧ multiRow χ w ∈ N}
  one_mem' := ⟨map_one χ, by rw [multiRow_one]; exact N.zero_mem⟩
  mul_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    refine ⟨by rw [map_mul, hu, hv, one_mul], ?_⟩
    rw [multiRow_mul, hu, toAdd_one, ← one_def, one_smul]
    exact N.add_mem hu' hv'
  inv_mem' := by
    rintro u ⟨hu, hu'⟩
    refine ⟨by rw [map_inv, hu, inv_one], ?_⟩
    rw [multiRow_inv, map_inv, hu, inv_one, toAdd_one, ← one_def, one_smul]
    exact N.neg_mem hu'

/-- The subgroup of the elements of the kernel with free differential in `N` is normal. -/
instance multiFoxKernel_normal : (multiFoxKernel χ N).Normal where
  conj_mem := by
    rintro u ⟨hu, hu'⟩ g
    refine ⟨by rw [map_mul, map_mul, hu, mul_one, map_inv, mul_inv_cancel], ?_⟩
    rw [multiRow_conj χ g u hu]
    exact N.smul_mem _ hu'

/-- If `χ` kills the relators `r i` and their free differentials lie in `N`, the differentials of
two words that differ by an element of the normal closure of the relators are congruent modulo
`N`. -/
theorem multiRow_sub_mem (r : ι → FreeGroup α) (hr : ∀ i, χ (r i) = 1)
    (hN : ∀ i, multiRow χ (r i) ∈ N) {w w' : FreeGroup α}
    (h : w⁻¹ * w' ∈ Subgroup.normalClosure (Set.range r)) :
    multiRow χ w' - multiRow χ w ∈ N := by
  have hle : Subgroup.normalClosure (Set.range r) ≤ multiFoxKernel χ N := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨hr i, hN i⟩
  have h2 := (hle h).2
  have h3 : multiRow χ w' = multiRow χ w +
      single (χ w).toAdd (1 : ℤ) • multiRow χ (w⁻¹ * w') := by
    rw [← multiRow_mul, mul_inv_cancel_left]
  rw [h3, add_sub_cancel_left]
  exact N.smul_mem _ h2

end Kernel

section Presentation

variable {G : Type*} [Group G] (r : ι → FreeGroup α) (π : FreeGroup α →* G)
  (ψ : G →* Multiplicative A)

/-- The submodule of `ℤ[A]^α` spanned by the rows of the matrix of the relators `r`. -/
noncomputable def multiRel (χ : FreeGroup α →* Multiplicative A) :
    Submodule (AddMonoidAlgebra ℤ A) (α → AddMonoidAlgebra ℤ A) :=
  Submodule.span (AddMonoidAlgebra ℤ A) (Set.range (multiMatrix r χ))

/-- The free differential of a relator lies in the submodule of the relations. -/
theorem multiRow_relator_mem (i : ι) : multiRow χ (r i) ∈ multiRel r χ :=
  Submodule.subset_span ⟨i, rfl⟩

variable (hπ : Function.Surjective π) (hker : π.ker = Subgroup.normalClosure (Set.range r))

omit [DecidableEq α] in
include hker in
/-- The composite of the presentation map with `ψ` is trivial on the relators. -/
theorem comp_relator_eq_one (i : ι) : (ψ.comp π) (r i) = 1 := by
  have h : r i ∈ π.ker := by
    rw [hker]
    exact Subgroup.subset_normalClosure ⟨i, rfl⟩
  rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 h, map_one]

include hker in
/-- Words with the same image in the presented group have the same free differential modulo the
relations. -/
theorem quotMk_multiRow_eq {w w' : FreeGroup α} (h : π w = π w') :
    (Submodule.Quotient.mk (multiRow (ψ.comp π) w) :
        (α → AddMonoidAlgebra ℤ A) ⧸ multiRel r (ψ.comp π)) =
      Submodule.Quotient.mk (multiRow (ψ.comp π) w') := by
  rw [Submodule.Quotient.eq]
  have h' := multiRow_sub_mem (ψ.comp π) (multiRel r (ψ.comp π)) r
    (comp_relator_eq_one r π ψ hker)
    (multiRow_relator_mem (ψ.comp π) r) (w := w') (w' := w)
    (by rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel])
  exact h'

/-- The homomorphism from the kernel of `ψ` to the quotient of `ℤ[A]^α` by the relations: the
class of the free differential of any word representing the element. -/
noncomputable def multiKerToQuot :
    ψ.ker →* Multiplicative ((α → AddMonoidAlgebra ℤ A) ⧸ multiRel r (ψ.comp π)) where
  toFun k := Multiplicative.ofAdd
    (Submodule.Quotient.mk (multiRow (ψ.comp π) (Function.surjInv hπ (k : G))))
  map_one' := by
    have h := quotMk_multiRow_eq r π ψ hker
      (w := Function.surjInv hπ ((1 : ψ.ker) : G)) (w' := 1)
      (by rw [Function.surjInv_eq hπ, map_one]; rfl)
    rw [h, multiRow_one, Submodule.Quotient.mk_zero, ofAdd_zero]
  map_mul' k k' := by
    have h := quotMk_multiRow_eq r π ψ hker
      (w := Function.surjInv hπ ((k * k' : ψ.ker) : G))
      (w' := Function.surjInv hπ (k : G) * Function.surjInv hπ (k' : G))
      (by rw [Function.surjInv_eq hπ, map_mul, Function.surjInv_eq hπ, Function.surjInv_eq hπ]; rfl)
    have hk : (ψ.comp π) (Function.surjInv hπ (k : G)) = 1 := by
      rw [MonoidHom.comp_apply, Function.surjInv_eq hπ]
      exact k.2
    rw [h, multiRow_mul, hk, toAdd_one, ← one_def, one_smul, Submodule.Quotient.mk_add, ofAdd_add]

include hker in
/-- The homomorphism `multiKerToQuot` is computed on any word representing the element. -/
theorem multiKerToQuot_apply (w : FreeGroup α) (hw : π w ∈ ψ.ker) :
    multiKerToQuot r π ψ hπ hker ⟨π w, hw⟩ =
      Multiplicative.ofAdd (Submodule.Quotient.mk (multiRow (ψ.comp π) w)) := by
  change Multiplicative.ofAdd (Submodule.Quotient.mk
    (multiRow (ψ.comp π) (Function.surjInv hπ (π w)))) = _
  rw [quotMk_multiRow_eq r π ψ hker (Function.surjInv_eq hπ (π w))]

include hker in
/-- Conjugation by `g` acts on the image of `multiKerToQuot` as multiplication by the basis
element `ψ g`. -/
theorem multiKerToQuot_conj (g : G) (k : ψ.ker) :
    (multiKerToQuot r π ψ hπ hker
        ⟨g * k * g⁻¹, (MonoidHom.normal_ker ψ).conj_mem k k.2 g⟩).toAdd =
      (single (ψ g).toAdd (1 : ℤ) : AddMonoidAlgebra ℤ A) •
        (multiKerToQuot r π ψ hπ hker k).toAdd := by
  obtain ⟨u, rfl⟩ := hπ g
  obtain ⟨k, hk⟩ := k
  obtain ⟨v, rfl⟩ := hπ k
  have h1 : π u * π v * (π u)⁻¹ = π (u * v * u⁻¹) := by rw [map_mul, map_mul, map_inv]
  have hmem : π (u * v * u⁻¹) ∈ ψ.ker := by
    rw [← h1]
    exact (MonoidHom.normal_ker ψ).conj_mem _ hk _
  have e : (⟨π u * π v * (π u)⁻¹, (MonoidHom.normal_ker ψ).conj_mem _ hk _⟩ : ψ.ker) =
      ⟨π (u * v * u⁻¹), hmem⟩ := Subtype.ext h1
  have hv : (ψ.comp π) v = 1 := hk
  change (multiKerToQuot r π ψ hπ hker
    ⟨π u * π v * (π u)⁻¹, (MonoidHom.normal_ker ψ).conj_mem _ hk _⟩).toAdd = _
  rw [e, multiKerToQuot_apply r π ψ hπ hker _ hmem, multiKerToQuot_apply r π ψ hπ hker v hk,
    toAdd_ofAdd, toAdd_ofAdd, multiRow_conj (ψ.comp π) u v hv, Submodule.Quotient.mk_smul]
  rfl

variable (hψ : Function.Surjective ψ)

/-- The linear map from the Alexander module of `(G, ψ)` to the quotient of `ℤ[A]^α` by the
relations, induced by the free differential. -/
noncomputable def multiModuleToQuot :
    MultiModule ψ hψ →ₗ[AddMonoidAlgebra ℤ A]
      (α → AddMonoidAlgebra ℤ A) ⧸ multiRel r (ψ.comp π) :=
  MultiModule.liftLinear ψ hψ (multiKerToQuot r π ψ hπ hker) (multiKerToQuot_conj r π ψ hπ hker)

/-- The map `multiModuleToQuot` sends the class of the image of a word `w` to the class of the
free differential of `w`. -/
theorem multiModuleToQuot_mk (w : FreeGroup α) (hw : π w ∈ ψ.ker) :
    multiModuleToQuot r π ψ hπ hker hψ (MultiModule.mk ψ hψ ⟨π w, hw⟩) =
      Submodule.Quotient.mk (multiRow (ψ.comp π) w) := by
  change (multiKerToQuot r π ψ hπ hker ⟨π w, hw⟩).toAdd = _
  rw [multiKerToQuot_apply r π ψ hπ hker w hw, toAdd_ofAdd]

/-! ### Injectivity

A section `s` of `ψ ∘ π`, not a homomorphism in general, gives an additive map `sectionMap` from
`ℤ[A]^α` back to the Alexander module: the basis element `a` in the coordinate `j` goes to the
class of `s a * x_j * (s (a + ψ x_j))⁻¹`.  It sends `a • d w` to the class of
`s a * w * (s (a + ψ w))⁻¹`, hence it kills the relations and inverts the map induced by the free
differential. -/

section Injective

variable (s : A → FreeGroup α) (hs : ∀ a, ψ (π (s a)) = Multiplicative.ofAdd a)

/-- The element `s a * w * (s (a + ψ w))⁻¹` of the kernel of `ψ`, for a section `s` of
`ψ ∘ π`. -/
def sectionKer (a : A) (w : FreeGroup α) : ψ.ker :=
  ⟨π (s a * w * (s (a + (ψ (π w)).toAdd))⁻¹), by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hs, hs,
      ofAdd_add, ofAdd_toAdd, mul_inv_cancel]⟩

/-- The coordinate `j` of the additive map attached to a section. -/
noncomputable def sectionCoord (j : α) : AddMonoidAlgebra ℤ A →+ MultiModule ψ hψ :=
  (Finsupp.liftAddHom fun a : A => zmultiplesHom (MultiModule ψ hψ)
    (MultiModule.mk ψ hψ (sectionKer π ψ s hs a (FreeGroup.of j)))).comp
    (AddMonoidAlgebra.coeffAddEquiv : AddMonoidAlgebra ℤ A ≃+ (A →₀ ℤ)).toAddMonoidHom

omit [DecidableEq α] in
/-- The coordinate maps on the basis elements. -/
theorem sectionCoord_single (j : α) (a : A) (c : ℤ) :
    sectionCoord π ψ hψ s hs j (single a c) =
      c • MultiModule.mk ψ hψ (sectionKer π ψ s hs a (FreeGroup.of j)) := by
  change Finsupp.liftAddHom _ (single a c : AddMonoidAlgebra ℤ A).coeff = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.liftAddHom_apply_single]
  rfl

variable [Fintype α]

/-- The additive map from `ℤ[A]^α` to the Alexander module attached to a section `s` of
`ψ ∘ π`. -/
noncomputable def sectionMap : (α → AddMonoidAlgebra ℤ A) →+ MultiModule ψ hψ :=
  ∑ j, (sectionCoord π ψ hψ s hs j).comp (Pi.evalAddMonoidHom (fun _ => AddMonoidAlgebra ℤ A) j)

omit [DecidableEq α] in
/-- The additive map attached to a section, coordinate by coordinate. -/
theorem sectionMap_apply (v : α → AddMonoidAlgebra ℤ A) :
    sectionMap π ψ hψ s hs v = ∑ j, sectionCoord π ψ hψ s hs j (v j) := by
  unfold sectionMap
  rw [AddMonoidHom.finsetSum_apply]
  rfl

/-- The class of an inverse is the opposite of the class. -/
theorem MultiModule.mk_inv (k : ψ.ker) : MultiModule.mk ψ hψ k⁻¹ = -MultiModule.mk ψ hψ k := by
  have h := MultiModule.mk_mul ψ hψ k⁻¹ k
  rw [inv_mul_cancel, MultiModule.mk_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- **The additive map of a section on free differentials.**  It sends `a • d w` to the class of
`s a * w * (s (a + ψ w))⁻¹`. -/
theorem sectionMap_single_smul_multiRow (w : FreeGroup α) : ∀ a : A,
    sectionMap π ψ hψ s hs (single a (1 : ℤ) • multiRow (ψ.comp π) w) =
      MultiModule.mk ψ hψ (sectionKer π ψ s hs a w) := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    intro a
    rw [multiRow_one, smul_zero, map_zero]
    have h : sectionKer π ψ s hs a 1 = 1 := by
      apply Subtype.ext
      simp [sectionKer]
    rw [h, MultiModule.mk_one]
  | of j =>
    intro a
    rw [multiRow_of, sectionMap_apply, Finset.sum_eq_single j]
    · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, sectionCoord_single, one_smul]
    · intro i _ hij
      rw [Pi.smul_apply, Pi.single_eq_of_ne hij, smul_zero, map_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  | inv_of j ih =>
    intro a
    have h1 : single a (1 : ℤ) • multiRow (ψ.comp π) (FreeGroup.of j)⁻¹ =
        -(single (a + ((ψ.comp π) (FreeGroup.of j)⁻¹).toAdd) (1 : ℤ) •
          multiRow (ψ.comp π) (FreeGroup.of j)) := by
      rw [multiRow_inv, smul_neg, smul_smul, single_mul_single, mul_one]
    rw [h1, map_neg, ih, ← MultiModule.mk_inv]
    congr 1
    apply Subtype.ext
    simp [sectionKer, mul_assoc]
  | mul x y ihx ihy =>
    intro a
    have h1 : single a (1 : ℤ) • multiRow (ψ.comp π) (x * y) =
        single a (1 : ℤ) • multiRow (ψ.comp π) x +
          single (a + ((ψ.comp π) x).toAdd) (1 : ℤ) • multiRow (ψ.comp π) y := by
      rw [multiRow_mul, smul_add, smul_smul, single_mul_single, mul_one]
    rw [h1, map_add, ihx, ihy, ← MultiModule.mk_mul]
    congr 1
    apply Subtype.ext
    simp [sectionKer, mul_assoc, add_assoc]

include hker in
/-- The additive map of a section vanishes on all multiples of the free differential of a
relator. -/
theorem sectionMap_smul_multiRow_relator (p : AddMonoidAlgebra ℤ A) (i : ι) :
    sectionMap π ψ hψ s hs (p • multiRow (ψ.comp π) (r i)) = 0 := by
  induction p using AddMonoidAlgebra.induction_on with
  | of a =>
    rw [AddMonoidAlgebra.of_apply, toAdd_ofAdd, sectionMap_single_smul_multiRow]
    have hi : π (r i) = 1 := by
      have h : r i ∈ π.ker := by
        rw [hker]
        exact Subgroup.subset_normalClosure ⟨i, rfl⟩
      exact MonoidHom.mem_ker.1 h
    have h : sectionKer π ψ s hs a (r i) = 1 := by
      apply Subtype.ext
      simp [sectionKer, hi]
    rw [h, MultiModule.mk_one]
  | add p q hp hq => rw [add_smul, map_add, hp, hq, add_zero]
  | smul c p hp => rw [smul_assoc, map_zsmul, hp, smul_zero]

include hker in
/-- The additive map of a section vanishes on the submodule of the relations. -/
theorem sectionMap_eq_zero_of_mem {v : α → AddMonoidAlgebra ℤ A}
    (hv : v ∈ multiRel r (ψ.comp π)) : sectionMap π ψ hψ s hs v = 0 := by
  suffices h : ∀ p : AddMonoidAlgebra ℤ A, sectionMap π ψ hψ s hs (p • v) = 0 by
    simpa using h 1
  unfold multiRel at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro p
    exact sectionMap_smul_multiRow_relator r π ψ hker hψ s hs p i
  | zero =>
    intro p
    rw [smul_zero, map_zero]
  | add x y _ _ hx hy =>
    intro p
    rw [smul_add, map_add, hx p, hy p, add_zero]
  | smul a x _ hx =>
    intro p
    rw [smul_smul]
    exact hx (p * a)

/-- On the free differential of a word of the kernel the additive map of a section gives the
class of the word. -/
theorem sectionMap_multiRow (w : FreeGroup α) (hw : π w ∈ ψ.ker) :
    sectionMap π ψ hψ s hs (multiRow (ψ.comp π) w) = MultiModule.mk ψ hψ ⟨π w, hw⟩ := by
  have h := sectionMap_single_smul_multiRow π ψ hψ s hs w 0
  rw [← one_def, one_smul] at h
  rw [h]
  have hw' : ψ (π w) = 1 := MonoidHom.mem_ker.1 hw
  have h2 := single_smul_mk ψ hψ (π (s 0)) ⟨π w, hw⟩
  rw [hs, toAdd_ofAdd, ← one_def, one_smul] at h2
  rw [h2]
  congr 1
  apply Subtype.ext
  simp [sectionKer, hw']

end Injective

include hker in
/-- **The free differential embeds the Alexander module.**  The linear map from the Alexander
module of `(G, ψ)` to the quotient of `ℤ[A]^α` by the rows of the matrix of the relators is
injective. -/
theorem multiModuleToQuot_injective [Fintype α] :
    Function.Injective (multiModuleToQuot r π ψ hπ hker hψ) := by
  have hχ : Function.Surjective (ψ.comp π) := hψ.comp hπ
  set s : A → FreeGroup α := fun a => Function.surjInv hχ (Multiplicative.ofAdd a) with hsdef
  have hs : ∀ a, ψ (π (s a)) = Multiplicative.ofAdd a := fun a =>
    Function.surjInv_eq hχ (Multiplicative.ofAdd a)
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using MultiModule.induction_on with
  | h k =>
    obtain ⟨k, hk⟩ := k
    obtain ⟨w, rfl⟩ := hπ k
    rw [multiModuleToQuot_mk, Submodule.Quotient.mk_eq_zero] at hx
    rw [← sectionMap_multiRow π ψ hψ s hs w hk]
    exact sectionMap_eq_zero_of_mem r π ψ hker hψ s hs hx

end Presentation

end FurtherProofs.RationalSurgery.Alexander
