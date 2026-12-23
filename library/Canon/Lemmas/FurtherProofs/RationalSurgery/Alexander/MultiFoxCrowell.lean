/-
The order of the Alexander module of a finitely presented group, in several variables.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Alexander.MultiFox
import Canon.Lemmas.RingTheory.FittingMultiple

/-!
# The order of the Alexander module of a presented group

Let `G` be a group with finitely many generators `x_j` and relators `r_i`, let `ψ` be a
homomorphism of `G` onto a commutative group `A`, `Λ = ℤ[A]`, and let `J` be the matrix of the
free differentials of the relators read in `Λ`.  The free differential embeds the Alexander
module `H` of `(G, ψ)` into the module `Λ^gens / rows of J`
(`Alexander.multiModuleToQuot_injective`).  For a word `g`, with `u = ψ g - 1`, the module `C`
presented by `J` with the row `d g` added receives `H`, with `u C` inside the image, and maps
back to `H` by `e_j ↦ [g, x_j]`, with `u H` inside the image.  Hence a power of `u` carries the
zeroth elementary ideal of each of `H` and `C` into that of the other, and the zeroth elementary
ideal of `C` lies between `u E₁(J)` and `E₁(J)`.  If this holds for two words with relatively
prime `u`, the orders of `H` are the greatest common divisors of the minors of `J` of size one
less than the number of generators.

## Main statements

* `Alexander.isOrder_multiModule_iff_of_isRelPrime`: the comparison over a Noetherian domain
  with greatest common divisors, for two words with relatively prime `ψ g - 1`.
-/

namespace FurtherProofs.RationalSurgery.Alexander

open _root_.Alexander
open _root_.AddMonoidAlgebra

variable {α : Type*} [DecidableEq α] [Fintype α] {A : Type*} [AddCommGroup A]

/-- The linear form `v ↦ ∑_j v_j (χ x_j - 1)` on `ℤ[A]^α`. -/
noncomputable def augLinear (χ : FreeGroup α →* Multiplicative A) :
    (α → AddMonoidAlgebra ℤ A) →ₗ[AddMonoidAlgebra ℤ A] AddMonoidAlgebra ℤ A where
  toFun v := v ⬝ᵥ augVec χ
  map_add' v w := add_dotProduct v w _
  map_smul' c v := smul_dotProduct c v _

/-- The linear form on a free differential: `d w ↦ χ w - 1`. -/
theorem augLinear_multiRow (χ : FreeGroup α →* Multiplicative A) (w : FreeGroup α) :
    augLinear χ (multiRow χ w) = single (χ w).toAdd (1 : ℤ) - 1 :=
  multiRow_dotProduct_augVec χ w

/-- The endomorphism `v ↦ (χ g - 1) v - ε(v) d g` of `ℤ[A]^α`, where `ε` is the linear form
`augLinear`: on free differentials it is the commutator with `g`. -/
noncomputable def commLinear (χ : FreeGroup α →* Multiplicative A) (g : FreeGroup α) :
    (α → AddMonoidAlgebra ℤ A) →ₗ[AddMonoidAlgebra ℤ A] (α → AddMonoidAlgebra ℤ A) :=
  (single (χ g).toAdd (1 : ℤ) - 1 : AddMonoidAlgebra ℤ A) • LinearMap.id -
    (augLinear χ).smulRight (multiRow χ g)

/-- The endomorphism `commLinear` sends the free differential of `w` to that of the commutator
of `g` and `w`. -/
theorem commLinear_multiRow (χ : FreeGroup α →* Multiplicative A) (g w : FreeGroup α) :
    commLinear χ g (multiRow χ w) = multiRow χ (g * w * g⁻¹ * w⁻¹) := by
  rw [multiRow_commutator]
  simp only [commLinear, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, augLinear_multiRow]

section Presentation

variable {G : Type*} [Group G] {ι : Type*} (r : ι → FreeGroup α) (π : FreeGroup α →* G)
  (ψ : G →* Multiplicative A) (hπ : Function.Surjective π)
  (hker : π.ker = Subgroup.normalClosure (Set.range r)) (hψ : Function.Surjective ψ)

omit [DecidableEq α] [Fintype α] in
/-- The image of a commutator of words lies in the kernel of `ψ`. -/
theorem map_commutator_mem_ker (g w : FreeGroup α) : π (g * w * g⁻¹ * w⁻¹) ∈ ψ.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, map_mul, map_mul, map_mul,
    map_inv, map_inv, mul_comm (ψ (π g)), mul_assoc, mul_assoc, mul_inv_cancel_left,
    mul_inv_cancel]

/-- The linear map from `ℤ[A]^α` to the Alexander module of `(G, ψ)` sending the `j`-th basis
vector to the class of the commutator of `g` and the generator `x_j`. -/
noncomputable def commToModule (g : FreeGroup α) :
    (α → AddMonoidAlgebra ℤ A) →ₗ[AddMonoidAlgebra ℤ A] MultiModule ψ hψ :=
  Fintype.linearCombination (AddMonoidAlgebra ℤ A) fun j =>
    MultiModule.mk ψ hψ ⟨π (g * FreeGroup.of j * g⁻¹ * (FreeGroup.of j)⁻¹),
      map_commutator_mem_ker π ψ g (FreeGroup.of j)⟩

/-- The map `commToModule` on a basis vector. -/
theorem commToModule_single (g : FreeGroup α) (j : α) :
    commToModule π ψ hψ g (Pi.single j 1) =
      MultiModule.mk ψ hψ ⟨π (g * FreeGroup.of j * g⁻¹ * (FreeGroup.of j)⁻¹),
        map_commutator_mem_ker π ψ g (FreeGroup.of j)⟩ := by
  rw [commToModule, Fintype.linearCombination_apply_single, one_smul]

/-- Under the embedding of the Alexander module by the free differential, `commToModule` is the
endomorphism `commLinear` of `ℤ[A]^α`. -/
theorem multiModuleToQuot_commToModule (g : FreeGroup α) (v : α → AddMonoidAlgebra ℤ A) :
    multiModuleToQuot r π ψ hπ hker hψ (commToModule π ψ hψ g v) =
      Submodule.Quotient.mk (commLinear (ψ.comp π) g v) := by
  have h : multiModuleToQuot r π ψ hπ hker hψ ∘ₗ commToModule π ψ hψ g =
      (multiRel r (ψ.comp π)).mkQ ∘ₗ commLinear (ψ.comp π) g := by
    refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
    change multiModuleToQuot r π ψ hπ hker hψ (commToModule π ψ hψ g (Pi.single j 1)) =
      Submodule.Quotient.mk (commLinear (ψ.comp π) g (Pi.single j 1))
    rw [commToModule_single, multiModuleToQuot_mk, ← multiRow_of (ψ.comp π) j,
      commLinear_multiRow]
  exact LinearMap.congr_fun h v

include hπ hker in
/-- The map `commToModule` sends the free differential of a word `w` of the kernel to
`ψ g - 1` times the class of `w`. -/
theorem commToModule_multiRow (g w : FreeGroup α) (hw : π w ∈ ψ.ker) :
    commToModule π ψ hψ g (multiRow (ψ.comp π) w) =
      (single (ψ (π g)).toAdd (1 : ℤ) - 1 : AddMonoidAlgebra ℤ A) •
        MultiModule.mk ψ hψ ⟨π w, hw⟩ := by
  apply multiModuleToQuot_injective r π ψ hπ hker hψ
  have hw' : (ψ.comp π) w = 1 := hw
  rw [multiModuleToQuot_commToModule, map_smul, multiModuleToQuot_mk, commLinear,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    augLinear_multiRow, hw', toAdd_one, ← one_def, sub_self, zero_smul, sub_zero,
    Submodule.Quotient.mk_smul]
  rfl

include hπ hker in
/-- The map `commToModule` kills the free differential of `g`. -/
theorem commToModule_multiRow_self (g : FreeGroup α) :
    commToModule π ψ hψ g (multiRow (ψ.comp π) g) = 0 := by
  apply multiModuleToQuot_injective r π ψ hπ hker hψ
  rw [multiModuleToQuot_commToModule, commLinear_multiRow, mul_inv_cancel_right,
    mul_inv_cancel, multiRow_one, map_zero, Submodule.Quotient.mk_zero]

include hπ hker in
/-- The map `commToModule` kills the free differentials of the relators. -/
theorem commToModule_multiRow_relator (g : FreeGroup α) (i : ι) :
    commToModule π ψ hψ g (multiRow (ψ.comp π) (r i)) = 0 := by
  have h1 : π (r i) = 1 := by
    have h : r i ∈ π.ker := by
      rw [hker]
      exact Subgroup.subset_normalClosure ⟨i, rfl⟩
    exact MonoidHom.mem_ker.1 h
  have hw : π (r i) ∈ ψ.ker := by rw [h1]; exact one_mem _
  rw [commToModule_multiRow r π ψ hπ hker hψ g (r i) hw]
  have h2 : (⟨π (r i), hw⟩ : ψ.ker) = 1 := Subtype.ext h1
  rw [h2, MultiModule.mk_one, smul_zero]

/-- The submodule of `ℤ[A]^α` spanned by the free differentials of the relators and of the word
`g`. -/
noncomputable def multiRelWith (g : FreeGroup α) :
    Submodule (AddMonoidAlgebra ℤ A) (α → AddMonoidAlgebra ℤ A) :=
  Submodule.span (AddMonoidAlgebra ℤ A)
    (Set.range (Matrix.withRow (multiRow (ψ.comp π) g) (multiMatrix r (ψ.comp π))))

omit [Fintype α] in
/-- The relations lie in the larger submodule. -/
theorem multiRel_le_multiRelWith (g : FreeGroup α) :
    multiRel r (ψ.comp π) ≤ multiRelWith r π ψ g := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨some i, rfl⟩

omit [Fintype α] in
/-- The free differential of `g` lies in the larger submodule. -/
theorem multiRow_mem_multiRelWith (g : FreeGroup α) :
    multiRow (ψ.comp π) g ∈ multiRelWith r π ψ g :=
  Submodule.subset_span ⟨none, rfl⟩

include hπ hker in
/-- The map `commToModule` kills the larger submodule. -/
theorem multiRelWith_le_ker (g : FreeGroup α) :
    multiRelWith r π ψ g ≤ LinearMap.ker (commToModule π ψ hψ g) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨(_ | i), rfl⟩
  · exact commToModule_multiRow_self r π ψ hπ hker hψ g
  · exact commToModule_multiRow_relator r π ψ hπ hker hψ g i

include hπ hker in
/-- **From the Alexander module to the Jacobian.**  For every word `g`, the element
`(ψ g - 1) ^ |α|` multiplies the maximal minors of a matrix of relations between generators of
the Alexander module into the ideal of the minors of size `|α| - 1` of the matrix of the
relators. -/
theorem pow_mul_mem_elementaryIdeal_one (g : FreeGroup α) {p q : Type*} [Fintype p]
    (B : Matrix q p (AddMonoidAlgebra ℤ A))
    (πB : (p → AddMonoidAlgebra ℤ A) →ₗ[AddMonoidAlgebra ℤ A] MultiModule ψ hψ)
    (hπB : Function.Surjective πB) (hB : ∀ i, B i ∈ LinearMap.ker πB)
    {x : AddMonoidAlgebra ℤ A} (hx : x ∈ B.elementaryIdeal 0) :
    (single (ψ (π g)).toAdd (1 : ℤ) - 1 : AddMonoidAlgebra ℤ A) ^ Fintype.card α * x ∈
      (multiMatrix r (ψ.comp π)).elementaryIdeal 1 := by
  refine Matrix.elementaryIdeal_zero_withRow_le_elementaryIdeal_one _
    (multiRow (ψ.comp π) g) ?_
  refine Module.pow_mul_mem_elementaryIdeal_zero B _ πB (multiRelWith r π ψ g).mkQ
    (Submodule.mkQ_surjective _) hB (Submodule.ker_mkQ _)
    ((Submodule.mapQ (multiRel r (ψ.comp π)) (multiRelWith r π ψ g) LinearMap.id
      (multiRel_le_multiRelWith r π ψ g)).comp (multiModuleToQuot r π ψ hπ hker hψ)) _
    (fun j => ?_) hx
  obtain ⟨b, hb⟩ := hπB (MultiModule.mk ψ hψ ⟨π (g * FreeGroup.of j * g⁻¹ * (FreeGroup.of j)⁻¹),
    map_commutator_mem_ker π ψ g (FreeGroup.of j)⟩)
  refine ⟨b, ?_⟩
  rw [hb, LinearMap.comp_apply, multiModuleToQuot_mk, Submodule.mapQ_apply, LinearMap.id_apply,
    multiRow_commutator, multiRow_of, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.eq]
  have h1 : (ψ.comp π) g = ψ (π g) := rfl
  rw [h1, sub_sub_cancel_left]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (multiRow_mem_multiRelWith r π ψ g))

include hπ hker in
/-- **From the Jacobian to the Alexander module.**  For every word `g`, a power of `ψ g - 1`
multiplies the minors of size `|α| - 1` of the matrix of the relators into the ideal of the
maximal minors of a relation matrix of the Alexander module. -/
theorem pow_mul_mem_elementaryIdeal_zero (g : FreeGroup α) {p q : Type*} [Fintype p]
    [DecidableEq p] (B : Matrix q p (AddMonoidAlgebra ℤ A))
    (πB : (p → AddMonoidAlgebra ℤ A) →ₗ[AddMonoidAlgebra ℤ A] MultiModule ψ hψ)
    (hπB : Function.Surjective πB)
    (hB : LinearMap.ker πB = Submodule.span (AddMonoidAlgebra ℤ A) (Set.range B))
    {x : AddMonoidAlgebra ℤ A} (hx : x ∈ (multiMatrix r (ψ.comp π)).elementaryIdeal 1) :
    (single (ψ (π g)).toAdd (1 : ℤ) - 1 : AddMonoidAlgebra ℤ A) ^ (Fintype.card p + 1) * x ∈
      B.elementaryIdeal 0 := by
  have h1 := Matrix.mul_mem_elementaryIdeal_zero_withRow (multiMatrix r (ψ.comp π))
    (multiRow (ψ.comp π) g) (augVec (ψ.comp π)) _
    (multiMatrix_mulVec_augVec (ψ.comp π) r (comp_relator_eq_one r π ψ hker))
    (multiRow_dotProduct_augVec (ψ.comp π) g) hx
  have h2 := Module.pow_mul_mem_elementaryIdeal_zero
    (Matrix.withRow (multiRow (ψ.comp π) g) (multiMatrix r (ψ.comp π))) B
    (multiRelWith r π ψ g).mkQ πB hπB
    (fun i => by
      rw [Submodule.ker_mkQ]
      exact Submodule.subset_span ⟨i, rfl⟩) hB
    ((multiRelWith r π ψ g).liftQ (commToModule π ψ hψ g)
      (multiRelWith_le_ker r π ψ hπ hker hψ g))
    (single (ψ (π g)).toAdd (1 : ℤ) - 1) (fun j => ?_) h1
  · rw [pow_succ, mul_assoc]
    exact h2
  · induction h : πB (Pi.single j 1) using MultiModule.induction_on with
    | h k =>
      obtain ⟨k, hk⟩ := k
      obtain ⟨w, rfl⟩ := hπ k
      refine ⟨multiRow (ψ.comp π) w, ?_⟩
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply,
        commToModule_multiRow r π ψ hπ hker hψ g w hk]

include hπ hker in
/-- **The order of the Alexander module of a presented group.**  Let `G` be the group with
generators `x_j`, `j : α`, and relators `r i`, let `ψ` be a homomorphism of `G` onto a
commutative group `A` whose group ring `ℤ[A]` is a Noetherian domain with greatest common
divisors, and suppose that `ψ g₁ - 1` and `ψ g₂ - 1` are relatively prime for two elements
`g₁`, `g₂`.  Then the orders of the Alexander module of `(G, ψ)` are the greatest common divisors
of the minors of size `|α| - 1` of the matrix of the free differentials of the relators. -/
theorem isOrder_multiModule_iff_of_isRelPrime [IsDomain (AddMonoidAlgebra ℤ A)]
    [IsGCDMonoid (AddMonoidAlgebra ℤ A)] [IsNoetherianRing (AddMonoidAlgebra ℤ A)]
    (g₁ g₂ : FreeGroup α)
    (hrel : IsRelPrime (single (ψ (π g₁)).toAdd (1 : ℤ) - 1 : AddMonoidAlgebra ℤ A)
      (single (ψ (π g₂)).toAdd (1 : ℤ) - 1))
    (d : AddMonoidAlgebra ℤ A) :
    Module.IsOrderB (AddMonoidAlgebra ℤ A) (MultiModule ψ hψ) d ↔
      (multiMatrix r (ψ.comp π)).elementaryIdeal 1 ≤ Ideal.span {d} ∧
        ∀ e : AddMonoidAlgebra ℤ A,
          (multiMatrix r (ψ.comp π)).elementaryIdeal 1 ≤ Ideal.span {e} → e ∣ d := by
  have hfin : Module.Finite (AddMonoidAlgebra ℤ A) (MultiModule ψ hψ) :=
    Module.Finite.of_injective (multiModuleToQuot r π ψ hπ hker hψ)
      (multiModuleToQuot_injective r π ψ hπ hker hψ)
  obtain ⟨p, s, hs⟩ := Module.Finite.exists_fin (R := AddMonoidAlgebra ℤ A)
    (M := MultiModule ψ hψ)
  set πB := Fintype.linearCombination (AddMonoidAlgebra ℤ A) s with hπBdef
  have hπB : Function.Surjective πB := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hs]
  obtain ⟨q, t, ht⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (LinearMap.ker πB))
  set B : Matrix (Fin q) (Fin p) (AddMonoidAlgebra ℤ A) := Matrix.of t with hBdef
  have hB : LinearMap.ker πB = Submodule.span (AddMonoidAlgebra ℤ A) (Set.range B) := ht.symm
  have hB' : ∀ i, B i ∈ LinearMap.ker πB := fun i => by
    rw [hB]
    exact Submodule.subset_span ⟨i, rfl⟩
  have key : ∀ e : AddMonoidAlgebra ℤ A, B.elementaryIdeal 0 ≤ Ideal.span {e} ↔
      (multiMatrix r (ψ.comp π)).elementaryIdeal 1 ≤ Ideal.span {e} := by
    intro e
    constructor
    · intro he
      refine Ideal.le_span_singleton_of_isRelPrime
        (hrel.pow (m := Fintype.card (Fin p) + 1) (n := Fintype.card (Fin p) + 1))
        (fun z hz => ?_) (fun z hz => ?_) he
      · exact pow_mul_mem_elementaryIdeal_zero r π ψ hπ hker hψ g₁ B πB hπB hB hz
      · exact pow_mul_mem_elementaryIdeal_zero r π ψ hπ hker hψ g₂ B πB hπB hB hz
    · intro he
      refine Ideal.le_span_singleton_of_isRelPrime
        (hrel.pow (m := Fintype.card α) (n := Fintype.card α))
        (fun z hz => ?_) (fun z hz => ?_) he
      · exact pow_mul_mem_elementaryIdeal_one r π ψ hπ hker hψ g₁ B πB hπB hB' hz
      · exact pow_mul_mem_elementaryIdeal_one r π ψ hπ hker hψ g₂ B πB hπB hB' hz
  rw [Module.isOrder_iff_elementaryIdeal_zero_of_surjective B πB hπB hB d, key d]
  exact and_congr_right fun _ => forall_congr' fun e => by rw [key e]

end Presentation

end FurtherProofs.RationalSurgery.Alexander
