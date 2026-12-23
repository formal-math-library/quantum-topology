/-
The crystal `B(∞)` and the crystals of orthonormal words in the two parts of the library.
-/
import Canon.Lemmas.Links3.Proofs.Crystal.BalancedTriple
import Canon.Lemmas.Links3.Proofs.Crystal.Basic
import Canon.Lemmas.Links3.Proofs.Crystal.KashiwaraHalf
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.InducedCrystal
import Canon.Published3.Crystal.InfinityCrystal

/-!
# The crystal `B(∞)` in the two parts of the library

`Canon.CrystalLattice.HasOrthonormalWords.crystal` is the crystal on the classes modulo `q` of the
vectors `f_{i₁} ⋯ f_{iₖ} x₀` of a vector space `M` over `ℚ(q)` with operators `e_i` and `f_i`.  When
`M` is isomorphic to Lusztig's algebra `f`, so that the operators are Kashiwara's operators `ẽ_i`
and `f̃_i` and `x₀` is `1`, it is the official crystal attached to the crystal basis
`(L(∞), B(∞))`.  The algebra presented by the quantum Serre relations is such a space, and its
crystal `Canon.QuantumGroup.infinityCrystal` is the official crystal `B(∞)`.

## Main definitions

* `Published3.Links.InfinityCrystal.elementEquiv`: the bijection of the sets of classes.

## Main statements

* `Published3.Links.InfinityCrystal.epsilon_elementEquiv`: the functions `ε_i` agree.
* `Published3.Links.InfinityCrystal.isIso_elementEquiv`: the crystals agree.
* `Published3.Links.InfinityCrystal.isIso_infinityCrystal`: the crystals `B(∞)` agree.
-/

noncomputable section

namespace Published3.Links.InfinityCrystal

open QuantumGroup Canon.CrystalLattice
open scoped Pointwise

section Quotient

variable {R : Subalgebra ℚ (RatFunc ℚ)} {M N : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  [AddCommGroup N] [Module (RatFunc ℚ) N]

/-- An isomorphism of spaces that takes a lattice `L` onto a lattice `L'` and a submodule `P` of `L`
onto a submodule `P'` of `L'` induces an isomorphism of the quotients. -/
def quotientEquiv (φ : M ≃ₗ[RatFunc ℚ] N) {L : Submodule R M} {L' : Submodule R N}
    (hL : L.map (φ.restrictScalars R).toLinearMap = L') {P : Submodule R L} {P' : Submodule R L'}
    (hP : ∀ (x : L) (y : L'), (y : N) = φ x → (y ∈ P' ↔ x ∈ P)) : (L ⧸ P) ≃ (L' ⧸ P') :=
  (Submodule.Quotient.equiv P P' ((φ.restrictScalars R).ofSubmodules L L' hL) (by
    ext y
    obtain ⟨x, rfl⟩ := ((φ.restrictScalars R).ofSubmodules L L' hL).surjective y
    rw [hP x _ rfl]
    exact ((φ.restrictScalars R).ofSubmodules L L' hL).injective.mem_set_image)).toEquiv

end Quotient

variable {I : Type*} {C : CartanDatum I} {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  {e f : I → M →ₗ[RatFunc ℚ] M} {x₀ : M} (φ : M ≃ₗ[RatFunc ℚ] LusztigAlgebraB C)

section Lattice

variable (hf : ∀ i x, φ (f i x) = LusztigAlgebraB.kashiwaraF C i (φ x)) (h1 : φ x₀ = 1)
include hf h1

/-- The isomorphism takes the vector of a word to the vector of the word. -/
theorem map_foldr (w : List I) :
    φ (w.foldr (fun i => f i) x₀) = (w.map (LusztigAlgebraB.kashiwaraF C)).prod 1 := by
  induction w with
  | nil => exact h1
  | cons i w ih =>
    rw [List.foldr_cons, hf, ih, List.map_cons, List.prod_cons, Module.End.mul_apply]

/-- The isomorphism takes the lattice of the words onto `L(∞)`. -/
theorem map_wordLattice : (wordLattice f x₀).map
    (φ.restrictScalars Canon.regularAtZero).toLinearMap = LusztigAlgebraB.crystalLattice C := by
  rw [wordLattice, Submodule.map_span, ← Set.range_comp, LusztigAlgebraB.crystalLattice]
  congr 2
  exact funext fun w => map_foldr φ hf h1 w

/-- The isomorphism takes `L(∞)` to the lattice of the words. -/
theorem mem_crystalLattice_iff (x : M) :
    φ x ∈ LusztigAlgebraB.crystalLattice C ↔ x ∈ wordLattice f x₀ := by
  rw [← map_wordLattice φ hf h1]
  exact φ.injective.mem_set_image

/-- The isomorphism takes `q L(∞)` to the multiples of `q` in the lattice of the words. -/
theorem mem_X_smul_crystalLattice_iff (x : M) :
    φ x ∈ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C ↔
      x ∈ qMul (wordLattice f x₀) := by
  refine (BalancedTriple.mem_qMul_iff (L := LusztigAlgebraB.crystalLattice C)).symm.trans ?_
  change (RatFunc.X : RatFunc ℚ)⁻¹ • φ x ∈ LusztigAlgebraB.crystalLattice C ↔
    (RatFunc.X : RatFunc ℚ)⁻¹ • x ∈ wordLattice f x₀
  rw [← map_smul]
  exact mem_crystalLattice_iff φ hf h1 _

/-- The bijection of the classes modulo `q` that the isomorphism induces. -/
def classEquiv : Reduction (wordLattice f x₀) ≃ (↥(LusztigAlgebraB.crystalLattice C) ⧸
    Submodule.comap (LusztigAlgebraB.crystalLattice C).subtype
      ((RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)) :=
  quotientEquiv (R := Crystal.regularAtZero) φ (map_wordLattice φ hf h1) fun _ _ hxy =>
    Iff.trans (iff_of_eq (congrArg (· ∈ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)
      hxy)) ((mem_X_smul_crystalLattice_iff φ hf h1 _).trans
        (reduce_eq_zero_iff.symm.trans (Submodule.Quotient.mk_eq_zero _)))

/-- The class of `x` goes to the class of the image of `x`. -/
theorem classEquiv_reduce (x : wordLattice f x₀) :
    classEquiv φ hf h1 (reduce x) =
      Submodule.Quotient.mk ⟨φ x, (mem_crystalLattice_iff φ hf h1 x).2 x.2⟩ :=
  rfl

/-- Zero goes to zero. -/
theorem classEquiv_zero : classEquiv φ hf h1 0 = 0 :=
  (classEquiv_reduce φ hf h1 0).trans ((Submodule.Quotient.mk_eq_zero _).2 (by
    rw [Submodule.mem_comap]
    exact (mem_X_smul_crystalLattice_iff φ hf h1 0).2 (zero_mem _)))

/-- The bijection takes the classes of the words that are not zero onto `B(∞)`. -/
theorem classEquiv_mem_crystal_iff (b : Reduction (wordLattice f x₀)) :
    classEquiv φ hf h1 b ∈ LusztigAlgebraB.crystal C ↔ b ∈ wordClasses f x₀ := by
  have h0 : classEquiv φ hf h1 b ≠ 0 ↔ b ≠ 0 := by
    rw [← classEquiv_zero φ hf h1, (classEquiv φ hf h1).injective.ne_iff]
  refine and_congr h0 (exists_congr fun w => ?_)
  constructor
  · rintro ⟨x, hx, hxb⟩
    refine (classEquiv φ hf h1).injective (Eq.trans ?_ hxb)
    rw [classEquiv_reduce]
    exact congrArg _ (Subtype.ext ((map_foldr φ hf h1 w).trans hx.symm))
  · rintro rfl
    exact ⟨_, map_foldr φ hf h1 w, rfl⟩

/-- The bijection from the set of the classes of the words onto `B(∞)`: it takes the class of `x` to
the class of the image of `x`. -/
def elementEquiv : wordClasses f x₀ ≃ LusztigAlgebraB.crystal C :=
  (classEquiv φ hf h1).subtypeEquiv fun b => (classEquiv_mem_crystal_iff φ hf h1 b).symm

/-- An operator on the classes of the words goes to the operator on the classes of `L(∞)`. -/
theorem classEquiv_reductionMap {t : M →ₗ[RatFunc ℚ] M}
    {T : Module.End (RatFunc ℚ) (LusztigAlgebraB C)}
    (ht : ∀ x, φ (t x) = T (φ x)) (h : ∀ x ∈ wordLattice f x₀, t x ∈ wordLattice f x₀)
    (hT : ∀ x ∈ LusztigAlgebraB.crystalLattice C, T x ∈ LusztigAlgebraB.crystalLattice C)
    (b : Reduction (wordLattice f x₀)) :
    classEquiv φ hf h1 (reductionMap t h b) =
      BasisCrystal.onClasses T hT (classEquiv φ hf h1 b) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  exact congrArg Submodule.Quotient.mk (Subtype.ext (ht x))

/-- The powers of an operator on the classes. -/
theorem classEquiv_iterate_reductionMap {t : M →ₗ[RatFunc ℚ] M}
    {T : Module.End (RatFunc ℚ) (LusztigAlgebraB C)}
    (ht : ∀ x, φ (t x) = T (φ x)) (h : ∀ x ∈ wordLattice f x₀, t x ∈ wordLattice f x₀)
    (hT : ∀ x ∈ LusztigAlgebraB.crystalLattice C, T x ∈ LusztigAlgebraB.crystalLattice C)
    (m : ℕ) (b : Reduction (wordLattice f x₀)) :
    classEquiv φ hf h1 ((reductionMap t h)^[m] b) =
      (BasisCrystal.onClasses T hT ^ m) (classEquiv φ hf h1 b) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', classEquiv_reductionMap φ hf h1 ht h hT, ih, pow_succ',
      Module.End.mul_apply]

variable {Bf : LinearMap.BilinForm (RatFunc ℚ) M} (h : HasOrthonormalWords Bf e f x₀)
  (he : ∀ i x, φ (e i x) = LusztigAlgebraB.kashiwaraE C i (φ x))
  (hB : LusztigAlgebraB.IsCrystalBasis C (LusztigAlgebraB.crystalLattice C)
    (LusztigAlgebraB.crystal C))
include he

/-- **The functions `ε_i` agree**: for a space of orthonormal words that is isomorphic to Lusztig's
algebra `f` with Kashiwara's operators, `Canon.CrystalLattice.HasOrthonormalWords.epsNat` is the
official function `ε_i` of the crystal basis `(L(∞), B(∞))`. -/
theorem epsilon_elementEquiv (i : I) (b : wordClasses f x₀) :
    BasisCrystal.epsilon hB i (elementEquiv φ hf h1 b) = h.epsNat i b := by
  refine congrArg sSup (Set.ext fun m => not_congr ?_)
  refine Iff.trans (iff_of_eq (congrArg (· = _) (classEquiv_iterate_reductionMap φ hf h1 (he i)
    (h.shortening.map_mem i) (hB.stable_e i) m b.1).symm)) ?_
  rw [← classEquiv_zero φ hf h1, (classEquiv φ hf h1).injective.eq_iff]

omit he in
/-- The degree of a class is the weight of its word. -/
theorem degree_elementEquiv (b : wordClasses f x₀) :
    BasisCrystal.degree hB (elementEquiv φ hf h1 b) = HasOrthonormalWords.classWeight b := by
  have hb := HasOrthonormalWords.wordClass_classWord b
  refine BasisCrystal.degree_eq hB (x := ⟨_, (mem_crystalLattice_iff φ hf h1 _).2
    (foldr_mem_wordLattice f x₀ (HasOrthonormalWords.classWord b))⟩) ?_
    (congrArg (classEquiv φ hf h1) hb)
  change φ _ ∈ _
  rw [map_foldr φ hf h1]
  exact LusztigAlgebraB.kashiwaraF_monomial_mem_weightSpace C _

variable {P : Type*} [AddCommGroup P] (W : WeightLattice C P)

/-- **The crystals agree**: for a space of orthonormal words that is isomorphic to Lusztig's algebra
`f` with Kashiwara's operators, the isomorphism induces an isomorphism of crystals from
`Canon.CrystalLattice.HasOrthonormalWords.crystal`, over the simple roots and coroots of a weight
lattice and with start weight `0`, to the official crystal attached to the crystal basis
`(L(∞), B(∞))`. -/
theorem isIso_elementEquiv :
    (Crystal.equivAbstract (h.crystal (C.rootDatum W.root W.coroot W.coroot_root) 0)).IsIso
      (BasisCrystal.crystal hB W) (elementEquiv φ hf h1) := by
  have hwt (b : wordClasses f x₀) : (BasisCrystal.crystal hB W).wt (elementEquiv φ hf h1 b) =
      (Crystal.equivAbstract (h.crystal (C.rootDatum W.root W.coroot W.coroot_root) 0)).wt b := by
    change -(BasisCrystal.degree hB _).sum _ = 0 - Canon.RootDatum.natRootHom _ _
    rw [degree_elementEquiv, zero_sub, Canon.RootDatum.natRootHom, Canon.RootDatum.rootHom,
      Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    simp
  have hε (i : I) (b : wordClasses f x₀) :
      (BasisCrystal.crystal hB W).ε i (elementEquiv φ hf h1 b) =
        (Crystal.equivAbstract (h.crystal (C.rootDatum W.root W.coroot W.coroot_root) 0)).ε i b :=
    congrArg (fun n : ℕ => ((n : ℤ) : WithBot ℤ)) (epsilon_elementEquiv φ hf h1 h he hB i b)
  refine AbstractCrystal.isIso_of_f_iff _ hwt hε (fun i b => ?_) fun i b b' => ?_
  · refine (AbstractCrystal.φ_eq_ε_add _ i _).trans ?_
    rw [hwt, hε]
    exact (AbstractCrystal.φ_eq_ε_add _ i _).symm
  · refine (BasisCrystal.within_eq_some_iff _).trans (Iff.trans ?_ partialMap_eq_some_iff.symm)
    refine Iff.trans (iff_of_eq (congrArg (· = _) (classEquiv_reductionMap φ hf h1 (hf i)
      (map_mem_wordLattice i) (hB.stable_f i) b.1).symm)) ?_
    exact (classEquiv φ hf h1).injective.eq_iff

end Lattice

/-- The operators and the start vector of the negative half go to those of Lusztig's algebra `f`,
so the set `B(∞)` of one goes to that of the other. -/
def infinityEquiv (C : CartanDatum I) :
    Canon.NegativeHalf.crystalSet C.toOther ≃ LusztigAlgebraB.crystal C :=
  elementEquiv (LusztigAlgebraB.ofOther C).toLinearEquiv (KashiwaraHalf.ofOther_kashiwaraF C)
    (map_one (LusztigAlgebraB.ofOther C))

/-- **The crystals `B(∞)` agree**: for the simple roots and coroots of a weight lattice, the
isomorphism from the algebra presented by the quantum Serre relations to Lusztig's algebra `f`
induces an isomorphism of crystals from `Canon.QuantumGroup.infinityCrystal` to the official crystal
`B(∞)`. -/
theorem isIso_infinityCrystal {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
    (hD : ∀ η, Canon.QuantumGroup.IsCrystalDegree C.toOther η) :
    (Crystal.equivAbstract (Canon.QuantumGroup.infinityCrystal
      (C.rootDatum W.root W.coroot W.coroot_root) hD)).IsIso
        (BasisCrystal.infinity W) (infinityEquiv C) :=
  isIso_elementEquiv _ _ _ _ (KashiwaraHalf.ofOther_kashiwaraE C) _ W

end Published3.Links.InfinityCrystal
