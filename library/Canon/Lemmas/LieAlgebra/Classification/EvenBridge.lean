/-
Lie superalgebras with zero odd part as Lie algebras.
-/
import Canon.Lemmas.LieSuper.Classical
import Canon.LieSuper.Supertrace
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# Purely even Lie superalgebras and Lie algebras

A Lie superalgebra `g` on `L` whose odd part is zero is a Lie algebra, as soon as `2` is
invertible in the ring of scalars (the structure `LieSuperalgebraB` asks for antisymmetry, and
`⁅x, x⁆ = 0` follows from it only then).  This file carries notions across.

* `LieSuperalgebraB.lieRing`, `LieSuperalgebraB.lieAlgebra`: the Lie ring and Lie algebra
  structures on `L` with `⁅x, y⁆ = g.bracket x y`.  They are definitions, to be installed
  locally with `letI`.
* `LieSuperalgebraB.isSimple_iff_lieAlgebra_isSimple`: `g` is simple if and only if this Lie
  algebra is simple.
* `LieSuperalgebraB.supertrace_eq_trace`, `LieSuperalgebraB.supertrace_bracket_comp_bracket`:
  the supertrace is the trace, and the Killing form of the Lie algebra is
  `str (ad x ∘ ad y)`.
* `LieSuperalgebraB.isSubquotientOf_of_equiv_lieSubalgebra`: a purely even `g` that is
  isomorphic to a Lie subalgebra of matrices is a subquotient of the matrix superalgebra on a
  basis of vectors of one parity.
* `LieSuperalgebraB.isSl_of_equiv`, `LieSuperalgebraB.isOsp_of_equiv_so`,
  `LieSuperalgebraB.isOsp_of_equiv_sp`: a purely even `g` isomorphic to `sl m`, `so m`, `sp n`
  is `sl(m|0)`, `osp(m|0)`, `osp(0|2n)`.
-/

open Matrix

namespace LieSuperalgebraB

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  (g : LieSuperalgebraB R L)

/-! ### Purely even Lie superalgebras -/

/-- If the odd part is zero the even part is everything. -/
theorem part_zero_eq_top (hodd : g.part 1 = ⊥) : g.part 0 = ⊤ := by
  have h := g.isCompl.sup_eq_top
  rwa [hodd, sup_bot_eq] at h

/-- The bracket of a purely even Lie superalgebra is antisymmetric. -/
theorem bracket_eq_neg_of_part_one_eq_bot (hodd : g.part 1 = ⊥) (x y : L) :
    g.bracket x y = -g.bracket y x := by
  have hx : ∀ z : L, z ∈ g.part 0 := fun z => by rw [g.part_zero_eq_top hodd]; trivial
  simpa using g.bracket_skew 0 0 x y (hx x) (hx y)

/-- The Jacobi identity of a purely even Lie superalgebra, in Leibniz form. -/
theorem bracket_leibniz_of_part_one_eq_bot (hodd : g.part 1 = ⊥) (x y z : L) :
    g.bracket x (g.bracket y z) = g.bracket (g.bracket x y) z + g.bracket y (g.bracket x z) := by
  have hx : ∀ z : L, z ∈ g.part 0 := fun z => by rw [g.part_zero_eq_top hodd]; trivial
  have h := g.jacobi 0 0 0 x y z (hx x) (hx y) (hx z)
  simp only [ZMod.val_zero, mul_zero, pow_zero, one_smul] at h
  rw [g.bracket_eq_neg_of_part_one_eq_bot hodd z (g.bracket x y),
    g.bracket_eq_neg_of_part_one_eq_bot hodd z x, map_neg] at h
  rw [← sub_eq_zero, ← h]
  abel

/-- The bracket of an element with itself vanishes in a purely even Lie superalgebra over a ring
in which `2` is invertible. -/
theorem bracket_self_of_part_one_eq_bot (hodd : g.part 1 = ⊥) (h2 : IsUnit (2 : R)) (x : L) :
    g.bracket x x = 0 := by
  have h := g.bracket_eq_neg_of_part_one_eq_bot hodd x x
  have h' : (2 : R) • g.bracket x x = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  obtain ⟨u, hu⟩ := h2
  have := congrArg (fun v => (↑u⁻¹ : R) • v) h'
  simpa [← hu, smul_smul] using this

/-- The Lie ring structure on the underlying module of a purely even Lie superalgebra over a
ring in which `2` is invertible: `⁅x, y⁆ = g.bracket x y`. -/
@[reducible]
def lieRing (hodd : g.part 1 = ⊥) (h2 : IsUnit (2 : R)) : LieRing L where
  bracket x y := g.bracket x y
  add_lie x y z := by simp
  lie_add x y z := by simp
  lie_self x := g.bracket_self_of_part_one_eq_bot hodd h2 x
  leibniz_lie x y z := g.bracket_leibniz_of_part_one_eq_bot hodd x y z

/-- The Lie algebra structure on the underlying module of a purely even Lie superalgebra over a
ring in which `2` is invertible. -/
@[reducible]
def lieAlgebra (hodd : g.part 1 = ⊥) (h2 : IsUnit (2 : R)) :
    @LieAlgebra R L _ (g.lieRing hodd h2) :=
  letI := g.lieRing hodd h2
  { lie_smul := fun c x y => by
      change g.bracket x (c • y) = c • g.bracket x y
      simp }

/-- In the Lie algebra of a purely even Lie superalgebra, the bracket is the bracket. -/
theorem lie_eq_bracket (hodd : g.part 1 = ⊥) (h2 : IsUnit (2 : R)) (x y : L) :
    letI := g.lieRing hodd h2
    ⁅x, y⁆ = g.bracket x y :=
  rfl

/-- In the Lie algebra of a purely even Lie superalgebra, the adjoint action of `x` is
`g.bracket x`. -/
theorem ad_eq_bracket (hodd : g.part 1 = ⊥) (h2 : IsUnit (2 : R)) (x : L) :
    letI := g.lieRing hodd h2
    letI := g.lieAlgebra hodd h2
    LieAlgebra.ad R L x = g.bracket x :=
  rfl

/-- A submodule of a purely even Lie superalgebra is an ideal if and only if it absorbs the
bracket: the grading condition is empty. -/
theorem isIdeal_iff_of_part_one_eq_bot (hodd : g.part 1 = ⊥) (I : Submodule R L) :
    g.IsIdeal I ↔ ∀ x y : L, y ∈ I → g.bracket x y ∈ I := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [g.part_zero_eq_top hodd, hodd, inf_top_eq, inf_bot_eq, sup_bot_eq]

/-- A purely even Lie superalgebra over a ring in which `2` is invertible is simple if and only
if the Lie algebra that it defines is simple. -/
theorem isSimple_iff_lieAlgebra_isSimple (hodd : g.part 1 = ⊥) (h2 : IsUnit (2 : R)) :
    g.IsSimple ↔ @LieAlgebra.IsSimple R L _ (g.lieRing hodd h2) (g.lieAlgebra hodd h2) := by
  let _ := g.lieRing hodd h2
  let _ := g.lieAlgebra hodd h2
  constructor
  · rintro ⟨⟨x, y, hxy⟩, hI⟩
    refine ⟨fun I => ?_, fun hab => hxy (hab.trivial x y)⟩
    have hI' : g.IsIdeal (I : Submodule R L) :=
      (g.isIdeal_iff_of_part_one_eq_bot hodd _).mpr fun x y hy => I.lie_mem hy
    rcases hI _ hI' with h | h
    · exact Or.inl ((LieSubmodule.toSubmodule_eq_bot I).mp h)
    · exact Or.inr ((LieSubmodule.toSubmodule_eq_top I).mp h)
  · rintro ⟨hI, hab⟩
    refine ⟨?_, fun I hIid => ?_⟩
    · by_contra hne
      push Not at hne
      exact hab ⟨fun x y => hne x y⟩
    · have hmem := (g.isIdeal_iff_of_part_one_eq_bot hodd I).mp hIid
      let J : LieIdeal R L := { I with lie_mem := fun {x y} hy => hmem x y hy }
      rcases hI J with h | h
      · exact Or.inl (by simpa [J] using congrArg LieSubmodule.toSubmodule h)
      · exact Or.inr (by simpa [J] using congrArg LieSubmodule.toSubmodule h)

/-- The parity operator of a purely even Lie superalgebra is the identity. -/
theorem parityOperator_eq_one (hodd : g.part 1 = ⊥) : g.parityOperator = 1 := by
  ext x
  have h0 : x ∈ g.part 0 := by rw [g.part_zero_eq_top hodd]; trivial
  simp [LieSuper.parityOperator, Submodule.projection_apply_of_mem_left g.isCompl h0,
    Submodule.projection_apply_of_mem_right g.isCompl.symm h0]

/-- The supertrace of a purely even Lie superalgebra is the trace. -/
theorem supertrace_eq_trace (hodd : g.part 1 = ⊥) (f : Module.End R L) :
    g.supertrace f = LinearMap.trace R L f := by
  simp [LieSuper.supertrace, g.parityOperator_eq_one hodd]

/-- For a purely even Lie superalgebra, the form `str (ad x ∘ ad y)` is the Killing form of the
Lie algebra that it defines. -/
theorem supertrace_bracket_comp_bracket (hodd : g.part 1 = ⊥) (h2 : IsUnit (2 : R)) (x y : L) :
    letI := g.lieRing hodd h2
    letI := g.lieAlgebra hodd h2
    g.supertrace (g.bracket x ∘ₗ g.bracket y) = killingForm R L x y := by
  rw [g.supertrace_eq_trace hodd]
  rfl

/-! ### Matrices over a basis of vectors of one parity -/

section OneParity

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ZMod 2)

omit [Fintype ι] [DecidableEq ι] in
/-- If all basis vectors have the same parity, every matrix is even. -/
theorem parityPart_zero_eq_top_of_const (hε : ∀ a b, ε a = ε b) :
    parityPart (R := R) ε 0 = ⊤ := by
  refine eq_top_iff.mpr fun M _ a b hab => absurd ?_ hab
  rw [hε a b]
  exact CharTwo.add_self_eq_zero (ε b)

omit [Fintype ι] [DecidableEq ι] in
/-- If all basis vectors have the same parity, the only odd matrix is zero. -/
theorem eq_zero_of_mem_parityPart_one_of_const (hε : ∀ a b, ε a = ε b) {M : Matrix ι ι R}
    (hM : M ∈ parityPart ε 1) : M = 0 := by
  ext a b
  refine hM a b ?_
  rw [hε a b, CharTwo.add_self_eq_zero]
  exact zero_ne_one

/-- If all basis vectors have the same parity, the supercommutator of two matrices is their
commutator. -/
theorem superCommutator_eq_commutator_of_const (hε : ∀ a b, ε a = ε b) (X Y : Matrix ι ι R) :
    LieSuper.superCommutator (parityPart (R := R) ε) X Y = X * Y - Y * X := by
  ext a b
  rw [superCommutator_matrix_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hε a c, CharTwo.add_self_eq_zero, ZMod.val_zero, zero_mul, pow_zero, one_mul]

/-- A purely even Lie superalgebra `g` that is isomorphic, with its bracket, to a Lie subalgebra
`S'` of matrices is the subquotient by zero of the matrix superalgebra over a basis of vectors of
one parity, on the subspace `S` that corresponds to `S'` under a bijection `σ` of the index
sets. -/
theorem isSubquotientOf_of_equiv_lieSubalgebra {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (hε : ∀ a b, ε a = ε b) (σ : ι ≃ ι') (S : Submodule R (Matrix ι ι R))
    (S' : LieSubalgebra R (Matrix ι' ι' R)) (hS : ∀ X, X ∈ S ↔ Matrix.reindex σ σ X ∈ S')
    (hodd : g.part 1 = ⊥) (e : L ≃ₗ[R] S') (he : ∀ x y, e (g.bracket x y) = ⁅e x, e y⁆) :
    g.IsSubquotientOf (parityPart ε)
      (fun X Y => LieSuper.superCommutator (parityPart (R := R) ε) X Y) S ⊥ := by
  have hmul : ∀ X Y : Matrix ι ι R, Matrix.reindex σ σ (X * Y - Y * X) =
      ⁅Matrix.reindex σ σ X, Matrix.reindex σ σ Y⁆ := by
    intro X Y
    rw [Ring.lie_def]
    simp only [Matrix.reindex_apply, Matrix.submatrix_sub, Matrix.submatrix_mul_equiv, Pi.sub_apply]
  have hcl : ∀ X ∈ S, ∀ Y ∈ S, X * Y - Y * X ∈ S := by
    intro X hX Y hY
    rw [hS, hmul]
    exact S'.lie_mem ((hS X).mp hX) ((hS Y).mp hY)
  let ψ : S →ₗ[R] S' :=
    ((Matrix.reindexLinearEquiv R R σ σ).toLinearMap.comp S.subtype).codRestrict S'.toSubmodule
      fun X => (hS X).mp X.2
  have hψ : ∀ X : S, (ψ X : Matrix ι' ι' R) = Matrix.reindex σ σ (X : Matrix ι ι R) :=
    fun X => rfl
  refine ⟨?_, ?_, e.symm.toLinearMap ∘ₗ ψ, ?_, ?_, ?_, ?_⟩
  · intro X hX Y hY
    beta_reduce
    rw [superCommutator_eq_commutator_of_const ε hε]
    exact hcl X hX Y hY
  · rw [parityPart_zero_eq_top_of_const ε hε, inf_top_eq]
    exact le_sup_left
  · intro y
    have hy : (Matrix.reindex σ σ).symm (e y : Matrix ι' ι' R) ∈ S := by
      rw [hS, Equiv.apply_symm_apply]
      exact (e y).2
    refine ⟨⟨_, hy⟩, ?_⟩
    have : ψ ⟨_, hy⟩ = e y := Subtype.ext (by rw [hψ]; exact Equiv.apply_symm_apply _ _)
    change e.symm (ψ ⟨_, hy⟩) = y
    rw [this, LinearEquiv.symm_apply_apply]
  · intro X
    have h0 : (ψ X : Matrix ι' ι' R) = Matrix.reindexLinearEquiv R R σ σ (X : Matrix ι ι R) := rfl
    rw [Submodule.mem_bot, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.map_eq_zero_iff, ← Submodule.coe_eq_zero, h0, LinearEquiv.map_eq_zero_iff,
      Submodule.coe_eq_zero]
  · intro i X hX
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · rw [g.part_zero_eq_top hodd]
      trivial
    · have hX0 : X = 0 := Subtype.ext (eq_zero_of_mem_parityPart_one_of_const ε hε hX)
      rw [hX0, map_zero]
      exact zero_mem _
  · intro X Y Z hZ
    beta_reduce at hZ
    rw [superCommutator_eq_commutator_of_const ε hε] at hZ
    have hZ' : ψ Z = ⁅ψ X, ψ Y⁆ := Subtype.ext (by
      rw [hψ, hZ, hmul, LieSubalgebra.coe_bracket, hψ, hψ])
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hZ', LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]

end OneParity

/-! ### The classical families -/

section Classical

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A purely even Lie superalgebra that is isomorphic, with its bracket, to the Lie algebra
`sl m` of matrices of trace zero is `sl(m|0)`. -/
theorem isSl_of_equiv (hodd : g.part 1 = ⊥) {m : ℕ}
    (e : L ≃ₗ[R] LieAlgebra.SpecialLinear.sl (Fin m) R)
    (he : ∀ x y, e (g.bracket x y) = ⁅e x, e y⁆) : g.IsSl m 0 := by
  refine g.isSubquotientOf_of_equiv_lieSubalgebra (blockParity (Fin m) (Fin 0)) ?_
    (Equiv.sumEmpty (Fin m) (Fin 0)) _ _ ?_ hodd e he
  · rintro (a | a) (b | b)
    · rfl
    · exact b.elim0
    · exact a.elim0
    · exact a.elim0
  · intro X
    change Matrix.supertrace (R := R) (blockParity (Fin m) (Fin 0)) X = 0 ↔
      Matrix.trace (Matrix.reindex (Equiv.sumEmpty (Fin m) (Fin 0))
        (Equiv.sumEmpty (Fin m) (Fin 0)) X) = 0
    have h : Matrix.supertrace (R := R) (blockParity (Fin m) (Fin 0)) X =
        Matrix.trace (Matrix.reindex (Equiv.sumEmpty (Fin m) (Fin 0))
          (Equiv.sumEmpty (Fin m) (Fin 0)) X) := by
      simp [Matrix.supertrace, Matrix.trace, blockParity]
    rw [h]

/-- If all basis vectors have the same parity, the matrices that preserve the form of `osp` in
the graded sense are those that preserve it in the plain sense. -/
theorem mem_ospSubmodule_iff_of_const (m n : ℕ)
    (hε : ∀ a b, blockParity (Fin m) (Fin n ⊕ Fin n) a = blockParity (Fin m) (Fin n ⊕ Fin n) b)
    (X : Matrix (Fin m ⊕ (Fin n ⊕ Fin n)) (Fin m ⊕ (Fin n ⊕ Fin n)) R) :
    X ∈ ospSubmodule R m n ↔ Xᵀ * ospForm R m n + ospForm R m n * X = 0 := by
  have hexp : ∀ a b, ((blockParity (Fin m) (Fin n ⊕ Fin n) a +
      blockParity (Fin m) (Fin n ⊕ Fin n) b).val *
        (blockParity (Fin m) (Fin n ⊕ Fin n) a).val) = 0 := by
    intro a b
    rw [hε a b, CharTwo.add_self_eq_zero, ZMod.val_zero, zero_mul]
  constructor
  · intro h
    ext a b
    have := h a b
    rw [hexp, pow_zero, one_mul] at this
    simpa using this
  · intro h a b
    rw [hexp, pow_zero, one_mul]
    simpa using congrFun (congrFun h a) b

/-- A purely even Lie superalgebra that is isomorphic, with its bracket, to the Lie algebra
`so m` of antisymmetric matrices is `osp(m|0)`. -/
theorem isOsp_of_equiv_so (hodd : g.part 1 = ⊥) {m : ℕ}
    (e : L ≃ₗ[R] LieAlgebra.Orthogonal.so (Fin m) R)
    (he : ∀ x y, e (g.bracket x y) = ⁅e x, e y⁆) : g.IsOsp m 0 := by
  have hε : ∀ a b, blockParity (Fin m) (Fin 0 ⊕ Fin 0) a =
      blockParity (Fin m) (Fin 0 ⊕ Fin 0) b := by
    rintro (a | a) (b | b)
    · rfl
    · exact isEmptyElim b
    · exact isEmptyElim a
    · exact isEmptyElim a
  refine ⟨0, rfl, g.isSubquotientOf_of_equiv_lieSubalgebra (blockParity (Fin m) (Fin 0 ⊕ Fin 0))
    hε (Equiv.sumEmpty (Fin m) (Fin 0 ⊕ Fin 0)) _ _ ?_ hodd e he⟩
  intro X
  set σ := Equiv.sumEmpty (Fin m) (Fin 0 ⊕ Fin 0)
  have hG : Matrix.reindex σ σ (ospForm R m 0) = 1 := by
    ext i j
    simp [σ, ospForm, Matrix.one_apply]
  rw [mem_ospSubmodule_iff_of_const m 0 hε, LieAlgebra.Orthogonal.mem_so, eq_neg_iff_add_eq_zero,
    ← (Matrix.reindex σ σ).injective.eq_iff]
  have hre : Matrix.reindex σ σ (Xᵀ * ospForm R m 0 + ospForm R m 0 * X) =
      (Matrix.reindex σ σ X)ᵀ + Matrix.reindex σ σ X := by
    have h1 : Matrix.reindex σ σ (Xᵀ * ospForm R m 0 + ospForm R m 0 * X) =
        (Matrix.reindex σ σ X)ᵀ * Matrix.reindex σ σ (ospForm R m 0) +
          Matrix.reindex σ σ (ospForm R m 0) * Matrix.reindex σ σ X := by
      simp only [Matrix.reindex_apply, Matrix.submatrix_add, Matrix.submatrix_mul_equiv,
        Matrix.transpose_submatrix, Pi.add_apply]
    rw [h1, hG, mul_one, one_mul]
  rw [hre]
  exact ⟨fun h => by rw [h]; rfl, fun h => by rw [h]; rfl⟩

/-- A purely even Lie superalgebra that is isomorphic, with its bracket, to the symplectic Lie
algebra `sp n` of `2n × 2n` matrices is `osp(0|2n)`. -/
theorem isOsp_of_equiv_sp (hodd : g.part 1 = ⊥) {n : ℕ}
    (e : L ≃ₗ[R] LieAlgebra.Symplectic.sp (Fin n) R)
    (he : ∀ x y, e (g.bracket x y) = ⁅e x, e y⁆) : g.IsOsp 0 (2 * n) := by
  have hε : ∀ a b, blockParity (Fin 0) (Fin n ⊕ Fin n) a =
      blockParity (Fin 0) (Fin n ⊕ Fin n) b := by
    rintro (a | a) (b | b)
    · exact a.elim0
    · exact a.elim0
    · exact b.elim0
    · rfl
  refine ⟨n, rfl, g.isSubquotientOf_of_equiv_lieSubalgebra (blockParity (Fin 0) (Fin n ⊕ Fin n))
    hε (Equiv.emptySum (Fin 0) (Fin n ⊕ Fin n)) _ _ ?_ hodd e he⟩
  intro X
  set σ := Equiv.emptySum (Fin 0) (Fin n ⊕ Fin n)
  have hG : Matrix.reindex σ σ (ospForm R 0 n) = Matrix.J (Fin n) R := by
    ext i j
    simp [σ, ospForm]
  have hre : Matrix.reindex σ σ (Xᵀ * ospForm R 0 n + ospForm R 0 n * X) =
      (Matrix.reindex σ σ X)ᵀ * Matrix.J (Fin n) R +
        Matrix.J (Fin n) R * Matrix.reindex σ σ X := by
    rw [← hG]
    simp only [Matrix.reindex_apply, Matrix.submatrix_add, Matrix.submatrix_mul_equiv,
      Matrix.transpose_submatrix, Pi.add_apply]
  rw [mem_ospSubmodule_iff_of_const 0 n hε, ← (Matrix.reindex σ σ).injective.eq_iff, hre,
    LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg,
    eq_neg_iff_add_eq_zero]
  exact ⟨fun h => by rw [h]; rfl, fun h => by rw [h]; rfl⟩

end Classical

end LieSuperalgebraB
