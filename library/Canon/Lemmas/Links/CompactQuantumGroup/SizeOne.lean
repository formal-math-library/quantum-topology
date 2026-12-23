/-
Compact matrix quantum groups with a fundamental matrix of size one, such as the circle group.
-/
import Canon.BraidRep.Basic
import Canon.QuantumGroup.Corepresentation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Fundamental matrices of size one

When the fundamental matrix of a compact matrix quantum group has a single entry `u`, the tensor
powers of the fundamental corepresentation are the characters `u ^ k` with `k ≥ 0`.  For the circle
group, which has the coordinate as its entry, the conjugate character is none of them.
-/

noncomputable section

namespace Published.CompactQuantumGroup

open CategoryTheory CStarMinTensor Matrix UnitaryCorep
open scoped CStarAlgebra

/-- The coordinate function of the circle. -/
def circleCoord : C(Circle, ℂ) := ⟨fun z => z, by fun_prop⟩

@[simp]
theorem circleCoord_apply (z : Circle) : circleCoord z = z := rfl

theorem circleCoord_mem_unitary : circleCoord ∈ unitary C(Circle, ℂ) := by
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;>
  · ext z
    simp [← Complex.normSq_eq_conj_mul_self, Complex.mul_conj]

/-- The functional calculus of a unitary element. -/
def circleLift {B : Type*} [CStarAlgebra B] {b : B} (hb : b ∈ unitary B) : C(Circle, ℂ) →⋆ₐ[ℂ] B :=
  (cfcHom (isStarNormal_of_mem_unitary hb)).comp (ContinuousMap.compStarAlgHom' ℂ ℂ
    ⟨fun x => (⟨x.1, spectrum.subset_circle_of_unitary hb x.2⟩ : Circle), by fun_prop⟩)

theorem circleLift_coord {B : Type*} [CStarAlgebra B] {b : B} (hb : b ∈ unitary B) :
    circleLift hb circleCoord = b :=
  cfcHom_id (isStarNormal_of_mem_unitary hb)

theorem tmul_mem_unitary {A : Type*} [CStarAlgebra A] {a : A} (ha : a ∈ unitary A) :
    tmul a a ∈ unitary (CStarMinTensor A A) := by
  obtain ⟨h1, h2⟩ := Unitary.mem_iff.1 ha
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩
  · rw [star_tmul, tmul_mul_tmul, h1, tmul_one_one]
  · rw [star_tmul, tmul_mul_tmul, h2, tmul_one_one]

/-- The circle group, with the coordinate as fundamental matrix. -/
def circleGroup : CompactMatrixQuantumGroup.{0} 1 where
  carrier := C(Circle, ℂ)
  fund := Matrix.of fun _ _ => circleCoord
  fund_mem_unitary := by
    obtain ⟨h1, h2⟩ := Unitary.mem_iff.1 circleCoord_mem_unitary
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;>
    · refine Matrix.ext fun i j => ?_
      rw [Matrix.mul_apply, Fintype.sum_subsingleton _ j, Subsingleton.elim i j,
        Matrix.one_apply_eq, Matrix.star_apply]
      assumption
  isUnit_transpose := by
    refine IsUnit.of_mul_eq_one (Matrix.of fun _ _ => star circleCoord) ?_
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Fintype.sum_subsingleton _ j, Subsingleton.elim i j, Matrix.one_apply_eq]
    exact (Unitary.mem_iff.1 circleCoord_mem_unitary).2
  dense_adjoin := by
    have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      (StarAlgebra.adjoin ℂ (Set.range fun _ : Fin 1 × Fin 1 => circleCoord)) (by
        intro z w hzw
        exact ⟨circleCoord, ⟨circleCoord, StarAlgebra.subset_adjoin ℂ _ ⟨(0, 0), rfl⟩, rfl⟩,
          fun h => hzw (Circle.ext h)⟩)
    rw [dense_iff_closure_eq, ← StarSubalgebra.topologicalClosure_coe]
    exact congrArg SetLike.coe h
  comul := circleLift (tmul_mem_unitary circleCoord_mem_unitary)
  comul_fund i j := by
    rw [Fintype.sum_subsingleton _ j]
    exact circleLift_coord _

/-- The one-dimensional corepresentation of a group-like unitary. -/
def character {n : ℕ} {G : CompactMatrixQuantumGroup.{0} n} (a : G.carrier)
    (ha : a ∈ unitary G.carrier) (h : G.comul a = tmul a a) : UnitaryCorep G where
  dim := 1
  mat := Matrix.of fun _ _ => a
  mat_mem_unitary := by
    obtain ⟨h1, h2⟩ := Unitary.mem_iff.1 ha
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;>
    · refine Matrix.ext fun i j => ?_
      rw [Matrix.mul_apply, Fintype.sum_subsingleton _ j, Subsingleton.elim i j,
        Matrix.one_apply_eq, Matrix.star_apply]
      assumption
  comul_mat i j := by
    rw [Fintype.sum_subsingleton _ j]
    exact h

/-- With a fundamental matrix of size one, the tensor powers of the fundamental corepresentation are
the powers of its entry. -/
theorem tensorPow_fundamental (G : CompactMatrixQuantumGroup.{0} 1) (k : ℕ) :
    (BraidRep.tensorPow (fundamental G) k).dim = 1 ∧
      ∀ i j, (BraidRep.tensorPow (fundamental G) k).mat i j = G.fund 0 0 ^ k := by
  induction k with
  | zero =>
    refine ⟨rfl, fun (i j : Fin 1) => ?_⟩
    rw [pow_zero]
    exact (congrArg (fun x => (1 : Matrix (Fin 1) (Fin 1) G.carrier) x j)
      (Subsingleton.elim i j)).trans (Matrix.one_apply_eq j)
  | succ k ih =>
    obtain ⟨hd, hm⟩ := ih
    refine ⟨(one_mul _).trans hd, fun p q => ?_⟩
    obtain ⟨⟨i, a⟩, rfl⟩ := (finProdFinEquiv (m := 1)
      (n := (BraidRep.tensorPow (fundamental G) k).dim)).surjective p
    obtain ⟨⟨j, b⟩, rfl⟩ := (finProdFinEquiv (m := 1)
      (n := (BraidRep.tensorPow (fundamental G) k).dim)).surjective q
    refine (finKron_apply G.fund (BraidRep.tensorPow (fundamental G) k).mat i a j b).trans ?_
    rw [hm, Subsingleton.elim i 0, Subsingleton.elim j 0, pow_succ']

/-- With a fundamental matrix of size one, a vector `t` with `∑ i, t_i v_ij = t_j u ^ k` gives a
nonzero intertwiner to the `k`-th power. -/
theorem exists_hom_tensorPow {G : CompactMatrixQuantumGroup.{0} 1} {V : UnitaryCorep G} (k : ℕ)
    {t : Fin V.dim → ℂ} (ht : t ≠ 0) (h : ∀ j, ∑ i, t i • V.mat i j = t j • G.fund 0 0 ^ k) :
    ∃ f : V ⟶ BraidRep.tensorPow (fundamental G) k, f ≠ 0 := by
  obtain ⟨hd, hm⟩ := tensorPow_fundamental G k
  have : Subsingleton (Fin (BraidRep.tensorPow (fundamental G) k).dim) := by
    rw [hd]
    infer_instance
  refine ⟨homMk (Matrix.of fun _ j => t j) ?_, fun h0 => ht (funext fun j => ?_)⟩
  · rw [mem_intertwiners]
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_subsingleton _ i, hm]
    change ∑ l, algebraMap ℂ G.carrier (t l) * V.mat l j = _ * algebraMap ℂ G.carrier (t j)
    simp only [← Algebra.smul_def, ← Algebra.commutes, h]
  · exact congrFun (congrFun (congrArg Hom.matrix h0) ⟨0, hd.symm ▸ one_pos⟩) j

/-- A nonzero intertwiner between one-dimensional corepresentations makes their entries equal. -/
theorem eq_of_intertwiner {n : ℕ} {G : CompactMatrixQuantumGroup.{0} n} {V W : UnitaryCorep G}
    {a b : G.carrier} (hV : V.dim = 1) (hW : W.dim = 1) (ha : ∀ i j, V.mat i j = a)
    (hb : ∀ i j, W.mat i j = b) {f : V ⟶ W} (hf : f ≠ 0) : a = b := by
  have : Subsingleton (Fin V.dim) := hV ▸ inferInstance
  have : Subsingleton (Fin W.dim) := hW ▸ inferInstance
  obtain ⟨i, j, hij⟩ : ∃ i j, Hom.matrix f i j ≠ 0 := by
    by_contra! h
    exact hf (hom_ext (Matrix.ext h))
  have h := congrFun (congrFun (Hom.comm f) i) j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_subsingleton _ j,
    Fintype.sum_subsingleton _ i, ha, hb] at h
  change algebraMap ℂ G.carrier (Hom.matrix f i j) * a = b * algebraMap ℂ _ (Hom.matrix f i j) at h
  rw [← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def, ← sub_eq_zero, ← smul_sub,
    smul_eq_zero] at h
  exact sub_eq_zero.1 (h.resolve_left hij)

/-- A one-dimensional corepresentation is irreducible. -/
theorem isIrreducible_of_dim_eq_one {n : ℕ} {G : CompactMatrixQuantumGroup.{0} n}
    {V : UnitaryCorep G} (h : V.dim = 1) : V.IsIrreducible := by
  have : Subsingleton (Fin V.dim) := h ▸ inferInstance
  refine ⟨h ▸ one_ne_zero, fun f => ⟨Hom.matrix f ⟨0, h ▸ one_pos⟩ ⟨0, h ▸ one_pos⟩, hom_ext ?_⟩⟩
  ext i j
  rw [matrix_smul, matrix_id, Matrix.smul_apply, Subsingleton.elim i ⟨0, h ▸ one_pos⟩,
    Subsingleton.elim j ⟨0, h ▸ one_pos⟩, Matrix.one_apply_eq, smul_eq_mul, mul_one]

theorem star_circleCoord_ne_pow (k : ℕ) : star circleCoord ≠ circleCoord ^ k := by
  intro h
  have hζ := Complex.isPrimitiveRoot_exp (k + 2) (by omega)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ((k + 2 : ℕ) : ℂ))
  have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have h1 : star ζ = ζ ^ k := congrArg (fun f : C(Circle, ℂ) => f ⟨ζ, by simp [Submonoid.unitSphere, hn]⟩) h
  refine hζ.pow_ne_one_of_pos_of_lt (l := k + 1) (by omega) (by omega) ?_
  rw [pow_succ, ← h1, Complex.star_def, Complex.conj_mul', hn]
  norm_num

/-- The conjugate character of the circle group. -/
def circleConj : UnitaryCorep circleGroup :=
  character (G := circleGroup) (star circleCoord) (Unitary.star_mem circleCoord_mem_unitary)
    ((map_star (circleLift (tmul_mem_unitary circleCoord_mem_unitary)) circleCoord).trans
      ((congrArg star (circleLift_coord _)).trans (star_tmul _ _)))

/-- The conjugate character of the circle has no nonzero intertwiner to a tensor power of the
fundamental corepresentation. -/
theorem circleConj_hom_eq_zero {k : ℕ}
    (f : circleConj ⟶ BraidRep.tensorPow (fundamental circleGroup) k) : f = 0 := by
  by_contra hf
  exact star_circleCoord_ne_pow k (eq_of_intertwiner (G := circleGroup) rfl
    (tensorPow_fundamental circleGroup k).1 (fun _ _ => rfl)
    (tensorPow_fundamental circleGroup k).2 hf)

end Published.CompactQuantumGroup

end
