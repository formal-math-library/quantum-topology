/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Periodicity
import Canon.Lemmas.KTheory.Banach.SkeletalTower
import Canon.Lemmas.KTheory.Banach.SuspensionVanishing
import Mathlib.Analysis.Complex.Basic

/-!
# Periodicity of the suspensions by Euclidean spaces

Periodicity for the trivial character says that a suspension by two more dimensions does not
change equivariant `K_0`, naturally in the algebra.  So the suspensions by the Euclidean spaces
of even dimension have the groups of the algebra, and those of odd dimension those of the
suspension by the line, which vanish when invertible matrices with scalar part one have countable
spectrum.

## Main results

* `KTheory.AlgAction.euclideanPeriodicity`: the isomorphism from degree `j` to degree `j + 2`.
* `KTheory.AlgAction.euclideanPeriodicity_natural`: its naturality.
* `KTheory.AlgAction.k0EquivEuclideanEven`: the even degrees.
* `KTheory.AlgAction.k0_zeroAtInfty_euclidean_odd_eq_zero`: vanishing in odd degree.
-/

open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap (mapValues constHom continuous_mapValues)

namespace KTheory

namespace AlgAction

/-- The trivial line times the `j`-dimensional Euclidean space is the one of dimension
`j + 2`. -/
noncomputable def trivialLineProdHomeomorph (G : Type*) [Group G] [TopologicalSpace G] (j : ℕ) :
    WeightLine (1 : G →ₜ* Circle) × EuclideanSpace ℝ (Fin j) ≃ₜ
      EuclideanSpace ℝ (Fin (j + 2)) :=
  (((WeightLine.toComplex 1).trans Complex.equivRealProdCLM.toHomeomorph).prodCongr
      (Homeomorph.refl _)).trans
    ((Homeomorph.prodAssoc ℝ ℝ (EuclideanSpace ℝ (Fin j))).trans
      (((Homeomorph.refl ℝ).prodCongr (lineProdHomeomorph j)).trans (lineProdHomeomorph (j + 1))))

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A B : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  (α : AlgAction G A) {β : AlgAction G B}

/-- A function on the trivial line with values in functions on a Euclidean space, as a function
on the Euclidean space of two dimensions more. -/
noncomputable def fromTrivialLine (G A : Type*) [Group G] [TopologicalSpace G]
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (j : ℕ) :
    C₀(WeightLine (1 : G →ₜ* Circle), C₀(EuclideanSpace ℝ (Fin j), A)) →ₙₐ[ℂ]
      C₀(EuclideanSpace ℝ (Fin (j + 2)), A) :=
  (ZeroAtInftyContinuousMap.compNonUnitalAlgHom (R := ℂ)
    (trivialLineProdHomeomorph G j).symm.toCocompactMap).comp uncurryZeroAtInfty

/-- The inverse of `fromTrivialLine`. -/
noncomputable def toTrivialLine (G A : Type*) [Group G] [TopologicalSpace G]
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (j : ℕ) :
    C₀(EuclideanSpace ℝ (Fin (j + 2)), A) →ₙₐ[ℂ]
      C₀(WeightLine (1 : G →ₜ* Circle), C₀(EuclideanSpace ℝ (Fin j), A)) :=
  curryZeroAtInfty.comp (ZeroAtInftyContinuousMap.compNonUnitalAlgHom (R := ℂ)
    (trivialLineProdHomeomorph G j).toCocompactMap)

omit [IsTopologicalGroup G] in
/-- The values of `fromTrivialLine`. -/
@[simp]
theorem fromTrivialLine_apply (j : ℕ)
    (F : C₀(WeightLine (1 : G →ₜ* Circle), C₀(EuclideanSpace ℝ (Fin j), A)))
    (z : EuclideanSpace ℝ (Fin (j + 2))) :
    fromTrivialLine G A j F z =
      F ((trivialLineProdHomeomorph G j).symm z).1 ((trivialLineProdHomeomorph G j).symm z).2 :=
  rfl

omit [IsTopologicalGroup G] in
/-- The values of `toTrivialLine`. -/
@[simp]
theorem toTrivialLine_apply (j : ℕ) (F : C₀(EuclideanSpace ℝ (Fin (j + 2)), A))
    (u : WeightLine (1 : G →ₜ* Circle)) (v : EuclideanSpace ℝ (Fin j)) :
    toTrivialLine G A j F u v = F (trivialLineProdHomeomorph G j (u, v)) := rfl

omit [IsTopologicalGroup G] in
/-- The trivial character fixes its line. -/
theorem smul_trivialLine (g : G) (z : WeightLine (1 : G →ₜ* Circle)) : g • z = z :=
  (WeightLine.toComplex 1).injective (by simp)

/-- `fromTrivialLine` is equivariant. -/
theorem isEquivariant_fromTrivialLine (j : ℕ) :
    ((α.zeroAtInfty (EuclideanSpace ℝ (Fin j))).zeroAtInftySpace
      (WeightLine (1 : G →ₜ* Circle))).IsEquivariant
      (α.zeroAtInfty (EuclideanSpace ℝ (Fin (j + 2)))) (fromTrivialLine G A j) :=
  fun g F => by
    ext z
    simp [zeroAtInftySpace, zeroAtInfty, smul_trivialLine]

/-- `toTrivialLine` is equivariant. -/
theorem isEquivariant_toTrivialLine (j : ℕ) :
    (α.zeroAtInfty (EuclideanSpace ℝ (Fin (j + 2)))).IsEquivariant
      ((α.zeroAtInfty (EuclideanSpace ℝ (Fin j))).zeroAtInftySpace
        (WeightLine (1 : G →ₜ* Circle))) (toTrivialLine G A j) :=
  fun g F => by
    ext u v
    simp [zeroAtInftySpace, zeroAtInfty, smul_trivialLine]

variable [CompleteSpace A]

/-- **Periodicity of suspensions.** Two dimensions more do not change equivariant `K_0`. -/
noncomputable def euclideanPeriodicity (j : ℕ) :
    (α.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0 ≃+
      (α.zeroAtInfty (EuclideanSpace ℝ (Fin (j + 2)))).k0 :=
  ((α.zeroAtInfty (EuclideanSpace ℝ (Fin j))).bottEquiv 1).trans
    (k0Equiv (fromTrivialLine G A j) (toTrivialLine G A j) (α.isEquivariant_fromTrivialLine j)
      (α.isEquivariant_toTrivialLine j)
      (fun F => by ext u v; simp)
      fun F => by ext z; simp)

/-- The isomorphism is multiplication by the Bott element followed by the change of variables. -/
theorem euclideanPeriodicity_apply (j : ℕ) (x : (α.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0) :
    α.euclideanPeriodicity j x = k0Map (fromTrivialLine G A j)
      (α.isEquivariant_fromTrivialLine j)
      ((α.zeroAtInfty (EuclideanSpace ℝ (Fin j))).bottHom 1 x) := rfl

variable {α}

/-- **Periodicity of suspensions is natural.** -/
theorem euclideanPeriodicity_natural [CompleteSpace B] (j : ℕ) {f : A →ₙₐ[ℂ] B}
    (hf : α.IsEquivariant β f) (hc : Continuous f)
    (x : (α.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0) :
    β.euclideanPeriodicity j
        (k0Map (mapValues (EuclideanSpace ℝ (Fin j)) f hc) (hf.mapValues hc) x) =
      k0Map (mapValues (EuclideanSpace ℝ (Fin (j + 2))) f hc) (hf.mapValues hc)
        (α.euclideanPeriodicity j x) := by
  have h := bottHom_k0Map (α := α.zeroAtInfty (EuclideanSpace ℝ (Fin j)))
    (β := β.zeroAtInfty (EuclideanSpace ℝ (Fin j))) (1 : G →ₜ* Circle)
    (f := mapValues (EuclideanSpace ℝ (Fin j)) f hc) (hf.mapValues hc)
    (continuous_mapValues _ f hc) x
  refine (congrArg (k0Map (fromTrivialLine G B j) (β.isEquivariant_fromTrivialLine j)) h).trans ?_
  rw [euclideanPeriodicity_apply]
  refine (k0Map_k0Map _ _ _).trans (Eq.trans ?_ (k0Map_k0Map _ _ _).symm)
  exact k0Map_congr _ _ (fun F => ZeroAtInftyContinuousMap.ext fun z => rfl) _

variable (α)

omit [CompleteSpace A] [IsTopologicalGroup G] in
/-- The suspension in dimension zero is the algebra. -/
noncomputable def k0EquivEuclideanZero :
    (α.zeroAtInfty (EuclideanSpace ℝ (Fin 0))).k0 ≃+ α.k0 :=
  k0Equiv (ZeroAtInftyContinuousMap.evalHom (0 : EuclideanSpace ℝ (Fin 0))) (constHom (EuclideanSpace ℝ (Fin 0)))
    (fun _ _ => rfl) (fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)
    (fun F => ZeroAtInftyContinuousMap.ext fun x => congrArg F (Subsingleton.elim 0 x))
    fun _ => rfl

/-- The suspensions in even degree have the groups of the algebra. -/
noncomputable def k0EquivEuclideanEven :
    ∀ k : ℕ, α.k0 ≃+ (α.zeroAtInfty (EuclideanSpace ℝ (Fin (2 * k)))).k0
  | 0 => α.k0EquivEuclideanZero.symm
  | k + 1 => (k0EquivEuclideanEven k).trans (α.euclideanPeriodicity (2 * k))

/-- If the suspension by the line has zero `K_0`, so do the suspensions in odd degree. -/
theorem k0_zeroAtInfty_euclidean_odd_eq_zero_of_real
    (h : ∀ x : (α.zeroAtInfty ℝ).k0, x = 0)
    (k : ℕ) (x : (α.zeroAtInfty (EuclideanSpace ℝ (Fin (2 * k + 1)))).k0) : x = 0 := by
  induction k with
  | zero =>
    let e : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
      (Homeomorph.prodUnique ℝ (EuclideanSpace ℝ (Fin 0))).symm.trans (lineProdHomeomorph 0)
    exact (α.k0EquivHomeomorph e).injective <| (h _).trans (map_zero _).symm
  | succ k ih =>
    rw [← (α.euclideanPeriodicity (2 * k + 1)).apply_symm_apply x,
      ih ((α.euclideanPeriodicity _).symm x), map_zero]

/-- If invertible matrices with scalar part one have countable spectrum, the suspensions in odd
degree have zero `K_0`. -/
theorem k0_zeroAtInfty_euclidean_odd_eq_zero
    (hspec : ∀ (n : ℕ) (g : Matrix (Fin n) (Fin n) (Unitization ℂ A)), IsUnit g →
      g.map (Unitization.fstHom ℂ A) = 1 → (spectrum ℂ g).Countable)
    (k : ℕ) (x : (α.zeroAtInfty (EuclideanSpace ℝ (Fin (2 * k + 1)))).k0) : x = 0 :=
  α.k0_zeroAtInfty_euclidean_odd_eq_zero_of_real (α.k0_zeroAtInfty_real_eq_zero hspec) k x

end AlgAction

end KTheory
