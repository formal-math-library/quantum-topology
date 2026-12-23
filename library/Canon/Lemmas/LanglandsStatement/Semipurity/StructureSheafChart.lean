import Canon.DerivedGeometry.DModules
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Canon.Lemmas.LanglandsStatement.Semipurity.CoordinateRegular
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenAcyclic
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenBase

/-!
# Local cohomology of the structure sheaf along a coordinate subspace

Let `U` be an affine open with coordinates of a scheme over a field of characteristic zero and `Y`
the zero locus in `U` of `m` of them. The extensions by `O` with supports in `Y`, as D-modules, are
concentrated in degree `m`, and there the classes killed by the `m` coordinates are the multiples
of one class with annihilator their ideal, killed by the remaining coordinate derivatives.

## Main results

* `Semipurity.exists_coordinateSocle_structureModule`.
-/

universe w u

open CategoryTheory Limits Abelian TopologicalSpace Opposite AlgebraicGeometry DerivedGeometry
  LanglandsStatement

noncomputable section

namespace Semipurity

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  {U : X.left.Opens}

attribute [local instance] sectionsAlgebra

/-- Functions on an open as sections of its differential operators. -/
def functionOperators (U : X.left.Opens) :
    Γ(X.left, U) →+* (differentialOperatorSheaf X).obj.obj (op U) :=
  mulOn X U

omit [CharZero k] in
/-- A function acts on functions by multiplication. -/
theorem functionOperators_smul {V : X.left.Opens} (h : V ≤ U) (a : Γ(X.left, U))
    (s : Γ(X.left, V)) :
    (differentialOperatorSheaf X).obj.map (homOfLE h).op (functionOperators X U a) •
      (show (structureModule X).val.obj (op V) from s) = restrictSections X h a * s :=
  rfl

omit [CharZero k] in
theorem functionOperators_smul_self (a s : Γ(X.left, U)) :
    functionOperators X U a • (show (structureModule X).val.obj (op U) from s) = a * s :=
  congrArg (fun b : Γ(X.left, U) => b * s) (restrictSections_self X U a)

variable (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))

/-- A coordinate derivative as an operator on the open. -/
def coordinateOperator (i : Fin n) : (differentialOperatorSheaf X).obj.obj (op U) :=
  (differentialFrameOn X hU c).op i

/-- The commutation relation of a coordinate derivative with functions. -/
theorem coordinateOperator_mul (i : Fin n) (a : Γ(X.left, U)) :
    coordinateOperator X hU c i * functionOperators X U a =
      functionOperators X U a * coordinateOperator X hU c i +
        functionOperators X U (c.deriv i a) := by
  have h := (differentialFrameOn X hU c).op_coeff i a
  rw [coe_differentialFrameOn_coeff, coe_differentialFrameOn_coeff] at h
  exact h

/-- The coordinate derivatives kill the constant function. -/
theorem coordinateOperator_one (i : Fin n) :
    coordinateOperator X hU c i •
      (show (structureModule X).val.obj (op U) from (1 : Γ(X.left, U))) = 0 := by
  have h := congrArg (fun P : differentialOperators k Γ(X.left, U) => P.1 (1 : Γ(X.left, U)))
    ((AlgEquiv.ofBijective _ (evalOperators_bijective X hU c)).apply_symm_apply
      (c.derivOperator i))
  exact h.trans (c.deriv i).map_one_eq_zero

variable [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [IsNoetherianRing Γ(X.left, U)] {m : ℕ} (e : Fin m ↪ Fin n)

/-- Extensions by `O` with supports in the zero locus of some coordinates are concentrated in
their number, where the socle has one horizontal generator. -/
theorem exists_coordinateSocle_structureModule {Y : Set X.left} (hY : IsLocallyClosed Y)
    (hYeq : Y = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j)))) :
    IsChartConcentrated (functionOperators X U) (fun f => X.left.basicOpen f)
        (fun f => X.left.basicOpen_le f) hY (structureModule X) m ∧
      ∃ ε : ChartExt (functionOperators X U) le_rfl hY (structureModule X) m,
        CoordinateSocle (fun j => c.coord (e j)) ε ∧ ∀ i, i ∉ Set.range e →
          (differentialOperatorSheaf X).obj.map (homOfLE (le_refl U)).op
            (coordinateOperator X hU c i) • ε = 0 := by
  classical
  have hqc := (DModule.structureSheaf X).property
  obtain ⟨H₀, ε₀, hε₀, hor₀⟩ := exists_coordinateSocle_zero
    (ψ := functionOperators X U) (B := fun f => X.left.basicOpen f)
    (hB := fun f => X.left.basicOpen_le f) (hW := U.isOpen.isLocallyClosed)
    (O := structureModule X) (ε₀ := (1 : Γ(X.left, U)))
    (fun p => subsingleton_ext_freeOn_of_isAffineOpen _ hU _ hqc p)
    (fun f p => subsingleton_ext_freeOn_of_isAffineOpen _ (hU.basicOpen f) _ hqc p)
    (fun f => by
      show Function.Bijective fun s : Γ(X.left, X.left.basicOpen f) =>
        restrictSections X (X.left.basicOpen_le f) f * s
      have hunit : IsUnit (restrictSections X (X.left.basicOpen_le f) f) := by
        have := hU.isLocalization_basicOpen f
        exact IsLocalization.Away.algebraMap_isUnit (S := Γ(X.left, X.left.basicOpen f)) f
      obtain ⟨u, hu⟩ := hunit
      rw [← hu]
      exact u.mulLeft_bijective)
    (fun f s => by
      have := hU.isLocalization_basicOpen f
      obtain ⟨⟨a, ⟨_, i, rfl⟩⟩, h⟩ := IsLocalization.surj
        (S := Γ(X.left, X.left.basicOpen f)) (Submonoid.powers f) s
      exact ⟨i, a, (mul_comm _ _).trans h⟩)
    (fun f a h => by
      have := hU.isLocalization_basicOpen f
      obtain ⟨⟨_, i, rfl⟩, hi⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f)
        Γ(X.left, X.left.basicOpen f) a).1 h
      exact ⟨i, (functionOperators_smul_self X _ a).trans hi⟩)
    (by
      refine ⟨fun a b h => ?_, fun s => ⟨show Γ(X.left, U) from s,
        (functionOperators_smul_self X s 1).trans (mul_one (show Γ(X.left, U) from s))⟩⟩
      exact (mul_one a).symm.trans ((functionOperators_smul_self X a 1).symm.trans
        (h.trans ((functionOperators_smul_self X b 1).trans (mul_one b)))))
  have hdual : ∀ j, c.deriv (e j) (c.coord (e j)) = 1 := fun j => by simp
  have hortho : Pairwise fun i j => c.deriv (e i) (c.coord (e j)) = 0 := fun i j h => by
    simp [e.injective.ne h]
  obtain ⟨H, ε, hε, hor⟩ := exists_coordinateSocle (fun f g => X.left.basicOpen_mul f g) H₀ hε₀
    (fun j => c.coord (e j)) (fun j => coordinateOperator X hU c (e j))
    (fun j => c.deriv (e j)) (fun j => coordinateOperator_mul X hU c (e j))
    (fun i j => (differentialFrameOn X hU c).op_commute (e i) (e j)) hdual hortho
    (isSMulRegular_quotient_span _ hdual hortho) Y hY hYeq
  refine ⟨H, ε, hε, fun i hi => hor _ (c.deriv i) (coordinateOperator_mul X hU c i) (fun j => ?_)
    (hor₀ _ (coordinateOperator_one X hU c i))⟩
  rw [CoordinateSystem.deriv_coord, if_neg fun h => hi ⟨j, h.symm⟩]

end Semipurity
