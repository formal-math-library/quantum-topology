import Canon.Lemmas.FurtherNotions.CircleSymmetry.CoherentCocycle
import Canon.Lemmas.FurtherNotions.CircleSymmetry.SuspendedCocycle

/-!
# Cocycles of a suspension spectrum

Let `X` be a spectrum with cofibred base points whose structure maps collapse the ends of the
cylinders and the segments over the base points, so that each level is the suspension of the one
before. Then a cocycle of the first level relative to the base point is the first term of a family
of cocycles, and so gives a map from `X` to the spectrum of cocycles.

## Main results

* `FurtherNotions.CircleSymmetry.exists_cocycleFamily`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open CobordismProgram Topology AlgebraicTopology SSet
open scoped unitInterval

noncomputable section

namespace FurtherNotions.CircleSymmetry

/-- The cylinder on the singular complex maps to the singular complex of the cylinder. -/
def cylinderSimplices (X : Type) [TopologicalSpace X] :
    TopCat.toSSet.obj (TopCat.of X) ⊗ Δ[1] ⟶ TopCat.toSSet.obj (TopCat.of (I × X)) where
  app k := ↾fun p => (TopCat.toSSetObjEquiv _ k).symm
    ⟨fun z => (intervalWeight p.2 z, TopCat.toSSetObjEquiv _ k p.1 z),
      (intervalWeight p.2).continuous.prodMk (TopCat.toSSetObjEquiv _ k p.1).continuous⟩
  naturality k l θ := ConcreteCategory.hom_ext _ _ fun p => by
    apply (TopCat.toSSetObjEquiv _ l).injective
    refine ContinuousMap.ext fun z => ?_
    exact congrArg (fun t => (t, _)) (intervalWeight_map θ p.2 z)

/-- All of a simplex at the vertex `i` of the interval has weight `i`. -/
theorem intervalWeight_const (i : Fin 2) (k : SimplexCategoryᵒᵖ)
    (z : _root_.stdSimplex ℝ (Fin (k.unop.len + 1))) :
    (intervalWeight (SSet.stdSimplex.const.{0} 1 i k) z : ℝ) = (i : ℕ) := by
  have h : (SSet.stdSimplex.asOrderHom (SSet.stdSimplex.const.{0} 1 i k) :
      Fin (k.unop.len + 1) → Fin 2) = fun _ => i := rfl
  change _root_.stdSimplex.map
    (SSet.stdSimplex.asOrderHom (SSet.stdSimplex.const.{0} 1 i k)) z 1 = _
  rw [h, _root_.stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  fin_cases i <;> simp [_root_.stdSimplex.sum_eq_one z]

/-- The beginning of the cylinder. -/
theorem ι₀_cylinderSimplices (X : Type) [TopologicalSpace X] :
    ι₀ ≫ cylinderSimplices X =
      TopCat.toSSet.map (TopCat.ofHom (.prodMk (.const _ 0) (.id X))) := by
  ext k p
  apply (TopCat.toSSetObjEquiv _ k).injective
  refine ContinuousMap.ext fun z => ?_
  exact congrArg (fun t => (t, _)) (Subtype.ext ((intervalWeight_const 0 k z).trans Nat.cast_zero))

/-- The end of the cylinder. -/
theorem ι₁_cylinderSimplices (X : Type) [TopologicalSpace X] :
    ι₁ ≫ cylinderSimplices X =
      TopCat.toSSet.map (TopCat.ofHom (.prodMk (.const _ 1) (.id X))) := by
  ext k p
  apply (TopCat.toSSetObjEquiv _ k).injective
  refine ContinuousMap.ext fun z => ?_
  exact congrArg (fun t => (t, _)) (Subtype.ext ((intervalWeight_const 1 k z).trans Nat.cast_one))

variable {A : Type} [AddCommGroup A]

/-- **A cocycle of the first level relative to the base point is the first term of a family.** -/
theorem exists_cocycleFamily (X : SequentialSpectrum.{0})
    (hb : ∀ n, Cofibred ({X.base n} : Set (X.space n)))
    (hc : ∀ n, IsCollapse (cylinderBase (X.base n)) (X.structMap n)) {m : ℕ}
    {φ : singularCochain (X.space 0) A (m + 2)}
    (hφ : φ ∈ relativeCocycles ℤ (X.space 0) A {X.base 0} (m + 2)) :
    ∃ c : CocycleFamily A m (singularSpectrum.obj X), c.cocycle 0 = φ := by
  have step (n : ℕ) (u : relativeCocycles ℤ (X.space n) A {X.base n} (m + n + 2)) :
      ∃ v : relativeCocycles ℤ (X.space (n + 1)) A {X.base (n + 1)} (m + (n + 1) + 2),
        ∃ η : singularCochain (I × X.space n) A (m + n + 2),
          singularCoboundary ℤ _ A _ η = singularCochainMap ℤ A _ (X.structMap n) v.1 ∧
          singularCochainMap ℤ A _ (.prodMk (.const _ 0) (.id _)) η = 0 ∧
          singularCochainMap ℤ A _ (.prodMk (.const _ 1) (.id _)) η = u.1 ∧
          singularCochainMap ℤ A _ (.prodMk (.id I) (.const _ (X.base n))) η = 0 := by
    obtain ⟨ψ, hψ, η, h⟩ := exists_suspended_cocycle (hb n) (X.structMap n) (hc n) u.2
    rw [X.structMap_zero] at hψ
    exact ⟨⟨ψ, hψ⟩, η, h⟩
  choose v η hη h₀ h₁ h₂ using step
  let u (n : ℕ) : relativeCocycles ℤ (X.space n) A {X.base n} (m + n + 2) :=
    Nat.rec ⟨φ, hφ⟩ v n
  refine ⟨{
    cocycle := fun n => (u n).1
    coboundary_cocycle := fun n => (u n).2.2
    cocycle_base := fun n => funext fun p =>
      mem_relativeCochains_iff_forall.1 (u n).2.1 _ fun _ => rfl
    cylinder := fun n => pullCochain (cylinderSimplices _) (η n (u n))
    coboundary_cylinder := fun n => (coboundary_pullCochain _ _).trans
      (congrArg (pullCochain (cylinderSimplices _)) (hη n (u n)))
    cylinder_zero := fun n => (congrArg (pullCochain · (η n (u n)))
      (ι₀_cylinderSimplices _)).trans (h₀ n (u n))
    cylinder_one := fun n => (congrArg (pullCochain · (η n (u n)))
      (ι₁_cylinderSimplices _)).trans (h₁ n (u n))
    cylinder_base := fun n => funext fun p => ?_ }, rfl⟩
  exact congrFun (h₂ n (u n)) ((TopCat.toSSetObjEquiv (TopCat.of I) _).symm (intervalWeight p.2))

end FurtherNotions.CircleSymmetry
