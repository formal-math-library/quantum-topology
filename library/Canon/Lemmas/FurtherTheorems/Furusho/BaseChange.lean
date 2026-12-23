import Canon.Associator.Hexagon
import Canon.Lemmas.Associator.PentagonHexagon.Basic
import Canon.Lemmas.KashiwaraVergne.MapCoeffBasic

/-!
# Change of coefficients of a solution of the pentagon equation

Let `L` be a commutative algebra over a commutative ring `k`.  A series `Φ` in two noncommuting
letters over `L` is the change of coefficients of a series `φ` over `k` when each of its terms is
the image of the term of `φ` of the same degree under the map of free algebras that fixes the
letters.  Then `Φ` is group-like when `φ` is, and it satisfies the pentagon equation when `φ`
does.  Over fields the condition says that the coefficients of the words agree.

## Main results

* `FurtherTheorems.Furusho.freeMap k L X`: the map of free algebras.
* `FurtherTheorems.Furusho.isGroupLike_of_component_eq`,
  `FurtherTheorems.Furusho.satisfiesPentagon_of_component_eq`: the two properties.
* `FurtherTheorems.Furusho.component_eq_of_coeff_eq`: the condition on the coefficients of the words.
-/

open PowerSeries ChordDiagram TensorProduct Associator

namespace FurtherTheorems.Furusho

section Ring

variable (k L : Type*) [CommRing k] [CommRing L] [Algebra k L]

/-- The change of coefficients of noncommutative polynomials: the map of free algebras that fixes
the letters. -/
noncomputable def freeMap (X : Type*) : FreeAlgebra k X →ₐ[k] FreeAlgebra L X :=
  FreeAlgebra.lift k (FreeAlgebra.ι L)

/-- The change of coefficients fixes the letters. -/
@[simp]
theorem freeMap_ι {X : Type*} (x : X) : freeMap k L X (FreeAlgebra.ι k x) = FreeAlgebra.ι L x :=
  FreeAlgebra.lift_ι_apply _ _

/-- The change of coefficients of the tensor square of the noncommutative polynomials. -/
noncomputable def squareMap (X : Type*) :
    FreeAlgebra k X ⊗[k] FreeAlgebra k X →ₐ[k] FreeAlgebra L X ⊗[L] FreeAlgebra L X :=
  Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeLeft :
      FreeAlgebra L X →ₐ[L] _).restrictScalars k).comp (freeMap k L X))
    (((Algebra.TensorProduct.includeRight :
      FreeAlgebra L X →ₐ[L] _).restrictScalars k).comp (freeMap k L X))
    fun a b => by simp [Commute, SemiconjBy]

/-- The change of coefficients of a pure tensor. -/
@[simp]
theorem squareMap_tmul {X : Type*} (a b : FreeAlgebra k X) :
    squareMap k L X (a ⊗ₜ[k] b) = freeMap k L X a ⊗ₜ[L] freeMap k L X b := by
  refine (Algebra.TensorProduct.lift_tmul _ _ _ a b).trans ?_
  simp

/-- The coproduct commutes with the change of coefficients. -/
theorem freeComul_freeMap {X : Type*} (x : FreeAlgebra k X) :
    freeComul L X (freeMap k L X x) = squareMap k L X (freeComul k X x) := by
  have h : ((freeComul L X).restrictScalars k).comp (freeMap k L X) =
      (squareMap k L X).comp (freeComul k X) := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    simp [freeComul]
  exact DFunLike.congr_fun h x

variable {k L}

/-- Values at the images of elements are the images of the values. -/
theorem lift_freeMap {S : Type*} [Ring S] [Algebra L S] [Algebra k S] [IsScalarTower k L S]
    {S₀ : Type*} [Ring S₀] [Algebra k S₀] (c : S₀ →ₐ[k] S) (a b : S₀)
    (x : FreeAlgebra k (Fin 2)) :
    FreeAlgebra.lift L ![c a, c b] (freeMap k L (Fin 2) x) =
      c (FreeAlgebra.lift k ![a, b] x) := by
  have h : ((FreeAlgebra.lift L ![c a, c b]).restrictScalars k).comp (freeMap k L (Fin 2)) =
      c.comp (FreeAlgebra.lift k ![a, b]) := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    fin_cases i <;> simp
  exact DFunLike.congr_fun h x

variable {φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
  {Φ : GradedCompletion (FreeAlgebra.gradedPart L (Fin 2))}
  (hc : ∀ d, GradedCompletion.component (FreeAlgebra.gradedPart L (Fin 2)) d Φ =
    freeMap k L (Fin 2) (GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) d φ))

include hc

/-- The change of coefficients of a value of a series. -/
theorem map_eval {S : Type*} [Ring S] [Algebra L S] [Algebra k S] [IsScalarTower k L S]
    {S₀ : Type*} [Ring S₀] [Algebra k S₀] (c : S₀ →ₐ[k] S) (a b : S₀) :
    PowerSeries.map c.toRingHom (eval φ a b) = eval Φ (c a) (c b) := by
  ext d
  rw [coeff_map, coeff_eval, coeff_eval, hc]
  exact (lift_freeMap c a b _).symm

/-- A group-like series stays group-like when the coefficients are changed. -/
theorem isGroupLike_of_component_eq (h : IsGroupLike φ) : IsGroupLike Φ := by
  refine ⟨by rw [hc, h.component_zero, map_one], fun d => ?_⟩
  rw [hc, freeComul_freeMap, h.comul_component, map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [squareMap_tmul, hc, hc]

/-- A solution of the pentagon equation stays one when the coefficients are changed. -/
theorem satisfiesPentagon_of_component_eq (h : SatisfiesPentagon φ) : SatisfiesPentagon Φ := by
  let _ : Algebra k (HorizontalAlgebra L 4) :=
    Algebra.compHom (HorizontalAlgebra L 4) (algebraMap k L)
  have : IsScalarTower k L (HorizontalAlgebra L 4) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let c : HorizontalAlgebra k 4 →ₐ[k] HorizontalAlgebra L 4 :=
    HorizontalAlgebra.lift (HorizontalAlgebra.ι L)
      (fun i j l hij hil hjl => HorizontalAlgebra.chord_mul_add i j l hij hil hjl)
      (fun i j l m hij hlm h1 h2 h3 h4 =>
        HorizontalAlgebra.chord_mul_chord_of_disjoint i j l m hij hlm h1 h2 h3 h4)
  have hd : ∀ (i j : Fin 4) (h : i ≠ j),
      c (HorizontalAlgebra.chord k i j h) = HorizontalAlgebra.chord L i j h := fun i j h =>
    HorizontalAlgebra.lift_chord _ _ _ i j h
  have e := congrArg (PowerSeries.map c.toRingHom) h
  unfold SatisfiesPentagon
  simpa only [map_mul, map_eval hc c, map_add, hd] using e

end Ring

section Field

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {X : Type*}

/-- The change of coefficients applies the map of fields to the coefficient of every word. -/
theorem repr_freeMap (a : FreeAlgebra K X) (w : FreeMonoid X) :
    (FreeAlgebra.basisFreeMonoid L X).repr (freeMap K L X a) w =
      algebraMap K L ((FreeAlgebra.basisFreeMonoid K X).repr a w) := by
  have h : ((Finsupp.lapply w).comp
      (FreeAlgebra.basisFreeMonoid L X).repr.toLinearMap).restrictScalars K ∘ₗ
        (freeMap K L X).toLinearMap =
      (Algebra.linearMap K L) ∘ₗ (Finsupp.lapply w).comp
        (FreeAlgebra.basisFreeMonoid K X).repr.toLinearMap := by
    refine (FreeAlgebra.basisFreeMonoid K X).ext fun v => ?_
    have hv : freeMap K L X (FreeAlgebra.basisFreeMonoid K X v) =
        FreeAlgebra.basisFreeMonoid L X v := by
      induction v using FreeMonoid.inductionOn' with
      | one => simp [FreeAlgebra.basisFreeMonoid_apply]
      | of_mul x v ih =>
        simp only [FreeAlgebra.basisFreeMonoid_apply, map_mul] at ih ⊢
        rw [ih]
        simp
    classical
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, hv,
      LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.lapply_apply, Finsupp.single_apply,
      Algebra.linearMap_apply]
    split_ifs <;> simp
  exact LinearMap.congr_fun h a

/-- Series over two fields whose words have the same coefficients are changes of coefficients of
each other. -/
theorem component_eq_of_coeff_eq {φ : KV.Ass K X} {Φ : KV.Ass L X}
    (h : ∀ w, KV.Ass.coeff w Φ = algebraMap K L (KV.Ass.coeff w φ)) (d : ℕ) :
    GradedCompletion.component (FreeAlgebra.gradedPart L X) d Φ =
      freeMap K L X (GradedCompletion.component (FreeAlgebra.gradedPart K X) d φ) := by
  refine (FreeAlgebra.basisFreeMonoid L X).repr.injective (Finsupp.ext fun w => ?_)
  rw [repr_freeMap]
  by_cases hw : w.length = d
  · subst hw
    exact h (FreeMonoid.toList w)
  · exact (KV.Ass.repr_coeff_eq_zero Φ hw).trans
      ((congrArg (algebraMap K L) (KV.Ass.repr_coeff_eq_zero φ hw)).trans (map_zero _)).symm

end Field

end FurtherTheorems.Furusho
