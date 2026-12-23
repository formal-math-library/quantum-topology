import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf.PowerRepresentation
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The powers of an affine group

The first power of `G` is `G`, the zeroth is trivial, the points of `Gⁿ⁺¹` are pairs of points of
`G` and of `Gⁿ`, and those of `G²` are algebra maps out of `H ⊗ H`.  The square of the
multiplicative group has four rational points of order at most two.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement WithConv
open scoped TensorProduct

namespace LanglandsTheory.PowerGroup

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The first power of `G` is `G`. -/
def oneIso : powerGroup k H 1 ≅ affineGroupFunctor k H :=
  NatIso.ofComponents
    (fun R => (MulEquiv.piUnique fun _ : Fin 1 => HopfAlgebra.Points k H R).toGrpIso)
    fun _ => GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

/-- The zeroth power is trivial. -/
theorem subsingleton_zero (R : CommAlgCat.{u} k) : Subsingleton ((powerGroup k H 0).obj R) :=
  inferInstanceAs (Subsingleton (Fin 0 → HopfAlgebra.Points k H R))

/-- The points of the next power are the pairs of a point and a point of the power, naturally and
compatibly with the products. -/
theorem exists_succ_mulEquiv (n : ℕ) :
    ∃ e : ∀ R : CommAlgCat.{u} k, (powerGroup k H (n + 1)).obj R ≃*
        (affineGroupFunctor k H).obj R × (powerGroup k H n).obj R,
      ∀ (R S : CommAlgCat.{u} k) (f : R ⟶ S) x,
        e S ((powerGroup k H (n + 1)).map f x) =
          ((affineGroupFunctor k H).map f (e R x).1, (powerGroup k H n).map f (e R x).2) :=
  ⟨fun R =>
    { toFun := fun (x : Fin (n + 1) → HopfAlgebra.Points k H R) => (x 0, fun i => x i.succ)
      invFun := fun x => show Fin (n + 1) → HopfAlgebra.Points k H R from Fin.cons x.1 x.2
      left_inv := fun x => Fin.cons_self_tail x
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl },
    fun _ _ _ _ => rfl⟩

/-- A point of `G` is the same as an algebra map out of `H`. -/
def pointsEquiv (R : Type u) [CommRing R] [Algebra k R] :
    HopfAlgebra.Points k H R ≃ (H →ₐ[k] R) where
  toFun g := g.1.ofConv
  invFun f := HopfAlgebra.Points.ofAlgHom k H f
  left_inv g := Units.ext (congrArg toConv (AlgHom.comp_id g.1.ofConv))
  right_inv f := AlgHom.comp_id f

/-- **The square of `G` is represented by `H ⊗ H`**, naturally: the pair `(g, g')` goes to
`a ⊗ b ↦ g(a) g'(b)`. -/
theorem exists_two_equiv :
    ∃ e : ∀ R : CommAlgCat.{u} k, (powerGroup k H 2).obj R ≃ (H ⊗[k] H →ₐ[k] R),
      (∀ (R : CommAlgCat.{u} k) (g : Fin 2 → HopfAlgebra.Points k H R) a b,
        e R g (a ⊗ₜ b) = (g 0).1.ofConv a * (g 1).1.ofConv b) ∧
      ∀ (R S : CommAlgCat.{u} k) (f : R ⟶ S) x,
        e S ((powerGroup k H 2).map f x) = f.hom.comp (e R x) := by
  refine ⟨fun R =>
    { toFun := fun (g : Fin 2 → HopfAlgebra.Points k H R) =>
        Algebra.TensorProduct.lift (g 0).1.ofConv (g 1).1.ofConv fun _ _ => Commute.all _ _
      invFun := fun φ => show Fin 2 → HopfAlgebra.Points k H R from
        ![(pointsEquiv k H R).symm (φ.comp Algebra.TensorProduct.includeLeft),
          (pointsEquiv k H R).symm (φ.comp Algebra.TensorProduct.includeRight)]
      left_inv := ?_
      right_inv := fun φ => ?_ },
    fun R g a b => Algebra.TensorProduct.lift_tmul (g 0).1.ofConv (g 1).1.ofConv
      (fun _ _ => Commute.all _ _) a b,
    fun R S f x => Algebra.TensorProduct.ext' fun a b => ?_⟩
  · intro g
    change Fin 2 → HopfAlgebra.Points k H R at g
    funext i
    fin_cases i <;> refine (pointsEquiv k H R).injective ?_ <;>
      refine AlgHom.ext fun a => ?_ <;> simp [pointsEquiv] <;> rfl
  · refine Algebra.TensorProduct.ext' fun a b => ?_
    rw [Algebra.TensorProduct.lift_tmul]
    change (pointsEquiv k H R ((pointsEquiv k H R).symm _)) a *
      (pointsEquiv k H R ((pointsEquiv k H R).symm _)) b = _
    simp [← map_mul]
  · refine (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all _ _) a b).trans ?_
    refine Eq.trans ?_ (congrArg f.hom
      (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all _ _) a b)).symm
    rw [map_mul]
    rfl

/-- The square of the multiplicative group has more than two points killed by two. -/
theorem exists_two_torsion_gm :
    ∃ g g' : Fin 2 → HopfAlgebra.Points ℚ (AddMonoidAlgebra ℚ ℤ) (CommAlgCat.of ℚ ℚ),
      g ≠ g' ∧ g ≠ 1 ∧ g' ≠ 1 ∧ g * g = 1 ∧ g' * g' = 1 := by
  let p : HopfAlgebra.Points ℚ (AddMonoidAlgebra ℚ ℤ) (CommAlgCat.of ℚ ℚ) :=
    HopfAlgebra.Points.ofAlgHom ℚ _
      (AddMonoidAlgebra.lift ℚ ℚ ℤ ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (-1))))
  have hp : p ≠ 1 := fun h => by
    have h' := congrArg (fun q : HopfAlgebra.Points ℚ (AddMonoidAlgebra ℚ ℤ) (CommAlgCat.of ℚ ℚ) =>
      q.1.ofConv (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ))) h
    change AddMonoidAlgebra.lift ℚ ℚ ℤ _ (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ)) =
      Algebra.linearMap ℚ ℚ (Coalgebra.counit (R := ℚ) (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ))) at h'
    rw [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.counit_single] at h'
    norm_num at h'
  have hpp : p * p = 1 := by
    refine Units.ext (WithConv.ofConv_injective
      (AddMonoidAlgebra.algHom_ext (fun m => ?_) (Subsingleton.elim _ _)))
    change LinearMap.mul' ℚ ℚ (TensorProduct.map _ _
      (Coalgebra.comul (R := ℚ) (AddMonoidAlgebra.single m (1 : ℚ)))) =
        Algebra.linearMap ℚ ℚ (Coalgebra.counit (R := ℚ) (AddMonoidAlgebra.single m (1 : ℚ)))
    rw [AddMonoidAlgebra.comul_single, AddMonoidAlgebra.counit_single]
    simp only [CommSemiring.comul_apply, CommSemiring.counit_apply, TensorProduct.map_tmul,
      AddMonoidAlgebra.lsingle_apply, LinearMap.mul'_apply, Algebra.linearMap_apply]
    change AddMonoidAlgebra.lift ℚ ℚ ℤ _ (AddMonoidAlgebra.single m 1) *
      AddMonoidAlgebra.lift ℚ ℚ ℤ _ (AddMonoidAlgebra.single m 1) = _
    rw [AddMonoidAlgebra.lift_single]
    simp [← mul_zpow]
  refine ⟨![p, 1], ![1, p], fun h => hp (congrFun h 0), fun h => hp (congrFun h 0),
    fun h => hp (congrFun h 1), funext fun i => ?_, funext fun i => ?_⟩ <;>
  fin_cases i <;> simp [hpp]

end LanglandsTheory.PowerGroup

end
