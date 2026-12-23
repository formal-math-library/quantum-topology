import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points

/-!
# Arithmetic of the values of cocharacters at units

The value `l(v)` of a cocharacter at a unit is additive in `l`, multiplicative in `v` and natural
in the algebra.  For a commutative group two successive moves of a section of a torsor, by points
`a · l(v)` and `b · m(v)`, are therefore one move by `(a * b) · (l + m)(v)`: positions of
successive modifications of bundles add.

## Main results

* `LanglandsTheory.cocharacterPoint_add`, `LanglandsTheory.cocharacterPoint_mul`,
  `LanglandsTheory.cocharacterPoint_comp`: the laws.
* `LanglandsTheory.lift_act_position_add`: successive moves of a section.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  LanglandsStatement
open scoped LaurentPolynomial MonObj

namespace LanglandsTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {R R' : CommAlgCat.{u} k}

/-- The point of the torus that a cocharacter gives at a unit, as a map out of the characters. -/
def cocharacterValue (l : Λ →+ ℤ) (v : (R : Type u)ˣ) : AddMonoidAlgebra k Λ →ₐ[k] R :=
  AddMonoidAlgebra.lift k R Λ
    ((Units.coeHom R).comp ((zpowersHom (R : Type u)ˣ v).comp l.toMultiplicative))

omit [IsAlgClosed k] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
theorem cocharacterValue_single (l : Λ →+ ℤ) (v : (R : Type u)ˣ) (x : Λ) :
    cocharacterValue (k := k) l v (AddMonoidAlgebra.single x 1) =
      ((v ^ l x : (R : Type u)ˣ) : R) := by
  simp [cocharacterValue]

omit [IsAlgClosed k] in
/-- The map of test schemes of a map of algebras is the map of spectra. -/
theorem testHom_eq_algHomEquivSpec (φ : R ⟶ R') : testHom φ = algHomEquivSpec φ.hom :=
  Over.OverMorphism.ext rfl

/-- The value of a cocharacter, through the torus. -/
theorem cocharacterPoint_eq (l : Λ →+ ℤ) (v : (R : Type u)ˣ) :
    GrassmannianPoint.cocharacterPoint P l v = algHomEquivSpec
      ((cocharacterValue l v).comp (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)) := by
  refine (testHom_eq_algHomEquivSpec (R := CommAlgCat.of k H) (R' := R) _).trans
    (congrArg algHomEquivSpec (AlgHom.ext fun a => ?_))
  change AddMonoidAlgebra.lift k R ℤ _ (AddMonoidAlgebra.mapDomain l (P.torus a)) =
    cocharacterValue l v (P.torus a)
  induction P.torus a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [AddMonoidAlgebra.mapDomain_add, map_add, hf, hg]
  | single x c =>
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.lift_single, cocharacterValue,
      AddMonoidAlgebra.lift_single]
    simp

/-- The value is natural in the algebra. -/
theorem cocharacterPoint_comp (l : Λ →+ ℤ) (v : (R : Type u)ˣ) (φ : R ⟶ R') :
    testHom φ ≫ GrassmannianPoint.cocharacterPoint P l v =
      GrassmannianPoint.cocharacterPoint P l (Units.map φ.hom.toRingHom.toMonoidHom v) := by
  rw [cocharacterPoint_eq, cocharacterPoint_eq, testHom_eq_algHomEquivSpec]
  refine (algHomEquivSpec_comp φ.hom _).symm.trans ?_
  rw [← AlgHom.comp_assoc]
  refine congrArg (fun f => algHomEquivSpec (AlgHom.comp f _)) ?_
  refine AddMonoidAlgebra.algHom_ext (fun x => ?_) ?_
  swap
  · ext
  rw [AlgHom.comp_apply, cocharacterValue_single, cocharacterValue_single, ← map_zpow]
  rfl

/-- The value is additive in the cocharacter. -/
theorem cocharacterPoint_add (l m : Λ →+ ℤ) (v : (R : Type u)ˣ) :
    GrassmannianPoint.cocharacterPoint P (l + m) v =
      GrassmannianPoint.cocharacterPoint P l v * GrassmannianPoint.cocharacterPoint P m v := by
  rw [cocharacterPoint_eq, cocharacterPoint_eq, cocharacterPoint_eq]
  refine Eq.trans ?_ (algHomEquivSpec_mul (WithConv.toConv _) (WithConv.toConv _))
  refine congrArg algHomEquivSpec ?_
  refine Eq.trans ?_ (AlgHom.convMul_comp_bialgHom_distrib (WithConv.toConv _)
    (WithConv.toConv _) P.torus)
  refine congrArg (fun f : AddMonoidAlgebra k Λ →ₐ[k] R =>
    f.comp (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)) ?_
  refine AddMonoidAlgebra.algHom_ext (fun x => ?_) ?_
  swap
  · ext
  simp [AlgHom.convMul_apply, cocharacterValue_single, zpow_add]

/-- The value is multiplicative in the unit. -/
theorem cocharacterPoint_mul (l : Λ →+ ℤ) (v w : (R : Type u)ˣ) :
    GrassmannianPoint.cocharacterPoint P l (v * w) =
      GrassmannianPoint.cocharacterPoint P l v * GrassmannianPoint.cocharacterPoint P l w := by
  rw [cocharacterPoint_eq, cocharacterPoint_eq, cocharacterPoint_eq]
  refine Eq.trans ?_ (algHomEquivSpec_mul (WithConv.toConv _) (WithConv.toConv _))
  refine congrArg algHomEquivSpec ?_
  refine Eq.trans ?_ (AlgHom.convMul_comp_bialgHom_distrib (WithConv.toConv _)
    (WithConv.toConv _) P.torus)
  refine congrArg (fun f : AddMonoidAlgebra k Λ →ₐ[k] R =>
    f.comp (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)) ?_
  refine AddMonoidAlgebra.algHom_ext (fun x => ?_) ?_
  swap
  · ext
  simp [AlgHom.convMul_apply, cocharacterValue_single, mul_zpow]

/-- For a commutative group, moving a section by `a · l(v)` and then by `b · m(v)` is moving it by
`(a * b) · (l + m)(v)`: successive positions add. -/
theorem lift_act_position_add [IsCommMonObj (hopfGroup k H)]
    {Y : Over (Spec (CommRingCat.of k))} {Q : SchemeTorsor (hopfGroup k H) Y}
    (F : testScheme R ⟶ Q.tot) (a b : testScheme R ⟶ hopfGroup k H) (l m : Λ →+ ℤ)
    (v : (R : Type u)ˣ) :
    lift (lift (lift (lift F a ≫ Q.act) (GrassmannianPoint.cocharacterPoint P l v) ≫ Q.act) b ≫
        Q.act) (GrassmannianPoint.cocharacterPoint P m v) ≫ Q.act =
      lift (lift F (a * b) ≫ Q.act) (GrassmannianPoint.cocharacterPoint P (l + m) v) ≫ Q.act := by
  simp only [SchemeTorsor.act, ← Q.action.act_mul, cocharacterPoint_add]
  congr 2
  rw [mul_assoc a, mul_comm (GrassmannianPoint.cocharacterPoint P l v) b, ← mul_assoc a,
    mul_assoc (a * b)]

end LanglandsTheory

end
