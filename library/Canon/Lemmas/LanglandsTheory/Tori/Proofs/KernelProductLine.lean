import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.LocallyProduct
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareWeights
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass

/-!
# The product kernel

The kernel of a product of tori on `(S₁ × S₂) × (D₁ × D₂)` is the tensor product of the pullbacks
of the kernels of the factors.  Its class at a family of points is the product of the classes of
the factors at the components, so it is a line bundle, it is trivial at the pair of the points
where the factors are, it restricts to each factor where the other one is trivial, it is
multiplicative in pairs, and along an Abel–Jacobi map in one coordinate it is the universal local
system of that coordinate.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4;
Laumon, *Transformation de Fourier généralisée*, Section 3.

## Main results

* `LanglandsTheory.ProductKernel.exists_isLineBundle_sheafClass`: the kernel;
* `LanglandsTheory.ProductKernel.pullbackClass_lift`: its values at families;
* `LanglandsTheory.ProductKernel.pullbackClass_prodMap_fst`,
  `LanglandsTheory.ProductKernel.pullbackClass_prodMap_snd`: restriction to the factors;
* `LanglandsTheory.ProductKernel.pullbackClass_lift_toPoint`: triviality at the pair of points;
* `LanglandsTheory.ProductKernel.pullbackClass_lift_mul`: multiplicativity;
* `LanglandsTheory.ProductKernel.pullbackClass_lift_abelJacobi_fst`,
  `LanglandsTheory.ProductKernel.pullbackClass_lift_abelJacobi_snd`: universality.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory
open DerivedGeometry InfinityCat
open DerivedGeometry.Prestack (sheafClass pullbackClass SheafClasses)

noncomputable section

namespace LanglandsTheory.ProductKernel

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

section General

variable {S₁ S₂ D₁ D₂ W : Prestack k}

/-- The class of the product kernel of two classes: the product of their pullbacks. -/
abbrev kernelClass (c₁ : SheafClasses (Prestack.prod S₁ D₁))
    (c₂ : SheafClasses (Prestack.prod S₂ D₂)) :
    SheafClasses (Prestack.prod (Prestack.prod S₁ S₂) (Prestack.prod D₁ D₂)) :=
  pullbackClass (Prestack.prod.map (Prestack.prod.fst S₁ S₂) (Prestack.prod.fst D₁ D₂)) c₁ *
    pullbackClass (Prestack.prod.map (Prestack.prod.snd S₁ S₂) (Prestack.prod.snd D₁ D₂)) c₂

/-- A sheaf with the class of the product of two line bundles is a line bundle. -/
theorem isLineBundle_of_sheafClass {P₁ : (Prestack.QCoh (Prestack.prod S₁ D₁) : SSet.{u + 1}) _⦋0⦌}
    {P₂ : (Prestack.QCoh (Prestack.prod S₂ D₂) : SSet.{u + 1}) _⦋0⦌}
    {K : (Prestack.QCoh (Prestack.prod (Prestack.prod S₁ S₂) (Prestack.prod D₁ D₂)) :
      SSet.{u + 1}) _⦋0⦌}
    (h₁ : Prestack.IsLineBundle _ P₁) (h₂ : Prestack.IsLineBundle _ P₂)
    (hK : sheafClass K = kernelClass (sheafClass P₁) (sheafClass P₂)) :
    Prestack.IsLineBundle _ K := by
  rw [kernelClass, Prestack.pullbackClass_sheafClass, Prestack.pullbackClass_sheafClass] at hK
  obtain ⟨i⟩ := Prestack.sheafClass_eq_mul_iff.1 hK
  exact (h₁.pullback _).of_iso_tensor _ (h₂.pullback _) i

/-- **The product kernel exists**: a line bundle with the product of the pullbacks as its class. -/
theorem exists_isLineBundle_sheafClass
    {P₁ : (Prestack.QCoh (Prestack.prod S₁ D₁) : SSet.{u + 1}) _⦋0⦌}
    {P₂ : (Prestack.QCoh (Prestack.prod S₂ D₂) : SSet.{u + 1}) _⦋0⦌}
    (h₁ : Prestack.IsLineBundle _ P₁) (h₂ : Prestack.IsLineBundle _ P₂) :
    ∃ K, Prestack.IsLineBundle _ K ∧
      sheafClass K = kernelClass (sheafClass P₁) (sheafClass P₂) :=
  let ⟨K, hK⟩ := Prestack.exists_sheafClass_eq (kernelClass (sheafClass P₁) (sheafClass P₂))
  ⟨K, isLineBundle_of_sheafClass h₁ h₂ hK, hK⟩

variable (c₁ : SheafClasses (Prestack.prod S₁ D₁)) (c₂ : SheafClasses (Prestack.prod S₂ D₂))

/-- **The value of the product kernel at a family** is the product of the values at the
components. -/
theorem pullbackClass_lift (h : W ⟶ Prestack.prod S₁ S₂) (p : W ⟶ Prestack.prod D₁ D₂) :
    pullbackClass (Prestack.prod.lift h p) (kernelClass c₁ c₂) =
      pullbackClass (Prestack.prod.lift (h ≫ Prestack.prod.fst S₁ S₂)
          (p ≫ Prestack.prod.fst D₁ D₂)) c₁ *
        pullbackClass (Prestack.prod.lift (h ≫ Prestack.prod.snd S₁ S₂)
          (p ≫ Prestack.prod.snd D₁ D₂)) c₂ := by
  rw [kernelClass, map_mul, Prestack.pullbackClass_pullbackClass,
    Prestack.pullbackClass_pullbackClass, Prestack.prod.lift_map, Prestack.prod.lift_map]

/-- A class trivial on the axis over a point is trivial at every family constant there. -/
theorem pullbackClass_lift_const {S D : Prestack k} {c : SheafClasses (Prestack.prod S D)}
    {q : Prestack.point k ⟶ D}
    (hc : pullbackClass (Prestack.prod.lift (𝟙 S) (Prestack.toPoint S ≫ q)) c = 1)
    (g : W ⟶ S) (p : W ⟶ D) (hp : p = Prestack.toPoint W ≫ q) :
    pullbackClass (Prestack.prod.lift g p) c = 1 := by
  rw [show Prestack.prod.lift g p = g ≫ Prestack.prod.lift (𝟙 S) (Prestack.toPoint S ≫ q) from
      Prestack.prod.hom_ext
        (by rw [Category.assoc, Prestack.prod.lift_fst, Prestack.prod.lift_fst, Category.comp_id])
        (by rw [Category.assoc, Prestack.prod.lift_snd, Prestack.prod.lift_snd, hp,
          ← Category.assoc, Prestack.toPoint_ext (g ≫ _) (Prestack.toPoint W)]),
    ← Prestack.pullbackClass_pullbackClass, hc, map_one]

variable {c₁ c₂}

/-- **Restriction to the first factor**: along a point where the second class is trivial. -/
theorem pullbackClass_prodMap_fst {q₂ : Prestack.point k ⟶ D₂}
    (h₂ : pullbackClass (Prestack.prod.lift (𝟙 S₂) (Prestack.toPoint S₂ ≫ q₂)) c₂ = 1) :
    pullbackClass (Prestack.prod.map (𝟙 (Prestack.prod S₁ S₂))
        (Prestack.prod.lift (𝟙 D₁) (Prestack.toPoint D₁ ≫ q₂))) (kernelClass c₁ c₂) =
      pullbackClass (Prestack.prod.map (Prestack.prod.fst S₁ S₂) (𝟙 D₁)) c₁ := by
  let g : Prestack.prod (Prestack.prod S₁ S₂) D₁ ⟶ Prestack.prod S₁ S₂ :=
    Prestack.prod.fst _ _
  let p : Prestack.prod (Prestack.prod S₁ S₂) D₁ ⟶ Prestack.prod D₁ D₂ :=
    Prestack.prod.snd _ _ ≫ Prestack.prod.lift (𝟙 D₁) (Prestack.toPoint D₁ ≫ q₂)
  have hp₁ : p ≫ Prestack.prod.fst D₁ D₂ = Prestack.prod.snd _ _ ≫ 𝟙 D₁ := by
    rw [Category.assoc, Prestack.prod.lift_fst]
  have hp₂ : p ≫ Prestack.prod.snd D₁ D₂ = Prestack.toPoint _ ≫ q₂ := by
    rw [Category.assoc, Prestack.prod.lift_snd, ← Category.assoc,
      Prestack.toPoint_ext (_ ≫ Prestack.toPoint D₁) (Prestack.toPoint _)]
  rw [Prestack.prod.map, Prestack.prod.map, Category.comp_id, pullbackClass_lift, hp₁,
    pullbackClass_lift_const h₂ (g ≫ Prestack.prod.snd S₁ S₂) (p ≫ Prestack.prod.snd D₁ D₂) hp₂,
    mul_one]

/-- **Restriction to the second factor**: along a point where the first class is trivial. -/
theorem pullbackClass_prodMap_snd {q₁ : Prestack.point k ⟶ D₁}
    (h₁ : pullbackClass (Prestack.prod.lift (𝟙 S₁) (Prestack.toPoint S₁ ≫ q₁)) c₁ = 1) :
    pullbackClass (Prestack.prod.map (𝟙 (Prestack.prod S₁ S₂))
        (Prestack.prod.lift (Prestack.toPoint D₂ ≫ q₁) (𝟙 D₂))) (kernelClass c₁ c₂) =
      pullbackClass (Prestack.prod.map (Prestack.prod.snd S₁ S₂) (𝟙 D₂)) c₂ := by
  let g : Prestack.prod (Prestack.prod S₁ S₂) D₂ ⟶ Prestack.prod S₁ S₂ :=
    Prestack.prod.fst _ _
  let p : Prestack.prod (Prestack.prod S₁ S₂) D₂ ⟶ Prestack.prod D₁ D₂ :=
    Prestack.prod.snd _ _ ≫ Prestack.prod.lift (Prestack.toPoint D₂ ≫ q₁) (𝟙 D₂)
  have hp₁ : p ≫ Prestack.prod.fst D₁ D₂ = Prestack.toPoint _ ≫ q₁ := by
    rw [Category.assoc, Prestack.prod.lift_fst, ← Category.assoc,
      Prestack.toPoint_ext (_ ≫ Prestack.toPoint D₂) (Prestack.toPoint _)]
  have hp₂ : p ≫ Prestack.prod.snd D₁ D₂ = Prestack.prod.snd _ _ ≫ 𝟙 D₂ := by
    rw [Category.assoc, Prestack.prod.lift_snd]
  rw [Prestack.prod.map, Prestack.prod.map, Category.comp_id, pullbackClass_lift, hp₂,
    pullbackClass_lift_const h₁ (g ≫ Prestack.prod.fst S₁ S₂) (p ≫ Prestack.prod.fst D₁ D₂) hp₁,
    one_mul]

/-- **The product kernel is trivial at the pair of the points** where the factors are. -/
theorem pullbackClass_lift_toPoint {q₁ : Prestack.point k ⟶ D₁} {q₂ : Prestack.point k ⟶ D₂}
    (h₁ : pullbackClass (Prestack.prod.lift (𝟙 S₁) (Prestack.toPoint S₁ ≫ q₁)) c₁ = 1)
    (h₂ : pullbackClass (Prestack.prod.lift (𝟙 S₂) (Prestack.toPoint S₂ ≫ q₂)) c₂ = 1) :
    pullbackClass (Prestack.prod.lift (𝟙 (Prestack.prod S₁ S₂))
        (Prestack.toPoint _ ≫ Prestack.prod.lift q₁ q₂)) (kernelClass c₁ c₂) = 1 := by
  rw [pullbackClass_lift, pullbackClass_lift_const h₁ _ _ ?_, pullbackClass_lift_const h₂ _ _ ?_,
    one_mul]
  · rw [Category.assoc, Prestack.prod.lift_snd]
  · rw [Category.assoc, Prestack.prod.lift_fst]

end General

section Poincare

open AlgebraicGeometry ClassicalLanglands LanglandsStatement

variable {X : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌}
  {S D W : Prestack k}

/-- The class of a Poincaré bundle at a tensor product of families of line bundles. -/
theorem pullbackClass_lift_poincare_mul (hP : HasPoincareLaws L a m P)
    (h : W ⟶ localSystems X Z) (p : W ⟶ (picardSquare X).deRham) :
    pullbackClass (Prestack.prod.lift h (p ≫ ClassicalPrestack.deRhamMap m)) (sheafClass P) =
      pullbackClass (Prestack.prod.lift h (p ≫ ClassicalPrestack.deRhamMap (picardSquareFst X)))
          (sheafClass P) *
        pullbackClass (Prestack.prod.lift h (p ≫ ClassicalPrestack.deRhamMap (picardSquareSnd X)))
          (sheafClass P) := by
  simp only [Prestack.pullbackClass_sheafClass]
  exact hP.toSkeleton_familyValue_mul (Prestack.isSymmetricMonoidal_qcoh W) h p

/-- The class of a Poincaré bundle at a family of points of the curve. -/
theorem pullbackClass_lift_poincare_abelJacobi (hP : HasPoincareLaws L a m P)
    (h : W ⟶ localSystems X Z) (x : W ⟶ schemeDeRham X) :
    pullbackClass (Prestack.prod.lift h (x ≫ ClassicalPrestack.deRhamMap a)) (sheafClass P) =
      pullbackClass (Prestack.prod.lift h x) (sheafClass (universalBundle L)) := by
  refine Eq.trans ?_ (congrArg (pullbackClass (Prestack.prod.lift h x))
    ((Prestack.pullbackClass_sheafClass _ _).trans (Prestack.sheafClass_eq_iff.2 hP.2.1)))
  exact Eq.trans (congrArg (fun f => pullbackClass f (sheafClass P))
      ((Prestack.prod.lift_map _ _ _ _).trans
        (congrArg (fun t => Prestack.prod.lift t (x ≫ ClassicalPrestack.deRhamMap a))
          (Category.comp_id h))).symm)
    (Prestack.pullbackClass_pullbackClass _ _ _).symm

variable {c : SheafClasses (Prestack.prod S D)}

/-- **The product kernel is multiplicative**: a product in the first coordinate and a product
relation in the second give a product of values. -/
theorem pullbackClass_lift_mul (hP : HasPoincareLaws L a m P)
    (h : W ⟶ Prestack.prod (localSystems X Z) S) (p : W ⟶ (picardSquare X).deRham)
    {d d₁ d₂ : W ⟶ D}
    (hd : pullbackClass (Prestack.prod.lift (h ≫ Prestack.prod.snd _ _) d) c =
      pullbackClass (Prestack.prod.lift (h ≫ Prestack.prod.snd _ _) d₁) c *
        pullbackClass (Prestack.prod.lift (h ≫ Prestack.prod.snd _ _) d₂) c) :
    pullbackClass (Prestack.prod.lift h
        (Prestack.prod.lift (p ≫ ClassicalPrestack.deRhamMap m) d))
        (kernelClass (sheafClass P) c) =
      pullbackClass (Prestack.prod.lift h (Prestack.prod.lift
          (p ≫ ClassicalPrestack.deRhamMap (picardSquareFst X)) d₁))
          (kernelClass (sheafClass P) c) *
        pullbackClass (Prestack.prod.lift h (Prestack.prod.lift
          (p ≫ ClassicalPrestack.deRhamMap (picardSquareSnd X)) d₂))
          (kernelClass (sheafClass P) c) := by
  simp only [pullbackClass_lift, Prestack.prod.lift_fst, Prestack.prod.lift_snd]
  rw [pullbackClass_lift_poincare_mul hP, hd, mul_mul_mul_comm]

/-- **The product kernel is universal in the first coordinate**: at a point of the curve there
and at the point of triviality in the second coordinate. -/
theorem pullbackClass_lift_abelJacobi_fst (hP : HasPoincareLaws L a m P)
    {q : Prestack.point k ⟶ D}
    (hc : pullbackClass (Prestack.prod.lift (𝟙 S) (Prestack.toPoint S ≫ q)) c = 1)
    (h : W ⟶ Prestack.prod (localSystems X Z) S) (x : W ⟶ schemeDeRham X) :
    pullbackClass (Prestack.prod.lift h (Prestack.prod.lift
        (x ≫ ClassicalPrestack.deRhamMap a) (Prestack.toPoint W ≫ q)))
        (kernelClass (sheafClass P) c) =
      pullbackClass (Prestack.prod.lift (h ≫ Prestack.prod.fst _ _) x)
        (sheafClass (universalBundle L)) := by
  rw [pullbackClass_lift, Prestack.prod.lift_fst, Prestack.prod.lift_snd,
    pullbackClass_lift_poincare_abelJacobi hP, pullbackClass_lift_const hc _ _ rfl, mul_one]

/-- **The product kernel is universal in the second coordinate**: at a point of the curve there
and at the point of triviality in the first coordinate. -/
theorem pullbackClass_lift_abelJacobi_snd (hP : HasPoincareLaws L a m P)
    {q : Prestack.point k ⟶ D}
    (hc : pullbackClass (Prestack.prod.lift (𝟙 S) (Prestack.toPoint S ≫ q)) c = 1)
    (h : W ⟶ Prestack.prod S (localSystems X Z)) (x : W ⟶ schemeDeRham X) :
    pullbackClass (Prestack.prod.lift h (Prestack.prod.lift
        (Prestack.toPoint W ≫ q) (x ≫ ClassicalPrestack.deRhamMap a)))
        (kernelClass c (sheafClass P)) =
      pullbackClass (Prestack.prod.lift (h ≫ Prestack.prod.snd _ _) x)
        (sheafClass (universalBundle L)) := by
  rw [pullbackClass_lift, Prestack.prod.lift_fst, Prestack.prod.lift_snd,
    pullbackClass_lift_poincare_abelJacobi hP, pullbackClass_lift_const hc _ _ rfl, one_mul]

end Poincare

end LanglandsTheory.ProductKernel

end
