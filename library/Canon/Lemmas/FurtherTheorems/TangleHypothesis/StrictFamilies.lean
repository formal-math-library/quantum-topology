import Canon.Lemmas.FurtherTheorems.TangleHypothesis.CoherentAdjunction
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.KanExtension
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.TargetInvariance

/-!
# Strict families and the transposes of coherent transformations

Coherent transformations out of the diagrams `Φ Q` into `G` are those out of `Q` into a diagram `X`
when `X` represents the coherent families.  A natural transformation `Q ⟶ X` is the transpose of the
coherent family that it represents.

Let `j` identify the restriction of `X` along a functor `p` with a diagram `Y`.  The identity of
`Y`, carried through the coherent right Kan extension, becomes the unit of `X`, and out of the
products it becomes the family that the identity of `X` represents.

## Main results

* `FurtherTheorems.TangleHypothesis.Represents.transpose_family`
* `FurtherTheorems.TangleHypothesis.precomp_ranUnitOver`
* `FurtherTheorems.TangleHypothesis.precomp_eq_family`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open Checks.FunctorSpace (directionSpace)

namespace FurtherTheorems.TangleHypothesis

variable {C D : Type} [SmallCategory C] [SmallCategory D]

/-- The natural transformation out of the bar resolution that a strict family gives. -/
theorem toNatTrans_ofNatTrans {Q X : C ⥤ SSet.{u}} (α : Q ⟶ X) (K : SSet.{u}) :
    coherentBar.toNatTrans (CoherentFamily.ofNatTrans_isCoherent α K) =
      coherentBar.counit Q ▷ _ ≫ fst _ _ ≫ α := by
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun Δ =>
    ConcreteCategory.hom_ext _ _ fun ⟨a, κ⟩ => ?_)
  let b : coherentBar.Simplex Q d Δ := a
  change (X.map b.arrow).app Δ ((α.app _).app Δ ((Q.map b.chain.hom).app Δ b.val)) =
    (α.app d).app Δ ((Q.map (b.chain.hom ≫ b.arrow)).app Δ b.val)
  rw [← coherentBar.map_app_map_app]
  exact (congrArg (fun m => m.app Δ ((Q.map b.chain.hom).app Δ b.val)) (α.naturality b.arrow)).symm

namespace Represents

variable {Φ : (C ⥤ SSet.{u}) ⥤ D ⥤ SSet.{u}} {G : D ⥤ SSet.{u}} {X : C ⥤ SSet.{u}}
  (R : Represents Φ G X)

/-- The coherent transformation that a natural transformation into `X` represents. -/
def family {Q : C ⥤ SSet.{u}} (α : Q ⟶ X) : coherentNat (Φ.obj Q) G _⦋0⦌ :=
  R.equiv Q Δ[0] (fst _ _ ≫ α)

/-- The transpose of the coherent transformation that a natural transformation represents is this
natural transformation. -/
theorem transpose_family {Q : C ⥤ SSet.{u}} (α : Q ⟶ X) :
    (R.transpose Q).app _ (R.family α) = coherentNat.ofNatTrans α := by
  refine ((R.barIso Q).app (op ⦋0⦌)).toEquiv.injective ?_
  refine (((R.barIso Q).app (op ⦋0⦌)).toEquiv.apply_symm_apply _).trans (Subtype.ext ?_)
  refine (R.equiv_precomp (coherentBar.counit Q) (fst _ _ ≫ α)).symm.trans ?_
  exact congrArg (fun m => (R.equiv (coherentBar Q) Δ[0] m).1) (toNatTrans_ofNatTrans α _).symm

end Represents

/-- The unit of the coherent right Kan extension followed by the restriction is the unit of the
cobar resolution. -/
theorem whiskerLeft_ranUnit_ranRestrict (p : D ⥤ C) (Y : C ⥤ SSet.{u}) :
    Functor.whiskerLeft p (ranUnit p Y) ≫ (ranRestrict p).app (p ⋙ Y) = toCobar.app (p ⋙ Y) := by
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun Δ =>
    ConcreteCategory.hom_ext _ _ fun y => Subtype.ext ?_)
  refine funext fun n => funext fun τ => SSet.hom_ext fun Δ' =>
    ConcreteCategory.hom_ext _ _ fun ⟨h, t, v⟩ => ?_
  let f : d ⟶ τ.left := ULift.down h
  change (Y.map (p.map τ.hom)).app Δ' ((Y.map (p.map f)).app Δ'
    ((Y.obj (p.obj d)).map (SSet.stdSimplex.objEquiv v).op y)) = _
  rw [coherentBar.map_app_map_app, ← p.map_comp]
  rfl

/-- The unit represents the identity of the restriction. -/
theorem representsRan_family_ranUnit (p : D ⥤ C) (Y : C ⥤ SSet.{u}) :
    (representsRan p (p ⋙ Y)).family (ranUnit p Y) = coherentNat.ofNatTrans (𝟙 (p ⋙ Y)) := by
  have h : fst Y ((Functor.const C).obj (Δ[0] : SSet.{u})) ≫
      lift (𝟙 Y) { app := fun _ => SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) } = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (NatTrans.ext (funext fun _ =>
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  rw [Represents.family, ranUnit, ← Category.assoc, h, Category.id_comp]
  exact Equiv.apply_symm_apply _ _

/-- A commutative square of simplicial sets, on path components. -/
theorem mapπ₀_square {S T T' V : SSet.{u}} {f : S ⟶ T} {g : T ⟶ V} {f' : S ⟶ T'} {g' : T' ⟶ V}
    (h : f ≫ g = f' ≫ g') (x : SSet.π₀ S) :
    SSet.mapπ₀ g (SSet.mapπ₀ f x) = SSet.mapπ₀ g' (SSet.mapπ₀ f' x) := by
  rw [← SSet.mapπ₀_comp_apply, h, SSet.mapπ₀_comp_apply]

section

variable (p : D ⥤ C) {X : C ⥤ SSet.{u}} {Y : D ⥤ SSet.{u}} (j : p ⋙ X ⟶ Y)

/-- The unit of the coherent right Kan extension over a diagram with restriction `Y`. -/
def ranUnitOver : X ⟶ (ranFunctor p).obj Y :=
  ranUnit p X ≫ (ranFunctor p).map j

/-- Restricted along `p` it is the unit of the cobar resolution. -/
theorem whiskerLeft_ranUnitOver : Functor.whiskerLeft p (ranUnitOver p j) ≫ (ranRestrict p).app Y =
    j ≫ toCobar.app Y :=
  (Category.assoc (Functor.whiskerLeft p (ranUnit p X)) _ _).trans
    ((congrArg (_ ≫ ·) ((ranRestrict p).naturality j)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (whiskerLeft_ranUnit_ranRestrict p X)).trans (toCobar.naturality j).symm)))

/-- The identity of `Y`, as a class of transformations out of the restriction of the coherent right
Kan extension, restricts to the unit. -/
theorem precomp_ranUnitOver (hj : ∀ d, IsWeakEquivalence (j.app d))
    (hX : ∀ c, SSet.KanComplex (X.obj c)) (hY : ∀ d, SSet.KanComplex (Y.obj d))
    {x₁ : SSet.π₀ (coherentNat (cobarFunctor.obj Y) Y)}
    (h₁ : SSet.mapπ₀ (coherentNat.precomp (toCobar.app Y) Y) x₁ =
      SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 Y)))
    {x₃ : SSet.π₀ (coherentNat (p ⋙ (ranFunctor p).obj Y) (p ⋙ X))}
    (h₃ : SSet.mapπ₀ (coherentNat.postcomp _ j) x₃ =
      SSet.mapπ₀ (coherentNat.precomp ((ranRestrict p).app Y) Y) x₁) :
    SSet.mapπ₀ (coherentNat.precomp (ranUnitOver p j) _)
      (SSet.mapπ₀ ((representsRan p (p ⋙ X)).transpose ((ranFunctor p).obj Y)) x₃) =
      SSet.π₀.mk (coherentNat.ofNatTrans (ranUnit p X)) := by
  have a : SSet.mapπ₀ (coherentNat.precomp (Functor.whiskerLeft p (ranUnitOver p j)) Y)
      (SSet.mapπ₀ (coherentNat.postcomp _ j) x₃) = SSet.π₀.mk (coherentNat.ofNatTrans j) := by
    refine (congrArg _ h₃).trans ((mapπ₀_square (f' := coherentNat.precomp (toCobar.app Y) Y)
      (g' := coherentNat.precomp j Y) ?_ x₁).trans ?_)
    · rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp]
      exact congrArg (coherentNat.precomp · _) (whiskerLeft_ranUnitOver p j)
    · exact (congrArg _ h₁).trans (congrArg SSet.π₀.mk
        ((coherentNat.precomp_ofNatTrans j (𝟙 _)).trans
          (congrArg coherentNat.ofNatTrans (Category.comp_id j))))
  have b : SSet.mapπ₀ (coherentNat.precomp (Functor.whiskerLeft p (ranUnitOver p j)) (p ⋙ X)) x₃ =
      SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 _)) := by
    refine (isWeakEquivalence_postcomp (p ⋙ X) j hj
      (fun _ => hX _) hY).bijective_mapπ₀.injective ?_
    refine (mapπ₀_square (coherentNat.precomp_postcomp _ j).symm x₃).trans (a.trans ?_)
    exact (congrArg SSet.π₀.mk ((coherentNat.postcomp_ofNatTrans (𝟙 _) j).trans
      (congrArg coherentNat.ofNatTrans (Category.id_comp j)))).symm
  refine (mapπ₀_square ((representsRan p (p ⋙ X)).precomp_transpose
    (ranUnitOver p j)).symm x₃).trans ((congrArg _ b).trans (congrArg SSet.π₀.mk ?_))
  rw [← representsRan_family_ranUnit]
  exact (representsRan p (p ⋙ X)).transpose_family (ranUnit p X)

end

section

variable {B : Type} [SmallCategory B] {P : B ⥤ D} {p : D ⥤ C} {F G : B ⥤ SSet.{u}}
  {Y : D ⥤ SSet.{u}} (j : p ⋙ directionSpace (P ⋙ p) F G ⟶ Y)

/-- A class of transformations out of the product with `Y` that comes from the identity of `Y`
restricts to the universal family. -/
theorem precomp_eq_family (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hu : ∀ c, IsWeakEquivalence ((ranUnit p (directionSpace (P ⋙ p) F G)).app c))
    {x₇ : SSet.π₀ (coherentNat (F ⊗ (P ⋙ cobarFunctor.obj Y)) G)}
    (h : SSet.mapπ₀ (coherentNat.precomp (ranUnitOver p j) _)
      (SSet.mapπ₀ (coherentNat.postcomp _ (ranUnit p (directionSpace (P ⋙ p) F G)))
        (SSet.mapπ₀ ((representsDirection (P ⋙ p) F G).transpose _)
          (SSet.mapπ₀ (coherentNat.precomp (F ◁ Functor.whiskerLeft P ((ranRestrict p).app Y)) G)
            x₇))) = SSet.π₀.mk (coherentNat.ofNatTrans (ranUnit p _))) :
    SSet.mapπ₀ (coherentNat.precomp (F ◁ Functor.whiskerLeft P j) G)
      (SSet.mapπ₀ (coherentNat.precomp (F ◁ Functor.whiskerLeft P (toCobar.app Y)) G) x₇) =
        SSet.π₀.mk ((representsDirection (P ⋙ p) F G).family (𝟙 _)) := by
  let X := directionSpace (P ⋙ p) F G
  let R := representsDirection (P ⋙ p) F G
  have e : F ◁ Functor.whiskerLeft P (j ≫ toCobar.app Y) = F ◁ Functor.whiskerLeft P
      (Functor.whiskerLeft p (ranUnitOver p j) ≫ (ranRestrict p).app Y) :=
    congrArg (fun f => F ◁ Functor.whiskerLeft P f) (whiskerLeft_ranUnitOver p j).symm
  refine (mapπ₀_square (f' := coherentNat.precomp
    (F ◁ Functor.whiskerLeft P ((ranRestrict p).app Y)) G) (g' := coherentNat.precomp
      (F ◁ Functor.whiskerLeft P (Functor.whiskerLeft p (ranUnitOver p j))) G) ?_ x₇).trans ?_
  · rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
    exact congrArg (coherentNat.precomp · G) e
  refine (R.isWeakEquivalence_transpose hG fun _ =>
    (coherentBar.isWeakEquivalence_counit_app X _).tensor_left _).bijective_mapπ₀.injective ?_
  refine Eq.trans ?_ (congrArg SSet.π₀.mk (R.transpose_family (𝟙 X))).symm
  refine (mapπ₀_square (R.precomp_transpose (ranUnitOver p j)) _).trans ?_
  refine (isWeakEquivalence_postcomp X (ranUnit p X) hu
    (fun _ => coherentNat.kanComplex_of_kanComplex hG)
    fun _ => coherentNat.kanComplex_of_kanComplex fun _ =>
      coherentNat.kanComplex_of_kanComplex hG).bijective_mapπ₀.injective ?_
  refine (mapπ₀_square (coherentNat.precomp_postcomp (ranUnitOver p j) _).symm _).trans (h.trans ?_)
  exact (congrArg SSet.π₀.mk ((coherentNat.postcomp_ofNatTrans (𝟙 X) _).trans
    (congrArg coherentNat.ofNatTrans (Category.id_comp _)))).symm

end

end FurtherTheorems.TangleHypothesis
