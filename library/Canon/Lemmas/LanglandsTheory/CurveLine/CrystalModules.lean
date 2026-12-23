import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points.ReductionPoints
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafPointBaseChange
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafPointRings
import Canon.Lemmas.InfinityCat.NerveHoFunctor
import Canon.DerivedGeometry.ClassicalDeRham

/-!
# The modules of a crystal at points in reductions

An algebra with a point of a prestack in groupoids `X` in its reduction is a dg point of `X_dR`
over the resolved algebra, strictly functorially.  So homology in degree zero of a crystal on `X`
is a functor to algebras with a module, with algebras the given ones, and along every arrow out of
a point where the value of the crystal is connective it is a base change.

## Main definitions and results

* `LanglandsTheory.CrystalPoint X`: the category of these points.
* `LanglandsTheory.CrystalPoint.modules F`: the functor, with `modulesRingIso`, natural.
* `LanglandsTheory.CrystalPoint.isSemilinearBaseChange_modules`: base change.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  DerivedGeometry InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsTheory

/-- Points along a nerve over the nerve of a functor have its values as rings and its maps as maps
of rings. -/
theorem pointMap_of_nerveMap {k : Type u} [CommRing k] {J : Type (u + 1)} [Category.{u} J]
    {B Y : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k)) (p : Y ⟶ B) {ψ : nerve J ⟶ Y}
    {G : J ⥤ CommAlgCat.{u} k} (h : ψ ≫ p ≫ π = nerveMap G) :
    ∃ h₀ : ∀ j, pointRing π p (ψ.app _ (nerveEquiv.symm j)) = G.obj j,
      ∀ {i j : J} (f : i ⟶ j), pointMap π p ((nerve.edgeMk f).map ψ) =
        eqToHom (h₀ i) ≫ G.map f ≫ eqToHom (h₀ j).symm :=
  ⟨fun j => congrArg nerveEquiv
      (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) (nerveEquiv.symm j)),
    fun {i j} f => by
      have h₁ : (((nerve.edgeMk f).map ψ).map (p ≫ π)).edge = ComposableArrows.mk₁ (G.map f) :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌))
          (nerve.edgeMk f).edge).trans
          (ComposableArrows.ext₁ (G := ComposableArrows.mk₁ (G.map f)) rfl rfl
            ((Category.id_comp _).trans (Category.comp_id _)).symm)
      exact ((Arrow.mk_eq_mk_iff _ _).1 (ComposableArrows.arrowEquiv.symm.injective
        ((nerve.mk₁_homEquiv_apply (((nerve.edgeMk f).map ψ).map (p ≫ π))).trans
          ((ComposableArrows.mk₁_hom _).trans h₁)))).2.2⟩

/-- Two squares, one of them read along equalities of objects, make one. -/
theorem square_of_eqToHom {C : Type*} [Category C] {A A' P P' Q Q' S S' : C} {a : A ⟶ A'}
    {iz : A ⟶ P} {iw : A' ⟶ P'} {m : P ⟶ P'} (hr : a ≫ iw = iz ≫ m) {pz : Q = P} {pw : Q' = P'}
    {sz : Q ⟶ S} {sw : Q' ⟶ S'} {r : S ⟶ S'}
    (hn : (eqToHom pz ≫ m ≫ eqToHom pw.symm) ≫ sw = sz ≫ r) :
    a ≫ iw ≫ eqToHom pw.symm ≫ sw = (iz ≫ eqToHom pz.symm ≫ sz) ≫ r := by
  subst pz pw
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hn ⊢
  rw [Category.assoc, ← hn, reassoc_of% hr]

/-- A base change of algebras with modules is one over isomorphic algebras. -/
theorem RingModule.isSemilinearBaseChange_of_iso {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k}
    {M N : RingModule k} (eM : A ≅ M.ring) (eN : B ≅ N.ring) (f : A ⟶ B) (g : M ⟶ N)
    (hg : f ≫ eN.hom = eM.hom ≫ g.ring) (hb : (RingModule.Hom.semilinear g).IsSemilinearBaseChange)
    (g' : letI := Module.compHom M.module eM.hom.hom.toRingHom
      letI := Module.compHom N.module eN.hom.hom.toRingHom
      M.module →ₛₗ[f.hom.toRingHom] N.module) (hg' : ∀ m, g.map m = g' m) :
    letI := Module.compHom M.module eM.hom.hom.toRingHom
    letI := Module.compHom N.module eN.hom.hom.toRingHom
    g'.IsSemilinearBaseChange := by
  let := Module.compHom M.module eM.hom.hom.toRingHom
  let := Module.compHom N.module eN.hom.hom.toRingHom
  have hφ : g.ring ≫ eN.inv = eM.inv ≫ f := by
    rw [Iso.comp_inv_eq, Category.assoc, hg, Iso.inv_hom_id_assoc]
  exact hb.of_equiv g' eM.inv.hom.toRingHom eN.inv.hom.toRingHom
    (AddMonoidHom.id _) (AddMonoidHom.id _)
    (fun y => ⟨eN.hom.hom y, ConcreteCategory.congr_hom eN.hom_inv_id y⟩)
    Function.surjective_id Function.bijective_id (ConcreteCategory.congr_hom hφ)
    (fun r m => congrArg (· • m) (ConcreteCategory.congr_hom eM.inv_hom_id r).symm)
    (fun r m => congrArg (· • m) (ConcreteCategory.congr_hom eN.inv_hom_id r).symm) hg'

variable {k : Type u} [Field k] [CharZero k] (X : ClassicalPrestack k)

/-- An algebra with a point of a prestack in groupoids over the reduced components of its
resolution, which are its reduction. -/
structure CrystalPoint : Type (u + 1) where
  /-- The algebra. -/
  alg : CommAlgCat.{u} k
  /-- The point. -/
  pt : X.obj
  p_pt : X.p.obj pt = (resolvedReduction k).obj alg

namespace CrystalPoint

variable {X}

/-- A map of algebras with a map of points over its reduction. -/
@[ext]
structure Hom (z w : CrystalPoint X) where
  /-- The map of algebras. -/
  alg : z.alg ⟶ w.alg
  /-- The map of points. -/
  pt : z.pt ⟶ w.pt
  p_pt : X.p.map pt =
    eqToHom z.p_pt ≫ (resolvedReduction k).map alg ≫ eqToHom w.p_pt.symm

instance category : Category (CrystalPoint X) where
  Hom := Hom
  id z := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp f g := ⟨f.alg ≫ g.alg, f.pt ≫ g.pt, by simp [f.p_pt, g.p_pt]⟩
  id_comp f := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

variable (X) in
/-- The algebra of a point. -/
@[simps]
def toAlgebra : CrystalPoint X ⥤ CommAlgCat.{u} k where
  obj z := z.alg
  map f := f.alg

variable (X) in
/-- The point of the prestack of a point. -/
@[simps]
def toPoint : CrystalPoint X ⥤ X.obj where
  obj z := z.pt
  map f := f.pt

variable (X) in
/-- The points lie over the reduced components of the resolutions of the algebras. -/
theorem toPoint_p : toPoint X ⋙ X.p = toAlgebra X ⋙ resolvedReduction k :=
  CategoryTheory.Functor.ext (fun z => z.p_pt) fun _ _ f => f.p_pt

variable (X) in
/-- The points of the prestack lie over the reduced components of the resolved algebras. -/
theorem nerveMap_toPoint_proj : nerveMap (toPoint X) ≫ X.pointsProjection =
    ((nerveMap (toAlgebra X) ≫ resolvedPoints k) ≫ toAnimated k) ≫
      animatedAlgebras.reducedPiZero k := by
  rw [Category.assoc, Category.assoc, resolvedPoints_reducedPiZero]
  exact congrArg nerveMap (toPoint_p X)

variable (X) in
/-- The point of the de Rham prestack of a point. -/
def toDeRham : nerve (CrystalPoint X) ⟶ X.deRham.points :=
  (isPullback_fibreProduct X.pointsProjection (animatedAlgebras.reducedPiZero k)).lift
    (nerveMap (toPoint X)) ((nerveMap (toAlgebra X) ≫ resolvedPoints k) ≫ toAnimated k)
    (nerveMap_toPoint_proj X)

variable (X) in
/-- The point of the de Rham prestack lies over the resolved algebra. -/
theorem toDeRham_proj : toDeRham X ≫ X.deRham.proj =
    (nerveMap (toAlgebra X) ≫ resolvedPoints k) ≫ toAnimated k :=
  (isPullback_fibreProduct X.pointsProjection (animatedAlgebras.reducedPiZero k)).lift_snd _ _ _

variable (X) in
/-- **Algebras with points in their reductions are dg points of the de Rham prestack.** -/
def toDgPoints :
    nerve (CrystalPoint X) ⟶ (Prestack.dgPoints X.deRham : SSet.{u + 1}) :=
  (Prestack.isPullback_dgPoints X.deRham).lift (toDeRham X)
    (nerveMap (toAlgebra X) ≫ resolvedPoints k) (toDeRham_proj X)

/-- Functors before a map of simplicial sets which comes from a functor compose to a nerve map. -/
theorem nerveMap_comp₃ {A B C E : Type (u + 1)} [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [Category.{u} E] (F : A ⥤ B) (G : B ⥤ C) {H : C ⥤ E} {D : SSet.{u + 1}} (o : nerve C ⟶ D)
    {t : D ⟶ nerve E} (h : o ≫ t = nerveMap H) :
    (nerveMap F ≫ nerveMap G ≫ o) ≫ t = nerveMap (F ⋙ G ⋙ H) := by
  rw [Category.assoc, Category.assoc, h]
  rfl

variable (X) in
/-- The algebra of a point over `π₀`. -/
theorem toDgPoints_piZero :
    (toDgPoints X ≫ Prestack.dgPoints.point X.deRham) ≫ X.deRham.proj ≫
      animatedAlgebras.piZero k =
        nerveMap (toAlgebra X ⋙ resolvedSemifree k ⋙ RanContractible.semifreePiZero k) := by
  refine (congrArg (· ≫ X.deRham.proj ≫ animatedAlgebras.piZero k)
    ((Prestack.isPullback_dgPoints X.deRham).lift_fst _ _ (toDeRham_proj X))).trans ?_
  rw [← Category.assoc, toDeRham_proj, resolvedPoints, Category.assoc]
  exact nerveMap_comp₃ _ _ _ (RanContractible.ofNerve_piZero k)

variable (X) in
/-- The points, in the homotopy category of dg points. -/
def toHo : CrystalPoint X ⥤
    ((truncation 2).obj (Prestack.dgPoints X.deRham : SSet.{u + 1})).HomotopyCategory :=
  nerveHoFunctor (toDgPoints X)

/-- The dg point of a point. -/
abbrev dgPoint (z : CrystalPoint X) : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌ :=
  (toDgPoints X).app _ (nerveEquiv.symm z)

/-- The ring of the dg point of a point is the components of its resolved algebra. -/
theorem pointRing_dgPoint (z : CrystalPoint X) :
    pointRing (animatedAlgebras.piZero k) X.deRham.proj
        ((toDgPoints X ≫ Prestack.dgPoints.point X.deRham).app _ (nerveEquiv.symm z)) =
      (resolvedSemifree k ⋙ RanContractible.semifreePiZero k).obj z.alg :=
  (pointMap_of_nerveMap (animatedAlgebras.piZero k) X.deRham.proj (toDgPoints_piZero X)).choose z

/-- The map of rings of an arrow is that of the components of its resolved algebras. -/
theorem pointMap_dgPoint {z w : CrystalPoint X} (f : z ⟶ w) :
    pointMap (animatedAlgebras.piZero k) X.deRham.proj
        ((nerve.edgeMk f).map (toDgPoints X ≫ Prestack.dgPoints.point X.deRham)) =
      eqToHom (pointRing_dgPoint z) ≫
        (resolvedSemifree k ⋙ RanContractible.semifreePiZero k).map f.alg ≫
          eqToHom (pointRing_dgPoint w).symm :=
  (pointMap_of_nerveMap (animatedAlgebras.piZero k) X.deRham.proj
    (toDgPoints_piZero X)).choose_spec f

variable (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)

/-- **The modules of a crystal at the points**: homology in degree zero of its values. -/
def modules : CrystalPoint X ⥤ RingModule k :=
  toHo X ⋙ Prestack.sheafPointHomology F

/-- The algebra of the module at a point is that of the point. -/
def modulesRingIso (z : CrystalPoint X) : z.alg ≅ ((modules F).obj z).ring :=
  ((resolvedPiZeroIso k).app z.alg).symm ≪≫ eqToIso (pointRing_dgPoint z).symm ≪≫
    Prestack.sheafPointRing F (dgPoint z)

/-- The module map along an arrow is that of the edge of dg points. -/
theorem modules_map {z w : CrystalPoint X} (f : z ⟶ w) :
    (modules F).map f = SemifreePair.ringHomologyMap
      (Prestack.sheafEdge F ((nerve.edgeMk f).map (toDgPoints X))) :=
  Prestack.sheafPointHomology_map_homMk (Y := X.deRham) F ((nerve.edgeMk f).map (toDgPoints X))

/-- The identifications of algebras are natural. -/
theorem modulesRingIso_naturality {z w : CrystalPoint X} (f : z ⟶ w) :
    f.alg ≫ (modulesRingIso F w).hom = (modulesRingIso F z).hom ≫ ((modules F).map f).ring := by
  have hn := Prestack.sheafPointRing_naturality F ((nerve.edgeMk f).map (toDgPoints X))
  replace hn : pointMap (animatedAlgebras.piZero k) X.deRham.proj
      ((nerve.edgeMk f).map (toDgPoints X ≫ Prestack.dgPoints.point X.deRham)) ≫ _ = _ := hn
  rw [pointMap_dgPoint] at hn
  have hr : f.alg ≫ (resolvedPiZeroIso k).inv.app w.alg = (resolvedPiZeroIso k).inv.app z.alg ≫
      (resolvedSemifree k ⋙ RanContractible.semifreePiZero k).map f.alg :=
    (resolvedPiZeroIso k).inv.naturality f.alg
  refine Eq.trans ?_ (congrArg ((modulesRingIso F z).hom ≫ ·)
    (congrArg RingModule.Hom.ring (modules_map F f)).symm)
  exact square_of_eqToHom (pz := pointRing_dgPoint z) (pw := pointRing_dgPoint w) hr hn

/-- The module of a crystal at a point, over the algebra of the point. -/
instance moduleAt (z : CrystalPoint X) : Module z.alg ((modules F).obj z).module :=
  Module.compHom _ (modulesRingIso F z).hom.hom.toRingHom

/-- The map of modules along an arrow is semilinear over the map of algebras. -/
theorem modules_map_smul {z w : CrystalPoint X} (f : z ⟶ w) (a : z.alg)
    (m : ((modules F).obj z).module) :
    ((modules F).map f).map (a • m) = f.alg.hom a • ((modules F).map f).map m :=
  (((modules F).map f).map_smul ((modulesRingIso F z).hom.hom a) m).trans
    (congrArg (· • ((modules F).map f).map m)
      (ConcreteCategory.congr_hom (modulesRingIso_naturality F f) a).symm)

/-- The map of modules along an arrow. -/
def transition {z w : CrystalPoint X} (f : z ⟶ w) :
    ((modules F).obj z).module →ₛₗ[f.alg.hom.toRingHom] ((modules F).obj w).module where
  toFun := ((modules F).map f).map
  map_add' := map_add _
  map_smul' := modules_map_smul F f

/-- The value of a crystal at a point is connective. -/
def IsConnectiveAt (z : CrystalPoint X) : Prop :=
  ∀ a, ∀ n : ℤ, n < 0 →
    ((Prestack.valueTuple X.deRham F (dgPoint z)).obj a).toDGModule.HomologyVanishes n

/-- **Base change.**  Out of a point where the value of the crystal is connective every arrow gives
a base change of modules. -/
theorem isSemilinearBaseChange_modules {z w : CrystalPoint X} (f : z ⟶ w)
    (hc : IsConnectiveAt F z) :
    (RingModule.Hom.semilinear ((modules F).map f)).IsSemilinearBaseChange := by
  have h := Prestack.isSemilinearBaseChange_sheafEdge F ((nerve.edgeMk f).map (toDgPoints X)) hc
  rw [modules_map]
  exact h

/-- Base change, over the algebras of the points. -/
theorem isSemilinearBaseChange_transition {z w : CrystalPoint X} (f : z ⟶ w)
    (hc : IsConnectiveAt F z) : (transition F f).IsSemilinearBaseChange :=
  RingModule.isSemilinearBaseChange_of_iso (modulesRingIso F z) (modulesRingIso F w) f.alg
    ((modules F).map f) (modulesRingIso_naturality F f) (isSemilinearBaseChange_modules F f hc)
    (transition F f) fun _ => rfl

end CrystalPoint

end LanglandsTheory

end
