import Canon.LanglandsStatement.StackLine.Operations
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.RootsFunctor
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.StartSign
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeInvolution

/-!
# Changing the root at one cut

A morphism to chains on the curve with roots gives a line, that of the bundle at a cut, a section
of its gerbe of square roots, the root there, and a morphism of the gerbe to chains with roots,
with the root at the cut changed.  The section followed by this is the morphism.

See more: Gaitsgory's outline for GL(2), twisted D-modules on the stack of Hecke modifications.

## Main definitions and results

* `LanglandsTheory.Hecke.updatedFunctor`, `LanglandsTheory.Hecke.ownSection`.
* `LanglandsTheory.Hecke.ownSection_comp_updatedFunctor`: **the morphism factors**.
* `LanglandsTheory.Hecke.map_gerbeNeg_updatedFunctor`: **`-1` changes the sign at the cut**.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry

namespace LanglandsTheory.Hecke

section Transport

variable {k : Type u} [CommRing k] {Y : ClassicalPrestack k} {M : StackLine Y}

/-- The pairing of a root at a point, over an equal algebra. -/
def lowerSquare {a : Y.obj} {R : CommAlgCat.{u} k} (h : R = Y.p.obj a) (P : RootAt M a) :
    transportModule h P.root →ₗ[R] transportModule h P.root →ₗ[R]
      transportModule h (M.module a) :=
  LinearMap.mk₂ R (fun (x : P.root) (y : P.root) => P.square x y)
    (fun x x' y => LinearMap.map_add₂ P.square x x' y)
    (fun r x y => LinearMap.map_smul₂ P.square ((eqToHom h).hom r) x y)
    (fun x y y' => (P.square x).map_add y y')
    (fun r x y => (P.square x).map_smul ((eqToHom h).hom r) y)

/-- It spans. -/
theorem lowerSquare_surjective {a : Y.obj} {R : CommAlgCat.{u} k} (h : R = Y.p.obj a)
    (P : RootAt M a) : Function.Surjective (TensorProduct.lift (lowerSquare h P)) := by
  subst h
  intro z
  obtain ⟨w, hw⟩ := P.square_surjective z
  rw [← hw]
  clear hw
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul x y =>
    exact ⟨(show transportModule (rfl : Y.p.obj a = Y.p.obj a) P.root from x) ⊗ₜ
      (show transportModule (rfl : Y.p.obj a = Y.p.obj a) P.root from y), rfl⟩
  | add v w hv hw =>
    obtain ⟨x, hx⟩ := hv
    obtain ⟨y, hy⟩ := hw
    exact ⟨x + y, (map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)⟩

/-- A root read over an equal algebra and back. -/
theorem transport_lowerSquare {a : Y.obj} {R : CommAlgCat.{u} k} (h : R = Y.p.obj a)
    (P : RootAt M a)
    (i : Module.Invertible (Y.p.obj a) (transportModule h.symm (transportModule h P.root))) (hs) :
    (⟨transportModule h.symm (transportModule h P.root), i,
      transportPairing h.symm ((lowerSquare h P).compr₂
        (LinearEquiv.refl R (transportModule h (M.module a))).toLinearMap), hs⟩ : RootAt M a) =
      P := by
  subst h
  obtain ⟨N, _, q, _⟩ := P
  rfl

end Transport

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}
  {ρ : ModuleOperation.{u + 1}} {W : ClassicalPrestack k}
  (F : W.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory) (D₀ : GlobalCut ρ)

/-- The bundle at a cut of the image of a point. -/
def bundleFunctor : W.toBasedCategory ⥤ᵇ (bunStack X G).toBasedCategory where
  obj w := (cutFunctor D₀).obj ((forgetCurveRoots L ρ).obj (F.obj w))
  map φ := (cutFunctor D₀).map ((forgetCurveRoots L ρ).map (F.map φ))
  map_id w := (congrArg (cutFunctor D₀).map ((congrArg (forgetCurveRoots L ρ).map
    (F.map_id w)).trans ((forgetCurveRoots L ρ).map_id _))).trans ((cutFunctor D₀).map_id _)
  map_comp φ ψ := (congrArg (cutFunctor D₀).map ((congrArg (forgetCurveRoots L ρ).map
    (F.map_comp φ ψ)).trans ((forgetCurveRoots L ρ).map_comp _ _))).trans
      ((cutFunctor D₀).map_comp _ _)
  w := ((F.comp (forgetCurveRoots L ρ)).comp (cutFunctor D₀)).w

/-- The map of bundles at the cut. -/
theorem bundleFunctor_map {w w' : W.obj} (φ : w ⟶ w') :
    (bundleFunctor F D₀).map φ =
      (cutFunctor D₀).map ((forgetCurveRoots L ρ).map (F.map φ)) :=
  rfl

/-- The map of roots at the cut is over the map of bundles there. -/
theorem rootHom_point_bundleFunctor {w w' : W.obj} (φ : w ⟶ w') :
    (rootHom (F.map φ) D₀).point = (bundleFunctor F D₀).map φ :=
  rootHom_point (F.map φ) D₀

/-- The line at a cut, on the source. -/
abbrev lineAtCut : StackLine W :=
  L.pullback (bundleFunctor F D₀)

/-- The chain under a point of the gerbe. -/
def curveOfRoot :
    (squareRootGerbe (lineAtCut F D₀)).toBasedCategory ⥤ᵇ (curveFibre X G ρ).toBasedCategory where
  obj P := (forgetCurveRoots L ρ).obj (F.obj P.point)
  map m := (forgetCurveRoots L ρ).map (F.map m.point)
  map_id (P : SquareRootPoint (lineAtCut F D₀)) :=
    (congrArg (forgetCurveRoots L ρ).map (F.map_id P.point)).trans
      ((forgetCurveRoots L ρ).map_id _)
  map_comp {P Q R : SquareRootPoint (lineAtCut F D₀)} (m : P ⟶ Q) (m' : Q ⟶ R) :=
    (congrArg (forgetCurveRoots L ρ).map (F.map_comp m.point m'.point)).trans
      ((forgetCurveRoots L ρ).map_comp _ _)
  w := ((squareRootGerbeProj (lineAtCut F D₀)).comp (F.comp (forgetCurveRoots L ρ))).w

/-- The roots of the line as roots of `L` at the bundles at the cut. -/
abbrev imageRoots :
    (squareRootGerbe (lineAtCut F D₀)).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory :=
  squareRootGerbeMap (bundleFunctor F D₀) (StackLine.Iso.refl _)

/-- A root of the line, as a root of the bundle at the cut. -/
def newRoot (P : SquareRootPoint (lineAtCut F D₀)) :
    RootAt L ((bundleFunctor F D₀).obj P.point) :=
  let Q : SquareRootPoint L := SquareRootPoint.image (bundleFunctor F D₀) (StackLine.Iso.refl _) P
  ⟨Q.root, Q.invertible, Q.square, Q.square_surjective⟩

/-- A map of roots of the line, as one of roots of the bundles at the cut. -/
def newRootHom {P Q : SquareRootPoint (lineAtCut F D₀)} (m : P ⟶ Q) :
    (newRoot F D₀ P).point ⟶ (newRoot F D₀ Q).point :=
  (imageRoots F D₀).map m

open Classical in
/-- The roots at the cuts with the root at the cut changed. -/
def updatedRoots (P : SquareRootPoint (lineAtCut F D₀)) (D : GlobalCut ρ) :
    RootAt L ((cutFunctor D).obj ((curveOfRoot F D₀).obj P)) :=
  Function.update (ownRoots (F.obj P.point)) D₀ (newRoot F D₀ P) D

/-- At the cut the root is the new one. -/
theorem updatedRoots_self (P : SquareRootPoint (lineAtCut F D₀)) :
    updatedRoots F D₀ P D₀ = newRoot F D₀ P := by
  classical
  exact Function.update_self ..

/-- At the other cuts the roots are the old ones. -/
theorem updatedRoots_of_ne (P : SquareRootPoint (lineAtCut F D₀)) {D : GlobalCut ρ} (h : D ≠ D₀) :
    updatedRoots F D₀ P D = ownRoots (F.obj P.point) D := by
  classical
  exact Function.update_of_ne h ..

open Classical in
/-- Their maps. -/
def updatedHom {P Q : SquareRootPoint (lineAtCut F D₀)} (m : P ⟶ Q) (D : GlobalCut ρ) :
    (updatedRoots F D₀ P D).point ⟶ (updatedRoots F D₀ Q D).point :=
  updateRootHom (R := ownRoots (F.obj P.point)) (S := ownRoots (F.obj Q.point))
    (x := newRoot F D₀ P) (y := newRoot F D₀ Q) (newRootHom F D₀ m)
    (fun D => rootHom (F.map m.point) D) D

/-- At the cut the map is that of the new roots. -/
theorem updatedHom_self {P Q : SquareRootPoint (lineAtCut F D₀)} (m : P ⟶ Q) :
    updatedHom F D₀ m D₀ = castRootHom (updatedRoots_self F D₀ P) (updatedRoots_self F D₀ Q)
      (newRootHom F D₀ m) := by
  classical
  exact updateRootHom_self (R := ownRoots (F.obj P.point)) (S := ownRoots (F.obj Q.point))
    (x := newRoot F D₀ P) (y := newRoot F D₀ Q) (newRootHom F D₀ m)
    (fun D => rootHom (F.map m.point) D)

/-- At the other cuts it is that of the old ones. -/
theorem updatedHom_of_ne {P Q : SquareRootPoint (lineAtCut F D₀)} (m : P ⟶ Q) {D : GlobalCut ρ}
    (h : D ≠ D₀) : updatedHom F D₀ m D = castRootHom (updatedRoots_of_ne F D₀ P h)
      (updatedRoots_of_ne F D₀ Q h) (rootHom (F.map m.point) D) := by
  classical
  exact updateRootHom_of_ne (R := ownRoots (F.obj P.point)) (S := ownRoots (F.obj Q.point))
    (x := newRoot F D₀ P) (y := newRoot F D₀ Q) (newRootHom F D₀ m)
    (fun D => rootHom (F.map m.point) D) h

/-- They are over the maps of bundles. -/
theorem updatedHom_point {P Q : SquareRootPoint (lineAtCut F D₀)} (m : P ⟶ Q) (D : GlobalCut ρ) :
    (updatedHom F D₀ m D).point = (cutFunctor D).map ((curveOfRoot F D₀).map m) := by
  classical
  exact updateRootHom_point _ _
    (fun D => (cutFunctor D).map ((forgetCurveRoots L ρ).map (F.map m.point))) rfl
    (fun D => rootHom_point _ D) D

/-- Their identities. -/
theorem updatedHom_id (P : SquareRootPoint (lineAtCut F D₀)) (D : GlobalCut ρ) :
    updatedHom F D₀ (𝟙 P) D = 𝟙 _ := by
  classical
  exact updateRootHom_id (R := ownRoots (F.obj P.point)) (x := newRoot F D₀ P)
    (f := newRootHom F D₀ (𝟙 P)) (g := fun D => rootHom (F.map (𝟙 P.point)) D)
    ((imageRoots F D₀).map_id P) (rootHom_map_id F P.point) D

/-- Their composites. -/
theorem updatedHom_comp {P Q R : SquareRootPoint (lineAtCut F D₀)} (m : P ⟶ Q) (m' : Q ⟶ R)
    (D : GlobalCut ρ) :
    updatedHom F D₀ (m ≫ m') D = updatedHom F D₀ m D ≫ updatedHom F D₀ m' D := by
  classical
  exact updateRootHom_comp (R := ownRoots (F.obj P.point)) (S := ownRoots (F.obj Q.point))
    (T := ownRoots (F.obj R.point))
    (x := newRoot F D₀ P) (y := newRoot F D₀ Q) (z := newRoot F D₀ R)
    (f := newRootHom F D₀ m) (f' := newRootHom F D₀ m')
    (f'' := newRootHom F D₀ (m ≫ m'))
    (g := fun D => rootHom (F.map m.point) D) (g' := fun D => rootHom (F.map m'.point) D)
    (g'' := fun D => rootHom (F.map (m.point ≫ m'.point)) D)
    ((imageRoots F D₀).map_comp m m') (rootHom_map_comp F m.point m'.point) D

/-- **The morphism of the gerbe with the root at the cut changed.** -/
def updatedFunctor :
    (squareRootGerbe (lineAtCut F D₀)).toBasedCategory ⥤ᵇ
      (rootedCurveFibre L ρ).toBasedCategory :=
  rootsFunctor (curveOfRoot F D₀) (updatedRoots F D₀) (updatedHom F D₀) (updatedHom_point F D₀)
    (updatedHom_id F D₀) (updatedHom_comp F D₀)

/-- A root of the bundle at the cut, as a root of the line. -/
def lowerPoint (w : W.obj) (R : RootAt L ((bundleFunctor F D₀).obj w)) :
    SquareRootPoint (lineAtCut F D₀) where
  point := w
  root := transportModule ((bundleFunctor F D₀).w_obj w).symm R.root
  invertible := @invertible_transportModule _ _ _ _ _ _ R.invertible
  square := lowerSquare ((bundleFunctor F D₀).w_obj w).symm R
  square_surjective := lowerSquare_surjective _ _

/-- Its image is that root. -/
theorem newRoot_lowerPoint (w : W.obj) (R : RootAt L ((bundleFunctor F D₀).obj w)) :
    newRoot F D₀ (lowerPoint F D₀ w R) = R :=
  transport_lowerSquare ((bundleFunctor F D₀).w_obj w).symm R _ _

/-- The root at the cut, as a root of the line. -/
abbrev ownRootPoint (w : W.obj) : SquareRootPoint (lineAtCut F D₀) :=
  lowerPoint F D₀ w (ownRoots (F.obj w) D₀)

/-- **The section by the root at the cut.** -/
def ownSection : W.toBasedCategory ⥤ᵇ (squareRootGerbe (lineAtCut F D₀)).toBasedCategory where
  obj w := ownRootPoint F D₀ w
  map {w w'} φ :=
    { point := φ
      root := transportMap ((bundleFunctor F D₀).w_obj w).symm
        ((bundleFunctor F D₀).w_obj w').symm (rootHom (F.map φ) D₀).root
      root_smul := transportMap_smul ((bundleFunctor F D₀).w_obj w).symm
        ((bundleFunctor F D₀).w_obj w').symm _ (CategoryTheory.Functor.congr_hom
          (bundleFunctor F D₀).w φ)
        (root_smul_of_point_eq (rootHom (F.map φ) D₀) (rootHom_point_bundleFunctor F D₀ φ))
      span_range_root := span_transportModule_eq_top ((bundleFunctor F D₀).w_obj w').symm _
        (rootHom (F.map φ) D₀).span_range_root
      map_square := map_square_of_point_eq (rootHom (F.map φ) D₀)
        (rootHom_point_bundleFunctor F D₀ φ) }
  map_id w := SquareRootPoint.Hom.ext rfl (AddMonoidHom.ext fun x => DFunLike.congr_fun
    (congrArg SquareRootPoint.Hom.root (rootHom_map_id F w D₀)) x)
  map_comp φ ψ := SquareRootPoint.Hom.ext rfl (AddMonoidHom.ext fun x => DFunLike.congr_fun
    (congrArg SquareRootPoint.Hom.root (rootHom_map_comp F φ ψ D₀)) x)
  w := rfl

/-- The image of the root at the cut is that root. -/
theorem newRoot_ownRootPoint (w : W.obj) :
    newRoot F D₀ ((ownSection F D₀).obj w) = ownRoots (F.obj w) D₀ :=
  newRoot_lowerPoint F D₀ w (ownRoots (F.obj w) D₀)

/-- **The morphism is the section followed by the morphism of the gerbe.** -/
theorem ownSection_comp_updatedFunctor :
    (ownSection F D₀).comp (updatedFunctor F D₀) = F := by
  classical
  refine Eq.trans (b := rootsFunctor (W := W) (F.comp (forgetCurveRoots L ρ))
    (fun w => updatedRoots F D₀ ((ownSection F D₀).obj w))
    (fun {_ _} φ D => updatedHom F D₀ ((ownSection F D₀).map φ) D)
    (fun φ D => updatedHom_point F D₀ ((ownSection F D₀).map φ) D)
    (fun w D => (congrArg (updatedHom F D₀ · D) ((ownSection F D₀).map_id w)).trans
      (updatedHom_id F D₀ _ D))
    (fun φ ψ D => (congrArg (updatedHom F D₀ · D) ((ownSection F D₀).map_comp φ ψ)).trans
      (updatedHom_comp F D₀ _ _ D))) rfl (rootsFunctor_eq F _ rfl _ _ _ _ _ (fun w => ?_) ?_)
  · refine heq_of_eq (funext fun D => ?_)
    show Function.update (ownRoots (F.obj w)) D₀ (newRoot F D₀ ((ownSection F D₀).obj w)) D = _
    rw [newRoot_ownRootPoint, Function.update_eq_self]
  · intro w w' φ D
    by_cases h : D = D₀
    · subst h
      refine (heq_of_eq (congrArg SquareRootPoint.Hom.root (updateRootHom_self _ _))).trans
        ((castRootHom_root _ _ _).trans ?_)
      exact HEq.rfl
    · exact (heq_of_eq (congrArg SquareRootPoint.Hom.root (updateRootHom_of_ne _ _ h))).trans
        (castRootHom_root _ _ _)

end LanglandsTheory.Hecke

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {ρ : ModuleOperation.{u + 1}} {W : ClassicalPrestack k}
  (F : W.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory) (D₀ : GlobalCut ρ)

/-- The map of roots of `-1` negates. -/
theorem newRootHom_gerbeNeg (P : SquareRootPoint (lineAtCut F D₀)) (y : (newRoot F D₀ P).root) :
    (newRootHom F D₀ ((gerbeNeg (lineAtCut F D₀)).hom.app P)).root y = -y := by
  change ((gerbeNeg (lineAtCut F D₀)).hom.app P).root y = -y
  rfl

/-- **`-1` goes to the change of sign at the cut.** -/
theorem map_gerbeNeg_updatedFunctor (P : SquareRootPoint (lineAtCut F D₀))
    (Q : GlobalCut ((updatedFunctor F D₀).obj P).1.chain.operation → Prop)
    (hQ : ∀ D, Q (cutAt ((forgetCurveRoots L ρ).obj ((updatedFunctor F D₀).obj P)) D) ↔ D = D₀) :
    ((updatedFunctor F D₀).map ((gerbeNeg (lineAtCut F D₀)).hom.app P)).1 =
      cutNeg ((updatedFunctor F D₀).obj P).1 Q := by
  classical
  let A := (updatedFunctor F D₀).obj P
  let ν : P ⟶ P := (gerbeNeg (lineAtCut F D₀)).hom.app P
  let ψ : A ⟶ A := ⟨cutNeg A.1 Q, IsHomLift.of_fac' _ _ _ A.2 A.2 (by simp; rfl)⟩
  refine congrArg Subtype.val (show (updatedFunctor F D₀).map ν = ψ from ?_)
  have hs := rootsFunctorMap_spec (curveOfRoot F D₀) (updatedRoots F D₀) (updatedHom F D₀)
    (updatedHom_point F D₀) ν
  have hc : (forgetCurveRoots L ρ).map ((updatedFunctor F D₀).map ν) =
      (forgetCurveRoots L ρ).map ψ :=
    (hs.1.trans ((congrArg (forgetCurveRoots L ρ).map (F.map_id P.point)).trans
      ((forgetCurveRoots L ρ).map_id _))).trans (Subtype.ext rfl)
  refine hom_ext_rootHom hc fun D => SquareRootPoint.Hom.ext
    ((rootHom_point _ D).trans ((congrArg (cutFunctor D).map hc).trans (rootHom_point ψ D).symm))
    (AddMonoidHom.ext fun x => ?_)
  have cast : ∀ {R R' : SquareRootPoint L} (e : R = R') (f : R' ⟶ R') (_ : ∀ y, f.root y = -y)
      (y : R.root), (eqToHom e ≫ f ≫ eqToHom e.symm).root y = -y := by
    rintro R _ rfl f hf y
    simpa using hf y
  have cast₀ : ∀ {R R' : SquareRootPoint L} (e : R = R') (f : R' ⟶ R') (_ : ∀ y, f.root y = y)
      (y : R.root), (eqToHom e ≫ f ≫ eqToHom e.symm).root y = y := by
    rintro R _ rfl f hf y
    simpa using hf y
  refine (DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root (hs.2 D)) x).trans ?_
  by_cases h : D = D₀
  · refine Eq.trans ?_ (cutNeg_root_pos _ ((hQ D).2 h) x).symm
    refine cast (rootPoint_withRoots _ _ D) (updatedHom F D₀ ν D) (fun y => ?_) x
    subst h
    refine (DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root (updateRootHom_self _ _)) y).trans
      ?_
    exact castRootHom_root_neg _ _ (newRootHom_gerbeNeg F D P) y
  · refine Eq.trans ?_ (cutNeg_root_neg _ (fun q => h ((hQ D).1 q)) x).symm
    refine cast₀ (rootPoint_withRoots _ _ D) (updatedHom F D₀ ν D) (fun y => ?_) x
    refine (DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root
      (updateRootHom_of_ne _ _ h)) y).trans ?_
    refine castRootHom_root_self _ _ ?_ y
    intro z
    exact congrArg (fun g => SquareRootPoint.Hom.root g z) (rootHom_map_id F P.point D)

end LanglandsTheory.Hecke

end
