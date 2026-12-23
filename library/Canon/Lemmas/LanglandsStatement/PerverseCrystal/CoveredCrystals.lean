import Canon.Lemmas.DerivedGeometry.PrincipalOpens.Basic
import Canon.Lemmas.DerivedGeometry.SmoothDescent.DescendedMaps
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.CoveringPoint
import Canon.Lemmas.LanglandsStatement.Whittaker.ChartDescent

/-!
# Maps of crystals on a prestack covered by a point

Let `a` be a point of a classical prestack `Y`, étale over an affine space, that covers the reduced
points.  Let `w` be a dg point over a discrete dg algebra with `a` as its point.  Then the values of
crystals on `Y` at `w` bound their maps.

## Main results

Let `F` be a crystal whose value at `w` has no homology below degree `d`.

* `DerivedGeometry.ClassicalPrestack.subsingleton_hom_of_cover`: there is at most one map to a
  crystal whose value has no homology from degree `d` on;
* `DerivedGeometry.ClassicalPrestack.hom_ext_of_cover`: a map to a crystal whose value has no
  homology above degree `d` is determined by its value at `w`.
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial SSet
open InfinityCat (NFin vertex_mem_fullSubcomplex_iff)
open InfinityCat.MarkedPair (Descends baseAt)

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

open SpacePoints

variable {k : Type u} [Field k] [CharZero k] {n : ℕ}

/-- **The identity of an étale algebra has an edge to every dg point.** -/
theorem nonempty_edge_of_etale {B : CommAlgCat.{u} k} {f : MvPolynomial (Fin n) k →ₐ[k] B}
    (hf : f.Etale) {R : (semifreeAlgebras k).Obj}
    (hR : ∀ q ≠ 0, Subsingleton (R.1.homologyModule q)) [IsReduced R.1.zeroHomology]
    {w : (affinePoints B) _⦋0⦌}
    (hw : (Prestack.dgPoints.algebra _).app _ w = algebraVertex R) [IsIso (classicalPointAt w).2]
    (y : (affinePoints B) _⦋0⦌) : Nonempty (Edge w y) := by
  obtain ⟨φ, hφ, hφ₀⟩ := exists_cover k n
  let ψ : affineSpaceRing k n ⟶ B := CommAlgCat.ofHom (f.comp (affineSpaceRingEquiv k n).toAlgHom)
  have sq := IsPullback.of_hasPullback (affinePointsMap ψ) φ
  obtain ⟨R', ι, q, t, -, hq, ht, -, htw⟩ := exists_underSlice_of_etale hφ hφ₀
    (RingHom.Etale.respectsIso.2 _ (affineSpaceRingEquiv k n).toRingEquiv hf) hR hw sq
  obtain ⟨x, hx⟩ := surjective_cover hφ hφ₀ ((affinePointsMap ψ).app _ y)
  obtain ⟨z, hz, -⟩ := ((Types.isPullback_iff _ _ _ _).1
    (sq.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))).2.2 y x hx.symm
  obtain ⟨σ, -, hσ⟩ := InfinityCat.exists_lift_of_rlp_mono ht
    (⊥ : (pullback (affinePointsMap ψ) φ).Subcomplex).ι (Subcomplex.isInitialBot.to _) (𝟙 _)
    (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨e⟩ := (isStronglyInitial_sliceVertex_homOfMap hq).nonempty_edge (σ.app _ z)
  exact ⟨(e.map (t ≫ pullback.fst (affinePointsMap ψ) φ)).ofEq htw
    ((congrArg ((pullback.fst (affinePointsMap ψ) φ).app _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋0⦌)) z)).trans hz)⟩

variable {Y : ClassicalPrestack k} {a : Y.obj} {f : MvPolynomial (Fin n) k →ₐ[k] Y.p.obj a}
  (hf : f.Etale) {R : (semifreeAlgebras k).Obj}
  (hR : ∀ q ≠ 0, Subsingleton (R.1.homologyModule q)) [IsReduced R.1.zeroHomology]
  {w : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌}
  (hw : (Prestack.dgPoints.algebra _).app _ w = algebraVertex R)
  (hwa : Nonempty (a ≅ classicalPointAt w))

include hf hR hw hwa in
/-- A dg point over an étale algebra has an edge to every dg point whose point receives a map from
its own. -/
theorem nonempty_edge_of_hom {y : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌}
    (g : a ⟶ classicalPointAt y) : Nonempty (Edge w y) := by
  obtain ⟨i⟩ := hwa
  let F := Y.mapsFrom a
  let c : F.Elements := ⟨a, ⟨𝟙 a⟩⟩
  let hc : IsInitial c := IsInitial.ofUniqueHom
    (fun x => CategoryOfElements.homMk c x x.2.down (ULift.ext _ _ (Category.id_comp _)))
    fun x m => CategoryOfElements.ext _ _ _ (by
      have h := congrArg ULift.down m.2
      exact (Category.id_comp _).symm.trans h)
  let r := ClassicalPrestack.classicalPoints Y
  let v (z) (h : a ⟶ classicalPointAt z) : (InfinityCat.nerveElements r F).left _⦋0⦌ :=
    InfinityCat.elementsOverMk r F z ⟨h⟩
  have hv (z h) : (InfinityCat.nerveElements r F).hom.app _ (v z h) = z :=
    InfinityCat.fst_elementsOverMk r z _
  let p := Y.corepresentedPoints hc
  have hp (z h) : (Prestack.dgPoints.algebra _).app _ (p.app _ (v z h)) =
      (Prestack.dgPoints.algebra _).app _ z :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.corepresentedPoints_algebra hc) (op ⦋0⦌))
      (v z h)).trans (congrArg ((Prestack.dgPoints.algebra _).app _) (hv z h))
  have hx : classicalPointAt (p.app _ (v w i.hom)) =
      (Y.corepresentedElements hc).obj ⟨classicalPointAt w, ⟨i.hom⟩⟩ :=
    (congrArg nerveEquiv ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (Y.corepresentedPoints_classicalPoints hc) (op ⦋0⦌)) (v w i.hom)).trans
        (congrArg ((nerveMap (Y.corepresentedElements hc)).app _)
          (InfinityCat.snd_elementsOverMk r w _)))).trans
      (congrArg (Y.corepresentedElements hc).obj (InfinityCat.liftElements_obj_zero F _ _))
  have : IsIso (classicalPointAt (p.app _ (v w i.hom))).2 := by
    rw [hx]
    exact inferInstanceAs (IsIso (Y.p.map i.hom))
  obtain ⟨e⟩ := nonempty_edge_of_etale hf hR ((hp w i.hom).trans hw) (p.app _ (v y g))
  obtain ⟨e'⟩ := nonempty_edge_of_trivialFibration (Y.trivialFibrations_corepresentedPoints hc) e
  exact ⟨(e'.map (InfinityCat.nerveElements r F).hom).ofEq (hv _ _) (hv _ _)⟩

variable (hY : Y.CoversReduced a)

include hY in
/-- Modules descend to the dg points whose point receives a map from a cover. -/
theorem descends_coveredPart :
    Descends (moduleFamilyProj k)
      (baseAt (Prestack.dgPoints.algebra Y.deRham ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
      (coveredPart a).ι := by
  have h := descends_reachedPoints Y (fun _ : PUnit.{u + 2} => a) fun x hx p =>
    ⟨⟨⟩, hY.exists_smooth x hx p⟩
  rwa [show Y.reachedPoints (fun _ : PUnit.{u + 2} => a) = {y | Nonempty (a ⟶ classicalPointAt y)}
    from Set.ext fun y => exists_const _] at h

include hf hR hw hwa hY in
/-- The dg points that are flat over a cover detect sections. -/
theorem detectsSections_of_cover :
    DetectsSections {y : (coveredPart a : SSet.{u + 1}) _⦋0⦌ | y.1 ∈ flatPointsOver R w} :=
  detectsSections_coveredPoints hf hY hR hw hwa

variable {F M : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌} {d : ℤ}
  (hF : ∀ m < d, ∀ i,
    ((tupleOf (Prestack.sectionValue _ F w)).obj i).toDGModule.HomologyVanishes m)

include hf hY hR hw hwa hF

/-- **Crystals whose values at an étale cover have homology in separate degrees** have at most one
map. -/
theorem subsingleton_hom_of_cover (hM : ∀ m, d ≤ m → ∀ i,
      ((tupleOf (Prestack.sectionValue _ M w)).obj i).toDGModule.HomologyVanishes m) :
    Subsingleton (hoObj F ⟶ hoObj M) :=
  subsingleton_hom_of_descends (descends_coveredPart hY)
    (detectsSections_of_cover hf hR hw hwa hY) fun _ ⟨_, _, e, hg, he⟩ =>
      trivialFibrations_fibre_sheafArrows e hg he hF hM

/-- **Maps of crystals with the same value at an étale cover are equal** if the homology of the
values there meets in one degree only. -/
theorem hom_ext_of_cover (hM : ∀ m, d < m → ∀ i,
      ((tupleOf (Prestack.sectionValue _ M w)).obj i).toDGModule.HomologyVanishes m)
    {f g : hoObj F ⟶ hoObj M}
    (hfg : (hoFunctor.map (Prestack.underlyingEvaluation _ w)).toFunctor.map f =
      (hoFunctor.map (Prestack.underlyingEvaluation _ w)).toFunctor.map g) : f = g :=
  let w' : (coveredPart a : SSet.{u + 1}) _⦋0⦌ :=
    ⟨w, (vertex_mem_fullSubcomplex_iff _).2 ⟨hwa.some.hom⟩⟩
  hom_ext_of_descends (descends_coveredPart hY) (detectsSections_of_cover hf hR hw hwa hY)
    (fun _ ⟨_, _, e, hg, he⟩ => exists_filler_fibre_sheafArrows e hg he hF hM) (y₀ := w')
    (fun y => by
      obtain ⟨e⟩ := nonempty_edge_of_hom hf hR hw hwa
        ((vertex_mem_fullSubcomplex_iff y.1).1 y.2).some
      exact ⟨(exists_edge_fullSubcomplex (x := w') e).choose⟩) hfg

end DerivedGeometry.ClassicalPrestack
