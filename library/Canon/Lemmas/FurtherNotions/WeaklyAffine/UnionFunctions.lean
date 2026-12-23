import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.Postnikov.ConerveImage
import Canon.Lemmas.LanglandsTheory.RankOne.PointValueUnit
import Canon.Lemmas.FurtherNotions.WeaklyAffine.FullAt
import Canon.Lemmas.FurtherNotions.WeaklyAffine.ProductModules
import Canon.Lemmas.FurtherNotions.WeaklyAffine.UnionSheaves
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Functions on a disjoint union of spectra

Let `k` be the product of the algebras `A n`.  Then the functions on the disjoint union of their
spectra are the ground ring `k`.

## Main results

* `FurtherNotions.isFullAt_pullback`: pullback from the point to the union is full on maps to the
  structure sheaf.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat DerivedGeometry DerivedGeometry.DGModule
  DerivedGeometry.Prestack
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k] [Algebra ℚ k]

variable (k) in
/-- The value of a sheaf on the point at the ground ring. -/
abbrev valueAtGround : (QCoh (point k) : SSet.{u + 1}) ⟶ moduleCategory (groundSemifree k) :=
  pointValue (rfl : (dgPoints.algebra (point k)).app _ (groundPoint k) = algebraVertex _)

/-- The values of the sheaves that come from the point are base changes. -/
theorem nonempty_iso_pointValue {Y : Prestack k} {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hv : (dgPoints.algebra Y).app _ v = algebraVertex S) :
    Nonempty (mapHo (underlyingPullback (toPoint Y)) ⋙ mapHo (pointValue hv) ≅
      mapHo (valueAtGround k) ⋙
        mapHo (moduleCategoryBaseChange (R := groundSemifree k) (S := S) (fromGround _))) := by
  let φ := algebraEdge (R := groundSemifree k) (S := S) (fromGround _)
  let w := (dgPointsMap (toPoint Y)).app _ v
  have hw : (dgPoints.algebra (point k)).app _ w = algebraVertex S := hv
  let e : Edge (groundPoint k) w :=
    Edge.mk ⟨((φ.map (toAnimated k)).edge, φ.edge), rfl⟩
      (Subtype.ext (Prod.ext (φ.map (toAnimated k)).src_eq φ.src_eq))
      (Subtype.ext (Prod.ext (((φ.map (toAnimated k)).tgt_eq.trans
        (congrArg ((toAnimated k).app _) hv.symm)).trans v.2.symm) (φ.tgt_eq.trans hv.symm)))
  have := LanglandsTheory.RankOne.quasicategory_sheaves (point k)
  have := quasicategory_moduleCategory S
  obtain ⟨θ⟩ := (areNaturallyEquivalent_pointValue (R := groundSemifree k) (S := S)
    (fromGround _) rfl hw e rfl).nonempty_iso_hoFunctor
  exact ⟨eqToIso ((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm.trans
    (congrArg (fun F => (hoFunctor.map F).toFunctor)
      (underlyingPullback_comp_pointValue _ _ rfl hw))) ≪≫ θ ≪≫
        eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _))⟩

/-- The spectra of a sequence of algebras. -/
abbrev spectra (A : ℕ → CommAlgCat.{u} k) (n : ULift.{u + 1} ℕ) : Prestack k :=
  Spec ((toAnimated k).app _ (algebraVertex (resolvedObj k (A n.down))))

/-- The identity of a member, as a dg point of the union. -/
abbrev memberPoint (A : ℕ → CommAlgCat.{u} k) (n : ULift.{u + 1} ℕ) :
    (dgPoints (disjointUnion (spectra A)) : SSet.{u + 1}) _⦋0⦌ :=
  (dgPointsMap (unionInclusion (spectra A) n)).app _
    (Spec.dgIdentityPoint (algebraVertex (resolvedObj k (A n.down))))

variable {A : ℕ → CommAlgCat.{u} k}

theorem algebra_memberPoint (n : ULift.{u + 1} ℕ) :
    (dgPoints.algebra _).app _ (memberPoint A n) = algebraVertex (resolvedObj k (A n.down)) :=
  rfl

/-- Maps of sheaves on the union are homotopic if their values at the members are. -/
theorem hom_ext_of_pointValue {x y : (QCoh (disjointUnion (spectra A)) : SSet.{u + 1}) _⦋0⦌}
    {a b : hoObj x ⟶ hoObj y}
    (h : ∀ n, (mapHo (pointValue (algebra_memberPoint (A := A) n))).map a =
      (mapHo (pointValue (algebra_memberPoint n))).map b) : a = b := by
  refine hom_ext_of_restrict fun n => ?_
  have hn : (dgPoints.algebra (spectra A n)).app _ (Spec.dgIdentityPoint
    (algebraVertex (resolvedObj k (A n.down)))) = algebraVertex (resolvedObj k (A n.down)) := rfl
  have := animatedAlgebras.quasicategory k
  have : (mapHo (pointValue hn)).IsEquivalence := isEquivalence_hoFunctor_map
    (isEquivalence_pointValue (isCoCartesianFibration_moduleFamilyProj k) rfl
      (isStronglyInitial_dgPoint_of_point
        (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) _
          (HomInitial.isStronglyInitial_identity _)))
  refine (mapHo (pointValue hn)).map_injective ?_
  have hF := (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm.trans
    (congrArg (fun F => (hoFunctor.map F).toFunctor) (underlyingPullback_comp_pointValue
      (unionInclusion (spectra A) n) hn rfl (algebra_memberPoint n)))
  exact (Functor.congr_hom hF a).trans ((congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) (h n)).trans
    (Functor.congr_hom hF b).symm)

variable (hA : ∀ y : ∀ n, A n, ∃! c : k, ∀ n, algebraMap k (A n) c = y n)

include hA

/-- A ring that is the product of algebras is their product as dg algebras. -/
theorem existsUnique_of_product (d : ℤ)
    (y : ∀ n : ULift.{u + 1} ℕ, ((degreeZeroAlgebras k).obj (A n.down)).obj.carrier)
    (hy : ∀ n, y n ∈ ((degreeZeroAlgebras k).obj (A n.down)).obj.deg d) :
    ∃! x, x ∈ (groundSemifree k).1.obj.deg d ∧ ∀ n : ULift.{u + 1} ℕ,
      (resolutionProj ((degreeZeroAlgebras k).obj (A n.down))).hom.toAlgHom
        ((fromGround (resolvedObj k (A n.down)).1).hom.toAlgHom x) = y n := by
  have h (n : ULift.{u + 1} ℕ) (x : k) :
      (resolutionProj ((degreeZeroAlgebras k).obj (A n.down))).hom.toAlgHom
        ((fromGround (resolvedObj k (A n.down)).1).hom.toAlgHom x) =
          algebraMap k (A n.down) x :=
    ((resolutionProj ((degreeZeroAlgebras k).obj (A n.down))).hom.toAlgHom.comp
      (fromGround (resolvedObj k (A n.down)).1).hom.toAlgHom).commutes x
  let y' (n : ℕ) : A n := y ⟨n⟩
  obtain ⟨c, hc, hu⟩ := hA y'
  refine ⟨c, ⟨?_, fun n => (h n c).trans (hc n.down)⟩,
    fun x hx => hu x fun n => (h ⟨n⟩ x).symm.trans (hx.2 ⟨n⟩)⟩
  change c ∈ groundDeg k d
  by_cases hd : d = 0
  · simp [groundDeg, hd]
  · have : c = 0 := (hu c hc).trans (hu 0 fun n => (map_zero _).trans
      (CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hd (hy ⟨n⟩)).symm).symm
    exact this ▸ zero_mem _

/-- **The functions on the union are the ground ring**: pullback from the point is full on maps to
the structure sheaf. -/
theorem isFullAt_pullback :
    IsFullAt (mapHo (underlyingPullback (toPoint (disjointUnion (spectra A)))))
      (hoObj (structureSheaf (point k))) := by
  have : (mapHo (valueAtGround k)).IsEquivalence := isEquivalence_hoFunctor_map
    (LanglandsTheory.RankOne.isEquivalence_pointValue_groundPoint (k := k))
  have hπ (n : ULift.{u + 1} ℕ) :
      IsHomologyBijective (resolutionProj ((degreeZeroAlgebras k).obj (A n.down))) :=
    isHomologyBijective_resolutionProj fun i hi =>
      (Submodule.eq_bot_iff _).2 fun _ => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hi.ne
  have hB (n : ULift.{u + 1} ℕ) (b) (hb : b ∈ ((degreeZeroAlgebras k).obj (A n.down)).obj.deg 1) :
      b = 0 := CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg one_ne_zero hb
  have hs := LanglandsTheory.RankOne.pointValue_app_structureSheaf (Y := point k)
    (rfl : (dgPoints.algebra (point k)).app _ (groundPoint k) = algebraVertex (groundSemifree k))
  exact .of_family (R := fun n => mapHo (pointValue (algebra_memberPoint (A := A) n)))
    hom_ext_of_pointValue (fun n => (nonempty_iso_pointValue (algebra_memberPoint n)).some)
    (fun x => exists_map_baseChange_eq (R := groundSemifree k) (existsUnique_of_product hA) hπ
      x.as.as hs)
    fun f => eq_id_of_map_baseChange_eq (R := groundSemifree k) (existsUnique_of_product hA) hB hs

end FurtherNotions
