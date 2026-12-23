import Canon.Lemmas.LanglandsTheory.CartanPosition.Orbit
import Canon.Lemmas.LanglandsTheory.Grassmannian.OrbitPoints
import Canon.Lemmas.LanglandsTheory.GrassmannianMaps
import Canon.Lemmas.LanglandsTheory.Tori.PositionBaseChange
import Canon.Lemmas.LanglandsTheory.Tori.PositionFrames
import Canon.Lemmas.LanglandsStatement.GrassmannianValueFixtures

/-!
# What the local Hecke space remembers of a point of the Grassmannian

A change of the frame moves the loop of a point on the left by the arc group, so it keeps the
position.  Hence the image of a point in the local Hecke space knows its position: for a
connected reductive group two points of different orbits at one rational point of the curve have
different images.  The restriction of a sheaf to the Grassmannian is computed at the images.

## Main results

* `LanglandsTheory.Grassmannian.hasPosition_iff_of_point_eq`: the position is that of the chain;
* `LanglandsTheory.Grassmannian.hasPosition_iff_of_toHeckeSpace_eq`: and so of the image;
* `LanglandsTheory.Grassmannian.exists_toHeckeSpace_ne`: the orbits have different images;
* `LanglandsTheory.Grassmannian.grassmannianParts_point`: the parts lie over the images;
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
open CartesianMonoidalCategory DerivedGeometry InfinityCat ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation
open scoped MonObj

namespace LanglandsTheory.Grassmannian

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

section Frames

open ChainMoves

variable [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ)

/-- A point has every position of a point with its chain and roots. -/
theorem hasPosition_of_point_eq {A B : RootedGrassmannianPoint k H X 0} (h : A.point = B.point)
    (hA : A.HasPosition P l) : B.HasPosition P l := by
  obtain ⟨p, eA, t, ht⟩ := A
  obtain ⟨q, eB, t', ht'⟩ := B
  obtain rfl : p = q := h
  let A : RootedGrassmannianPoint k H X 0 := ⟨p, eA, t, ht⟩
  obtain ⟨hk, s, hs, a, ϖ, v, hϖ, hv, hb⟩ := hasPosition_iff_shape.1 hA
  obtain ⟨g, hg⟩ := (GrassmannianMaps.bijective_frameAct A).2 ⟨t', ht'⟩
  let N := (ChainPoint.startNode A.isHecke).around (Set.univ : Set (Label p.chain.operation))
  have e : lift (A.frame : Disc p.chain N ⟶ _) g ≫ (p.chain.torsor N).act = t' :=
    congrArg Subtype.val hg
  have hb' := isMove_of_eq (C := p.chain) (n := N) e (hb.act_left g) ht'
  rw [discMap_start, ← mul_assoc] at hb'
  refine (hasPosition_iff_shape (A := (⟨p, eB, t', ht'⟩ : RootedGrassmannianPoint k H X 0))).2
    ⟨hk, ?_⟩
  refine ⟨s, hs, g⁻¹ * a, ϖ, v, hϖ, hv, ?_⟩
  rw [MonObj.comp_mul, GrpObj.comp_inv]
  exact hb'

/-- **The position of a point is that of its chain with roots**, whatever the frame. -/
theorem hasPosition_iff_of_point_eq {A B : RootedGrassmannianPoint k H X 0}
    (h : A.point = B.point) :
    A.HasPosition P l ↔ B.HasPosition P l :=
  ⟨hasPosition_of_point_eq P l h, hasPosition_of_point_eq P l h.symm⟩

/-- **The image in the local Hecke space knows the position.** -/
theorem hasPosition_iff_of_toHeckeSpace_eq
    (v w : (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)).points _⦋0⦌)
    (h : (RootedGrassmannianPoint.toHeckeSpace k H X 0).app _ v =
      (RootedGrassmannianPoint.toHeckeSpace k H X 0).app _ w) :
    (v.1.1.obj 0).obj.HasPosition P l ↔ (w.1.1.obj 0).obj.HasPosition P l :=
  hasPosition_iff_of_point_eq P l
    (congrArg (fun z : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 0 => z.obj 0)
      ((GrassmannianMaps.toHeckeSpace_app_eq_iff v w).1 h).2)

end Frames

section Parts

variable [CharZero k] {n : ℕ}

omit [CharZero k] in
/-- **The parts of the Grassmannian lie over its image in the local Hecke space.** -/
theorem grassmannianParts_point :
    grassmannianParts k H X n ≫ pullback.snd _ _ ≫ pullback.fst _ _ =
      (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n))).ι ≫ fst _ _ ≫
        RootedGrassmannianPoint.toHeckeSpace k H X n := by
  rw [grassmannianParts, pullback.lift_snd_assoc, pullback.lift_fst]

end Parts

section Separation

open HopfAlgebra GrassmannianValueFixtures

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **Different orbits have different images**: for two dominant cocharacters some rational
points of their orbits at `x`, over one algebra, go to different points of the local Hecke
space. -/
theorem exists_toHeckeSpace_ne (P : BorelTorus k H Λ) (hH : IsReductive k H)
    (x : testScheme (CommAlgCat.of k k) ⟶ X) {l m : Λ →+ ℤ} (hl : P.IsDominant l)
    (hm : P.IsDominant m) (hne : l ≠ m) :
    ∃ v w : (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)).points _⦋0⦌,
      RootedGrassmannianPoint.IsAt x (v.1.1.obj 0) ∧ RootedGrassmannianPoint.IsAt x (w.1.1.obj 0) ∧
        (v.1.1.obj 0).obj.HasPosition P l ∧ (w.1.1.obj 0).obj.HasPosition P m ∧
        v.1.2 = w.1.2 ∧ (RootedGrassmannianPoint.toHeckeSpace k H X 0).app _ v ≠
          (RootedGrassmannianPoint.toHeckeSpace k H X 0).app _ w := by
  obtain ⟨a, ha⟩ := exists_mem_orbitPoints hH P x hl
  obtain ⟨b, hb⟩ := exists_mem_orbitPoints hH P x hm
  have ha' := mem_pointsOver_orbitPoints.1 ha
  have hb' := mem_pointsOver_orbitPoints.1 hb
  obtain ⟨v, hv, ⟨i⟩⟩ := exists_point_over _ a.obj (nonempty_iso_of_mem_pointsOver ha)
  obtain ⟨w, hw, ⟨j⟩⟩ := exists_point_over _ b.obj (nonempty_iso_of_mem_pointsOver hb)
  have hal : (v.1.1.1.1.obj 0).obj.HasPosition P l :=
    hasPosition_of_hom P l i.inv.hom ((nonempty_iso_of_mem_pointsOver ha).elim fun e =>
      ⟨(grassmannianGerbe k H X 0).p.mapIso i ≪≫ e⟩) ha'.2
  have hbm : (w.1.1.1.1.obj 0).obj.HasPosition P m :=
    hasPosition_of_hom P m j.inv.hom ((nonempty_iso_of_mem_pointsOver hb).elim fun e =>
      ⟨(grassmannianGerbe k H X 0).p.mapIso j ≪≫ e⟩) hb'.2
  refine ⟨v.1.1, w.1.1, a.property.of_hom i.inv, b.property.of_hom j.inv, hal, hbm, ?_,
    fun h => hne ?_⟩
  · exact (show v.1.1.1.2 = (toAnimated k).app _ v.1.2 from v.2).trans
      ((congrArg ((toAnimated k).app _) (show v.1.2 = w.1.2 from hv.trans hw.symm)).trans
        (show w.1.1.1.2 = (toAnimated k).app _ w.1.2 from w.2).symm)
  · exact eq_of_mem_orbitPoints P hH
      (show (⟨v.1.1.1.1.obj 0, a.property.of_hom i.inv⟩ : (grassmannianGerbeAt (H := H) x).obj) ∈
        pointsOver x (orbitPoints P x l) from mem_pointsOver_orbitPoints.2 ⟨hl, hal⟩)
      (mem_pointsOver_orbitPoints.2
        ⟨hm, (hasPosition_iff_of_toHeckeSpace_eq P m v.1.1 w.1.1 h).2 hbm⟩)

end Separation

end LanglandsTheory.Grassmannian

end
