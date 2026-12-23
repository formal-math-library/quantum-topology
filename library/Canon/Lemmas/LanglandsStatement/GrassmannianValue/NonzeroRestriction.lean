import Canon.Lemmas.DerivedGeometry.SingularSupport.SupportedRetract
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.LanglandsTheory.Grassmannian.HeckeImage
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.HalfTwisted
import Canon.Lemmas.LanglandsStatement.TrivialGroupGrassmannian
import Canon.Lemmas.SatakeTheory.HeckeColourSheaf

/-!
# A half-twisted sheaf on the Grassmannian that is not zero

For the trivial group there is a half-twisted sheaf on the local Hecke spaces whose restriction to
the Grassmannian of `n + 1` points is free of rank one at the points with free roots.

## Main definitions and results

* `SatakeTheory.AreEquivalentModules.homologyVanishes`: what is equivalent to zero vanishes.
* `LanglandsStatement.IsFreeAtRoots N l`: the crystal `N` is free there.
* `LanglandsStatement.exists_halfTwisted_restriction`: the sheaf, from one on the gerbe of roots.
* `LanglandsStatement.exists_isHalfTwisted_restriction_ne_zero`: its restriction is not zero.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory SSet
open CartesianMonoidalCategory DerivedGeometry InfinityCat ClassicalLanglands LanglandsTheory

noncomputable section

/-- A module equivalent to one without homology has none. -/
theorem SatakeTheory.AreEquivalentModules.homologyVanishes {k : Type u} [Field k] [CharZero k]
    {m n : (moduleFamily k) _⦋0⦌} (h : AreEquivalentModules m n)
    (hm : (moduleFamilyToNFin k).app _ m = NFin.pt.{u + 1} 1)
    (hv : ∀ i a, ((tupleOf m).obj a).toDGModule.HomologyVanishes i) (i a) :
    ((tupleOf n).obj a).toDGModule.HomologyVanishes i := by
  obtain ⟨e, he, hp, rfl, rfl⟩ := h
  let v : (singleModules k : SSet.{u + 1}) _⦋1⦌ := ⟨e, (mem_ofSimplex_vertex_iff _ _).2
    ((congrArg Prod.snd hp).trans (congrArg ((NFin.{u + 1}).σ 0) hm))⟩
  obtain ⟨P, Q, f, hf⟩ := SemifreePair.exists_edge_eq v
  obtain rfl : SemifreePair.edge f = e := hf
  suffices h : Q.module.toDGModule.HomologyVanishes i from h
  intro y hy
  obtain ⟨x, hx, hxy⟩ := ((SemifreePair.isCoCartesianEdge_edge_proj_iff f).1 he i).1 y hy
  rw [← sub_sub_cancel ((DGModule.baseChangeLift f.algHom f.map).toLinearMap x) y]
  exact sub_mem (DGModule.map_mem_boundaries (DGModule.baseChangeLift f.algHom f.map)
    (SemifreeModule.mem_boundaries_baseChange f.algHom P.module
      (fun n x hx => hv n (0 : Fin 1) hx) hx)) hxy

namespace LanglandsStatement

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

attribute [local instance] TrivialGroupChain.subsingleton_sectionsOn

/-- A crystal on the Grassmannian of the trivial group is free on one generator of degree `l` at the
points with free roots. -/
def IsFreeAtRoots [CharZero k] {n : ℕ}
    (N : (Prestack.QCoh (ClassicalPrestack.deRham (grassmannianGerbe k k X n)) :
      SSet.{u + 1}) _⦋0⦌) (l : ℤ) : Prop :=
  ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k k X n)) :
      SSet.{u + 1}) _⦋0⦌) (P : ChainPoint.{u, u + 1} X (hopfGroup k k)),
    (Prestack.dgPoints.algebra _).app _ y = algebraVertex R →
      (deRhamPointObject _ y).obj.point = TrivialGroupChain.rootedOf P →
        SatakeTheory.AreEquivalentModules ((Prestack.sectionMap _ N).app _ y)
          (SatakeTheory.freeLineModule R l).1.1

/-- For the trivial group some half-twisted sheaf on the gerbe of roots gives a crystal on the
Grassmannian that is free on one generator of degree `l` at the points with free roots. -/
theorem exists_halfTwisted_restriction [CharZero k] (X : Over (Spec (CommRingCat.of k)))
    [IsProper X.hom] (n : ℕ) (l : ℤ) : ∃ F ∈ (halfTwisted (baseLine k)).obj (op ⦋0⦌),
      IsFreeAtRoots (grassmannianRestriction (heckeSheaf X n F) rfl) l := by
  obtain ⟨F, hF, hfree⟩ := SatakeTheory.exists_halfTwisted_heckeSheaf X n l
  refine ⟨F, hF, fun R y P hy hP => ?_⟩
  have h := hfree R ((grassmannianParts k k X n).app _ y) P (by
      rw [← NatTrans.comp_app_apply, grassmannianParts, pullback.lift_snd_assoc, pullback.lift_snd]
      exact hy) (by
      rw [← NatTrans.comp_app_apply, reassoc_of% Grassmannian.grassmannianParts_point,
        RootedGrassmannianPoint.toHeckeSpace_toChains]
      exact ComposableArrows.ext₀ hP)
  convert h using 1
  exact congrArg (fun f => f.app _ y)
      ((homVertexEquiv _ _).symm_apply_apply (grassmannianParts k k X n ≫ (heckeSheaf X n F).2.1))

/-- For the trivial group some half-twisted sheaf restricts to a crystal on the Grassmannian that is
free on one generator of degree `l` at the points with free roots. -/
theorem exists_isHalfTwisted_restriction [CharZero k] (X : Over (Spec (CommRingCat.of k)))
    [IsProper X.hom] (n : ℕ) (l : ℤ) : ∃ (M : (localHeckeSheaves k k X) _⦋0⦌)
      (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))),
      IsHalfTwisted M ∧ IsFreeAtRoots (grassmannianRestriction M hM) l :=
  let ⟨F, hF, h⟩ := exists_halfTwisted_restriction X n l
  ⟨heckeSheaf X n F, rfl, isHalfTwisted_heckeSheaf n hF, h⟩

/-- **A half-twisted sheaf whose restriction to the Grassmannian is not zero**, for the trivial
group and a curve with rational points. -/
theorem exists_isHalfTwisted_restriction_ne_zero [CharZero k] {n : ℕ}
    (x : Fin (n + 1) → (testScheme (CommAlgCat.of k k) ⟶ X)) :
    ∃ (M : (localHeckeSheaves k k X) _⦋0⦌)
      (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))),
      IsHalfTwisted M ∧ ∃ y i, ¬ ValueVanishes _ (grassmannianRestriction M hM) y i := by
  obtain ⟨M, hM, ht, hfree⟩ := exists_isHalfTwisted_restriction X n 0
  let R := algebraVertex (groundSemifreeObj k)
  let A := (toAnimated k).app (op ⦋0⦌) R
  let C := ((animatedAlgebras.reducedPiZero k).app _ A : ComposableArrows _ 0).left
  let p : Fin (n + 1) → (testScheme C ⟶ X) := fun i =>
    testHom (CommAlgCat.ofHom (Algebra.ofId k C)) ≫ x i
  let b : (grassmannianGerbe k k X n).obj := ⟨TrivialGroupChain.grassmannianPoint p,
    TrivialGroupChain.hasBaseChanges_grassmannianPoint p⟩
  let y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k k X n)) :
    SSet.{u + 1}) _⦋0⦌ := ⟨(⟨(ComposableArrows.mk₀ b, A), ComposableArrows.ext₀ rfl⟩, R), rfl⟩
  refine ⟨M, hM, ht, y, ?_⟩
  by_contra! hv
  have : Nontrivial (groundAlgebra k).zeroHomology := ⟨1, 0, fun h₁ => by
    obtain ⟨y, -, hy⟩ := (Ideal.Quotient.eq_zero_iff_mem.1 h₁ :
      (1 : CommDGAlgCat.zeroCycles (groundAlgebra k)) ∈ (groundAlgebra k).zeroBoundaries)
    exact one_ne_zero (α := k) hy.symm⟩
  refine not_unit_homologyVanishes (groundAlgebra k) ((hfree _ y _ rfl rfl).homologyVanishes
    (congrArg (fun f => (f.app _ y).2) (Prestack.sectionMap_proj _)) (fun i a => ?_) 0 (0 : Fin 1))
  have h' := hv i
  unfold ValueVanishes at h'
  rw [Prestack.sectionValue_eq_underlyingEvaluation] at h'
  revert a
  rw [Prestack.tupleOf_sectionMap]
  exact h'

end LanglandsStatement

end
