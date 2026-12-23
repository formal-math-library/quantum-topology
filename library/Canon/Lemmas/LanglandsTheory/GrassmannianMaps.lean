import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.Fibre
import Canon.Lemmas.SSet.ArrowVertex

/-!
# The Grassmannian over the local Hecke space, and its fibres over the curve

The map of the Grassmannian to the local Hecke space forgets exactly the frame: points with one
image differ by the frame alone, and the frames of one chain form a torsor under the group of
points of `G` on the disc, the arc group.  So restriction to the Grassmannian gives one module at
all frames of a chain.  A rational point of the Grassmannian of one point lies in exactly one
fibre over the rational points of the curve.

## Main results

* `LanglandsTheory.GrassmannianMaps.toHeckeSpace_app_eq_iff`: what the map forgets;
* `LanglandsTheory.GrassmannianMaps.bijective_frameAct`: the frames form an arc group torsor;
* `LanglandsTheory.GrassmannianMaps.grassmannianRestriction_value_eq`: invariance of the values;
* `LanglandsTheory.GrassmannianMaps.fibreRestriction_value`: the values on a fibre;
* `LanglandsTheory.GrassmannianMaps.existsUnique_isAt`: the fibres partition the rational points.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
open CartesianMonoidalCategory SSet DerivedGeometry InfinityCat ClassicalLanglands
open LanglandsStatement FactorisationOperation

noncomputable section

namespace LanglandsTheory.GrassmannianMaps

/-- Two sections of a torsor differ by exactly one point of the group. -/
theorem existsUnique_act_eq {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y : Over B}
    (P : SchemeTorsor G Y) {T : Over B} {s t : T ⟶ P.tot} (h : t ≫ P.proj = s ≫ P.proj) :
    ∃! a : T ⟶ G, lift s a ≫ P.act = t := by
  refine ⟨P.isPullback.lift t s h ≫ snd _ _, ?_, fun a ha => ?_⟩
  · dsimp only
    rw [show lift s (P.isPullback.lift t s h ≫ snd _ _) = P.isPullback.lift t s h from
      CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst, P.isPullback.lift_snd])
        (by rw [lift_snd])]
    exact P.isPullback.lift_fst t s h
  · rw [show P.isPullback.lift t s h = lift s a from P.isPullback.hom_ext
      (by rw [P.isPullback.lift_fst, ha]) (by rw [P.isPullback.lift_snd, lift_fst]), lift_snd]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ}

/-- **The map to the local Hecke space forgets exactly the frame**: two points have one image
exactly when they have one algebra and one chain with roots. -/
theorem toHeckeSpace_app_eq_iff
    (v w : (ClassicalPrestack.deRham (grassmannianGerbe k H X n)).points _⦋0⦌) :
    (RootedGrassmannianPoint.toHeckeSpace k H X n).app _ v =
        (RootedGrassmannianPoint.toHeckeSpace k H X n).app _ w ↔
      v.1.2 = w.1.2 ∧ (nerveMap (RootedGrassmannianPoint.toRooted k H X n)).app _ v.1.1 =
        (nerveMap (RootedGrassmannianPoint.toRooted k H X n)).app _ w.1.1 := by
  have h₁ : ∀ z, (pullback.fst reducedChains (nerveMap (RootedChainPoint.toBase k H X))).app
      (op ⦋0⦌) ((RootedGrassmannianPoint.toHeckeSpace k H X n).app (op ⦋0⦌) z) =
        (ComposableArrows.mk₀ (identity (heckeColour n)), z.1.2) := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _
      (RootedGrassmannianPoint.toHeckeSpace_fac k H X n)) (op ⦋0⦌)) z
  have h₂ : ∀ z, (pullback.snd reducedChains (nerveMap (RootedChainPoint.toBase k H X))).app
      (op ⦋0⦌) ((RootedGrassmannianPoint.toHeckeSpace k H X n).app (op ⦋0⦌) z) =
        (nerveMap (RootedGrassmannianPoint.toRooted k H X n)).app (op ⦋0⦌) z.1.1 := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _
      (RootedGrassmannianPoint.toHeckeSpace_fac k H X n)) (op ⦋0⦌)) z
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · have h' := ((h₁ v).symm.trans (congrArg _ h)).trans (h₁ w)
    exact (Prod.ext_iff.1 h').2
  · exact ((h₂ v).symm.trans (congrArg _ h)).trans (h₂ w)
  · exact ArrowVertex.pullback_vertex_ext
      ((h₁ v).trans ((congrArg (Prod.mk _) h.1).trans (h₁ w).symm))
      ((h₂ v).trans (h.2.trans (h₂ w).symm))

/-- Moving the frame of a point by a point of the group on the disc. -/
def frameAct (A : RootedGrassmannianPoint k H X n)
    (a : testScheme (PuncturedDiscData.functionsFunctor.obj (A.point.chain.discOn Set.univ)) ⟶
      hopfGroup k H) :
    {t : testScheme (PuncturedDiscData.functionsFunctor.obj (A.point.chain.discOn Set.univ)) ⟶
      (A.point.chain.torsor ((ChainPoint.startNode A.isHecke).around Set.univ)).tot //
        t ≫ (A.point.chain.torsor ((ChainPoint.startNode A.isHecke).around Set.univ)).proj = 𝟙 _} :=
  ⟨lift A.frame a ≫ (A.point.chain.torsor _).act, by
    rw [Category.assoc, SchemeTorsor.act, SchemeTorsor.act_proj, lift_fst_assoc]
    exact A.frame_proj⟩

/-- **The frames of one chain are a torsor under the arc group.** -/
theorem bijective_frameAct (A : RootedGrassmannianPoint k H X n) :
    Function.Bijective (frameAct A) := by
  refine ⟨fun a b hab => ?_, fun t => ?_⟩
  · exact (existsUnique_act_eq _ ((frameAct A b).2.trans A.frame_proj.symm)).unique
      (congrArg Subtype.val hab) rfl
  · obtain ⟨a, ha, -⟩ := existsUnique_act_eq _ (s := A.frame) (t := t.1)
      (t.2.trans A.frame_proj.symm)
    exact ⟨a, Subtype.ext ha⟩

section Restriction

variable [CharZero k]

/-- **Arc invariance of the restriction**: at dg points over one dg algebra with one chain with
roots, whatever the frames, the modules of a restricted sheaf are equal. -/
theorem grassmannianRestriction_value_eq (M : (localHeckeSheaves k H X) _⦋0⦌)
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n)))
    {y z : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
      SSet.{u + 1}) _⦋0⦌}
    (hA : y.1.2 = z.1.2)
    (hc : (RootedGrassmannianPoint.toHeckeSpace k H X n).app _ y.1.1 =
      (RootedGrassmannianPoint.toHeckeSpace k H X n).app _ z.1.1) :
    ((homVertexEquiv _ _).symm (grassmannianRestriction M hM).1.1.1).app _ y =
      ((homVertexEquiv _ _).symm (grassmannianRestriction M hM).1.1.1).app _ z := by
  obtain ⟨σ, s, hs⟩ := M
  obtain rfl : σ = _ := hM
  change ((homVertexEquiv _ _).symm (homVertexEquiv _ _ (grassmannianParts k H X n ≫ s))).app _ y =
    ((homVertexEquiv _ _).symm (homVertexEquiv _ _ (grassmannianParts k H X n ≫ s))).app _ z
  rw [Equiv.symm_apply_apply, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  refine congrArg (s.app (op ⦋0⦌)) (ArrowVertex.pullback_vertex_ext ?_ ?_)
  · rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, grassmannianParts, pullback.lift_fst]
    rfl
  · rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, grassmannianParts, pullback.lift_snd]
    refine ArrowVertex.pullback_vertex_ext ?_ ?_ <;>
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply]
    · rw [pullback.lift_fst]
      exact hc
    · rw [pullback.lift_snd]
      exact hA

/-- **The values on a fibre** are those on the Grassmannian at the included point. -/
theorem fibreRestriction_value (M : (localHeckeSheaves k H X) _⦋0⦌)
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    (homVertexEquiv _ _).symm (fibreRestriction M hM x).1.1.1 =
      Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (k := k)
          (grassmannianGerbeAt.inclusion (H := H) x)) ≫
        (homVertexEquiv _ _).symm (grassmannianRestriction M hM).1.1.1 := by
  let f := ClassicalPrestack.deRhamMap (k := k) (grassmannianGerbeAt.inclusion (H := H) x)
  have hι : Prestack.pullback f ≫ (Prestack.QCohTensor _).ι =
      (Prestack.QCohTensor _).ι ≫
        (MonoidalClosed.pre (Prestack.dgPointsMap f)).app (moduleFamily k) ▷ NFin.{u + 1} := rfl
  exact (congrArg (fun z => (homVertexEquiv _ _).symm z.1) (ConcreteCategory.congr_hom
    (NatTrans.congr_app hι (op ⦋0⦌)) (grassmannianRestriction M hM).1)).trans
      (homVertexEquiv_symm_pre_app (Prestack.dgPointsMap f) _)

end Restriction

/-- **The fibres partition the rational points**: a point of the Grassmannian of one point over
`k` lies in exactly one fibre. -/
theorem existsUnique_isAt (A : (grassmannianGerbe k H X 0).obj)
    (e : A.obj.point.chain.algebra ≅ CommAlgCat.of k k) :
    ∃! x : testScheme (CommAlgCat.of k k) ⟶ X, RootedGrassmannianPoint.IsAt x A := by
  have hsize : (colour A.obj.point.chain.operation).size = 0 := by
    rw [A.obj.operation_eq]
    rfl
  have hsub : Subsingleton (Label A.obj.point.chain.operation) :=
    ⟨fun i j => Fin.ext (by have := i.2; have := j.2; omega)⟩
  let i₀ : Label A.obj.point.chain.operation := ⟨0, by omega⟩
  let η := CommAlgCat.ofHom (Algebra.ofId k A.obj.point.chain.algebra)
  have h₁ : e.hom ≫ η = 𝟙 _ := by
    rw [show η = e.inv from CommAlgCat.hom_ext (Subsingleton.elim _ _), e.hom_inv_id]
  have h₂ : η ≫ e.hom = 𝟙 _ := CommAlgCat.hom_ext (Subsingleton.elim _ _)
  refine ⟨testHom e.hom ≫ A.obj.point.chain.points i₀, fun i => ?_, fun x hx => ?_⟩
  · obtain rfl := hsub.elim i i₀
    rw [← Category.assoc, ← PuncturedDiscData.testHom_comp, h₁, PuncturedDiscData.testHom_id]
    exact (Category.id_comp _).symm
  · rw [hx i₀, ← Category.assoc, ← PuncturedDiscData.testHom_comp, h₂,
      PuncturedDiscData.testHom_id]
    exact (Category.id_comp _).symm

end LanglandsTheory.GrassmannianMaps

end
