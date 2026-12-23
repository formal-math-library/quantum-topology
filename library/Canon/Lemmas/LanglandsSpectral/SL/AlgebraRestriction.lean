import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.CartesianFunctorEdge
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.LanglandsSpectral.SL.AlgebraFamilyFibration
import Canon.Lemmas.LanglandsSpectral.SL.CartesianFunctorLift
import Canon.Lemmas.LanglandsSpectral.SL.CoreflectionInert

/-!
# Restricting algebras to the ground ring

Restriction of scalars to the ground ring of an algebra is taken position by position; it is an
algebra, and its edge to the algebra is Cartesian over semifree algebras.

## Main results

* `LanglandsSpectral.isCartesianEdge_algebraFamily`: pointwise Cartesian edges are Cartesian.
* `LanglandsSpectral.exists_cartesianEdge_algebraFamily`: the restriction to the ground ring.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat
open SSet.Truncated (HomotopyCategory)
open MonoidalClosed (curry uncurry)

noncomputable section

namespace LanglandsSpectral

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- An edge of the family with Cartesian values is Cartesian. -/
theorem isCartesianEdge_algebraFamily (e : (algebraFamily k : SSet.{u + 1}) _⦋1⦌)
    (he : ∀ l : NFin.{u + 1} _⦋0⦌, SSet.IsCartesianEdge (moduleFamilyProj k)
      (((ihom.ev NFin.{u + 1}).app (moduleFamily k)).app _
        (NFin.{u + 1}.σ 0 l, (algebraFamilyFunctor k).app _ e))) :
    SSet.IsCartesianEdge (algebraFamilyProj k) e := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensorObj _ _
  have := innerFibration_moduleFamilyProj k
  have hg := (isCartesianEdge_iff_isCoCartesianEdge_op _).2 (isCoCartesianEdge_op_ihom_map
    (L := NFin.{u + 1}) (SSet.JoyalHorn.innerFibration_op (F := moduleFamilyProj k))
    ((algebraFamilyFunctor k).app _ e)
    fun l => (isCartesianEdge_iff_isCoCartesianEdge_op _).1 (he l))
  intro n σ₀ τ hσ₀ sq
  obtain ⟨⟨σ⟩⟩ := (hg n (σ₀ ≫ algebraFamilyFunctor k) (τ ≫ constantBase k)
    (by rw [NatTrans.comp_app_apply, hσ₀])
    ⟨by rw [Category.assoc, algebraFamilyFunctor_comp, ← Category.assoc, sq.w, Category.assoc]⟩)
  obtain ⟨l, hl, hlτ⟩ := exists_lift_algebraFamily k (j := Λ[n + 2, Fin.last (n + 2)].ι)
    (fun b => ⟨⟨b, by rw [SSet.horn_obj_zero]; trivial⟩, rfl⟩) σ₀ τ sq.w σ.l σ.fac_left
    σ.fac_right
  exact CommSq.HasLift.mk' ⟨l, hl, hlτ⟩

/-- A restriction of an algebra to the ground ring, position by position, is an algebra. -/
theorem mem_inertFamilies_of_cartesian (g : ((ihom NFin.{u + 1}).obj (moduleFamily k)) _⦋1⦌)
    {A : (DGAlgebra k) _⦋0⦌} {f₀ : (DGAlgebra k) _⦋1⦌}
    (hf₁ : (DGAlgebra k).δ 1 f₀ = algebraVertex (groundSemifree k))
    (hf₀ : (DGAlgebra k).δ 0 f₀ = A)
    (hg : ∀ l, SSet.IsCartesianEdge (moduleFamilyProj k)
      (((ihom.ev NFin.{u + 1}).app (moduleFamily k)).app _ (NFin.{u + 1}.σ 0 l, g)))
    (hgp : ((ihom NFin.{u + 1}).map (moduleFamilyProj k)).app _ g = (constantBase k).app _ f₀)
    (h : ((ihom NFin.{u + 1}).obj (moduleFamily k)).δ 0 g ∈ inertFamilies k) :
    ((ihom NFin.{u + 1}).obj (moduleFamily k)).δ 1 g ∈ inertFamilies k := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  have := quasicategory_moduleFamily (k := k)
  have : InnerFibration (lift (moduleFamilyToAlgebra k) (moduleFamilyToNFin k)) :=
    innerFibration_moduleFamilyProj k
  have : Quasicategory (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}) :=
    Prestack.quasicategory_mod _
  have : Quasicategory (fibre (moduleFamilyToAlgebra k) (algebraVertex (groundSemifree k)) :
      SSet.{u + 1}) := Prestack.quasicategory_mod _
  let ι := (Mod (algebraVertex (groundSemifree k))).ι
  let N := NFin.{u + 1}
  let F : N ⊗ Δ[1] ⟶ moduleFamily k := uncurry (SSet.yonedaEquiv.symm g)
  -- the homotopy of the edge
  have hFp : F ≫ moduleFamilyProj k = lift (snd _ _ ≫ SSet.yonedaEquiv.symm f₀) (fst _ _) := by
    dsimp only [F]
    rw [← MonoidalClosed.uncurry_natural_right, SSet.yonedaEquiv_symm_comp, hgp,
      ← SSet.yonedaEquiv_symm_comp, constantBase, ← MonoidalClosed.curry_natural_left,
      MonoidalClosed.uncurry_curry]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, braiding_hom_fst, whiskerLeft_snd, lift_fst]
    · rw [Category.assoc, braiding_hom_snd, whiskerLeft_fst, lift_snd]
  have hFA : F ≫ moduleFamilyToAlgebra k = snd _ _ ≫ SSet.yonedaEquiv.symm f₀ := by
    rw [show moduleFamilyToAlgebra k = moduleFamilyProj k ≫ fst _ _ from (lift_fst _ _).symm,
      ← Category.assoc, hFp]
    exact lift_fst _ _
  have hFN : F ≫ moduleFamilyToNFin k = fst _ _ := by
    have := congrArg (· ≫ snd _ _) hFp
    simpa [moduleFamilyProj] using this
  have hend : ∀ i : Fin 2, lift (𝟙 N) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ F =
      (homVertexEquiv _ _).symm (((ihom N).obj (moduleFamily k)).δ i.rev g) := fun i => by
    have h := homVertexEquiv_symm_app_eq_lift_comp_uncurry (SSet.yonedaEquiv.symm g)
      (stdSimplex.obj₀Equiv.symm i)
    rw [← overObjects.yonedaEquiv_symm_app_rev g i.rev, Fin.rev_rev]
    exact h.symm
  have hrange : Subcomplex.range (ι₀ ≫ F) ≤ Mod (algebraVertex (groundSemifree k)) :=
    range_le_fibre _ _ _ (by
      rw [Category.assoc, hFA, ← Category.assoc, ι₀_snd, const_comp]
      exact congrArg SSet.const ((overObjects.yonedaEquiv_symm_app_rev f₀ 1).trans hf₁))
  let B' : N ⟶ (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}) :=
    Subcomplex.lift _ hrange
  have hB' : B' ≫ ι = ι₀ ≫ F := Subcomplex.lift_ι _ _
  let B := ι₁ ≫ F
  obtain ⟨G, H, hH₀, hH₁, hHq, hH⟩ := exists_moduleCoreflection k
  have hfinal : ∀ {X : (moduleFamily k) _⦋0⦌}
      {v : (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}) _⦋0⦌}
      (ε : Edge (ι.app _ v) X), SSet.IsCartesianEdge (moduleFamilyProj k) ε.edge →
      IsInvertibleEdge (ε.map (moduleFamilyToNFin k)) → IsHoFinal ι ε := fun ε hc hi =>
    overObjects.bijective_map_comp_of_isStronglyFinal (isStronglyFinal_pointOfEdge_fibre
      (p := moduleFamilyToAlgebra k) (isStronglyInitial_groundSemifree k) ε hc hi)
  let η (z : N _⦋0⦌) : Edge (ι.app _ (B'.app _ z)) (B.app _ z) :=
    MapEdge.component F hB'.symm (rfl : ι₁ ≫ F = B) z
  have hη : ∀ z, IsHoFinal ι (η z) := fun z => by
    refine hfinal _ ?_ ((isInvertibleEdge_iff_edge _).2
      ⟨(Edge.InvStruct.invStructId z).ofEq ?_⟩)
    · have e : (η z).edge = ((ihom.ev N).app (moduleFamily k)).app _ (N.σ 0 z, g) := by
        refine Eq.trans ?_ ((congrArg (fun w => ((ihom.ev N).app (moduleFamily k)).app _
          (N.σ 0 z, w)) (Equiv.apply_symm_apply SSet.yonedaEquiv g)))
        rw [← ev_app_component]
        refine congrArg SSet.yonedaEquiv ?_
        dsimp only [F]
        rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]
      rw [e]
      exact hg z
    · show _ = (moduleFamilyToNFin k).app _ (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ F))
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hFN, lift_fst]
      exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => N.map r.op z) (Subsingleton.elim _ _)
  let tr (z : (moduleFamily k) _⦋0⦌) : Edge (ι.app _ (G.app _ z)) z :=
    MapEdge.component H hH₀ hH₁ z
  have htr : ∀ z, IsHoFinal ι (tr z) := fun z => by
    refine hfinal _ (hH z).1 ((isInvertibleEdge_iff_edge _).2
      ⟨(Edge.InvStruct.invStructId ((moduleFamilyToNFin k).app _ z)).ofEq ?_⟩)
    show _ = (moduleFamilyToNFin k).app _ (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ H))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hHq, component_fst_comp]
    rfl
  have hval : ∀ (i : Fin 2) (e : N _⦋1⦌),
      (lift (𝟙 N) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ F).app _ e =
        ((homVertexEquiv _ _).symm (((ihom N).obj (moduleFamily k)).δ i.rev g)).app _ e :=
    fun i e => congrArg (fun φ : N ⟶ moduleFamily k => φ.app _ e) (hend i)
  intro e he
  -- the end
  have hBe : IsCoCartesianEdge (moduleFamilyProj k) (B.app _ e) :=
    (congrArg (IsCoCartesianEdge _) (hval 1 e)).mpr (h e he)
  have hBN : (moduleFamilyToNFin k).app _ (B.app _ e) = e := by
    show (B ≫ moduleFamilyToNFin k).app _ e = e
    rw [show B ≫ moduleFamilyToNFin k = 𝟙 _ by rw [Category.assoc, hFN, ι₁_fst]]
    rfl
  have hBA : (moduleFamilyToAlgebra k).app _ (B.app _ e) = (DGAlgebra k).σ 0 A := by
    show (B ≫ moduleFamilyToAlgebra k).app _ e = _
    rw [show B ≫ moduleFamilyToAlgebra k = SSet.const A by
      rw [Category.assoc, hFA, ← Category.assoc, ι₁_snd, const_comp]
      exact congrArg SSet.const ((overObjects.yonedaEquiv_symm_app_rev f₀ 0).trans hf₀)]
    exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (DGAlgebra k).map r.op A) (Subsingleton.elim _ _)
  have hGB : IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k))) (G.app _ (B.app _ e)) :=
    isCoCartesianEdge_coreflection hH₀ hH₁ hHq (fun x => (hH x).1)
      (B.app _ e) hBe hBA (by rw [hBN]; exact he)
  -- the two squares
  let de : Edge (N.δ 1 e) (N.δ 0 e) := Edge.mk' e
  have hmod := (isSymmetricMonoidal_modProj (groundSemifree k)).isCoCartesianFibration
  have hBe' : IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k))) (de.map B').edge :=
    isCoCartesianEdge_of_final_squares ι (D := FinPtd.{u + 1}) hmod.1 (htr _) (htr _) (hη _) (hη _)
      ((de.map B).map G) (de.map B') (de.map B)
      (homMk_component_square H hH₀ hH₁ (de.map B)).symm
      (homMk_component_square F hB'.symm (rfl : ι₁ ≫ F = B) de).symm hGB
  refine (congrArg (IsCoCartesianEdge _) (Eq.trans ?_ (hval 0 e))).mp
    ((Straightening.isCoCartesianEdge_app_iff_of_isPullback
      (isCoCartesianFibration_moduleFamilyProj k)
      (Prestack.isPullback_mod (algebraVertex (groundSemifree k))) _).2 hBe')
  exact congrArg (fun φ : N ⟶ moduleFamily k => φ.app _ e) hB'

/-- Every algebra receives a Cartesian edge from an algebra over the ground ring, a
quasi-isomorphism on underlying modules. -/
theorem exists_cartesianEdge_algebraFamily (B : (algebraFamily k : SSet.{u + 1}) _⦋0⦌) :
    ∃ e : (algebraFamily k : SSet.{u + 1}) _⦋1⦌, (algebraFamily k : SSet.{u + 1}).δ 0 e = B ∧
      (algebraFamilyProj k).app _ ((algebraFamily k : SSet.{u + 1}).δ 1 e) =
        algebraVertex (groundSemifree k) ∧
      SSet.IsCartesianEdge (algebraFamilyProj k) e ∧
      IsQuasiIsoEdge ((algebraFamilyForget k).app _ e) := by
  have : InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  let N := NFin.{u + 1}
  obtain ⟨R', hR'⟩ := exists_algebraVertex_eq ((algebraFamilyProj k).app _ B)
  let f₀ := (algebraEdge (R := groundSemifree k) (fromGround R'.1)).edge
  have hf₀ : (DGAlgebra k).δ 0 f₀ = algebraVertex R' :=
    (algebraEdge (R := groundSemifree k) (fromGround R'.1)).tgt_eq
  let x := (algebraFamilyFunctor k).app _ B
  have hx : ((ihom N).map (moduleFamilyProj k)).app _ x =
      (constantBase k).app _ (algebraVertex R') := by
    rw [hR', ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, algebraFamilyFunctor_comp]
  have hev : ∀ {n : ℕ} (l : N _⦋n⦌) (a : (DGAlgebra k) _⦋n⦌),
      ((ihom.ev N).app (DGAlgebra k ⊗ N)).app _ (l, (constantBase k).app _ a) = (a, l) :=
    fun l a => congrArg (fun φ : N ⊗ DGAlgebra k ⟶ DGAlgebra k ⊗ N => φ.app _ (l, a))
      (MonoidalClosed.whiskerLeft_curry_ihom_ev_app (g := (β_ N (DGAlgebra k)).hom))
  obtain ⟨g, hg₀, hgp, hgc⟩ := exists_cartesian_ihom_lift (p := moduleFamilyProj k)
    (fun e => IsQuasiIsoEdge e) (x := x) (f := (constantBase k).app _ f₀)
    (by rw [← δ_naturality_apply, hf₀, hx]) fun l => by
      let z := ((ihom.ev N).app (moduleFamily k)).app _ (l, x)
      have hz : (moduleFamilyProj k).app _ z = (algebraVertex R', l) := by
        refine Eq.trans ?_ (hev l (algebraVertex R'))
        rw [← hx]
        exact congrArg (fun φ : N ⊗ (ihom N).obj (moduleFamily k) ⟶ DGAlgebra k ⊗ N =>
          φ.app _ (l, x)) (ihom.ev_naturality N (moduleFamilyProj k)).symm
      let Y := tupleOf z
      have hY : tupleVertex Y = z :=
        (CoherentNerve.eq_vertexOf_obj.{u} (C := (moduleTuples k).Obj) z).symm
      have hYA : Y.alg = R' :=
        congrArg (fun S : (DGAlgebra k) _⦋0⦌ => (show EnrichedFunctor SSet.{u}
          (SimplicialThickening (ULift.{u} (Fin 1))) (semifreeAlgebras k).Obj from S).obj ⟨⟨0⟩⟩)
          (congrArg Prod.fst hz)
      obtain ⟨e, h₁, h₂, h₀, h₃, h₄⟩ := exists_cartesianEdge_restriction (R := groundSemifree k) Y
        (fromGround Y.alg.1)
      refine ⟨e, h₀.trans hY, ?_, h₃, h₄⟩
      refine Eq.trans (Prod.ext (h₁.trans ?_) (h₂.trans ?_)) (hev (N.σ 0 l) f₀).symm
      · obtain rfl := hYA
        rfl
      · have hl : (moduleFamilyToNFin k).app _ z = l := congrArg Prod.snd hz
        rw [← hl, ← hY]
        refine Eq.trans ?_ (congrArg (N.σ 0) (CoherentNerve.toNerveApp_ofOrderFunctor
          (isConstantOnEdges_moduleTuplesToFinPtd k) 0 (ComposableArrows.mk₀ Y))).symm
        exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hmem₀ : ((ihom N).obj (moduleFamily k)).δ 0 g ∈ inertFamilies k := by
    rw [hg₀]
    have h := B.2.2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at h
    exact h
  have hmem₁ := mem_inertFamilies_of_cartesian k g
    (algebraEdge (R := groundSemifree k) (fromGround R'.1)).src_eq rfl (fun l => (hgc l).1) hgp
    hmem₀
  let e₀ : ((ihom N).obj (moduleFamily k) ⊗ DGAlgebra k : SSet.{u + 1}) _⦋1⦌ := (g, f₀)
  have hmem : e₀ ∈ (algebraFamily k).obj (op ⦋1⦌) :=
    show _ ∧ _ from ⟨hgp, mem_fullSubcomplex_of_edge (Edge.mk' g) hmem₁ hmem₀⟩
  refine ⟨⟨e₀, hmem⟩, Subtype.ext (Prod.ext hg₀ (hf₀.trans hR')),
    (algebraEdge (R := groundSemifree k) (fromGround R'.1)).src_eq,
    isCartesianEdge_algebraFamily k _ fun l => (hgc l).1, ?_⟩
  have h := (hgc (NFin.pt.{u + 1} 1)).2
  exact h

end LanglandsSpectral
