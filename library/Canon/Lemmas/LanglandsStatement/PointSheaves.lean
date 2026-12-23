import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.InfinityCat.ConstantCechNerve
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.PresentableAlgebras.OverObjects
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.DerivedGeometry.NegatedSheaves
import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.Segal.FamilySegal

/-!
# Two sheaves on the point

The identity of an object is terminal among the objects over it, pullback from the point to itself
is the identity, and over a nontrivial ring the structure sheaf and the zero sheaf on the point are
not isomorphic.

## Main results

* `InfinityCat.overObjects.isHomTerminal_edgeOver_id`: the identity is terminal.
* `DerivedGeometry.Prestack.underlyingPullback_point`
* `DerivedGeometry.Prestack.exists_not_iso`: two sheaves on the point that are not isomorphic.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open CategoryTheory.Limits

namespace InfinityCat.overObjects

variable {D : SSet.{u}}

/-- An object as a map from the point. -/
abbrev vtx (d : D _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ D := SSet.const d

/-- An edge as an object over its end. -/
def edgeOver {a b : D _⦋0⦌} (e : Edge a b) : (overObjects (𝟙 D) b) _⦋0⦌ :=
  SSet.yonedaEquiv (overObjects.mk (vtx a) (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge)
    (by rw [← Category.assoc, ι₀_snd, const_comp, yonedaEquiv_symm_app_zero, e.src_eq,
      Category.comp_id])
    (by rw [← Category.assoc, ι₁_snd, const_comp, yonedaEquiv_symm_app_one, e.tgt_eq]))

/-- The object of an edge over its end is its start. -/
theorem base_edgeOver {a b : D _⦋0⦌} (e : Edge a b) :
    (overObjects.base (𝟙 D) b).app _ (edgeOver e) = a := by
  rw [edgeOver, ← SSet.yonedaEquiv_comp, overObjects.mk_base]
  exact SSet.yonedaEquiv_const _

/-- The identity of an object is terminal among the objects over it. -/
theorem isHomTerminal_edgeOver_id [Quasicategory D] (d : D _⦋0⦌) :
    IsHomTerminal _ (edgeOver (Edge.id d)) := by
  have := quasicategory_overObjects (𝟙 D) d
  rw [← isStronglyFinal_iff_isHomTerminal]
  have hδ : D.δ 0 (D.σ 0 d) = d := SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) d
  let s : overObjects (𝟙 D) d ⟶ altSliceOver (SSet.yonedaEquiv.symm d) := pullback.snd _ _
  have hs : s.app _ (edgeOver (Edge.id d)) = altSliceOver.coneVertex d (D.σ 0 d) hδ := by
    rw [edgeOver, ← SSet.yonedaEquiv_comp, overObjects.mk, pullback.lift_snd]
    refine Subtype.ext (Prod.ext ?_ ?_)
    · ext m z
      exact congrArg ((SSet.yonedaEquiv.symm (D.σ 0 d)).app m) rfl
    · refine Eq.trans ?_ (congrArg SSet.yonedaEquiv.symm
        (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) d)).symm
      refine Eq.trans ?_ (SSet.yonedaEquiv_symm_zero d).symm
      ext m z
      rfl
  intro n σ hσ
  obtain ⟨τ, hτ⟩ := isStronglyFinal_coneVertex_id d hδ n (σ ≫ s)
    ((congrArg (s.app _) hσ).trans hs)
  exact ⟨τ ≫ inv s, by rw [reassoc_of% hτ, IsIso.hom_inv_id, Category.comp_id]⟩

/-- An invertible edge gives an isomorphism in the homotopy category. -/
theorem nonempty_iso_of_invertible [Quasicategory D] {a b : D _⦋0⦌} (e : Edge a b)
    (he : IsInvertibleEdge e) : Nonempty (SSet.hoObj a ≅ SSet.hoObj b) :=
  have := isIso_homMk_of_invStruct he.nonempty_invStruct.some
  ⟨@asIso _ _ _ _ (Truncated.HomotopyCategory.homMk e.toTruncated) this⟩

end InfinityCat.overObjects

namespace DerivedGeometry.Prestack

open InfinityCat

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Every single module over the algebra of an initial dg point is the value there of a sheaf. -/
theorem exists_sheaf_value {Y : Prestack k} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : InfinityCat.IsStronglyInitial y)
    (M : (InfinityCat.underlying (modProj ((dgPoints.algebra Y).app _ y)) :
      SSet.{u + 1}) _⦋0⦌) :
    ∃ x : (QCoh Y : SSet.{u + 1}) _⦋0⦌, (evaluation Y y).app _ x.1 = M.1 := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := rlp_evaluation_of_isStronglyInitial (isCoCartesianFibration_moduleFamilyProj k) Y hy _
    (MorphismProperty.monomorphisms.infer_property (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex).ι)
  have sq : CommSq ((Subcomplex.isInitialBot).to _) (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex).ι
      (evaluation Y y) (SSet.yonedaEquiv.symm M.1) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  have hv : (evaluation Y y).app _ (SSet.yonedaEquiv sq.lift) = M.1 := by
    rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  refine ⟨⟨SSet.yonedaEquiv sq.lift, (vertex_mem_fibre_iff _ _ _).2 ?_⟩, hv⟩
  rw [← evaluation_proj Y y, NatTrans.comp_app_apply, hv]
  exact (InfinityCat.vertex_mem_fibre_iff _ _ _).1 M.2

/-- Over a nontrivial ring the point has two sheaves that are not isomorphic. -/
theorem exists_not_iso [Nontrivial k] :
    ∃ M N : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌,
      ¬ Nonempty (SSet.hoObj M ≅ SSet.hoObj N) := by
  let a := algebraVertex (groundSemifree k)
  let y : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨((toAnimated k).app _ a, a), rfl⟩
  have hy : InfinityCat.IsStronglyInitial y :=
    (isStronglyInitial_dgPoint_iff _ trivialFibrations_point y).1
      (isStronglyInitial_groundSemifree k)
  let O : SemifreeTuple k := ⟨groundSemifree k, InfinityCat.FinPtd.of 1,
    fun _ => SemifreeModule.free _ (fun e : PEmpty.{u + 1} => e.elim)⟩
  obtain ⟨M, hM⟩ := exists_sheaf_value hy
    (unitObject (groundSemifree k))
  obtain ⟨N, hN⟩ := exists_sheaf_value hy
    ⟨⟨tupleVertex O, (tupleVertex_mem O rfl).1⟩, (tupleVertex_mem O rfl).2⟩
  refine ⟨M, N, fun ⟨e⟩ => ?_⟩
  have hMv : valueTuple _ M y = unitTuple (groundSemifree k) :=
    congrArg tupleOf (congrArg Subtype.val hM)
  have hNv : valueTuple _ N y = O := congrArg tupleOf (congrArg Subtype.val hN)
  have key := forall_valueTuple_of_retract ⟨e.hom, e.inv, e.hom_inv_id⟩ y
    (fun M => M.HomologyVanishes 0) (fun g g' hg hN => hN.of_maps g g' hg) (by
      rw [hNv]
      intro _ z _
      exact (Finsupp.ext fun i : PEmpty.{u + 1} => i.elim : z = 0) ▸ zero_mem _)
  rw [hMv] at key
  let xc : PUnit.{u + 1} →₀ (groundAlgebra k).obj.carrier := Finsupp.single PUnit.unit 1
  have hd : ∀ z : (SemifreeModule.unit (groundSemifree k).1.obj).toDGModule.carrier,
      (SemifreeModule.unit (groundSemifree k).1.obj).toDGModule.d z = 0 := fun z => by
    change SemifreeModule.extendD _ _ z = 0
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | single i c =>
      rw [SemifreeModule.extendD_single]
      change Finsupp.single i ((groundAlgebra k).obj.d c) + Twist.twist _ c • (0 : _ →₀ _) = 0
      rw [smul_zero, add_zero, show (groundAlgebra k).obj.d c = 0 from rfl, Finsupp.single_zero]
  obtain ⟨w, -, hw⟩ := key (0 : Fin 1) (x := xc)
    ⟨SemifreeModule.single_mem _ (SetLike.one_mem_graded _) (zero_add _), hd xc⟩
  rw [hd] at hw
  exact one_ne_zero ((Finsupp.single_eq_same.symm.trans
    (congrArg (fun z : PUnit →₀ k => z PUnit.unit) hw.symm)) : (1 : k) = 0)

/-- At a point over the ground ring every prestack has a sheaf whose module is the zero module. -/
theorem exists_zero_value (Y : Prestack k) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex (groundSemifree k)) :
    ∃ e : (QCoh Y : SSet.{u + 1}) _⦋0⦌, tupleOf ((sectionMap Y e).app _ y) =
      ⟨groundSemifree k, InfinityCat.FinPtd.of 1,
        fun _ => SemifreeModule.free _ (fun e : PEmpty.{u + 1} => e.elim)⟩ := by
  let a := algebraVertex (groundSemifree k)
  let y₀ : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌ := ⟨((toAnimated k).app _ a, a), rfl⟩
  have hy₀ : InfinityCat.IsStronglyInitial y₀ :=
    (isStronglyInitial_dgPoint_iff _ trivialFibrations_point y₀).1
      (isStronglyInitial_groundSemifree k)
  let O : SemifreeTuple k := ⟨groundSemifree k, InfinityCat.FinPtd.of 1,
    fun _ => SemifreeModule.free _ (fun e : PEmpty.{u + 1} => e.elim)⟩
  obtain ⟨N, hN⟩ := exists_sheaf_value hy₀
    ⟨⟨tupleVertex O, (tupleVertex_mem O rfl).1⟩, (tupleVertex_mem O rfl).2⟩
  have himg : (dgPointsMap (toPoint Y)).app _ y = y₀ := by
    refine Subtype.ext (Prod.ext ?_ hy)
    exact y.2.trans (congrArg ((toAnimated k).app _) hy)
  refine ⟨(underlyingPullback (toPoint Y)).app _ N, ?_⟩
  have hs : sectionMap Y ((underlyingPullback (toPoint Y)).app _ N) =
      dgPointsMap (toPoint Y) ≫ sectionMap (point k) N := by
    unfold sectionMap
    rfl
  rw [hs, NatTrans.comp_app_apply, himg]
  refine congrArg tupleOf (Eq.trans ?_ (congrArg Subtype.val hN))
  have hι : evaluation (point k) y₀ ≫ (Mod _).ι = coCartesianSectionsEval (moduleFamilyProj k)
      (dgPoints.algebra (point k) ▷ NFin.{u + 1}) y₀ := Subcomplex.lift_ι _ _
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hι (op ⦋0⦌)) N.1
  rw [NatTrans.comp_app_apply] at h
  refine Eq.trans ?_ h.symm
  refine Eq.trans (congrArg (fun φ => φ.app (op ⦋0⦌) y₀)
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry ((coCartesianSections (moduleFamilyProj k)
      (dgPoints.algebra (point k) ▷ NFin.{u + 1})).ι ≫ fst _ _) N.1)) ?_
  rw [coCartesianSectionsEval, NatTrans.comp_app_apply]
  refine congrArg _ (Prod.ext ?_ ?_)
  · exact (SSet.const_app_vertex y₀ N.1).symm
  · exact SSet.const_app_vertex N.1 y₀

/-- Pullback from the point to itself changes nothing. -/
theorem underlyingPullback_point :
    underlyingPullback (toPoint (point k)) = 𝟙 _ := by
  rw [show toPoint (point k) = 𝟙 _ from by ext1; ext1; rfl,
    ← cancel_mono (QCoh _).ι, underlyingPullback, Subcomplex.lift_ι, pullback_id,
    Category.comp_id, Category.id_comp]

end DerivedGeometry.Prestack

end
