import Canon.Lemmas.Links3.Proofs.FactorizationHomology.DiskDiagram
import Canon.Lemmas.Links3.Proofs.InfinityCat.SliceParts
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.CocartesianEdge
import Canon.Published3.FactorizationHomology.DiskUnions

/-!
# Disk unions and disks over a manifold

The underlying category of the official category of manifolds is equivalent to the category of
manifolds of the proofs: a family with one member goes to its disjoint union. This equivalence
identifies the two inclusions of disk unions in manifolds, and the two categories of disk unions
embedded in a manifold are equivalent over it.

## Main results

* `Published3.Links.DisksOverManifold.isDiskUnion_iff`
* `Published3.Links.DisksOverManifold.diskInclusion_agree`
* `Published3.Links.DisksOverManifold.diskUnionsOver_agree`
-/

open CategoryTheory Topology Simplicial SSet Opposite
open Canon (SegalGamma LabelledManifold manifoldDiagram diskDiagram diskIncl)
open Canon.RelativeNerve (overObject ofOverObject fibreIncl fibreIncl_toFibre)
open FactorizationHomology (MfldOp DiskOp)
open FactorizationHomology.IsFactorizationHomology (mfldVertex)
open InfinityCat (underlying IsInvertibleEdge IsEquivalence)
open Published3.Links.ManifoldDiagram Published3.Links.UniqueSimplices

noncomputable section

namespace Published3.Links.DisksOverManifold

variable {n : ℕ}

/-- **Disk unions.** The two notions of a disjoint union of finitely many copies of `ℝ^n` agree. -/
theorem isDiskUnion_iff (n : ℕ) (X : Type*) [TopologicalSpace X] :
    Published3.IsDiskUnion n X ↔ Canon.IsDiskUnion n X :=
  Iff.rfl

section Simplices

variable {d : SimplexCategoryᵒᵖ}

/-- The image of a simplex of families with one member lies over one object of Segal's category. -/
theorem base_toRelative (σ : (underlying (MfldOp.proj.{0} n) : SSet.{1}).obj d) :
    ((toRelative n).app d σ.1).base = (Functor.const _).obj (SegalGamma.mk 1) := by
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 σ.2
  exact congrArg (fun c : ComposableArrows InfinityCat.FinPtd.{1} d.unop.len =>
    c ⋙ InfinityCat.FinPtd.toSegal) hf.symm

/-- A simplex whose image lies over the one-element set consists of families with one member. -/
theorem mem_underlying_of_base (σ : (MfldOp.{0} n).obj d)
    (h : ((toRelative n).app d σ).base = (Functor.const _).obj (SegalGamma.mk 1)) :
    σ ∈ (underlying (MfldOp.proj.{0} n)).obj d :=
  (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0,
    (congrArg (fun c : ComposableArrows SegalGamma d.unop.len =>
      c ⋙ InfinityCat.FinPtd.ofSegal.{1}) h).symm⟩

/-- The inclusion of a value of the diagram of labelled manifolds in its relative nerve is
injective. -/
theorem fibreIncl_injective {X : SegalGamma} :
    Function.Injective ((fibreIncl (manifoldDiagram n) X).app d) := fun x y h => by
  have e : (Canon.RelativeNerve.initialSegment (Fin.last d.unop.len)).op = 𝟙 d :=
    Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))
  have h' := congrFun (eq_of_heq (Canon.RelativeNerve.Simplex.mk.inj h).2) (Fin.last d.unop.len)
  change ((manifoldDiagram n).obj X).map _ x = ((manifoldDiagram n).obj X).map _ y at h'
  rw [e] at h'
  exact ((((manifoldDiagram n).obj X).map_id_apply d x).symm.trans h').trans
    (((manifoldDiagram n).obj X).map_id_apply d y)

end Simplices

/-- The functor from the underlying category of the official category of manifolds to the category
of manifolds of the proofs. -/
def toLabelled (n : ℕ) :
    (underlying (MfldOp.proj.{0} n) : SSet.{1}) ⟶ (manifoldDiagram n).obj (SegalGamma.mk 1) :=
  Subcomplex.lift (B := overObject (manifoldDiagram n) (SegalGamma.mk 1))
    ((underlying (MfldOp.proj n)).ι ≫ toRelative n) (by
      rintro _ _ ⟨σ, rfl⟩
      exact base_toRelative σ) ≫ ofOverObject _ _

/-- In the relative nerve a simplex and its image under the functor agree. -/
theorem fibreIncl_toLabelled {d : SimplexCategoryᵒᵖ}
    (σ : (underlying (MfldOp.proj.{0} n) : SSet.{1}).obj d) :
    (fibreIncl (manifoldDiagram n) (SegalGamma.mk 1)).app d ((toLabelled n).app d σ) =
      (toRelative n).app d σ.1 :=
  fibreIncl_toFibre _ _ (base_toRelative σ)

/-- The functor has exactly one simplex over each simplex with given vertices over its vertices. -/
theorem hasUniqueSimplices_toLabelled (n : ℕ) : HasUniqueSimplices (toLabelled n) where
  eq_of_app {d σ σ'} h hv := by
    refine Subtype.ext (eq_of_relativeSimplex_eq ((fibreIncl_toLabelled σ).symm.trans
      ((congrArg _ h).trans (fibreIncl_toLabelled σ'))) fun a => ?_)
    exact congrArg (fun S : (underlying (MfldOp.proj.{0} n) : SSet.{1}) _⦋0⦌ =>
      vertexFamily S.1 ⟨0⟩) (hv (SimplexCategory.const _ _ a.down))
  exists_lift {m} τ x hx := by
    obtain ⟨σ, hσ, hσ'⟩ := exists_lift ((fibreIncl (manifoldDiagram n) (SegalGamma.mk 1)).app _ τ)
      (fun v => (x v).1) fun v => (fibreIncl_toLabelled (x v)).symm.trans ((congrArg _ (hx v)).trans
        (NatTrans.naturality_apply (fibreIncl (manifoldDiagram n) (SegalGamma.mk 1)) v.op τ))
    have hmem := mem_underlying_of_base (d := op ⦋m⦌) σ
      (congrArg Canon.RelativeNerve.Simplex.base hσ)
    exact ⟨⟨σ, hmem⟩, fibreIncl_injective ((fibreIncl_toLabelled ⟨σ, hmem⟩).trans hσ), fun v =>
      Subtype.ext (hσ' v)⟩

section Disks

/-- The members of a family whose disjoint union is a disk union are disk unions. -/
theorem exists_homeomorph_of_isDisk {S : MfldOp.Fam.{0} n}
    (h : (ofFamily S (𝟙 (SegalGamma.mk S.1))).IsDisk) (i : Fin S.1) :
    ∃ m : ℕ, Nonempty (S.2 i ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨m, ⟨e⟩⟩ := exists_homeomorph_parts h i
  have hr : Set.range (Sigma.mk i) =
      {x | (ofFamily S (𝟙 (SegalGamma.mk S.1))).label x = some i} := by
    rw [Set.range_sigmaMk]
    exact Set.ext fun x => (Option.some_inj (a := x.1)).symm
  exact ⟨m, ⟨(IsOpenEmbedding.sigmaMk.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hr)).trans e⟩⟩

/-- A manifold is a disk union in the official sense if its image is one. -/
theorem isDisk_toLabelled_iff (v : (underlying (MfldOp.proj.{0} n) : SSet.{1}) _⦋0⦌) :
    (Canon.manifoldDiagram.objectOf ((toLabelled n).app _ v)).IsDisk ↔
      v.1 ∈ (DiskOp.{0} n).obj (op ⦋0⦌) := by
  have h : (manifoldAt ((toRelative n).app _ v.1)).IsDisk ↔
      (Canon.manifoldDiagram.objectOf ((toLabelled n).app _ v)).IsDisk :=
    iff_of_eq (congrArg (fun s => (manifoldAt s).IsDisk) (fibreIncl_toLabelled v).symm)
  have h' : (manifoldAt ((toRelative n).app _ v.1)).IsDisk ↔
      (ofFamily (vertexFamily v.1 ⟨0⟩) (𝟙 _)).IsDisk :=
    iff_of_eq (congrArg (fun φ => (ofFamily (vertexFamily v.1 ⟨0⟩) φ).IsDisk)
      ((chain v.1).map_id 0))
  rw [← h, h', FactorizationHomology.mem_diskOp_vertex_iff]
  exact ⟨fun h => exists_homeomorph_of_isDisk h, fun h => isDisk_ofFamily h _⟩

/-- The official category of disk unions consists of the simplices that the functor sends to disk
unions. -/
theorem diskUnions_eq_preimage (n : ℕ) : diskUnions.{0} n =
    (Canon.manifoldDiagram.disks n (SegalGamma.mk 1)).preimage (toLabelled n) := by
  refine Subfunctor.ext (funext fun d => Set.ext fun σ => ?_)
  have h (i : Fin (d.unop.len + 1)) := isDisk_toLabelled_iff
    ((underlying (MfldOp.proj.{0} n) : SSet.{1}).map (SimplexCategory.const ⦋0⦌ d.unop i).op σ)
  simp only [NatTrans.naturality_apply] at h
  refine (FactorizationHomology.mem_diskOp_iff_forall_vertex σ.1).trans
    ⟨fun hσ i => (h i).2 (hσ _), fun hσ v => ?_⟩
  obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
  exact (h i).1 (hσ i)

/-- Every manifold is equivalent to a value of the functor, and every disk union to one that is a
disk union. -/
theorem exists_isInvertibleEdge_toLabelled
    (y : ((manifoldDiagram n).obj (SegalGamma.mk 1)) _⦋0⦌) :
    ∃ (v : (underlying (MfldOp.proj.{0} n) : SSet.{1}) _⦋0⦌) (e : Edge ((toLabelled n).app _ v) y),
      IsInvertibleEdge e ∧ ((Canon.manifoldDiagram.objectOf y).IsDisk →
        (Canon.manifoldDiagram.objectOf ((toLabelled n).app _ v)).IsDisk) := by
  obtain ⟨A, rfl⟩ : ∃ A : LabelledManifold n (SegalGamma.mk 1), y = labelledVertex A :=
    ⟨_, CoherentNerve.eq_ofNerve_zero y⟩
  obtain ⟨e, he⟩ :=
    exists_isInvertibleEdge (isoOfHomeomorph (partsHomeomorph A) (label_partsMap A))
  let v : (underlying (MfldOp.proj.{0} n) : SSet.{1}) _⦋0⦌ :=
    ⟨familyVertex (parts A), mem_underlying_of_base _ (ComposableArrows.ext₀ rfl)⟩
  have hv : (toLabelled n).app _ v = labelledVertex (ofFamily (parts A) (𝟙 (SegalGamma.mk 1))) :=
    fibreIncl_injective ((fibreIncl_toLabelled v).trans (relativeSimplex_familyVertex (parts A)))
  refine ⟨v, e.ofEq hv.symm rfl, InfinityCat.isInvertibleEdge_of_edge_eq rfl he, fun hA => ?_⟩
  exact (isDisk_toLabelled_iff v).2
    ((FactorizationHomology.mem_diskOp_vertex_iff _).2 (exists_homeomorph_parts hA))

end Disks

/-- The functor from the official category of disk unions to that of the proofs. -/
def toLabelledDisk (n : ℕ) :
    (diskUnions.{0} n : SSet.{1}) ⟶ (diskDiagram n).obj (SegalGamma.mk 1) :=
  Subcomplex.lift (B := Canon.manifoldDiagram.disks n (SegalGamma.mk 1))
    ((diskUnions n).ι ≫ toLabelled n) (by
      rintro _ _ ⟨σ, rfl⟩
      exact (diskUnions_eq_preimage n).le _ σ.2)

/-- Every disk union of the proofs is equivalent to a value of the functor that is one. -/
theorem exists_isDisk_toLabelled (y : ((manifoldDiagram n).obj (SegalGamma.mk 1)) _⦋0⦌)
    (hy : (Canon.manifoldDiagram.objectOf y).IsDisk) :
    ∃ (v : (underlying (MfldOp.proj.{0} n) : SSet.{1}) _⦋0⦌) (e : Edge ((toLabelled n).app _ v) y),
      (Canon.manifoldDiagram.objectOf ((toLabelled n).app _ v)).IsDisk ∧ IsInvertibleEdge e := by
  obtain ⟨v, e, he, h⟩ := exists_isInvertibleEdge_toLabelled y
  exact ⟨v, e, h hy, he⟩

/-- **The inclusion of disks in manifolds.** The functors from the official categories of manifolds
and of disk unions to those of the proofs are equivalences, and they identify the official inclusion
with the value at the one-element set of the inclusion of diagrams. -/
theorem diskInclusion_agree (n : ℕ) :
    IsEquivalence (toLabelled n) ∧ IsEquivalence (toLabelledDisk n) ∧
      toLabelledDisk n ≫ (diskIncl n).app (SegalGamma.mk 1) = diskInclusion n ≫ toLabelled n := by
  refine ⟨(hasUniqueSimplices_toLabelled n).isEquivalence fun y => ?_, ?_, rfl⟩
  · obtain ⟨v, e, he, -⟩ := exists_isInvertibleEdge_toLabelled y
    exact ⟨v, e, he⟩
  · have key : ∀ (C : (underlying (MfldOp.proj.{0} n) : SSet.{1}).Subcomplex)
        (_ : C = (Canon.manifoldDiagram.disks n (SegalGamma.mk 1)).preimage (toLabelled n))
        (h : Subcomplex.range (C.ι ≫ toLabelled n) ≤ Canon.manifoldDiagram.disks n _),
        IsEquivalence (Subcomplex.lift (C.ι ≫ toLabelled n) h) := by
      rintro _ rfl _
      exact SliceParts.isEquivalence_fromPreimage (hasUniqueSimplices_toLabelled n) _ rfl
        exists_isDisk_toLabelled
    exact key _ (diskUnions_eq_preimage n) _

/-- The image of a manifold is equivalent to the manifold with one label. -/
theorem exists_isInvertibleEdge_single (M : Type) [TopologicalSpace M]
    (hM : Canon.IsFinitaryManifold n M) :
    ∃ e : Edge ((toLabelled n).app _ (mfldVertex n ⟨TopCat.of M, isFinitaryManifold_iff.1 hM⟩))
      (Canon.manifoldDiagram.vertex (LabelledManifold.single M hM)), IsInvertibleEdge e := by
  let S : MfldOp.Fam.{0} n := ⟨1, fun _ => ⟨TopCat.of M, isFinitaryManifold_iff.1 hM⟩⟩
  let φ : (ofFamily S (𝟙 (SegalGamma.mk 1))).support ≃ₜ (LabelledManifold.single M hM).support :=
    { toFun := fun p => ⟨p.1.2, Option.some_ne_none _⟩
      invFun := fun x => ⟨⟨0, x.1⟩, Option.some_ne_none _⟩
      left_inv := fun ⟨⟨i, x⟩, h⟩ => by
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_sigma fun _ => continuous_id :
        Continuous fun p : S.total => (p.2 : M)).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((continuous_sigmaMk (σ := fun _ : Fin 1 => M) (i := 0)).comp
        continuous_subtype_val).subtype_mk _ }
  obtain ⟨e, he⟩ := exists_isInvertibleEdge
    (isoOfHomeomorph φ fun p => congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  let v := mfldVertex.{0} n ⟨TopCat.of M, isFinitaryManifold_iff.1 hM⟩
  have hS : v.1 = familyVertex S :=
    congrArg ((CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hv : (toLabelled n).app _ v = labelledVertex (ofFamily S (𝟙 (SegalGamma.mk 1))) :=
    fibreIncl_injective ((fibreIncl_toLabelled v).trans
      ((congrArg relativeSimplex hS).trans (relativeSimplex_familyVertex S)))
  have hy : Canon.manifoldDiagram.vertex (LabelledManifold.single M hM) = labelledVertex _ :=
    CoherentNerve.eq_ofNerve_zero (Canon.manifoldDiagram.vertex (LabelledManifold.single M hM))
  exact ⟨e.ofEq hv.symm hy.symm, InfinityCat.isInvertibleEdge_of_edge_eq rfl he⟩

/-- **Disks over a manifold.** The official category of disk unions embedded in a manifold is
equivalent to that of the proofs, by a functor that respects the projections to the category of
manifolds. -/
theorem diskUnionsOver_agree (M : Type) [TopologicalSpace M] (hM : Canon.IsFinitaryManifold n M) :
    ∃ Φ : (diskUnionsOver.{0} n ⟨TopCat.of M, isFinitaryManifold_iff.1 hM⟩ : SSet.{1}) ⟶
        (Canon.diskUnionsOver M hM : SSet.{1}), IsEquivalence Φ ∧
      Φ ≫ Canon.diskUnionsOver.forget M hM =
        (diskUnionsOver n _).ι ≫ InfinityCat.altSliceOver.forget _ ≫ toLabelled n := by
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_single M hM
  let D := Canon.manifoldDiagram.disks n (SegalGamma.mk 1)
  let y := Canon.manifoldDiagram.vertex (LabelledManifold.single M hM)
  obtain ⟨Φ, hΦ, hΦ'⟩ := SliceParts.exists_isEquivalence (hasUniqueSimplices_toLabelled n) D rfl
    exists_isDisk_toLabelled _ he
  let p := InfinityCat.altSliceOver.forget
    (SSet.yonedaEquiv.symm (mfldVertex.{0} n ⟨TopCat.of M, isFinitaryManifold_iff.1 hM⟩))
  have hC : diskUnionsOver.{0} n ⟨TopCat.of M, isFinitaryManifold_iff.1 hM⟩ =
      D.preimage (p ≫ toLabelled n) :=
    congrArg (fun C => C.preimage p) (diskUnions_eq_preimage n)
  have hC' : Canon.diskUnionsOver M hM = D.preimage (overVertex.forget y) :=
    (preimage_fullSubcomplex (overVertex.forget y) fun v =>
      (Canon.manifoldDiagram.objectOf v).IsDisk).symm
  rw [Canon.diskUnionsOver.forget, hC, hC']
  exact ⟨Φ, hΦ, congrArg (· ≫ D.ι) hΦ'⟩

end Published3.Links.DisksOverManifold
