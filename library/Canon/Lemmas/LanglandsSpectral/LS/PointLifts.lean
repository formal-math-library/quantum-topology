import Canon.Lemmas.DerivedGeometry.SingularityDeformation.SmoothExtensions
import Canon.Lemmas.DerivedGeometry.SingularSupport.SmoothSquareAlgebras
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.LanglandsSpectral.LS.ModelLifts
import Canon.Lemmas.LanglandsSpectral.LS.PointClasses

/-!
# Maps of dg points

A map out of a dg point to a point over a field factors through every map of dg points over it
with a given evaluation. Out of a smooth point such factorisations are given by maps of algebras,
uniquely up to homotopy.

## Main results

* `LanglandsSpectral.exists_comp_eq_of_isEvaluationAlong`;
* `LanglandsSpectral.exists_dgEdge_of_isSmoothPoint`, `LanglandsSpectral.exists_path_of_comp_eq`;
* `LanglandsSpectral.exists_dgEdge_comp`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack CommDGAlgCat
open SSet.Truncated.HomotopyCategory (homMk homMk_id)
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

omit [Algebra ℚ k] in
/-- An edge of points over the edge of a map of algebras is that of a map of dg points. -/
theorem exists_dgEdge {v w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (f : (algebraOf ((dgPoints.algebra Y).app _ v)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w)).1)
    (g : Edge v.1.1 w.1.1)
    (hg : Y.proj.app _ g.edge = (toAnimated k).app _ (algebraEdge f).edge) :
    ∃ E : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) v w,
      (dgPoints.algebra Y).app _ E.edge = (algebraEdge f).edge ∧ E.map (dgPoints.point Y) = g :=
  ⟨Edge.mk ⟨(g.edge, (algebraEdge f).edge), hg⟩
      (Subtype.ext (Prod.ext g.src_eq
        ((algebraEdge f).src_eq.trans (algebraVertex_algebraOf v.1.2))))
      (Subtype.ext (Prod.ext g.tgt_eq
        ((algebraEdge f).tgt_eq.trans (algebraVertex_algebraOf w.1.2)))),
    rfl, Edge.ext rfl⟩

omit [Algebra ℚ k] in
/-- The point of a dg point lies over the animated algebra of its algebra. -/
theorem proj_eq_toAnimated (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    Y.proj.app _ v.1.1 =
      (toAnimated k).app _ (algebraVertex (algebraOf ((dgPoints.algebra Y).app _ v))) :=
  v.2.trans (congrArg ((toAnimated k).app _) (algebraVertex_algebraOf _).symm)

omit [Algebra ℚ k] in
/-- An edge to the constant algebra of `K` realises each map out of `π₀`. -/
theorem exists_edgeMap_eq_constant {K : CommAlgCat.{u} k} {a P : (animatedAlgebras k) _⦋0⦌}
    (hP : P = constantVertex K)
    (M : pointRing (animatedAlgebras.piZero k) (𝟙 _) a ⟶
      pointRing (animatedAlgebras.piZero k) (𝟙 _) P) :
    ∃ β : Edge a P, edgeMap (animatedAlgebras.piZero k) β = M := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨j, hj⟩ := exists_iso_discreteVertex P hP
  obtain ⟨e₀, he₀⟩ := exists_edge_discreteVertex a
    (M ≫ edgeMap (animatedAlgebras.piZero k) j ≫ (discreteRingIso K).hom)
  have : IsIso (edgeClass j) := (isInvertibleEdge_iff_isIso_class j).1 hj
  obtain ⟨β, hβ⟩ := TwoCells.exists_homMk_eq (edgeClass e₀ ≫ inv (edgeClass j))
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff β j e₀).2
    (((congrArg (· ≫ edgeClass j) hβ).trans (Category.assoc _ _ _)).trans
      ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _)))
  have := isIso_edgeMap (animatedAlgebras.piZero k) hj
  refine ⟨β, (cancel_mono (edgeMap (animatedAlgebras.piZero k) j ≫
    (discreteRingIso K).hom)).1 ?_⟩
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (edgeMap_comp _ s))).trans he₀

omit [Algebra ℚ k] in
/-- The map on the rings of points of the class of an edge is that of its image. -/
theorem map_edgeClass_eq {x y : Y.points _⦋0⦌} (r : Edge x y) :
    (pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map (edgeClass r) =
      edgeMap (animatedAlgebras.piZero k) (r.map Y.proj) :=
  (pointRingFunctor_map_homMk _ _ r).trans (congrArg nerve.homEquiv (Edge.ext rfl))

omit [Algebra ℚ k] in
/-- A map out of an algebra isomorphic to `A` with given values on `A`. -/
theorem exists_hom_of_algEquiv {A : Type u} [CommRing A] [Algebra k A] {B C D : CommAlgCat.{u} k}
    (e : A ≃ₐ[k] B) (θ : A →ₐ[k] C) (c : C ≃ₐ[k] D) :
    ∃ M : B ⟶ D, (∀ y, M.hom (e y) = c (θ y)) ∧
      ∀ {B' : CommAlgCat.{u} k} (F : B' ⟶ B) (b : B') (y : A),
        F.hom b = e y → (F ≫ M).hom b = c (θ y) :=
  ⟨CommAlgCat.ofHom (c.toAlgHom.comp (θ.comp e.symm.toAlgHom)),
    fun y => congrArg (fun t => c (θ t)) (e.symm_apply_apply y), fun _ _ y h =>
      congrArg (fun t => c (θ t)) ((congrArg e.symm h).trans (e.symm_apply_apply y))⟩

variable {K : CommAlgCat.{u} k} {σ : Y.points _⦋0⦌}
  {v w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- Along a map of dg points the classes act on the rings of points as `H₀` does. -/
theorem map_edgeClass_pointRingEquiv
    {f : (algebraOf ((dgPoints.algebra Y).app _ v)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w)).1}
    (E : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) v w)
    (hE : (dgPoints.algebra Y).app _ E.edge = (algebraEdge f).edge)
    (y : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1) :
    ((pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map
        (edgeClass (E.map (dgPoints.point Y)))).hom (dgPoints.pointRingEquiv v y) =
      dgPoints.pointRingEquiv w (zeroHomologyMap f y) :=
  (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (pointRingFunctor_map_homMk _ _ _)) _).trans
    (dgPoints.pointMap_pointRingEquiv E hE y)

/-- **Factorisations through a map of dg points** exist for every evaluation over the given
one. -/
theorem exists_comp_eq_of_isEvaluationAlong
    {f : (algebraOf ((dgPoints.algebra Y).app _ v)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w)).1}
    (E : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) v w)
    (hE : (dgPoints.algebra Y).app _ E.edge = (algebraEdge f).edge)
    {h : hoObj v.1.1 ⟶ hoObj σ}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K}
    (hh : dgPoints.IsEvaluationAlong h (θ.comp (zeroHomologyMap f))) :
    ∃ r : hoObj w.1.1 ⟶ hoObj σ, edgeClass (E.map (dgPoints.point Y)) ≫ r = h ∧
      dgPoints.IsEvaluationAlong r θ := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨hσ, -⟩ := id hh
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq h
  have hiff := (isEvaluationAlong_iff hσ).1 hh
  generalize hC : constantEquiv hσ = C at hiff
  obtain ⟨M, hM, hMc⟩ := exists_hom_of_algEquiv (dgPoints.pointRingEquiv w) θ C
  obtain ⟨β, hβ⟩ := exists_edgeMap_eq_constant (a := Y.proj.app _ w.1.1) hσ M
  obtain ⟨c, ⟨t⟩⟩ := InfinityCat.exists_compStruct ((E.map (dgPoints.point Y)).map Y.proj) β
  have hc : edgeClass c = edgeClass (e.map Y.proj) := by
    refine edgeClass_eq_of_piZero hσ c (e.map Y.proj) ((edgeMap_comp _ t).symm.trans
      ((congrArg (edgeMap (animatedAlgebras.piZero k) ((E.map (dgPoints.point Y)).map Y.proj) ≫ ·)
          hβ).trans
        ((congrArg (· ≫ M) (map_edgeClass_eq (E.map (dgPoints.point Y))).symm).trans
            (Eq.trans ?_ (map_edgeClass_eq e)))))
    refine CommAlgCat.hom_ext (AlgHom.ext fun y => ?_)
    obtain ⟨y, rfl⟩ := (dgPoints.pointRingEquiv v).surjective y
    exact (hMc _ _ _ (map_edgeClass_pointRingEquiv E hE y)).trans (hiff y).symm
  obtain ⟨r, hr, hrβ⟩ := exists_comp_eq_of_edge Y.property (E.map (dgPoints.point Y)) e β
    (((TwoCells.nonempty_compStruct_iff ((E.map (dgPoints.point Y)).map Y.proj) β c).1 ⟨t⟩).trans
        hc)
  refine ⟨edgeClass r, hr, (isEvaluationAlong_iff hσ).2 fun y => ?_⟩
  have hπ : (pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map (edgeClass r) = M :=
    (map_edgeClass_eq r).trans ((congrArg (edgeMap (animatedAlgebras.piZero k))
      (Edge.ext hrβ : r.map Y.proj = β)).trans hβ)
  rw [hC]
  exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hπ) _).trans (hM y)

/-- A map of points along which evaluation is bijective is bijective on `π₀`. -/
theorem isIso_map_of_isEvaluationAlong [Quasicategory Y.points] {h : hoObj w.1.1 ⟶ hoObj σ}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K}
    (hh : dgPoints.IsEvaluationAlong h θ) (hθ : Function.Bijective θ) :
    IsIso ((pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map h) := by
  obtain ⟨hσ, -⟩ := id hh
  refine (ConcreteCategory.isIso_iff_bijective _).2
    ((Function.Bijective.of_comp_iff _ (dgPoints.pointRingEquiv w).bijective).1 ?_)
  exact (congrArg Function.Bijective (funext fun z => (isEvaluationAlong_iff hσ).1 hh z)).mpr
    ((constantEquiv hσ).bijective.comp hθ)

/-- **Maps of dg points compose.** -/
theorem exists_dgEdge_comp [Quasicategory Y.points] {z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {f : (algebraOf ((dgPoints.algebra Y).app _ v)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w)).1}
    (E : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) v w)
    (hE : (dgPoints.algebra Y).app _ E.edge = (algebraEdge f).edge)
    {φ : (algebraOf ((dgPoints.algebra Y).app _ w)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ z)).1}
    (F : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) w z)
    (hF : (dgPoints.algebra Y).app _ F.edge = (algebraEdge φ).edge) :
    ∃ G : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) v z,
      (dgPoints.algebra Y).app _ G.edge = (algebraEdge (f ≫ φ)).edge ∧
        edgeClass (E.map (dgPoints.point Y)) ≫ edgeClass (F.map (dgPoints.point Y)) =
          edgeClass (G.map (dgPoints.point Y)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff (algebraEdge f) (algebraEdge φ)
    (algebraEdge (f ≫ φ))).2 (homMk_algebraEdge_comp f φ)
  let b : Edge (Y.proj.app _ v.1.1) (Y.proj.app _ z.1.1) :=
    ((algebraEdge (f ≫ φ)).map (toAnimated k)).ofEq (proj_eq_toAnimated v).symm
      (proj_eq_toAnimated z).symm
  obtain ⟨g, hg, ⟨s⟩⟩ := SSet.leftFibrations.exists_composite Y.property
    (E.map (dgPoints.point Y)) (F.map (dgPoints.point Y)) (b := b)
    (Edge.CompStruct.mk ((toAnimated k).app _ t.simplex)
      (((δ_naturality_apply (toAnimated k) 2 t.simplex).symm.trans
        (congrArg ((toAnimated k).app _) (t.d₂.trans hE.symm))).trans E.edge.2.symm)
      (((δ_naturality_apply (toAnimated k) 0 t.simplex).symm.trans
        (congrArg ((toAnimated k).app _) (t.d₀.trans hF.symm))).trans F.edge.2.symm)
      ((δ_naturality_apply (toAnimated k) 1 t.simplex).symm.trans
        (congrArg ((toAnimated k).app _) t.d₁)))
  obtain ⟨G, hG, rfl⟩ := exists_dgEdge (f ≫ φ) g hg
  exact ⟨G, hG, (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩⟩

section Smooth

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {K : CommAlgCat.{u} k}
  {σ : Y.points _⦋0⦌} {v w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- **Out of a smooth point** a map to `σ` factors through a map of dg points. -/
theorem exists_dgEdge_of_isSmoothPoint (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hv : IsSmoothPoint Y v.1.1) {r : hoObj w.1.1 ⟶ hoObj σ}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K}
    (hr : dgPoints.IsEvaluationAlong r θ) (hθ : Function.Bijective θ)
    (h : hoObj v.1.1 ⟶ hoObj σ) :
    ∃ (f : (algebraOf ((dgPoints.algebra Y).app _ v)).1 ⟶
        (algebraOf ((dgPoints.algebra Y).app _ w)).1)
      (E : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) v w),
      (dgPoints.algebra Y).app _ E.edge = (algebraEdge f).edge ∧
        edgeClass (E.map (dgPoints.point Y)) ≫ r = h := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  have := isIso_map_of_isEvaluationAlong hr hθ
  obtain ⟨a, ha⟩ := (bijective_comp_of_isSmoothPoint hT hv r).2 h
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq a
  let b₁ : Edge ((toAnimated k).app _ (algebraVertex (algebraOf ((dgPoints.algebra Y).app _ v))))
      ((toAnimated k).app _ (algebraVertex (algebraOf ((dgPoints.algebra Y).app _ w)))) :=
    (e.map Y.proj).ofEq (proj_eq_toAnimated v) (proj_eq_toAnimated w)
  obtain ⟨f, hf⟩ := exists_map_of_edge hT b₁
  let b : Edge (Y.proj.app _ v.1.1) (Y.proj.app _ w.1.1) :=
    ((algebraEdge f).map (toAnimated k)).ofEq (proj_eq_toAnimated v).symm
      (proj_eq_toAnimated w).symm
  have hb : imageClass Y.proj a = edgeClass b :=
    (congrArg (imageClass Y.proj) he.symm).trans
      (edgeClass_eq_of_edge_eq (proj_eq_toAnimated v).symm (proj_eq_toAnimated w).symm b₁
        ((algebraEdge f).map (toAnimated k)) (e.map Y.proj) b rfl rfl hf.symm)
  obtain ⟨g, hg, hga⟩ := exists_edge_of_imageClass Y.property a b hb
  obtain ⟨E, hE, rfl⟩ := exists_dgEdge f g hg
  exact ⟨f, E, hE, (congrArg (· ≫ r) hga).trans ha⟩

/-- **Uniqueness out of a smooth point.** Maps of algebras of two factorisations that agree up to
an edge over the identity have one class. -/
theorem exists_path_of_comp_eq (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hv : IsSmoothPoint Y v.1.1) {R : (semifreeAlgebras k).Obj} {y y' : Y.points _⦋0⦌}
    (φ φ' : (algebraOf ((dgPoints.algebra Y).app _ v)).1 ⟶ R.1)
    (g : Edge v.1.1 y) (g' : Edge v.1.1 y') (ε : Edge y y') (r : hoObj y' ⟶ hoObj σ)
    [IsIso ((pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map r)]
    (hg : Y.proj.app _ g.edge = (toAnimated k).app _ (algebraEdge φ).edge)
    (hg' : Y.proj.app _ g'.edge = (toAnimated k).app _ (algebraEdge φ').edge)
    (hε : Y.proj.app _ ε.edge =
      (animatedAlgebras k).σ 0 ((toAnimated k).app _ (algebraVertex R)))
    (h : edgeClass g ≫ edgeClass ε ≫ r = edgeClass g' ≫ r) :
    ∃ H : (algebraOf ((dgPoints.algebra Y).app _ v)).1 ⟶ PathForms.obj R.1,
      H ≫ PathForms.eval R.1 0 = φ ∧ H ≫ PathForms.eval R.1 1 = φ' := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  have hgg : edgeClass g ≫ edgeClass ε = edgeClass g' :=
    (bijective_comp_of_isSmoothPoint hT hv r).1 ((Category.assoc _ _ _).trans h)
  exact exists_path_of_edgeClass_eq hT
    (edgeClass_eq_of_comp_over_identity g g' ε ((algebraEdge φ).map (toAnimated k))
      ((algebraEdge φ').map (toAnimated k)) hg hg' hε hgg)

end Smooth

end LanglandsSpectral

end
