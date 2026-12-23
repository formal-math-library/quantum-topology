/-
The action on the values of the comparison functor of an adjunction.
-/
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.Monadicity.Comparison
import Canon.Lemmas.InfinityCat.Monadicity.PairAction

/-!
# The action of the monad of an adjunction

The monad of `F ⊣ G` acts on the value at `d` of the comparison functor by an edge in the class
of the image under `G` of the counit at `d`.

## Main results

* `InfinityCat.Adjunction.exists_comparison_action`
* `InfinityCat.Adjunction.exists_comparison_last`: the edge of the module at `d` at the last
  vertex has the class of the identity.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat

namespace Monadicity

open LocalizationExistence (pairEdge pairCompStruct)

/-- An edge to an object with constant cocone has the class of the cocone of its source. -/
theorem exists_compStruct_edge_cocone {X : SSet.{u}} {x : X _⦋0⦌}
    {w t : (overObjects (𝟙 X) x) _⦋0⦌} (ε : Edge w t)
    (ht : overObjects.homotopy (SSet.yonedaEquiv.symm t) = SSet.const x) {y : X _⦋0⦌}
    (b c : Edge y x) (hb : b.edge = (overObjects.base _ _).app _ ε.edge)
    (hc : SSet.yonedaEquiv.symm c.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
        overObjects.homotopy (SSet.yonedaEquiv.symm w)) :
    ∃ k : Edge y x, Nonempty (Edge.CompStruct b (Edge.id x) k) ∧
      Nonempty (Edge.CompStruct c (Edge.id x) k) := by
  let O := overObjects (𝟙 X) x
  let Φ : O ⊗ Δ[1] ⟶ X := overObjects.homotopy (𝟙 O)
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let top : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  let q := edgeOfHom (𝟙 (Δ[1] : SSet.{u}))
  have hΦ₀ : ι₀ ≫ Φ = overObjects.base _ _ := by
    rw [overObjects.ι₀_homotopy, Category.id_comp]
    exact Category.comp_id _
  have hside : ∀ v : O _⦋0⦌, lift (SSet.const v) (𝟙 Δ[1]) ≫ Φ =
      lift (SSet.const pt) (𝟙 Δ[1]) ≫ overObjects.homotopy (SSet.yonedaEquiv.symm v) := fun v => by
    rw [← Category.comp_id (SSet.yonedaEquiv.symm v), overObjects.homotopy_comp,
      SSet.yonedaEquiv_symm_zero, lift_whiskerRight_assoc, comp_const]
  have hσ : ∀ {Y : SSet.{u}} (v : Y _⦋0⦌), (Edge.id v).edge =
      (SSet.const v : Δ[1] ⟶ Y).app _ top := fun {Y} v =>
    congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => Y.map g.op v)
      (Subsingleton.elim (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
  have hE : ∀ v : O _⦋0⦌, ((pairEdge (Edge.id v) q).map Φ).edge =
      (lift (SSet.const v) (𝟙 Δ[1]) ≫ Φ).app _ top := fun v => by
    change Φ.app _ ((Edge.id v).edge, top) = _
    rw [hσ v]
    rfl
  have hid : (Edge.id x).edge = ((pairEdge (Edge.id t) q).map Φ).edge := by
    rw [hE t, hside t, ht, comp_const, hσ x]
  have hend : ∀ i : Fin 2, (Edge.id (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌)).edge =
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : O ⟶ Δ[1]).app _ ε.edge := fun i =>
    congrArg (fun g => (Δ[1] : SSet.{u}).map g.op _)
      (Subsingleton.elim (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
  have hb' : ((pairEdge ε (Edge.id (stdSimplex.obj₀Equiv.symm 0))).map Φ).edge = b.edge := by
    rw [hb, ← hΦ₀]
    change Φ.app _ (ε.edge, _) = _
    rw [hend 0]
    rfl
  have hid' : ((pairEdge ε (Edge.id (stdSimplex.obj₀Equiv.symm 1))).map Φ).edge =
      (Edge.id x).edge := by
    have h : ι₁ ≫ Φ = SSet.const x := overObjects.ι₁_homotopy _
    rw [hσ x]
    change Φ.app _ (ε.edge, _) = _
    rw [hend 1]
    refine (congrArg (fun φ : O ⟶ X => φ.app _ ε.edge) h).trans ?_
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => X.map g.op x) (Subsingleton.elim _ _)
  have hc' : ((pairEdge (Edge.id w) q).map Φ).edge = c.edge := by
    rw [hE w, hside w, ← hc]
    exact SSet.yonedaEquiv.apply_symm_apply c.edge
  let s := (pairCompStruct (Edge.CompStruct.compId ε) (Edge.CompStruct.idComp q)).map Φ
  let r := (pairCompStruct (Edge.CompStruct.idComp ε) (Edge.CompStruct.compId q)).map Φ
  have hy : Φ.app _ (w, stdSimplex.obj₀Equiv.symm 0) = y :=
    ((pairEdge ε (Edge.id (stdSimplex.obj₀Equiv.symm 0))).map Φ).src_eq.symm.trans
      ((congrArg (X.δ 1) hb').trans b.src_eq)
  have hx : Φ.app _ (t, stdSimplex.obj₀Equiv.symm 1) = x :=
    ((pairEdge ε (Edge.id (stdSimplex.obj₀Equiv.symm 1))).map Φ).tgt_eq.symm.trans
      ((congrArg (X.δ 0) hid').trans (Edge.id x).tgt_eq)
  let dg : Edge y x := ((pairEdge ε q).map Φ).ofEq hy hx
  exact ⟨dg, ⟨s.ofEq hb' hid.symm rfl⟩, ⟨r.ofEq hc' hid' rfl⟩⟩

/-- Edges with the same composite with a degenerate edge have the same class. -/
theorem homMk_eq_of_compStruct_id {X : SSet.{u}} [Quasicategory X] {y x : X _⦋0⦌}
    {b c k : Edge y x} (s : Edge.CompStruct b (Edge.id x) k)
    (r : Edge.CompStruct c (Edge.id x) k) :
    Truncated.HomotopyCategory.homMk b.toTruncated =
      Truncated.HomotopyCategory.homMk c.toTruncated := by
  have hs := Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated
  have hr := Truncated.HomotopyCategory.homMk_comp_homMk r.toTruncated
  have h1 := Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj X) x
  exact ((Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) h1.symm).trans hs)).trans
    ((Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) h1.symm).trans hr)).symm

/-- The value at `d` of the induced transformation at the vertex of `g`. -/
theorem lift_const_precompTransformation_evalVertex {X Y Z W : SSet.{u}} (h : X ⊗ W ⟶ Y)
    (g : Y ⟶ Z) (d : X _⦋0⦌) :
    lift (SSet.const (homVertexEquiv Y Z g)) (𝟙 W) ≫ precompTransformation Z h ≫ evalVertex Z d =
      lift (SSet.const d) (𝟙 W) ≫ h ≫ g := by
  have hg : lift (𝟙 Y) (SSet.const (homVertexEquiv Y Z g)) ≫ (ihom.ev Y).app Z = g := by
    have h := homVertexEquiv_symm_curry_app ((ihom.ev Y).app Z) (homVertexEquiv Y Z g)
    rw [← MonoidalClosed.uncurry_id_eq_ev, MonoidalClosed.curry_uncurry] at h
    rw [← MonoidalClosed.uncurry_id_eq_ev]
    exact h.symm.trans (Equiv.symm_apply_apply _ _)
  conv_rhs => rw [← hg]
  rw [evalVertex, comp_lift_assoc, comp_const, Category.comp_id, comp_lift_assoc, comp_const,
    ← lift_whiskerLeft_assoc, precompTransformation, whiskerLeft_curry_ihom_ev_app,
    ← Category.assoc, ← Category.assoc, comp_lift_assoc, comp_const, Category.comp_id]
  simp only [← Category.assoc]
  refine congrArg (· ≫ (ihom.ev Y).app Z) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp [shuffle]
  · simp [shuffle]

end Monadicity

namespace Adjunction

open Monadicity

attribute [local instance] Adjunction.quasicategory_obj

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- The monad of an adjunction acts on the value of the comparison at `d` by an edge in the class
of the image under `G` of the counit at `d`. -/
theorem exists_comparison_action (adj : InfinityCat.Adjunction F G) (d : D.obj _⦋0⦌) :
    ∃ a c : Edge (G.hom.app _ (F.hom.app _ (G.hom.app _ d))) (G.hom.app _ d),
      a.edge = moduleActionSimplex adj.monad (adj.comparison.app _ d) ∧
      c.edge = G.hom.app _ (SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ adj.counit)) ∧
      Truncated.HomotopyCategory.homMk a.toTruncated =
        Truncated.HomotopyCategory.homMk c.toTruncated := by
  obtain ⟨ε, hε⟩ := exists_pairComparison_action adj.isStronglyFinal_finalPair
    (isStronglyFinal_functorsOverSelf G.hom) d
  let X : SSet.{u} := (ihom D.obj).obj C.obj
  let v : X _⦋0⦌ := homVertexEquiv D.obj C.obj G.hom
  let w := (pairAt (functorsOverBase G.hom) (functorsOverSelf G.hom)).app _ adj.finalPair
  let y : X _⦋0⦌ := homVertexEquiv D.obj C.obj (G.hom ≫ F.hom ≫ G.hom)
  have hw : (functorsOverBase G.hom).app _ w = y :=
    (congrArg (fun φ : (compatiblePairs (functorsOverBase G.hom) : SSet.{u}) ⟶ X =>
      φ.app _ adj.finalPair) (pairAt_comp (functorsOverBase_self G.hom))).trans
      (congrArg (((MonoidalClosed.pre G.hom).app C.obj).app _) adj.finalPair_endofunctor)
  let κ : X _⦋1⦌ := SSet.yonedaEquiv
    (lift (SSet.const v) (𝟙 Δ[1]) ≫ precompTransformation C.obj adj.counit)
  have hcocone : overObjects.homotopy (SSet.yonedaEquiv.symm w) =
      (SSet.const v ▷ Δ[1]) ≫ precompTransformation C.obj adj.counit := by
    have h₁ : SSet.yonedaEquiv.symm w = SSet.yonedaEquiv.symm adj.finalPair ≫
        pairAt (functorsOverBase G.hom) (functorsOverSelf G.hom) :=
      SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    have h₂ : SSet.yonedaEquiv.symm adj.finalPair ≫ pairsToComma G.hom =
        SSet.yonedaEquiv.symm ((adj.precomposition C).counitObject v) :=
      SSet.yonedaEquiv.injective
        (((SSet.yonedaEquiv_comp _ _).trans (congrArg ((pairsToComma G.hom).app _)
          (SSet.yonedaEquiv.apply_symm_apply _))).trans
          (adj.pairsToComma_finalPair.trans (SSet.yonedaEquiv.apply_symm_apply _).symm))
    rw [h₁, overObjects.homotopy_comp]
    refine Eq.trans ?_ ((congrArg overObjects.homotopy h₂).trans ?_)
    · rw [pairsToComma, overObjects.homotopy_comp, overObjects.homotopy_mk]
    · exact (congrArg overObjects.homotopy (SSet.yonedaEquiv.symm_apply_apply _)).trans
        (overObjects.homotopy_mk _ _ _ _)
  have hκ : SSet.yonedaEquiv.symm κ = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
      (𝟙 Δ[1]) ≫ overObjects.homotopy (SSet.yonedaEquiv.symm w) := by
    rw [hcocone, lift_whiskerRight_assoc, comp_const, Equiv.symm_apply_apply]
  have ht : overObjects.homotopy (SSet.yonedaEquiv.symm (functorsOverSelf G.hom)) =
      SSet.const v := by
    rw [functorsOverSelf, Equiv.symm_apply_apply, overObjects.homotopy_mk]
  let b : Edge y v := (ε.map (functorsOverBase G.hom)).ofEq hw (functorsOverBase_self G.hom)
  have hc₀ : X.δ 1 κ = y := by
    refine (δ_one_component _ _).trans ?_
    refine (congrArg (fun φ : X ⟶ (ihom D.obj).obj C.obj => φ.app _ v)
      (lift_const_precompTransformation (stdSimplex.obj₀Equiv.symm 0) adj.counit)).trans ?_
    exact congrArg (fun φ : D.obj ⟶ D.obj => homVertexEquiv D.obj C.obj (φ ≫ G.hom)) adj.ι₀_counit
  have hc₁ : X.δ 0 κ = v := by
    refine (δ_zero_component _ _).trans ?_
    refine (congrArg (fun φ : X ⟶ (ihom D.obj).obj C.obj => φ.app _ v)
      (lift_const_precompTransformation (stdSimplex.obj₀Equiv.symm 1) adj.counit)).trans ?_
    exact (congrArg (fun φ : D.obj ⟶ D.obj => homVertexEquiv D.obj C.obj (φ ≫ G.hom))
      adj.ι₁_counit).trans (congrArg (homVertexEquiv D.obj C.obj) (Category.id_comp G.hom))
  let c : Edge y v := Edge.mk κ hc₀ hc₁
  obtain ⟨k, ⟨P⟩, ⟨Q⟩⟩ := exists_compStruct_edge_cocone ε ht b c rfl hκ
  have hy : (evalVertex C.obj d).app _ y = G.hom.app _ (F.hom.app _ (G.hom.app _ d)) :=
    evalVertex_homVertexEquiv _ d
  have hv : (evalVertex C.obj d).app _ v = G.hom.app _ d := evalVertex_homVertexEquiv _ d
  refine ⟨(b.map (evalVertex C.obj d)).ofEq hy hv, (c.map (evalVertex C.obj d)).ofEq hy hv,
    hε.symm, ?_, ?_⟩
  · change (evalVertex C.obj d).app _ κ = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, lift_const_precompTransformation_evalVertex,
      ← Category.assoc, SSet.yonedaEquiv_comp]
  · let k' := (k.map (evalVertex C.obj d)).ofEq hy hv
    have hid : ((Edge.id v).map (evalVertex C.obj d)).edge = (Edge.id (G.hom.app _ d)).edge :=
      (congrArg Edge.edge (Edge.map_id v (evalVertex C.obj d))).trans (by rw [hv])
    have P' : Edge.CompStruct ((b.map (evalVertex C.obj d)).ofEq hy hv) (Edge.id _) k' :=
      (P.map (evalVertex C.obj d)).ofEq rfl hid rfl
    have Q' : Edge.CompStruct ((c.map (evalVertex C.obj d)).ofEq hy hv) (Edge.id _) k' :=
      (Q.map (evalVertex C.obj d)).ofEq rfl hid rfl
    exact homMk_eq_of_compStruct_id P' Q'

/-- The edge at the last vertex of the value of the comparison at `d` has the class of the
identity of `G d`. -/
theorem exists_comparison_last (adj : InfinityCat.Adjunction F G) (d : D.obj _⦋0⦌) :
    ∃ a : Edge (G.hom.app _ d) (G.hom.app _ d),
      a.edge = markedEntry (((homVertexEquiv (NDelta.{u} 1) (evaluationTotal C.obj)).symm
        (adj.comparison.app _ d).1.1).app _
        (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).edge) ∧
      Truncated.HomotopyCategory.homMk a.toTruncated =
        Truncated.HomotopyCategory.homMk (Edge.id (G.hom.app _ d)).toTruncated := by
  obtain ⟨ε, hε⟩ := exists_pairComparison_last adj.isStronglyFinal_finalPair
    (isStronglyFinal_functorsOverSelf G.hom) d
  let X : SSet.{u} := (ihom D.obj).obj C.obj
  let v : X _⦋0⦌ := homVertexEquiv D.obj C.obj G.hom
  have ht : overObjects.homotopy (SSet.yonedaEquiv.symm (functorsOverSelf G.hom)) =
      SSet.const v := by
    rw [functorsOverSelf, Equiv.symm_apply_apply, overObjects.homotopy_mk]
  let b : Edge v v := (ε.map (functorsOverBase G.hom)).ofEq (functorsOverBase_self G.hom)
    (functorsOverBase_self G.hom)
  have hid : SSet.yonedaEquiv.symm (Edge.id v).edge = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
      (𝟙 Δ[1]) ≫ overObjects.homotopy (SSet.yonedaEquiv.symm (functorsOverSelf G.hom)) := by
    rw [ht, comp_const]
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply]
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => X.map g.op v) (Subsingleton.elim _ _)
  obtain ⟨k, ⟨P⟩, ⟨Q⟩⟩ := exists_compStruct_edge_cocone ε ht b (Edge.id v) rfl hid
  have hv : (evalVertex C.obj d).app _ v = G.hom.app _ d := evalVertex_homVertexEquiv _ d
  have hid' : ((Edge.id v).map (evalVertex C.obj d)).edge = (Edge.id (G.hom.app _ d)).edge :=
    (congrArg Edge.edge (Edge.map_id v (evalVertex C.obj d))).trans (by rw [hv])
  let k' := (k.map (evalVertex C.obj d)).ofEq hv hv
  have P' : Edge.CompStruct ((b.map (evalVertex C.obj d)).ofEq hv hv) (Edge.id _) k' :=
    (P.map (evalVertex C.obj d)).ofEq rfl hid' rfl
  have Q' : Edge.CompStruct (Edge.id (G.hom.app _ d)) (Edge.id _) k' :=
    (Q.map (evalVertex C.obj d)).ofEq hid' hid' rfl
  exact ⟨(b.map (evalVertex C.obj d)).ofEq hv hv, hε.symm, homMk_eq_of_compStruct_id P' Q'⟩

end Adjunction

end InfinityCat
