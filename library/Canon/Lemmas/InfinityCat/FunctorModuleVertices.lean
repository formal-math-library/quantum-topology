import Canon.InfinityCat.ModuleExteriorProduct
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.LinearAdjoint.ActionSpan
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.ModuleUnit.ArrowsEndInner
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.InfinityCat.UnitalLifts.LocalTuples

/-!
# Objects of the module of a monoidal functor with no acting points

For a map `f : V ⟶ B` over pointed finite sets into a symmetric monoidal infinity-category, the
module of `f` is an inner fibration over the marked sets, every object of `B` is the marked entry
of an object with no acting points, and a coCartesian edge between such objects gives an
invertible edge of their marked entries.

## Main results

* `InfinityCat.functorModule.innerFibration_toBase`
* `InfinityCat.functorModule.exists_vertex`
* `InfinityCat.functorModule.exists_invertibleEdge_marked`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.functorModule

variable {V B : SSet.{u}} {qV : V ⟶ NFin.{u}} {qB : B ⟶ NFin.{u}} {f : V ⟶ B}

/-- The module of a map over pointed finite sets is an inner fibration over the marked sets. -/
theorem innerFibration_toBase (hB : IsCoCartesianFibration qB) (hV : InnerFibration qV)
    (hf : f ≫ qB = qV) : InnerFibration (toBase qB f) := by
  let G : NMarked.{u} Unit ⟶ NFin.{u} := nerveMap MarkedFin.collapse
  let P : SSet.{u} := pullback qV G
  let t : selfModule qB ⟶ pullback qB G :=
    TransformationArrows.finish qB MarkedFin.forgetMarked
  let g : P ⟶ pullback qB G :=
    pullback.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _) (by
      rw [Category.assoc, hf, pullback.condition])
  have ht : t ≫ pullback.fst _ _ = selfModule.toAlgebra qB :=
    TransformationArrows.finish_fst qB MarkedFin.forgetMarked
  have hts : t ≫ pullback.snd _ _ = selfModule.toBase qB :=
    TransformationArrows.finish_snd qB MarkedFin.forgetMarked
  have htG : selfModule.toAlgebra qB ≫ qB = selfModule.toBase qB ≫ G :=
    (congrArg (· ≫ qB) ht.symm).trans (((Category.assoc _ _ _).trans
      (congrArg (t ≫ ·) pullback.condition)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ G) hts)))
  let s : functorModule qB f ⟶ P :=
    pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ selfModule.toBase qB)
      (((congrArg (pullback.snd _ _ ≫ ·) hf.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ qB) pullback.condition.symm).trans (Category.assoc _ _ _)))).trans
        ((congrArg (pullback.fst _ _ ≫ ·) htG).trans (Category.assoc _ _ _).symm))
  have hs₁ : s ≫ pullback.fst _ _ = pullback.snd _ _ := pullback.lift_fst _ _ _
  have hs₂ : s ≫ pullback.snd _ _ = toBase qB f := pullback.lift_snd _ _ _
  have hg₁ : g ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f := pullback.lift_fst _ _ _
  have hg₂ : g ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hP : IsPullback (pullback.fst qV G) g f (pullback.fst qB G) := by
    refine IsPullback.of_bot ?_ hg₁.symm (IsPullback.of_hasPullback qB G)
    rw [hg₂, hf]
    exact IsPullback.of_hasPullback qV G
  have hF : IsPullback (s ≫ pullback.fst qV G)
      (pullback.fst (selfModule.toAlgebra qB) f) f (t ≫ pullback.fst qB G) := by
    rw [hs₁, ht]
    exact (IsPullback.of_hasPullback (selfModule.toAlgebra qB) f).flip
  have hw : s ≫ g = pullback.fst (selfModule.toAlgebra qB) f ≫ t := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hg₁, ← Category.assoc, hs₁, ht]
      exact pullback.condition.symm
    · rw [Category.assoc, Category.assoc, hg₂, hs₂, hts]
      rfl
  have := Straightening.innerFibration_of_isPullback (IsPullback.of_right hF hw hP).flip
    (TransformationArrows.innerFibration_finish (α := MarkedFin.forgetMarked) hB)
  have := Straightening.innerFibration_of_isPullback (IsPullback.of_hasPullback qV G) hV
  rw [← hs₂]
  exact ⟨MorphismProperty.comp_mem _ _ _ InnerFibration.mem InnerFibration.mem⟩

/-- The marked entry of an object. -/
noncomputable abbrev marked (qB : B ⟶ NFin.{u}) (f : V ⟶ B) : functorModule qB f ⟶ B :=
  pullback.fst _ _ ≫ selfModule.arrow qB ≫ arrowEnd B 0

/-- The marked entry lies over the marked set with its marked point kept. -/
theorem marked_comp (qB : B ⟶ NFin.{u}) (f : V ⟶ B) :
    marked qB f ≫ qB = toBase qB f ≫ nerveMap MarkedFin.withMarked := by
  rw [marked, toBase]
  simp only [Category.assoc]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (pullback.fst (selfModule.toAlgebra qB) f ≫ ·) ?_
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ qB)
    (TransformationArrows.ι₀_homotopy qB MarkedFin.forgetMarked).symm).trans
      (Category.assoc _ _ _))).trans
    ((congrArg (ι₀ ≫ ·) (TransformationArrows.homotopy_comp qB MarkedFin.forgetMarked)).trans
      (by rw [ι₀_comp_assoc, ι₀_nerveHomotopy]; rfl))

/-- The marked entry of an object with no acting points is one object. -/
theorem marked_mem_underlying (qB : B ⟶ NFin.{u}) (f : V ⟶ B) {w : (functorModule qB f) _⦋0⦌}
    (hw : (toBase qB f).app _ w = NMarked.pt.{u} (ι := Unit) 0) :
    (marked qB f).app _ w ∈ (underlying qB).obj (op ⦋0⦌) :=
  (vertex_mem_fibre_iff qB (NFin.pt.{u} 1) _).2 (by
    have e : (nerveMap MarkedFin.withMarked).app (op ⦋0⦌) (NMarked.pt.{u} (ι := Unit) 0) =
        NFin.pt.{u} 1 := ComposableArrows.ext₀ rfl
    refine Eq.trans ?_ ((congrArg ((nerveMap MarkedFin.withMarked).app (op ⦋0⦌)) hw).trans e)
    exact (NatTrans.comp_app_apply (marked qB f) qB _ _).symm.trans
      ((congrArg (fun z : functorModule qB f ⟶ NFin.{u} => z.app (op ⦋0⦌) w)
        (marked_comp qB f)).trans (NatTrans.comp_app_apply _ _ _ _)))

/-- Every object of `B` is the marked entry of an object with no acting points. -/
theorem exists_vertex (hB : IsSymmetricMonoidal qB) (hf : f ≫ qB = qV) {v : V _⦋0⦌}
    (hv : qV.app _ v = NFin.pt 0) {x : B _⦋0⦌} (hx : qB.app _ x = NFin.pt 1) :
    ∃ w : (functorModule qB f) _⦋0⦌,
      (toBase qB f).app _ w = NMarked.pt.{u} (ι := Unit) 0 ∧ (marked qB f).app _ w = x := by
  let C : SymmetricMonoidalInfinityCategory.{u} := ⟨B, qB, hB⟩
  have hc := hB.isCoCartesianFibration
  have := hc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory B := quasicategory_of_innerFibration qB
  let φ : FinPtd.of.{u} 1 ⟶ FinPtd.of.{u} 0 := MarkedPos.forgetKept 0
  obtain ⟨e, he₁, he₂, hec⟩ := hc.2 x
    (show NFin.{u} _⦋1⦌ from ComposableArrows.mk₁ φ)
    ((ComposableArrows.ext₀ rfl :
      (nerve FinPtd.{u}).δ 1 (ComposableArrows.mk₁ φ) = NFin.pt 1).trans hx.symm)
  have hz : qB.app _ (B.δ 0 e) = NFin.pt 0 := by
    rw [SSet.δ_naturality_apply, he₂]
    exact ComposableArrows.ext₀ rfl
  have hfv : qB.app _ (f.app _ v) = NFin.pt 0 := by
    rw [← NatTrans.comp_app_apply, hf, hv]
  let z : (fibre qB (NFin.pt 0) : SSet.{u}) _⦋0⦌ := ⟨_, (vertex_mem_fibre_iff _ _ _).2 hz⟩
  let z' : (fibre qB (NFin.pt 0) : SSet.{u}) _⦋0⦌ := ⟨_, (vertex_mem_fibre_iff _ _ _).2 hfv⟩
  have hfin : ∀ a : (fibre qB (NFin.pt 0) : SSet.{u}) _⦋0⦌, IsStronglyFinal a :=
    fun a n σ _ => Operators.exists_extension_fibre_zero C _ σ
  obtain ⟨c⟩ := (hfin z').nonempty_edge z
  have hci := (hfin z).isInvertibleEdge (hfin z') c
  let ci : Edge z.1 z'.1 := c.map (fibre qB (NFin.pt 0)).ι
  have hci' : IsInvertibleEdge ci := hci.map _
  have hcb : qB.app _ ci.edge = NFin.σ 0 (NFin.pt.{u} 0) := by
    obtain ⟨ψ, hψ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 c.edge.2
    refine hψ.symm.trans ?_
    rw [Subsingleton.elim ψ (SimplexCategory.σ (0 : Fin 1))]
    rfl
  have hcc := Straightening.isCoCartesianEdge_of_vertical_invertible hc ci hci' hcb
  let E : Edge x z.1 := Edge.mk e he₁ rfl
  let τ : Edge (qB.app _ x) (qB.app _ z'.1) :=
    Edge.mk (qB.app _ e) ((E.map qB).src_eq) ((E.map qB).tgt_eq.trans (hz.trans hfv.symm))
  have hτ : Edge.CompStruct (E.map qB) (ci.map qB) τ := by
    refine Edge.CompStruct.mk (NFin.{u}.σ 1 (qB.app _ e))
      (δ_comp_σ_succ_apply (i := (1 : Fin 2)) _) ?_ (δ_comp_σ_self_apply (i := (1 : Fin 2)) _)
    refine (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by simp) _).trans ?_
    exact (congrArg (NFin.σ 0) ((E.map qB).tgt_eq.trans hz)).trans hcb.symm
  obtain ⟨l, hlτ, ⟨T⟩⟩ := exists_compStruct_over E ci hτ
  have hl : IsCoCartesianEdge qB l.edge := T.d₁ ▸
    Straightening.isCoCartesianEdge_long hc T.simplex (T.d₂.symm ▸ hec) (T.d₀.symm ▸ hcc)
  have hlb : qB.app _ l.edge = ComposableArrows.mk₁ φ := hlτ.trans he₂
  let h : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ B := snd _ _ ≫ SSet.yonedaEquiv.symm l.edge
  let m : (NMarked.{u} Unit) _⦋0⦌ := NMarked.pt.{u} (ι := Unit) 0
  have hh : h ≫ qB = (SSet.const m : (Δ[0] : SSet.{u}) ⟶ NMarked.{u} Unit) ▷ Δ[1] ≫
      nerveHomotopy MarkedFin.forgetMarked := by
    rw [Category.assoc, SSet.yonedaEquiv_symm_comp, hlb]
    refine Eq.trans (congrArg (snd _ _ ≫ ·) ((Equiv.symm_apply_eq _).2
      (component_nerveHomotopy MarkedFin.forgetMarked (MarkedFin.of.{u} 0)).symm)) ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine congrArg (· ≫ nerveHomotopy MarkedFin.forgetMarked) ?_
    refine (comp_lift _ _ _).trans (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · refine (lift_fst _ _).trans (((SSet.comp_const _ _).trans ?_).trans
        (whiskerRight_fst _ _).symm)
      exact (SSet.comp_const _ _).symm
    · exact (lift_snd _ _).trans ((Category.comp_id _).trans (whiskerRight_snd _ _).symm)
  let a : (Δ[0] : SSet.{u}) ⟶ selfModule qB := TransformationArrows.mk h (SSet.const m) hh
    (fun k => by rw [component_snd_yonedaEquiv_symm]; exact hl)
  have ha : a ▷ Δ[1] ≫ TransformationArrows.homotopy qB MarkedFin.forgetMarked = h :=
    TransformationArrows.mk_homotopy _ _ _ _
  have ha₁ : a ≫ selfModule.toAlgebra qB = SSet.const v ≫ f := by
    rw [SSet.const_comp, selfModule.toAlgebra]
    refine Eq.trans (congrArg (a ≫ ·)
      (TransformationArrows.ι₁_homotopy qB MarkedFin.forgetMarked).symm) ?_
    refine (ι₁_comp_assoc a _).symm.trans ((congrArg (ι₁ ≫ ·) ha).trans ?_)
    rw [ι₁_snd_yonedaEquiv_symm, l.tgt_eq]
  have ha₀ : a ≫ selfModule.arrow qB ≫ arrowEnd B 0 = SSet.const x := by
    refine Eq.trans (congrArg (a ≫ ·)
      (TransformationArrows.ι₀_homotopy qB MarkedFin.forgetMarked).symm) ?_
    refine (ι₀_comp_assoc a _).symm.trans ((congrArg (ι₀ ≫ ·) ha).trans ?_)
    rw [ι₀_snd_yonedaEquiv_symm, l.src_eq]
  let b : (Δ[0] : SSet.{u}) ⟶ functorModule qB f := pullback.lift a (SSet.const v) ha₁
  let k₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine ⟨b.app _ k₀, ?_, ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (show b ≫ toBase qB f = SSet.const m by
        rw [toBase, pullback.lift_fst_assoc]
        exact TransformationArrows.mk_toBase _ _ _ _) (op ⦋0⦌)) k₀).trans ?_
    exact InfinityCat.const_app_zero m k₀
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (show b ≫ marked qB f = SSet.const x by
        rw [marked, pullback.lift_fst_assoc, ha₀]) (op ⦋0⦌)) k₀).trans ?_
    exact InfinityCat.const_app_zero x k₀

/-- A coCartesian edge between objects with no acting points gives an invertible edge between
their marked entries, over a degenerate edge. -/
theorem exists_invertibleEdge_marked (hB : IsCoCartesianFibration qB) (hV : InnerFibration qV)
    (hf : f ≫ qB = qV) {e : (functorModule qB f) _⦋1⦌}
    (he : (toBase qB f).app _ e = (NMarked.forgetEdge Unit 0).edge)
    (hc : IsCoCartesianEdge (toBase qB f) e) :
    B.IsInvertibleEdge ((marked qB f).app _ e) ∧
      qB.app _ ((marked qB f).app _ e) = NFin.σ 0 (NFin.pt.{u} 1) := by
  have hinner := innerFibration_toBase hB hV hf
  have hid : (NMarked.forgetEdge.{u} Unit 0).edge =
      (NMarked.{u} Unit).σ 0 (NMarked.pt 0) := by
    refine Eq.trans ?_ (nerve.σ₀_mk₀_eq (MarkedFin.of.{u} (ι := Unit) 0)).symm
    exact congrArg ComposableArrows.mk₁ (funext fun i : Fin 0 => i.elim0)
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have hb : (NMarked.{u} Unit).IsInvertibleEdge ((toBase qB f).app _ e) := by
    rw [he, hid]
    exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
  obtain ⟨I⟩ := IsCoCartesianEdge.isInvertibleEdge_of_base hinner (Edge.mk' e) hc hb
  refine ⟨⟨(I.map (marked qB f)).ofEq rfl⟩, ?_⟩
  have hm := marked_comp qB f
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hm (op ⦋1⦌)) e).trans ?_
  refine (congrArg ((nerveMap MarkedFin.withMarked).app (op ⦋1⦌)) (he.trans hid)).trans ?_
  refine (SSet.σ_naturality_apply (nerveMap MarkedFin.withMarked.{u}) 0 _).trans ?_
  exact congrArg (NFin.σ 0) (ComposableArrows.ext₀ rfl)

end InfinityCat.functorModule
