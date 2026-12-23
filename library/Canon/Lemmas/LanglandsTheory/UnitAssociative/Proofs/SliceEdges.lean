import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceDGPoints

/-!
# Edges of points of slices

An edge of points of a de Rham prestack is given by its morphism of classical points and its edge
of algebras.  So an edge over an identity of algebras into a point under a point `v` lifts to the
slice under `v`, with its start lifted.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.2, 2.1.

## Main results

* `LanglandsTheory.edge_eq_of_classical`: edges from their morphisms and algebras;
* `LanglandsTheory.map_eq_eqToHom_of_classical`: over a degenerate edge the morphism is vertical;
* `LanglandsTheory.exists_slicePoint_edge`: **lifts of edges to a slice**.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat DerivedGeometry LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] {W V : ClassicalPrestack k}

/-- Edges of points with one morphism of classical points and one edge of algebras are equal. -/
theorem edge_eq_of_classical {x y : (Prestack.dgPoints W.deRham : SSet.{u + 1}) _⦋1⦌}
    (h₁ : (ClassicalPrestack.classicalPoints W).app _ x =
      (ClassicalPrestack.classicalPoints W).app _ y)
    (h₂ : (Prestack.dgPoints.algebra W.deRham).app _ x =
      (Prestack.dgPoints.algebra W.deRham).app _ y) : x = y :=
  Types.ext_of_isPullback
    ((ClassicalPrestack.isPullback_classicalPoints W).map ((evaluation _ _).obj (op ⦋1⦌))) h₁ h₂

/-- The morphism of classical points of an edge over a degenerate edge of algebras is vertical. -/
theorem map_eq_eqToHom_of_classical {x y : (Prestack.dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌}
    (e : Edge x y) (he : (Prestack.dgPoints.algebra W.deRham).app _ e.edge =
      (DGAlgebra k).σ 0 ((Prestack.dgPoints.algebra W.deRham).app _ x))
    {a b : W.obj} {θ : a ⟶ b}
    (hθ : (ClassicalPrestack.classicalPoints W).app _ e.edge = ComposableArrows.mk₁ θ) :
    ∃ h : W.p.obj a = W.p.obj b, W.p.map θ = eqToHom h := by
  let r := ClosedSupport.dgReducedPiZero k
  let c := r.app _ ((Prestack.dgPoints.algebra W.deRham).app _ x)
  have hsq : ∀ {A B C D : SSet.{u + 1}} {f : A ⟶ B} {g : B ⟶ D} {f' : A ⟶ C} {g' : C ⟶ D},
      f ≫ g = f' ≫ g' → ∀ z : A _⦋1⦌, g.app _ (f.app _ z) = g'.app _ (f'.app _ z) :=
    fun h => ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌))
  have h₁ : (nerveMap W.p).app (op ⦋1⦌) (ComposableArrows.mk₁ θ) = (nerve _).σ 0 c :=
    ((congrArg ((nerveMap W.p).app (op ⦋1⦌)) hθ.symm).trans
      (hsq (ClassicalPrestack.isPullback_classicalPoints W).w e.edge)).trans
      ((congrArg (r.app _) he).trans (SSet.σ_naturality_apply r 0 _))
  have h₃ : (nerve (CommAlgCat.{u} k)).σ 0 c = ComposableArrows.mk₁ (𝟙 (c.obj 0)) :=
    (congrArg ((nerve _).σ 0)
      (ComposableArrows.ext₀ rfl : c = ComposableArrows.mk₀ (c.obj 0))).trans (nerve.σ₀_mk₀_eq _)
  have h₂ : ComposableArrows.mk₁ (W.p.map θ) = ComposableArrows.mk₁ (𝟙 (c.obj 0)) :=
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm :
      ComposableArrows.mk₁ (W.p.map θ) = (nerveMap W.p).app (op ⦋1⦌) (ComposableArrows.mk₁ θ)).trans
      (h₁.trans h₃)
  have h := CategoryTheory.Functor.congr_hom h₂ (homOfLE (Fin.zero_le (1 : Fin 2)))
  have ha : W.p.obj a = c.obj 0 := congrArg (fun z => z.obj 0) h₂
  have hb : W.p.obj b = c.obj 0 := congrArg (fun z => z.obj 1) h₂
  refine ⟨ha.trans hb.symm, ?_⟩
  change W.p.map θ = _ ≫ 𝟙 _ ≫ _ at h
  exact h.trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))

/-- **Lifts of edges to a slice**: a point with an edge over an identity of algebras from its image
to the image of a point of the slice base lifts to the slice, with the edge. -/
theorem exists_slicePoint_edge [CharZero k] (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory)
    {v : V.obj} {z : (Prestack.dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌}
    {b : (Prestack.dgPoints (sliceBase v).deRham : SSet.{u + 1}) _⦋0⦌}
    {y : (Prestack.dgPoints V.deRham : SSet.{u + 1}) _⦋0⦌}
    (hb : (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (ClassicalPrestack.elementsProj V
      (coyoneda.obj (op v))))).app _ b = y)
    {g : v ⟶ ClassicalPrestack.classicalPointAt y}
    (hg : ClassicalPrestack.classicalPointAt b =
      (⟨ClassicalPrestack.classicalPointAt y, g⟩ : (coyoneda.obj (op v)).Elements))
    (e : Edge ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap F)).app _ z) y)
    (he : (Prestack.dgPoints.algebra V.deRham).app _ e.edge =
      (DGAlgebra k).σ 0 ((Prestack.dgPoints.algebra W.deRham).app _ z))
    {θ : F.obj (ClassicalPrestack.classicalPointAt z) ⟶ ClassicalPrestack.classicalPointAt y}
    (hθ : (ClassicalPrestack.classicalPoints V).app _ e.edge = ComposableArrows.mk₁ θ) :
    ∃ (q : (Prestack.dgPoints (sliceTotal F v).deRham : SSet.{u + 1}) _⦋0⦌)
      (g' : v ⟶ F.obj (ClassicalPrestack.classicalPointAt z)),
      (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (ClassicalPrestack.elementsProj W
          (F.toFunctor ⋙ coyoneda.obj (op v))))).app _ q = z ∧
        ClassicalPrestack.classicalPointAt q =
          (⟨ClassicalPrestack.classicalPointAt z, g'⟩ :
            (F.toFunctor ⋙ coyoneda.obj (op v)).Elements) ∧
        g' ≫ θ = g ∧
        (Prestack.dgPoints.algebra (sliceTotal F v).deRham).app _ q =
          (Prestack.dgPoints.algebra W.deRham).app _ z ∧
        ∃ c : Edge ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (sliceMap F v))).app _ q) b,
          (Prestack.dgPoints.algebra (sliceBase v).deRham).app _ c.edge =
            (DGAlgebra k).σ 0 ((Prestack.dgPoints.algebra W.deRham).app _ z) ∧
          (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (ClassicalPrestack.elementsProj V
            (coyoneda.obj (op v))))).app _ c.edge = e.edge := by
  have hz := algebra_dgPointsMap (ClassicalPrestack.deRhamMap F) z
  obtain ⟨hv, hθ'⟩ := map_eq_eqToHom_of_classical e (he.trans (congrArg _ hz.symm)) hθ
  obtain ⟨q, g', hq, hqc, hg', hqa⟩ := exists_dgPoint_slice F z g θ hv hθ'
  let s := ClassicalPrestack.elementsProj V (coyoneda.obj (op v))
  let x := (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (sliceMap F v))).app _ q
  have hx : ClassicalPrestack.classicalPointAt x =
      (⟨F.obj (ClassicalPrestack.classicalPointAt z), g'⟩ : (coyoneda.obj (op v)).Elements) :=
    (classicalPointAt_dgPointsMap _ q).trans (congrArg (sliceMap F v).obj hqc)
  let θ₁ := CategoryOfElements.homMk
    (⟨F.obj (ClassicalPrestack.classicalPointAt z), g'⟩ : (coyoneda.obj (op v)).Elements)
    (⟨ClassicalPrestack.classicalPointAt y, g⟩ : (coyoneda.obj (op v)).Elements) θ hg'
  let θ₂ : ClassicalPrestack.classicalPointAt x ⟶ ClassicalPrestack.classicalPointAt b :=
    eqToHom hx ≫ θ₁ ≫ eqToHom hg.symm
  have hxa : (Prestack.dgPoints.algebra (sliceBase v).deRham).app _ x =
      (Prestack.dgPoints.algebra W.deRham).app _ z := (algebra_dgPointsMap _ q).trans hqa
  have hba : (Prestack.dgPoints.algebra (sliceBase v).deRham).app _ b =
      (Prestack.dgPoints.algebra W.deRham).app _ z :=
    ((algebra_dgPointsMap _ b).symm.trans (congrArg _ hb)).trans
      ((congrArg _ e.tgt_eq.symm).trans ((SSet.δ_naturality_apply _ 0 _).trans
        ((congrArg _ he).trans (SSet.δ_comp_σ_self_apply (S := DGAlgebra k) (i := (0 : Fin 1)) _))))
  have hp : (sliceBase v).p.map θ₂ = eqToHom
      ((congrArg (sliceBase v).p.obj hx).trans
        (hv.trans (congrArg (sliceBase v).p.obj hg.symm))) := by
    have h₁ : (sliceBase v).p.map θ₁ = eqToHom hv := hθ'
    exact ((sliceBase v).p.map_comp _ _).trans ((congrArg₂ (· ≫ ·) (eqToHom_map _ hx)
      ((((sliceBase v).p.map_comp _ _).trans (congrArg₂ (· ≫ ·) h₁ (eqToHom_map _ hg.symm))).trans
        (eqToHom_trans _ _))).trans (eqToHom_trans _ _))
  have hnv : ∀ w : (Prestack.dgPoints (sliceBase v).deRham : SSet.{u + 1}) _⦋0⦌,
      nerveEquiv.symm (ClassicalPrestack.classicalPointAt w) =
        (ClassicalPrestack.classicalPoints (sliceBase v)).app _ w :=
    fun w => nerveEquiv.symm_apply_apply _
  let a := (nerve.edgeMk θ₂).ofEq (hnv x) (hnv b)
  obtain ⟨c, hc₁, hc₂⟩ : ∃ c : Edge x b,
      (ClassicalPrestack.classicalPoints (sliceBase v)).app _ c.edge = a.edge ∧
      (Prestack.dgPoints.algebra (sliceBase v).deRham).app _ c.edge =
        (DGAlgebra k).σ 0 ((Prestack.dgPoints.algebra W.deRham).app _ z) := by
    let P := ClassicalPrestack.isPullback_classicalPoints (sliceBase v)
    obtain ⟨c, hc₁, hc₂⟩ := Types.exists_of_isPullback
      (P.map ((evaluation _ _).obj (op ⦋1⦌))) a.edge
      ((DGAlgebra k).σ 0 ((Prestack.dgPoints.algebra W.deRham).app _ z)) (by
        refine (ClassicalPrestack.nerveMap_app_edgeMk_of_eqToHom _ θ₂ _ hp).trans ?_
        refine Eq.trans ?_ (SSet.σ_naturality_apply (ClosedSupport.dgReducedPiZero k) 0 _).symm
        refine congrArg ((nerve _).σ 0) ((congrArg _ (hnv x)).trans ?_)
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app P.w (op ⦋0⦌)) x).trans
          (congrArg ((ClosedSupport.dgReducedPiZero k).app (op ⦋0⦌)) hxa))
    have hc₁' : (ClassicalPrestack.classicalPoints (sliceBase v)).app _ c = a.edge := hc₁
    have hc₂' : (Prestack.dgPoints.algebra (sliceBase v).deRham).app _ c =
        (DGAlgebra k).σ 0 ((Prestack.dgPoints.algebra W.deRham).app _ z) := hc₂
    have P₀ := P.map ((evaluation _ _).obj (op ⦋0⦌))
    refine ⟨Edge.mk c (Types.ext_of_isPullback P₀ ?_ ?_) (Types.ext_of_isPullback P₀ ?_ ?_),
      hc₁', hc₂'⟩
    · exact (SSet.δ_naturality_apply (ClassicalPrestack.classicalPoints (sliceBase v))
        1 c).trans ((congrArg _ hc₁').trans a.src_eq)
    · exact (SSet.δ_naturality_apply (Prestack.dgPoints.algebra (sliceBase v).deRham) 1 c).trans
        ((congrArg _ hc₂').trans
        ((SSet.δ_comp_σ_succ_apply (S := DGAlgebra k) (i := (0 : Fin 1)) _).trans hxa.symm))
    · exact (SSet.δ_naturality_apply (ClassicalPrestack.classicalPoints (sliceBase v))
        0 c).trans ((congrArg _ hc₁').trans a.tgt_eq)
    · exact (SSet.δ_naturality_apply (Prestack.dgPoints.algebra (sliceBase v).deRham) 0 c).trans
        ((congrArg _ hc₂').trans
        ((SSet.δ_comp_σ_self_apply (S := DGAlgebra k) (i := (0 : Fin 1)) _).trans hba.symm))
  refine ⟨q, g', hq, hqc, hg', hqa, c, hc₂, edge_eq_of_classical ?_ ?_⟩
  · refine ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (ClassicalPrestack.dgPointsMap_classicalPoints s) (op ⦋1⦌)) c.edge).trans
        ((congrArg ((ClassicalPrestack.pointsMap s).app _) hc₁).trans ?_)).trans hθ.symm
    have hs : ∀ {p p' : (coyoneda.obj (op v)).Elements} (h : p = p'),
        (CategoryOfElements.π _).map (eqToHom h) = eqToHom (congrArg (·.1) h) :=
      fun h => eqToHom_map _ h
    refine ComposableArrows.ext₁ (congrArg (fun p : (coyoneda.obj (op v)).Elements => p.1) hx)
      (congrArg (fun p : (coyoneda.obj (op v)).Elements => p.1) hg) ?_
    exact ((CategoryOfElements.π _).map_comp _ _).trans
      (congrArg₂ (· ≫ ·) (hs hx)
        (((CategoryOfElements.π _).map_comp _ _).trans (congrArg (_ ≫ ·) (hs hg.symm))))
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Prestack.dgPointsMap_algebra _) (op ⦋1⦌)) c.edge).trans (hc₂.trans he.symm)

end LanglandsTheory

end
