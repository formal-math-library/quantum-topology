import Canon.InfinityCat.ExternalEvaluation
import Canon.Lemmas.InfinityCat.EvaluationExtension
import Canon.Lemmas.InfinityCat.Operators.PointwiseTensor
import Canon.Lemmas.InfinityCat.TwoCellComponents

/-!
# Interchanges have the same components

Let evaluation at `S` be an equivalence from the colimit-preserving functors `U ⟶ T` to `T`.  A
transformation of such functors is then fixed by its component at `S`.  Applied to the two copies
of `U` one after the other, this shows that the components of an interchange are fixed up to
homotopy by those at the pair of spheres, hence by the unitors, and so is an exterior product of
two evaluations.

See more: Gaitsgory–Rozenblyum, Chapter 1, Sections 6.1 and 7.4.

## Main results

* `InfinityCat.TwoCells.app_eq_of_evaluation`: transformations are fixed by the component at `S`.
* `InfinityCat.IsInterchange.app_eq`: interchanges have homotopic components.
* `InfinityCat.IsExternalEvaluation.IsComposite.homMk_eq`: exterior products are homotopic.
* `InfinityCat.IsExternalEvaluation.IsComposite.exists_triangle`: that of two unitors is the unitor.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

open TwoCells (timesQCat rowMap pointQCat)

namespace TwoCells

/-- A 2-cell between functors out of the point is fixed by its component. -/
theorem eq_of_app_eq_pointQCat {D : SSet.QCat.{u}} {f g : pointQCat ⟶ D} {m n : f ⟶ g}
    (v : pointQCat.{u}.obj _⦋0⦌) (h : app m v = app n v) : m = n := by
  have : Quasicategory D.obj := D.property
  obtain ⟨a, a₀, a₁, rfl⟩ := exists_twoCell_eq m
  obtain ⟨b, b₀, b₁, rfl⟩ := exists_twoCell_eq n
  rw [app_twoCell, app_twoCell] at h
  obtain ⟨t⟩ := (nonempty_compStruct_iff (componentEdge a a₀ a₁ v) (Edge.id _)
    (componentEdge b b₀ b₁ v)).2
    ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans h))
  have key : ∀ c : pointQCat.{u}.obj ⊗ Δ[1] ⟶ D.obj,
      snd _ _ ≫ lift (SSet.const v) (𝟙 Δ[1]) ≫ c = c := fun c => by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c) ?_).trans (Category.id_comp c))
    exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  let σ : pointQCat.{u}.obj ⊗ Δ[2] ⟶ D.obj := snd _ _ ≫ SSet.yonedaEquiv.symm t.simplex
  have face : ∀ (i : Fin 3) (c : pointQCat.{u}.obj ⊗ Δ[1] ⟶ D.obj),
      D.obj.δ i t.simplex = SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ c) →
      (pointQCat.{u}.obj ◁ stdSimplex.δ i) ≫ σ = c := fun i c hc => by
    rw [whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
    refine Eq.trans ?_ (key c)
    refine congrArg (snd _ _ ≫ ·) ?_
    exact (congrArg SSet.yonedaEquiv.symm hc).trans (Equiv.symm_apply_apply _ _)
  refine (Category.comp_id _).symm.trans
    ((congrArg (_ ≫ ·) (twoCell_fst g (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).symm).trans
      ((twoCell_comp_twoCell_iff a _ b a₀ a₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) b₀ b₁).2
        ⟨σ, face 2 a t.d₂, face 0 _ ?_, face 1 b t.d₁⟩))
  exact t.d₀.trans
    (congrArg Edge.edge (componentEdge_fst g v (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _))).symm

/-- **Transformations are fixed by their component at `S`.** -/
theorem app_eq_of_evaluation {U T : SSet.QCat.{u}} {S : U.obj _⦋0⦌}
    (h : IsEquivalence ((cocontinuousFunctors.{w} U.obj T.obj).ι ≫ SSet.evalAt T.obj S))
    {f g : U ⟶ T} (hf : SSet.PreservesSmallColimits.{w} f.hom)
    (hg : SSet.PreservesSmallColimits.{w} g.hom) {m n : f ⟶ g} (e : app m S = app n S)
    (M : U.obj _⦋0⦌) : app m M = app n M := by
  let p : timesQCat U pointQCat ⟶ U := ObjectProperty.homMk (fst U.obj _)
  let v : pointQCat.{u}.obj _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hp : ∀ k : U ⟶ T, SSet.PreservesSmallColimits.{w} k.hom → ∀ y : pointQCat.{u}.obj _⦋0⦌,
      SSet.PreservesSmallColimits.{w} (lift (𝟙 U.obj) (SSet.const y) ≫ (p ≫ k).hom) :=
    fun k hk y => by
      change SSet.PreservesSmallColimits.{w} (lift (𝟙 U.obj) (SSet.const y) ≫ fst _ _ ≫ k.hom)
      rwa [lift_fst_assoc, Category.id_comp]
  have hS : ∀ x : U.obj _⦋0⦌, x = S → app m x = app n x := by
    rintro _ rfl
    exact e
  let r : pointQCat ⟶ timesQCat U pointQCat := rowMap pointQCat S
  let w' : (timesQCat U pointQCat).obj _⦋0⦌ := r.hom.app _ v
  have he : app (Bicategory.whiskerLeft p m) w' = app (Bicategory.whiskerLeft p n) w' :=
    (app_whiskerLeft p m w').trans ((hS _ (const_app_zero (X := pointQCat.{u}.obj) S v)).trans
      (app_whiskerLeft p n w').symm)
  have hr : Bicategory.whiskerLeft r (Bicategory.whiskerLeft p m) =
      Bicategory.whiskerLeft r (Bicategory.whiskerLeft p n) := by
    refine eq_of_app_eq_pointQCat v ?_
    exact (app_whiskerLeft r _ v).trans (he.trans (app_whiskerLeft r _ v).symm)
  have hmn : Bicategory.whiskerLeft p m = Bicategory.whiskerLeft p n :=
    (bijective_whiskerLeft_rowMap h (hp f hf) (hp g hg)).1 hr
  exact (app_whiskerLeft p m (M, v)).symm.trans
    ((congrArg (app · (M, v)) hmn).trans (app_whiskerLeft p n (M, v)))

end TwoCells

/-- Edges that complete the same pairs of triangles, the second of them invertible, are
homotopic. -/
theorem homMk_eq_of_triangles {X : SSet.{u}} [Quasicategory X] {a b : X _⦋0⦌} (e e' : Edge a b)
    {σ τ σ' τ' : X _⦋2⦌} (s₂ : X.δ 2 σ = X.δ 2 σ') (s₀ : X.δ 0 σ = X.δ 0 σ')
    (t₂ : X.δ 2 τ = e.edge) (t₂' : X.δ 2 τ' = e'.edge) (t₀ : X.δ 0 τ = X.δ 0 τ')
    (h : X.δ 1 σ = X.δ 1 τ) (h' : X.δ 1 σ' = X.δ 1 τ')
    {z : X _⦋0⦌} (c : Edge b z) (hc : c.edge = X.δ 0 τ) (hi : IsInvertibleEdge c) :
    HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated := by
  let r : Edge a z := Edge.mk (X.δ 1 τ)
    ((δ_comp_δ_self_apply (i := (1 : Fin 2)) τ).trans
      ((congrArg (X.δ 1) t₂).trans e.src_eq))
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) τ).symm.trans
      ((congrArg (X.δ 0) hc).symm.trans c.tgt_eq))
  let r' : Edge a z := Edge.mk (X.δ 1 τ')
    ((δ_comp_δ_self_apply (i := (1 : Fin 2)) τ').trans
      ((congrArg (X.δ 1) t₂').trans e'.src_eq))
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) τ').symm.trans
      ((congrArg (X.δ 0) (hc.trans t₀)).symm.trans c.tgt_eq))
  let f : Edge a (X.δ 0 (X.δ 2 σ)) := Edge.mk (X.δ 2 σ)
    ((δ_comp_δ_self_apply (i := (1 : Fin 2)) σ).symm.trans
      ((congrArg (X.δ 1) h).trans r.src_eq)) rfl
  let g : Edge (X.δ 0 (X.δ 2 σ)) z := Edge.mk (X.δ 0 σ)
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).trans ((congrArg (X.δ 0) h).trans r.tgt_eq))
  have k₁ := (TwoCells.nonempty_compStruct_iff f g r).1 ⟨Edge.CompStruct.mk σ rfl rfl h⟩
  have k₂ := (TwoCells.nonempty_compStruct_iff f g r').1
    ⟨Edge.CompStruct.mk σ' s₂.symm s₀.symm h'⟩
  have k₃ := (TwoCells.nonempty_compStruct_iff e c r).1 ⟨Edge.CompStruct.mk τ t₂ hc.symm rfl⟩
  have k₄ := (TwoCells.nonempty_compStruct_iff e' c r').1
    ⟨Edge.CompStruct.mk τ' t₂' (t₀.symm.trans hc.symm) rfl⟩
  have := (isInvertibleEdge_iff_isIso_class c).1 hi
  exact (cancel_mono (HomotopyCategory.homMk c.toTruncated)).1
    (k₃.trans ((k₁.symm.trans k₂).trans k₄.symm))

variable {U C D T : SSet.QCat.{u}} {S : U.obj _⦋0⦌} {aU : U.obj ⊗ U.obj ⟶ U.obj}
  {ηU : U.obj ⊗ Δ[1] ⟶ U.obj} {aC : U.obj ⊗ C.obj ⟶ C.obj} {ηC : C.obj ⊗ Δ[1] ⟶ C.obj}
  {aD : U.obj ⊗ D.obj ⟶ D.obj} {ηD : D.obj ⊗ Δ[1] ⟶ D.obj} {aT : U.obj ⊗ T.obj ⟶ T.obj}
  {ηT : T.obj ⊗ Δ[1] ⟶ T.obj} {P : C.obj ⊗ D.obj ⟶ T.obj}

/-- The source of interchanges. -/
abbrev interchangeSource (aU : U.obj ⊗ U.obj ⟶ U.obj) (aT : U.obj ⊗ T.obj ⟶ T.obj)
    (P : C.obj ⊗ D.obj ⟶ T.obj) : timesQCat (timesQCat U U) (timesQCat C D) ⟶ T :=
  ObjectProperty.homMk ((aU ⊗ₘ P) ≫ aT)

/-- The target of interchanges. -/
abbrev interchangeTarget (aC : U.obj ⊗ C.obj ⟶ C.obj) (aD : U.obj ⊗ D.obj ⟶ D.obj)
    (P : C.obj ⊗ D.obj ⟶ T.obj) : timesQCat (timesQCat U U) (timesQCat C D) ⟶ T :=
  ObjectProperty.homMk (tensorμ U.obj U.obj C.obj D.obj ≫ (aC ⊗ₘ aD) ≫ P)

/-- **Interchanges have homotopic components.** -/
theorem IsInterchange.app_eq
    (hev : IsEquivalence ((cocontinuousFunctors.{w} U.obj T.obj).ι ≫ SSet.evalAt T.obj S))
    (hU : PreservesColimitsInEachVariable.{w} aU) (hC : PreservesColimitsInEachVariable.{w} aC)
    (hD : PreservesColimitsInEachVariable.{w} aD) (hT : PreservesColimitsInEachVariable.{w} aT)
    (hP : PreservesColimitsInEachVariable.{w} P) (hηC : IsInvertibleTransformation ηC)
    (hηD : IsInvertibleTransformation ηD)
    {θ θ' : ((U.obj ⊗ U.obj) ⊗ (C.obj ⊗ D.obj)) ⊗ Δ[1] ⟶ T.obj}
    (h : IsInterchange S aU ηU aC ηC aD ηD aT ηT P θ)
    (h' : IsInterchange S aU ηU aC ηC aD ηD aT ηT P θ')
    (v : (timesQCat (timesQCat U U) (timesQCat C D)).obj _⦋0⦌) :
    TwoCells.app (TwoCells.twoCell (f := interchangeSource aU aT P)
        (g := interchangeTarget aC aD P) θ h.1 h.2.1) v =
      TwoCells.app (TwoCells.twoCell (f := interchangeSource aU aT P)
        (g := interchangeTarget aC aD P) θ' h'.1 h'.2.1) v := by
  have : Quasicategory T.obj := T.property
  let K := timesQCat (timesQCat U U) (timesQCat C D)
  let F : K ⟶ T := ObjectProperty.homMk ((aU ⊗ₘ P) ≫ aT)
  let G : K ⟶ T := ObjectProperty.homMk (tensorμ U.obj U.obj C.obj D.obj ≫ (aC ⊗ₘ aD) ≫ P)
  let m := TwoCells.twoCell (f := F) (g := G) θ h.1 h.2.1
  let n := TwoCells.twoCell (f := F) (g := G) θ' h'.1 h'.2.1
  change TwoCells.app m v = TwoCells.app n v
  obtain ⟨⟨M, N⟩, x, y⟩ := v
  let Same (k : K.obj _⦋0⦌) : Prop := TwoCells.app m k = TwoCells.app n k
  -- at the two spheres both are fixed by the unitors
  have base : Same ((S, S), (x, y)) := by
    obtain ⟨σ, τ, s₂, s₀, t₂, t₀, e⟩ := h.2.2.2 x y
    obtain ⟨σ', τ', s₂', s₀', t₂', t₀', e'⟩ := h'.2.2.2 x y
    let c₀ := (LocalizationExistence.pairEdge (Edge.mk' (componentSimplex ηC x))
      (Edge.mk' (componentSimplex ηD y))).map P
    have hc : IsInvertibleEdge c₀ := (Operators.isInvertibleEdge_of_fst_snd _
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' (componentSimplex ηC x)) rfl (hηC _))
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' (componentSimplex ηD y)) rfl (hηD _))).map P
    let z : T.obj _⦋0⦌ := T.obj.δ 0 (T.obj.δ 0 τ)
    let c : Edge (G.hom.app _ ((S, S), (x, y))) z := Edge.mk (T.obj.δ 0 τ)
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
        ((congrArg (T.obj.δ 0) t₂).trans (TwoCells.componentEdge (f := F) (g := G) θ h.1 h.2.1
          ((S, S), (x, y))).tgt_eq)) rfl
    refine (TwoCells.app_twoCell _ _ _ _).trans
      (Eq.trans ?_ (TwoCells.app_twoCell _ _ _ _).symm)
    exact homMk_eq_of_triangles _ _ (s₂.trans s₂'.symm) (s₀.trans s₀'.symm) t₂ t₂'
      (t₀.trans t₀'.symm) e e' c rfl
      (isInvertibleEdge_of_edge_eq (f := c₀) t₀.symm hc)
  -- then in each variable
  have step₁ : ∀ M' : U.obj _⦋0⦌, Same ((M', S), (x, y)) := fun M' => by
    let q : U ⟶ K := ObjectProperty.homMk
      (lift (lift (𝟙 U.obj) (SSet.const S)) (SSet.const ((x, y) : (timesQCat C D).obj _⦋0⦌)))
    have hq : ∀ k : U.obj _⦋0⦌, q.hom.app (op ⦋0⦌) k = ((k, S), (x, y)) := fun k =>
      Prod.ext (Prod.ext rfl (const_app_zero (X := U.obj) S k))
        (const_app_zero (X := U.obj) (Y := (timesQCat C D).obj) (x, y) k)
    have hf : SSet.PreservesSmallColimits.{w} (q ≫ F).hom := by
      have e : (q ≫ F).hom = tensorWith aU S ≫ tensorWith aT (P.app _ (x, y)) := by
        ext k a
        exact congrArg (fun t => aT.app k (aU.app k (a, _), t))
          (NatTrans.naturality_apply P _ ((x, y) : (C.obj ⊗ D.obj : SSet.{u}) _⦋0⦌))
      rw [e]
      exact PresentableObj.preservesSmallColimits_comp (hU.1 S) (hT.1 _)
    have hg : SSet.PreservesSmallColimits.{w} (q ≫ G).hom := by
      have e : (q ≫ G).hom = tensorWith aC x ≫
          lift (𝟙 C.obj) (SSet.const (aD.app (op ⦋0⦌) (S, y))) ≫ P := by
        ext k a
        exact congrArg (fun t => P.app k (aC.app k (a, _), t))
          (NatTrans.naturality_apply aD _ ((S, y) : (U.obj ⊗ D.obj : SSet.{u}) _⦋0⦌))
      rw [e]
      exact PresentableObj.preservesSmallColimits_comp (hC.1 x) (hP.1 _)
    have hw : ∀ k, TwoCells.app (Bicategory.whiskerLeft q m) k =
        TwoCells.app (Bicategory.whiskerLeft q n) k ↔ Same (q.hom.app _ k) := fun k => by
      rw [TwoCells.app_whiskerLeft, TwoCells.app_whiskerLeft]
      exact Iff.rfl
    exact hq M' ▸ (hw M').1 (TwoCells.app_eq_of_evaluation hev hf hg
      ((hw S).2 ((hq S).symm ▸ base)) M')
  let r : U ⟶ K := ObjectProperty.homMk
    (lift (lift (SSet.const M) (𝟙 U.obj)) (SSet.const ((x, y) : (timesQCat C D).obj _⦋0⦌)))
  have hr : ∀ k : U.obj _⦋0⦌, r.hom.app (op ⦋0⦌) k = ((M, k), (x, y)) := fun k =>
    Prod.ext (Prod.ext (const_app_zero (X := U.obj) M k) rfl)
      (const_app_zero (X := U.obj) (Y := (timesQCat C D).obj) (x, y) k)
  have hf : SSet.PreservesSmallColimits.{w} (r ≫ F).hom := by
    have e : (r ≫ F).hom =
        (lift (SSet.const M) (𝟙 U.obj) ≫ aU) ≫ tensorWith aT (P.app _ (x, y)) := by
      ext k a
      exact congrArg (fun t => aT.app k (aU.app k (_, a), t))
        (NatTrans.naturality_apply P _ ((x, y) : (C.obj ⊗ D.obj : SSet.{u}) _⦋0⦌))
    rw [e]
    exact PresentableObj.preservesSmallColimits_comp (hU.2 M) (hT.1 _)
  have hg : SSet.PreservesSmallColimits.{w} (r ≫ G).hom := by
    have e : (r ≫ G).hom = tensorWith aD y ≫
        lift (SSet.const (aC.app (op ⦋0⦌) (M, x))) (𝟙 D.obj) ≫ P := by
      ext k a
      exact congrArg (fun t => P.app k (t, aD.app k (a, _)))
        (NatTrans.naturality_apply aC _ ((M, x) : (U.obj ⊗ C.obj : SSet.{u}) _⦋0⦌))
    rw [e]
    exact PresentableObj.preservesSmallColimits_comp (hD.1 y) (hP.2 _)
  have hw : ∀ k, TwoCells.app (Bicategory.whiskerLeft r m) k =
      TwoCells.app (Bicategory.whiskerLeft r n) k ↔ Same (r.hom.app _ k) := fun k => by
    rw [TwoCells.app_whiskerLeft, TwoCells.app_whiskerLeft]
    exact Iff.rfl
  exact hr N ▸ (hw N).1 (TwoCells.app_eq_of_evaluation hev hf hg
    ((hw S).2 ((hr S).symm ▸ step₁ M)) N)

/-- A composite of a component of an interchange with the product of two edges, in the homotopy
category. -/
theorem IsInterchange.app_comp {θ : ((U.obj ⊗ U.obj) ⊗ (C.obj ⊗ D.obj)) ⊗ Δ[1] ⟶ T.obj}
    (h : IsInterchange S aU ηU aC ηC aD ηD aT ηT P θ) {M N : U.obj _⦋0⦌} {x x' : C.obj _⦋0⦌}
    {y y' : D.obj _⦋0⦌} (f : Edge (aC.app (op ⦋0⦌) (M, x)) x')
    (g : Edge (aD.app (op ⦋0⦌) (N, y)) y')
    (ε : Edge (aT.app (op ⦋0⦌) (aU.app (op ⦋0⦌) (M, N), P.app (op ⦋0⦌) (x, y)))
      (P.app (op ⦋0⦌) (x', y')))
    {σ : T.obj _⦋2⦌} (h₂ : T.obj.δ 2 σ = componentSimplex θ ((M, N), (x, y)))
    (h₀ : T.obj.δ 0 σ = P.app (op ⦋1⦌) (f.edge, g.edge)) (h₁ : T.obj.δ 1 σ = ε.edge) :
    TwoCells.app (TwoCells.twoCell (f := interchangeSource aU aT P)
        (g := interchangeTarget aC aD P) θ h.1 h.2.1) ((M, N), (x, y)) ≫
      HomotopyCategory.homMk ((LocalizationExistence.pairEdge f g).map P).toTruncated =
        HomotopyCategory.homMk ε.toTruncated := by
  have : Quasicategory T.obj := T.property
  exact (congrArg (· ≫ _) (TwoCells.app_twoCell _ _ _ _)).trans
    ((TwoCells.nonempty_compStruct_iff _ _ ε).1 ⟨Edge.CompStruct.mk σ h₂ h₀ h₁⟩)

/-- **The composites of interchanges with two given edges are homotopic.** -/
theorem IsExternalEvaluation.IsComposite.homMk_eq
    (hev : IsEquivalence ((cocontinuousFunctors.{w} U.obj T.obj).ι ≫ SSet.evalAt T.obj S))
    (hU : PreservesColimitsInEachVariable.{w} aU) (hC : PreservesColimitsInEachVariable.{w} aC)
    (hD : PreservesColimitsInEachVariable.{w} aD) (hT : PreservesColimitsInEachVariable.{w} aT)
    (hP : PreservesColimitsInEachVariable.{w} P) (hηC : IsInvertibleTransformation ηC)
    (hηD : IsInvertibleTransformation ηD) {M N : U.obj _⦋0⦌} {x x' : C.obj _⦋0⦌}
    {y y' : D.obj _⦋0⦌} {f : Edge (aC.app (op ⦋0⦌) (M, x)) x'}
    {g : Edge (aD.app (op ⦋0⦌) (N, y)) y'}
    {ε ε' : Edge (aT.app (op ⦋0⦌) (aU.app (op ⦋0⦌) (M, N), P.app (op ⦋0⦌) (x, y)))
      (P.app (op ⦋0⦌) (x', y'))}
    (h : IsExternalEvaluation.IsComposite S aU ηU aC ηC aD ηD aT ηT P f g ε)
    (h' : IsExternalEvaluation.IsComposite S aU ηU aC ηC aD ηD aT ηT P f g ε') :
    HomotopyCategory.homMk ε.toTruncated = HomotopyCategory.homMk ε'.toTruncated := by
  obtain ⟨θ, hθ, σ, h₂, h₀, h₁⟩ := h
  obtain ⟨θ', hθ', σ', h₂', h₀', h₁'⟩ := h'
  exact (hθ.app_comp f g ε h₂ h₀ h₁).symm.trans ((congrArg (· ≫ _) (IsInterchange.app_eq hev hU hC
    hD hT hP hηC hηD hθ hθ' ((M, N), (x, y)))).trans (hθ'.app_comp f g ε' h₂' h₀' h₁'))

/-- The composite of an interchange with two unitors at the sphere is that of the unitors of `U` and
`T`. -/
theorem IsExternalEvaluation.IsComposite.exists_triangle {x : C.obj _⦋0⦌} {y : D.obj _⦋0⦌}
    {evC : Edge (aC.app (op ⦋0⦌) (S, x)) x} {evD : Edge (aD.app (op ⦋0⦌) (S, y)) y}
    (hC : evC.edge = componentSimplex ηC x) (hD : evD.edge = componentSimplex ηD y)
    {ε : Edge (aT.app (op ⦋0⦌) (aU.app (op ⦋0⦌) (S, S), P.app (op ⦋0⦌) (x, y)))
      (P.app (op ⦋0⦌) (x, y))}
    (h : IsExternalEvaluation.IsComposite S aU ηU aC ηC aD ηD aT ηT P evC evD ε) :
    ∃ σ : T.obj _⦋2⦌,
      T.obj.δ 2 σ = aT.app (op ⦋1⦌) (componentSimplex ηU S, T.obj.σ 0 (P.app (op ⦋0⦌) (x, y))) ∧
        T.obj.δ 0 σ = componentSimplex ηT (P.app (op ⦋0⦌) (x, y)) ∧ T.obj.δ 1 σ = ε.edge := by
  have : Quasicategory T.obj := T.property
  obtain ⟨θ, hθ, s, s₂, s₀, s₁⟩ := h
  obtain ⟨σ, τ, p₂, p₀, t₂, t₀, e⟩ := hθ.2.2.2 x y
  let e₁ := TwoCells.componentEdge (f := interchangeSource aU aT P)
    (g := interchangeTarget aC aD P) θ hθ.1 hθ.2.1 ((S, S), (x, y))
  let e₂ := (LocalizationExistence.pairEdge evC evD).map P
  have t₀' : T.obj.δ 0 τ = e₂.edge :=
    t₀.trans (congrArg₂ (fun a b => P.app (op ⦋1⦌) (a, b)) hC.symm hD.symm)
  let r : Edge (aT.app (op ⦋0⦌) (aU.app (op ⦋0⦌) (S, S), P.app (op ⦋0⦌) (x, y)))
      (P.app (op ⦋0⦌) (x, y)) := Edge.mk (T.obj.δ 1 τ)
    ((δ_comp_δ_self_apply (i := (1 : Fin 2)) τ).trans ((congrArg (T.obj.δ 1) t₂).trans e₁.src_eq))
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) τ).symm.trans
      ((congrArg (T.obj.δ 0) t₀').trans e₂.tgt_eq))
  let f : Edge (aT.app (op ⦋0⦌) (aU.app (op ⦋0⦌) (S, S), P.app (op ⦋0⦌) (x, y)))
      (T.obj.δ 0 (T.obj.δ 2 σ)) := Edge.mk (T.obj.δ 2 σ)
    ((δ_comp_δ_self_apply (i := (1 : Fin 2)) σ).symm.trans
      ((congrArg (T.obj.δ 1) e).trans r.src_eq)) rfl
  let g : Edge (T.obj.δ 0 (T.obj.δ 2 σ)) (P.app (op ⦋0⦌) (x, y)) := Edge.mk (T.obj.δ 0 σ)
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).trans ((congrArg (T.obj.δ 0) e).trans r.tgt_eq))
  have k₁ := (TwoCells.nonempty_compStruct_iff f g r).1 ⟨Edge.CompStruct.mk σ rfl rfl e⟩
  have k₂ := (TwoCells.nonempty_compStruct_iff e₁ e₂ r).1 ⟨Edge.CompStruct.mk τ t₂ t₀' rfl⟩
  have k₃ := (TwoCells.nonempty_compStruct_iff e₁ e₂ ε).1 ⟨Edge.CompStruct.mk s s₂ s₀ s₁⟩
  obtain ⟨q⟩ := (TwoCells.nonempty_compStruct_iff f g ε).2 ((k₁.trans k₂.symm).trans k₃)
  exact ⟨q.simplex, q.d₂.trans p₂, q.d₀.trans p₀, q.d₁⟩

end InfinityCat
