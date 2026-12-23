import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.CommutativeModules.MembersUnique
import Canon.Lemmas.InfinityCat.ModuleTensorSymm
import Canon.Lemmas.InfinityCat.OperadicColimitUnique

/-!
# The tensor product of modules is unique

Every object over `⟨2⟩` with the members `M` and `N` may be used to form `M ⊗_A N`.  Any two tensor
products have equivalent underlying objects, and a module equivalent to a tensor product is one.

## Main results

* `InfinityCat.IsModuleTensor.exists_edge`
* `InfinityCat.IsModuleTensor.exists_isInvertibleEdge`
* `InfinityCat.IsModuleTensor.of_isInvertibleEdge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open commutativeModulesOver

/-- The injective maps out of `⟨2⟩` as semi-inert maps out of it. -/
def TwoPointed.toSemiInertFrom : TwoPointed.{u} ⥤ SemiInertFrom.{u} 2 where
  obj P := SemiInertFrom.mk (P.hom : FinPtd.of 2 ⟶ P.right) fun _ _ h _ => P.prop.2 h
  map u := SemiInertFrom.homMk u.right (MorphismProperty.Under.w u)
  map_id _ := SemiInertFrom.hom_ext rfl
  map_comp _ _ := SemiInertFrom.hom_ext rfl

/-- The squares from the injective maps out of `⟨2⟩` to the identity of `⟨1⟩` lie over the fold. -/
theorem nerveCocone_toPoint_source {d : SimplexCategoryᵒᵖ}
    (s : (nerve TwoPointed.{u} ⊗ Δ[1]).obj d) :
    semiInertArrows.source.app d ((nerveCocone TwoPointed.toPoint.{u}).app d s) =
      (SSet.yonedaEquiv.symm (NFin.fold.{u} 2).edge).app d s.2 :=
  congrArg (fun Φ : Fin 2 × TwoPointed.{u} ⥤ FinPtd.{u} =>
    (SimplexCategory.toCat.map (stdSimplex.objEquiv s.2)).toFunctor.prod' s.1 ⋙ Φ)
      TwoPointed.transformationFunctor_toPoint_left

/-- The map `Δ[1] ⟶ Δ[1]` onto the last vertex. -/
theorem δ_zero_comp_σ_one : stdSimplex.{u}.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
    SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  ext n z
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  change Fin.predAbove 1 (Fin.succAbove 0 (stdSimplex.asOrderHom z i)) = (1 : Fin 2)
  generalize stdSimplex.asOrderHom z i = t
  fin_cases t <;> rfl

/-- The map `Δ[1] ⟶ Δ[1]` onto the first vertex. -/
theorem δ_two_comp_σ_zero : stdSimplex.{u}.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
    SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  ext n z
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  change Fin.predAbove 0 (Fin.succAbove 2 (stdSimplex.asOrderHom z i)) = (0 : Fin 2)
  generalize stdSimplex.asOrderHom z i = t
  fin_cases t <;> rfl

variable {C : SSet.{u}} (q : C ⟶ NFin.{u}) (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)

/-- The diagrams of all objects over `⟨2⟩`. -/
noncomputable def modulePairFamily : nerve TwoPointed.{u} ⊗ fibreAt q A 2 ⟶ C :=
  nerveMap TwoPointed.toSemiInertFrom ▷ _ ≫
    SemiInertFrom.familyOf (fibreIncl q A 2) (fibreIncl_toFinPointed q A 2)

/-- The modules over `A` form an infinity-category. -/
theorem quasicategory_modulesOver [IsSymmetricMonoidal q] :
    Quasicategory (commutativeModulesOver q A : SSet.{u}) := by
  have : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have : InnerFibration (proj q A) := innerFibration_proj q A
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  exact quasicategory_of_innerFibration (proj q A)

/-- The values of a simplex of `Mod_A(C)^⊗` over a degeneration `θ` of the fold, at the squares from
the injective maps out of `⟨2⟩` to the identity of `⟨1⟩`. -/
noncomputable def modulePairPrism {n : SimplexCategory} (θ : stdSimplex.{u}.obj n ⟶ Δ[1])
    (t : (commutativeModulesOver q A : SSet.{u}).obj (op n))
    (ht : t.1.chain = θ ≫ SSet.yonedaEquiv.symm (NFin.fold.{u} 2).edge) :
    nerve TwoPointed.{u} ⊗ stdSimplex.{u}.obj n ⟶ C :=
  Subcomplex.lift
    (lift (snd _ _) (nerve TwoPointed.{u} ◁ θ ≫ nerveCocone TwoPointed.toPoint.{u}))
    (by
      rintro d _ ⟨s, rfl⟩
      refine (congrArg (fun φ => φ.app d s.2) ht).trans ?_
      exact (nerveCocone_toPoint_source ((nerve TwoPointed.{u} ◁ θ).app d s)).symm) ≫ t.1.map

variable {q A}

/-- The values lie over the targets. -/
theorem modulePairPrism_comp {n : SimplexCategory} (θ : stdSimplex.{u}.obj n ⟶ Δ[1])
    (t : (commutativeModulesOver q A : SSet.{u}).obj (op n)) (ht) :
    modulePairPrism q A θ t ht ≫ q =
      nerve TwoPointed.{u} ◁ θ ≫ nerveCocone TwoPointed.toPoint ≫ semiInertArrows.target :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) t.1.map_proj)

/-- The faces of the values of a simplex. -/
theorem whiskerLeft_modulePairPrism {m n : SimplexCategory} (φ : m ⟶ n)
    {θ : stdSimplex.{u}.obj n ⟶ Δ[1]} {θ' : stdSimplex.{u}.obj m ⟶ Δ[1]}
    {t : (commutativeModulesOver q A : SSet.{u}).obj (op n)}
    {t' : (commutativeModulesOver q A : SSet.{u}).obj (op m)} (ht)
    (hθ : stdSimplex.{u}.map φ ≫ θ = θ')
    (h : (commutativeModulesOver q A : SSet.{u}).map φ.op t = t') :
    ∃ ht', nerve TwoPointed.{u} ◁ stdSimplex.{u}.map φ ≫ modulePairPrism q A θ t ht =
      modulePairPrism q A θ' t' ht' := by
  subst hθ h
  exact ⟨(congrArg (stdSimplex.{u}.map φ ≫ ·) ht).trans (Category.assoc _ _ _).symm, rfl⟩

/-- The values of an edge over the fold. -/
theorem modulePairPrism_id {X Y : (commutativeModulesOver q A : SSet.{u}) _⦋0⦌} (f : Edge X Y)
    (hf : (proj q A).app _ f.edge = (NFin.fold 2).edge) (h) :
    modulePairPrism q A (𝟙 _) f.edge h = modulePairCocone q A f hf := by
  rfl

/-- The values of a map of modules are constant. -/
theorem modulePairPrism_const {Y Y' : (underlying (proj q A) : SSet.{u}) _⦋0⦌} (v : Edge Y Y') (h) :
    modulePairPrism q A (SSet.const (stdSimplex.obj₀Equiv.symm 1)) v.edge.1 h =
      constEdge (nerve TwoPointed.{u}) (v.map (moduleForget q A)) ≫ (underlying q).ι := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine Eq.trans ?_ (NatTrans.naturality_apply v.edge.1.1.map (stdSimplex.objEquiv z.2).op _)
  refine congrArg (v.edge.1.1.map.app d) (Subtype.ext (Prod.ext ?_ ?_))
  · exact SSet.stdSimplex.ext _ _ fun _ => rfl
  · have hc : v.edge.1.1.chain = SSet.const (NFin.pt 1) :=
      h.trans ((SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl)))
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (ι₁_nerveCocone TwoPointed.toPoint.{u}) d) z.1).trans ?_
    refine Eq.trans ?_ (congrArg (fun φ : Δ[1] ⟶ NFin.{u} => semiInertArrows.map
      (stdSimplex.objEquiv z.2).op (semiInertArrows.diagonal.app _ (yonedaEquiv φ))) hc).symm
    rfl

/-- The values of an edge of objects over `⟨2⟩` are those of the family of all diagrams. -/
theorem modulePairPrism_start {X X' : (fibreAt q A 2) _⦋0⦌} (i : Edge X X') (h) :
    modulePairPrism q A (SSet.const (stdSimplex.obj₀Equiv.symm 0)) i.edge.1 h =
      nerve TwoPointed.{u} ◁ SSet.yonedaEquiv.symm i.edge ≫ modulePairFamily q A := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine congrArg (i.edge.1.1.map.app d) (Subtype.ext (Prod.ext ?_ ?_))
  · exact SSet.stdSimplex.ext _ _ fun _ => rfl
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (ι₀_nerveCocone TwoPointed.toPoint.{u}) d) z.1

/-- The chain of a triangle over a degeneration of the fold. -/
theorem chain_eq_of_proj {t : (commutativeModulesOver q A : SSet.{u}) _⦋2⦌} {i : Fin 2}
    (ht : (proj q A).app _ t = NFin.{u}.σ i (NFin.fold 2).edge) :
    t.1.chain = stdSimplex.σ i ≫ SSet.yonedaEquiv.symm (NFin.fold.{u} 2).edge :=
  (SSet.yonedaEquiv.symm_apply_apply _).symm.trans ((congrArg SSet.yonedaEquiv.symm ht).trans
    (stdSimplex.σ_comp_yonedaEquiv_symm _ i).symm)

variable {X X' : (fibre (proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌}
  {Y Y' : (underlying (proj q A) : SSet.{u}) _⦋0⦌} {f : Edge X.1 Y.1}
  (hf : (proj q A).app _ f.edge = (NFin.fold 2).edge)

/-- The bar construction of `X` has the operadic colimits of its whole diagram. -/
theorem isOperadicColimit_cuts_modulePair_iff [IsSymmetricMonoidal q] :
    IsOperadicColimit (nerveMap TwoPointed.cuts ≫ modulePair q A X)
        (nerveMap TwoPointed.cuts ▷ Δ[1] ≫ modulePairCocone q A f hf)
        ((moduleForget q A).app _ Y) ↔
      IsOperadicColimit (modulePair q A X) (modulePairCocone q A f hf)
        ((moduleForget q A).app _ Y) := by
  have h := isOperadicColimit_cuts_iff f hf
  rwa [ι₀_modulePairCocone f hf X.2] at h

include hf in
/-- An edge over the fold followed by a map of modules lies over the fold. -/
theorem proj_of_compStruct {v : Edge Y Y'} {g : Edge X.1 Y'.1}
    (s : Edge.CompStruct f (v.map (underlying (proj q A)).ι) g) :
    (proj q A).app _ s.simplex = NFin.{u}.σ 1 (NFin.fold 2).edge := by
  refine nerve_ext_two (D := FinPtd.{u}) ?_ ?_
  · refine (δ_naturality_apply _ 2 _).symm.trans ((congrArg _ s.d₂).trans (hf.trans ?_))
    exact (δ_comp_σ_succ_apply (1 : Fin 2) _).symm
  · refine (δ_naturality_apply _ 0 _).symm.trans ((congrArg _ s.d₀).trans
      ((app_edge_of_fibre v.edge).trans ?_))
    refine Eq.symm ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans ?_)
    exact congrArg (NFin.{u}.σ 0) (NFin.fold 2).tgt_eq

/-- **A tensor product followed by a map of modules.**  Let `f` give an operadic colimit diagram.
Then `f` followed by a map of modules gives one exactly when the underlying edge of this map is
invertible. -/
theorem isOperadicColimit_modulePairCocone_iff [IsSymmetricMonoidal q] {v : Edge Y Y'}
    {g : Edge X.1 Y'.1} (hg : (proj q A).app _ g.edge = (NFin.fold 2).edge)
    (s : Edge.CompStruct f (v.map (underlying (proj q A)).ι) g)
    (h : IsOperadicColimit (modulePair q A X) (modulePairCocone q A f hf)
      ((moduleForget q A).app _ Y)) :
    IsOperadicColimit (modulePair q A X) (modulePairCocone q A g hg)
      ((moduleForget q A).app _ Y') ↔ IsInvertibleEdge (v.map (moduleForget q A)) := by
  have ht := chain_eq_of_proj (proj_of_compStruct hf s)
  let P := modulePairPrism q A (stdSimplex.σ 1) s.simplex ht
  obtain ⟨h₂', h₂⟩ := whiskerLeft_modulePairPrism (SimplexCategory.δ 2) ht
    (CosimplicialObject.δ_comp_σ_succ stdSimplex.{u} (i := (1 : Fin 2))) s.d₂
  obtain ⟨h₁', h₁⟩ := whiskerLeft_modulePairPrism (SimplexCategory.δ 1) ht
    (CosimplicialObject.δ_comp_σ_self stdSimplex.{u} (i := (1 : Fin 2))) s.d₁
  obtain ⟨h₀', h₀⟩ := whiskerLeft_modulePairPrism (SimplexCategory.δ 0) ht δ_zero_comp_σ_one s.d₀
  have hP₁ : nerve TwoPointed.{u} ◁ stdSimplex.δ 1 ≫ P = modulePairCocone q A g hg :=
    h₁.trans (modulePairPrism_id g hg h₁')
  have key := isOperadicColimit_postcomp_iff (T := P) (v.map (moduleForget q A))
    ((congrArg (fun F => IsOperadicColimit _ F _) (h₂.trans (modulePairPrism_id f hf h₂'))).mpr h)
    (h₀.trans (modulePairPrism_const v h₀'))
  rwa [hP₁, ι₀_modulePairCocone g hg X.2] at key

include hf in
/-- An edge of objects over `⟨2⟩` followed by an edge over the fold lies over the fold. -/
theorem proj_of_compStruct_start {i : Edge X' X} {g : Edge X'.1 Y.1}
    (s : Edge.CompStruct (i.map (fibre (proj q A) (NFin.pt 2)).ι) f g) :
    (proj q A).app _ s.simplex = NFin.{u}.σ 0 (NFin.fold 2).edge := by
  refine nerve_ext_two (D := FinPtd.{u}) ?_ ?_
  · refine (δ_naturality_apply _ 2 _).symm.trans ((congrArg _ s.d₂).trans
      ((app_edge_of_fibre i.edge).trans ?_))
    refine Eq.symm
      ((δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans ?_)
    exact congrArg (NFin.{u}.σ 0) (NFin.fold 2).src_eq
  · refine (δ_naturality_apply _ 0 _).symm.trans ((congrArg _ s.d₀).trans (hf.trans ?_))
    exact (δ_comp_σ_self_apply (0 : Fin 2) _).symm

/-- **The tensor product of an equivalent pair.**  An equivalence of objects over `⟨2⟩` followed by
`f` gives an operadic colimit diagram exactly when `f` gives one. -/
theorem isOperadicColimit_modulePairCocone_start_iff [IsSymmetricMonoidal q] {i : Edge X' X}
    (hi : IsInvertibleEdge i) {g : Edge X'.1 Y.1}
    (hg : (proj q A).app _ g.edge = (NFin.fold 2).edge)
    (s : Edge.CompStruct (i.map (fibre (proj q A) (NFin.pt 2)).ι) f g) :
    IsOperadicColimit (modulePair q A X') (modulePairCocone q A g hg)
        ((moduleForget q A).app _ Y) ↔
      IsOperadicColimit (modulePair q A X) (modulePairCocone q A f hf)
        ((moduleForget q A).app _ Y) := by
  have ht := chain_eq_of_proj (proj_of_compStruct_start hf s)
  let P := modulePairPrism q A (stdSimplex.σ 0) s.simplex ht
  obtain ⟨h₂', h₂⟩ := whiskerLeft_modulePairPrism (SimplexCategory.δ 2) ht δ_two_comp_σ_zero s.d₂
  obtain ⟨h₁', h₁⟩ := whiskerLeft_modulePairPrism (SimplexCategory.δ 1) ht
    (CosimplicialObject.δ_comp_σ_succ stdSimplex.{u} (i := (0 : Fin 2))) s.d₁
  obtain ⟨h₀', h₀⟩ := whiskerLeft_modulePairPrism (SimplexCategory.δ 0) ht
    (CosimplicialObject.δ_comp_σ_self stdSimplex.{u} (i := (0 : Fin 2))) s.d₀
  have hP₂ := h₂.trans (modulePairPrism_start i h₂')
  have hP₁ : nerve TwoPointed.{u} ◁ stdSimplex.δ 1 ≫ P = modulePairCocone q A g hg :=
    h₁.trans (modulePairPrism_id g hg h₁')
  have hP₀ : nerve TwoPointed.{u} ◁ stdSimplex.δ 0 ≫ P = modulePairCocone q A f hf :=
    h₀.trans (modulePairPrism_id f hf h₀')
  have hq : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory C := quasicategory_of_innerFibration q
  have hi' : ∀ k : (nerve TwoPointed.{u}) _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const k) (stdSimplex.δ 2) ≫ P)) := fun k => by
    let Ψ := lift (SSet.const k) (𝟙 _) ≫ modulePairFamily q A
    refine (congrArg (IsCoCartesianEdge q) ?_).mpr (isCoCartesianEdge_of_isInvertibleEdge hq
      (i.map Ψ) ((isInvertibleEdge_iff_edge _).1 (hi.map Ψ)))
    refine (congrArg SSet.yonedaEquiv ?_).trans ((SSet.yonedaEquiv_comp
      (SSet.yonedaEquiv.symm i.edge) Ψ).trans (congrArg (Ψ.app _) (Equiv.apply_symm_apply _ _)))
    have e : lift (SSet.const k) (stdSimplex.δ (2 : Fin 3)) =
        lift (SSet.const k) (𝟙 Δ[1]) ≫ nerve TwoPointed.{u} ◁ stdSimplex.δ 2 := by
      rw [lift_whiskerLeft, Category.id_comp]
    refine (congrArg (· ≫ P) e).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hP₂).trans ?_))
    rw [lift_whiskerLeft_assoc, ← Category.assoc, comp_lift, comp_const, Category.id_comp,
      Category.comp_id]
  have key := isOperadicColimit_precomp_iff P (y := (moduleForget q A).app _ Y) hi'
    ((modulePairPrism_comp _ _ _).trans (congrArg (_ ≫ ·) ((congrArg (· ≫ q) hP₀).trans
      (modulePairCocone_comp f hf)).symm))
    ((congrArg (ι₁ ≫ ·) hP₀).trans (ι₁_modulePairCocone f hf Y.2))
  rwa [hP₁, hP₀, ι₀_modulePairCocone g hg X'.2, ι₀_modulePairCocone f hf X.2] at key

/-- **The tensor product from a given pair.**  If `Y` is `M ⊗_A N`, every object over `⟨2⟩` with the
members `M` and `N` has an edge to `Y` over the fold that gives an operadic colimit diagram. -/
theorem IsModuleTensor.exists_edge {M N : (underlying (proj q A) : SSet.{u}) _⦋0⦌}
    (h : IsModuleTensor q A M N Y) {e₀ : Edge X.1 M.1} {e₁ : Edge X.1 N.1}
    (h₀ : (proj q A).app _ e₀.edge = (NFin.rho 2 0).edge)
    (c₀ : IsCoCartesianEdge (proj q A) e₀.edge)
    (h₁ : (proj q A).app _ e₁.edge = (NFin.rho 2 1).edge)
    (c₁ : IsCoCartesianEdge (proj q A) e₁.edge) :
    ∃ (g : Edge X.1 Y.1) (hg : (proj q A).app _ g.edge = (NFin.fold 2).edge),
      IsOperadicColimit (modulePair q A X) (modulePairCocone q A g hg)
        ((moduleForget q A).app _ Y) := by
  obtain ⟨hq, X', e₀', e₁', f, hf, h₀', c₀', h₁', c₁', h⟩ := h
  have : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have : InnerFibration (proj q A) := innerFibration_proj q A
  have : Quasicategory (commutativeModulesOver q A : SSet.{u}) := quasicategory_modulesOver q A
  have : Quasicategory (fibreAt q A 2) := quasicategory_fibre _ _
  obtain ⟨e⟩ := nonempty_iso_of_members (X := X) (X' := X') (M := ![M, N])
    (Fin.cons e₀ (Fin.cons e₁ finZeroElim)) (Fin.cons e₀' (Fin.cons e₁' finZeroElim))
    (Fin.forall_fin_two.2 ⟨⟨h₀, c₀⟩, h₁, c₁⟩) (Fin.forall_fin_two.2 ⟨⟨h₀', c₀'⟩, h₁', c₁'⟩)
  obtain ⟨i, hi⟩ := TwoCells.exists_homMk_eq e.hom
  obtain ⟨g, ⟨s⟩⟩ := exists_compStruct (i.map (fibre (proj q A) (NFin.pt 2)).ι) f
  have hg : (proj q A).app _ g.edge = (NFin.fold 2).edge := by
    refine (congrArg _ s.d₁.symm).trans ((δ_naturality_apply _ 1 _).trans
      ((congrArg _ (proj_of_compStruct_start hf s)).trans ?_))
    exact δ_comp_σ_succ_apply (0 : Fin 2) _
  have hi' : IsInvertibleEdge i := (isInvertibleEdge_iff_edge i).2
    ((SSet.isInvertibleEdge_iff_isIso_homMk i).2 (by rw [hi]; exact Iso.isIso_hom _))
  exact ⟨g, hg, (isOperadicColimit_modulePairCocone_start_iff hf hi' hg s).2
    ((isOperadicColimit_cuts_modulePair_iff hf).1 h)⟩

/-- **Modules equivalent to a tensor product** are tensor products. -/
theorem IsModuleTensor.of_isInvertibleEdge {M N : (underlying (proj q A) : SSet.{u}) _⦋0⦌}
    (h : IsModuleTensor q A M N Y) {v : Edge Y Y'} (hv : IsInvertibleEdge v) :
    IsModuleTensor q A M N Y' := by
  obtain ⟨hq, X, e₀, e₁, f, hf, h₀, c₀, h₁, c₁, h⟩ := h
  have : Quasicategory (commutativeModulesOver q A : SSet.{u}) := quasicategory_modulesOver q A
  obtain ⟨g, ⟨s⟩⟩ := exists_compStruct f (v.map (underlying (proj q A)).ι)
  have hg : (proj q A).app _ g.edge = (NFin.fold 2).edge := by
    refine (congrArg _ s.d₁.symm).trans ((δ_naturality_apply _ 1 _).trans
      ((congrArg _ (proj_of_compStruct hf s)).trans ?_))
    exact δ_comp_σ_self_apply (1 : Fin 2) _
  exact ⟨hq, X, e₀, e₁, g, hg, h₀, c₀, h₁, c₁, (isOperadicColimit_cuts_modulePair_iff hg).2
    ((isOperadicColimit_modulePairCocone_iff hf hg s
      ((isOperadicColimit_cuts_modulePair_iff hf).1 h)).2 (hv.map _))⟩

/-- Two edges out of `X` that give operadic colimit diagrams have equivalent targets, and the
equivalence follows the one to the other in the cocones. -/
theorem exists_isInvertibleEdge_of_modulePairCocone [IsSymmetricMonoidal q] {g : Edge X.1 Y'.1}
    (hg : (proj q A).app _ g.edge = (NFin.fold 2).edge)
    (h : IsOperadicColimit (modulePair q A X) (modulePairCocone q A f hf)
      ((moduleForget q A).app _ Y))
    (h' : IsOperadicColimit (modulePair q A X) (modulePairCocone q A g hg)
      ((moduleForget q A).app _ Y')) :
    ∃ (w : Edge ((moduleForget q A).app _ Y) ((moduleForget q A).app _ Y'))
      (T : nerve TwoPointed.{u} ⊗ Δ[2] ⟶ C), IsInvertibleEdge w ∧
        nerve TwoPointed.{u} ◁ stdSimplex.δ 2 ≫ T = modulePairCocone q A f hf ∧
        nerve TwoPointed.{u} ◁ stdSimplex.δ 1 ≫ T = modulePairCocone q A g hg ∧
        nerve TwoPointed.{u} ◁ stdSimplex.δ 0 ≫ T = constEdge _ w ≫ (underlying q).ι := by
  obtain ⟨w, T, hT₂, hT₁, hT₀⟩ := h.exists_postcomp h'.1 (ι₁_modulePairCocone g hg Y'.2)
    ((modulePairCocone_comp g hg).trans (modulePairCocone_comp f hf).symm)
  refine ⟨w, T, (isOperadicColimit_postcomp_iff w (hT₂ ▸ h) hT₀).1 ?_, hT₂, hT₁, hT₀⟩
  rw [hT₁, h'.1]
  exact h'

/-- **The tensor product of modules is unique.**  Any two tensor products of `M` and `N` have
equivalent underlying objects. -/
theorem IsModuleTensor.exists_isInvertibleEdge {M N : (underlying (proj q A) : SSet.{u}) _⦋0⦌}
    (h : IsModuleTensor q A M N Y) (h' : IsModuleTensor q A M N Y') :
    ∃ e : Edge ((moduleForget q A).app _ Y) ((moduleForget q A).app _ Y'), IsInvertibleEdge e := by
  obtain ⟨hq, X, e₀, e₁, f, hf, h₀, c₀, h₁, c₁, h⟩ := h
  obtain ⟨g, hg, hc⟩ := h'.exists_edge h₀ c₀ h₁ c₁
  obtain ⟨w, -, hw, -⟩ := exists_isInvertibleEdge_of_modulePairCocone hf hg
    ((isOperadicColimit_cuts_modulePair_iff hf).1 h) hc
  exact ⟨w, hw⟩

end InfinityCat
