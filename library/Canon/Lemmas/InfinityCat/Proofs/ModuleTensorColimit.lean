import Canon.Lemmas.InfinityCat.Proofs.BarConstructionSubsets
import Canon.Lemmas.InfinityCat.Proofs.ColimitConeTriangle
import Canon.Lemmas.InfinityCat.Proofs.ModuleColimits.FoldCone

/-!
# CoCartesian edges over the fold are operadic colimit diagrams

The cocone of an edge of `Mod_A(C)^⊗` over the fold of two points consists, on the downward-closed
subsets, of the values of the edge on the bar construction.  If the edge is coCartesian, these are
a colimit cone relative to `C`, so the cocone is an operadic colimit diagram, and the end of the
edge is the relative tensor product of the members of its start (Lurie, *Higher algebra*,
Theorem 4.5.2.1).

## Main results

* `InfinityCat.nerveMap_cuts_modulePairCocone`
* `InfinityCat.isOperadicColimit_of_isColimitOver`
* `InfinityCat.isModuleTensor_of_isCoCartesianEdge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.SemiInertOver

noncomputable section

namespace InfinityCat

/-- The edge of the cylinder at a vertex. -/
theorem NerveCone.component_cylinder {K : Type u} [Category.{0} K] (k : K) :
    SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm k)) (𝟙 Δ[1]) ≫ NerveCone.cylinder K) =
      ComposableArrows.mk₁ (Join.edge k (0 : Fin 1)) :=
  ComposableArrows.ext₁ rfl rfl rfl

/-- Arrows that an identification of their sources takes to each other are equal as edges. -/
theorem mk₁_eq_of_eqToHom_comp {D : Type u} [Category.{0} D] {a a' b : D} (h : a = a') {f : a ⟶ b}
    {g : a' ⟶ b} (e : eqToHom h ≫ g = f) : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g := by
  subst h e
  rw [eqToHom_refl, Category.id_comp]

/-- The squares from the downward-closed subsets to the identity of `⟨1⟩` are those of the cone of
the bar construction below the fold. -/
theorem nerveMap_cuts_nerveCocone_toPoint :
    nerveMap TwoPointed.cuts.{u} ▷ Δ[1] ≫ nerveCocone TwoPointed.toPoint =
      NerveCone.cylinder (DeltaN.{u} 1)ᵒᵖ ≫ nerveMap foldBarCone ≫
        nerveMap (toArrows foldChain) := by
  change _ = NerveCone.cylinder (DeltaN.{u} 1)ᵒᵖ ≫ nerveMap (foldBarCone ⋙ toArrows foldChain)
  have hmaps : TwoPointed.cuts.{u} ⋙ TwoPointed.toSemiInert = foldBarMaps ⋙ toArrows foldChain :=
    DeltaN.bar_op_cutArrow.symm.trans foldBarMaps_toArrows.symm
  refine cylinder_hom_ext ?_ ?_ fun x ↦ ?_
  · rw [ι₀_comp_assoc, ι₀_nerveCocone, ← Category.assoc, NerveCone.ι₀_cylinder]
    exact congrArg nerveMap hmaps
  · rw [ι₁_comp_assoc, ι₁_nerveCocone, ← Category.assoc, NerveCone.ι₁_cylinder]
    exact (comp_const _ _).trans ((congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans
      (const_comp _ _).symm)
  · obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
    refine (component_eq_app_σ _ _).symm.trans (Eq.trans ?_ (component_eq_app_σ _ _))
    refine ((congrArg (fun h ↦ SSet.yonedaEquiv (lift (SSet.const _) (𝟙 Δ[1]) ≫ h))
      (whiskerRight_nerveMap_comp_nerveHomotopy TwoPointed.cuts.{u} TwoPointed.toPoint.ι)).trans
        (component_nerveHomotopy _ X)).trans ?_
    refine Eq.trans ?_ (congrArg ((nerveMap (foldBarCone ⋙ toArrows foldChain)).app _)
      (NerveCone.component_cylinder X)).symm
    have e : (nerveMap (foldBarCone ⋙ toArrows foldChain)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (Join.edge X (0 : Fin 1))) =
        ComposableArrows.mk₁ ((foldBarCone ⋙ toArrows foldChain).map (Join.edge X (0 : Fin 1))) :=
      ComposableArrows.ext₁ rfl rfl rfl
    have h : TwoPointed.toSemiInert.obj (TwoPointed.cuts.obj X) =
        (toArrows foldChain).obj (foldBarMaps.obj X) := congrArg (fun Φ ↦ Φ.obj X) hmaps
    refine Eq.trans (mk₁_eq_of_eqToHom_comp h ?_) e.symm
    refine ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ ?_ (funext fun i ↦ ?_))
    · refine (congrArg (fun a ↦ a ≫ ((foldBarCone ⋙ toArrows foldChain).map
        (Join.edge X (0 : Fin 1))).hom.left) (FinPtd.SemiInertArrow.eqToHom_left h)).trans ?_
      rfl
    · refine (congrArg (fun a ↦ (a ≫ ((foldBarCone ⋙ toArrows foldChain).map
        (Join.edge X (0 : Fin 1))).hom.right) i) (FinPtd.SemiInertArrow.eqToHom_right h)).trans ?_
      exact congrArg (Option.bind · _) (FinPtd.eqToHom_apply _ i)

/-- The bar cone below the fold lies at the start of the fold, and its apex at the end. -/
theorem cylinder_foldBarCone_toSimplex :
    NerveCone.cylinder (DeltaN.{u} 1)ᵒᵖ ≫ nerveMap foldBarCone ≫ toSimplex foldChain = snd _ _ := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  induction d using Opposite.rec with | op k =>
  induction k using SimplexCategory.rec with | _ l =>
  have key : ∀ (a : (DeltaN.{u} 1)ᵒᵖ) (e : Fin 2), lev (foldBarCone.obj
      ((NerveCone.Cyl.foldFirst (K := (DeltaN.{u} 1)ᵒᵖ) (r := 0)).obj
        (NerveCone.Cyl.topObj ((a, 0), e)))) = e := by
    intro a e
    match e with
    | 0 => rfl
    | 1 => rfl
  exact SSet.stdSimplex.ext _ _ fun t ↦ key ((z.1 : ComposableArrows (DeltaN.{u} 1)ᵒᵖ l).obj t) _

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- The value of a module simplex at a semi-inert map over its chain is one of its map on the
nerve. -/
theorem CommutativeModuleSimplex.map_app_eq_toNerve {n : ℕ} {σ : ComposableArrows FinPtd.{u} n}
    (x : CommutativeModuleSimplex q ⦋n⦌) (h : x.chain = SSet.yonedaEquiv.symm σ)
    {d : SimplexCategoryᵒᵖ} (p : (matchedPairs x.chain semiInertArrows.source : SSet.{u}).obj d)
    (w : (nerve (SemiInertOver σ)).obj d) (h₁ : p.1.1 = (toSimplex σ).app d w)
    (h₂ : p.1.2 = (nerveMap (toArrows σ)).app d w) : x.map.app d p = (x.toNerve h).app d w :=
  congrArg (x.map.app d) (Subtype.ext (Prod.ext h₁ h₂))

/-- **The cocone of an edge over the fold on the downward-closed subsets** is that of its values on
the bar construction. -/
theorem nerveMap_cuts_modulePairCocone {X Y : (commutativeModulesOver q A : SSet.{u}) _⦋0⦌}
    (f : SSet.Edge X Y)
    (hf : (commutativeModulesOver.proj q A).app _ f.edge = (NFin.fold 2).edge)
    (he : CommutativeModuleSimplex.chain f.edge.1 = SSet.yonedaEquiv.symm foldChain.{u}) :
    nerveMap TwoPointed.cuts ▷ Δ[1] ≫ modulePairCocone q A f hf =
      NerveCone.cylinder (DeltaN.{u} 1)ᵒᵖ ≫ nerveMap foldBarCone ≫
        CommutativeModuleSimplex.toNerve f.edge.1 he := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  refine CommutativeModuleSimplex.map_app_eq_toNerve f.edge.1 he _ _ ?_ ?_
  · exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app cylinder_foldBarCone_toSimplex.{u} d) z).symm
  · have e := ConcreteCategory.congr_hom
      (NatTrans.congr_app nerveMap_cuts_nerveCocone_toPoint.{u} d) z
    exact e

/-- **A colimit cone relative to a symmetric monoidal infinity-category is an operadic colimit
diagram**, if its apex lies over `⟨1⟩` and the tensor product preserves colimits of its shape. -/
theorem isOperadicColimit_of_isColimitOver [IsSymmetricMonoidal q] {K : Type u} [Category.{0} K]
    (hq : IsCompatibleWithColimitsOfShape (nerve K) (𝟙 NFin.{u}) q)
    (γ : Join K (Fin 1) ⥤ FinPtd.{u}) (hγ : γ.obj (.right 0) = FinPtd.of 1)
    (Fc : nerve (Join K (Fin 1)) ⟶ C) (hFq : Fc ≫ q = nerveMap γ)
    (hcol : NerveCone.IsColimitOver q Fc)
    (y : (underlying q : SSet.{u}) _⦋0⦌) (hy : y.1 = Fc.app _ (NerveCone.rightVertex K 0 0)) :
    IsOperadicColimit (ι₀ ≫ NerveCone.cylinder K ≫ Fc) (NerveCone.cylinder K ≫ Fc) y := by
  obtain ⟨σ, h, σ₁, σ₂, σ₀, hh⟩ := NerveCone.exists_triangle_of_isColimitOver
    (q := (q : C ⟶ nerve FinPtd.{u})) IsSymmetricMonoidal.isCoCartesianFibration γ
    (s := NFin.pt 1) (congrArg nerveEquiv.symm hγ) (hq.1 _ rfl) Fc hFq hcol y hy
  exact ⟨rfl, σ, h, σ₁, σ₂, σ₀, hh, fun V T hT ↦
    hq.2 2 (NFin.pt 2) (NFin.pt 1) (fun _ ↦ NFin.pt 1) (NFin.rho 2) (NFin.fold 2)
      (fun j ↦ ⟨rfl, isCoCartesianEdge_id _⟩) rfl 1 (fun _ ↦ V) T hT h y hh⟩

/-- **The cocone of a coCartesian edge over the fold is an operadic colimit diagram** on the bar
construction. -/
theorem isOperadicColimit_of_isCoCartesianEdge [IsSymmetricMonoidal q]
    (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q)
    (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌)
    (Y : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌) (f : SSet.Edge X.1 Y.1)
    (hf : (commutativeModulesOver.proj q A).app _ f.edge = (NFin.fold 2).edge)
    (hfc : IsCoCartesianEdge (commutativeModulesOver.proj q A) f.edge) :
    IsOperadicColimit (nerveMap TwoPointed.cuts ≫ modulePair q A X)
      (nerveMap TwoPointed.cuts ▷ Δ[1] ≫ modulePairCocone q A f hf)
        ((moduleForget q A).app _ Y) := by
  have he := commutativeModulesOver.chain_eq_of_proj_eq (σ := foldChain.{u}) hf
  have e := nerveMap_cuts_modulePairCocone f hf he
  have hy : ((moduleForget q A).app _ Y).1 =
      (nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve f.edge.1 he).app _
        (NerveCone.rightVertex (DeltaN.{u} 1)ᵒᵖ 0 0) := by
    have e₁ := congrArg (ι₁ ≫ ·) e
    rw [ι₁_comp_assoc, ι₁_modulePairCocone f hf Y.2, ← Category.assoc, NerveCone.ι₁_cylinder] at e₁
    let v : (nerve (DeltaN.{u} 1)ᵒᵖ) _⦋0⦌ := nerveEquiv.symm (op (DeltaN.of DeltaN.two))
    exact (const_app_vertex (X := nerve (DeltaN.{u} 1)ᵒᵖ) _ v).symm.trans
      ((congrArg (fun φ ↦ φ.app _ v) ((comp_const _ _).symm.trans
        (e₁.trans (const_comp _ _)))).trans (const_app_vertex _ v))
  have key := isOperadicColimit_of_isColimitOver hq (foldBarCone ⋙ ObjectProperty.ι _ ⋙
    Comma.snd foldChain (𝟭 FinPtd.{u})) rfl _ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (CommutativeModuleSimplex.isInertPreserving_toNerve f.edge.1 he).1).trans rfl))
    (commutativeModulesOver.isColimitOver_foldBarCone_of_isCoCartesianEdge hq f.edge he hfc) _ hy
  rw [← e] at key
  have e₀ : ι₀ ≫ nerveMap TwoPointed.cuts ▷ Δ[1] ≫ modulePairCocone q A f hf =
      nerveMap TwoPointed.cuts ≫ modulePair q A X := by
    rw [ι₀_comp_assoc, ι₀_modulePairCocone f hf X.2]
    rfl
  exact e₀ ▸ key

/-- **The end of a coCartesian edge over the fold is the relative tensor product** of the members of
its start. -/
theorem isModuleTensor_of_isCoCartesianEdge [IsSymmetricMonoidal q]
    (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q)
    {M N Y : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌}
    (h : ∃ (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌)
      (e₀ : SSet.Edge X.1 M.1) (e₁ : SSet.Edge X.1 N.1) (f : SSet.Edge X.1 Y.1),
      (commutativeModulesOver.proj q A).app _ f.edge = (NFin.fold 2).edge ∧
        IsCoCartesianEdge (commutativeModulesOver.proj q A) f.edge ∧
        (commutativeModulesOver.proj q A).app _ e₀.edge = (NFin.rho 2 0).edge ∧
        IsCoCartesianEdge (commutativeModulesOver.proj q A) e₀.edge ∧
        (commutativeModulesOver.proj q A).app _ e₁.edge = (NFin.rho 2 1).edge ∧
        IsCoCartesianEdge (commutativeModulesOver.proj q A) e₁.edge) :
    IsModuleTensor q A M N Y := by
  obtain ⟨X, e₀, e₁, f, hf, hfc, he₀, he₀c, he₁, he₁c⟩ := h
  exact ⟨‹_›, X, e₀, e₁, f, hf, he₀, he₀c, he₁, he₁c,
    isOperadicColimit_of_isCoCartesianEdge hq X Y f hf hfc⟩

end InfinityCat
