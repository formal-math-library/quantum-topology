import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramModelSections
import Canon.Lemmas.LanglandsSpectral.ICN.TransportInjective
import Canon.Lemmas.LanglandsSpectral.LS.SplitPredicates
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TensorSplit

/-!
# Deformations of maps out of a diagram with an initial vertex

When a diagram of classical points has an initial vertex, with algebra `B`, maps out of it over
semifree models are the values at their tensor products with the resolution of `B`.  The tensor
product of `T ⊕ N[n] ⟶ T` is, up to maps bijective on homology, the projection of a split
extension.  So maps out of the diagram into a prestack have injective deformations when the
prestack has.

## Main results

* `LanglandsSpectral.injectiveOnShift_diagramStack`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.mappingFibration
open InfinityCat.LeftLocalization SSet.ArrowRetraction LanglandsStatement
open DerivedGeometry.RanContractible CommDGAlgCat DGQuotient SquareZeroIdeals
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

/-- The class of a map bijective on homology is an isomorphism. -/
theorem isIso_modelledMap_of_isHomologyBijective {X Y : (semifreeAlgebras k).Obj} {φ : X.1 ⟶ Y.1}
    (h : IsHomologyBijective φ) : IsIso (modelledMap φ) := by
  have := animatedAlgebras.quasicategory k
  exact (isInvertibleEdge_iff_isIso_class _).1 (InfinityCat.IsInvertibleEdge.map
    (IsHomologyBijective.isInvertibleEdge (X := X) (Y := Y) h) (toAnimated k))

/-- A map of semifree algebras and its resolution have equivalent classes. -/
theorem injectiveTransport_modelledMap_iff {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (hW : SSet.leftFibrations W.hom) {X Y : (semifreeAlgebras k).Obj} (φ : X.1 ⟶ Y.1) :
    InjectiveTransport W (modelledMap φ) ↔ InjectiveTransport W (resolvedClass φ) := by
  have := animatedAlgebras.quasicategory k
  have hX := fun i hi => (Submodule.eq_bot_iff _).2 fun a ha =>
    eq_zero_of_isSemifree_of_neg X.2 i hi a ha
  have hY := fun i hi => (Submodule.eq_bot_iff _).2 fun a ha =>
    eq_zero_of_isSemifree_of_neg Y.2 i hi a ha
  refine (@injectiveTransport_iff_of_commSq _ W _ _ _ _ _ hW (resolvedClass φ) (modelledMap φ)
    (modelledMap (X := resolvedAlgebra X.1) (Y := X) (resolutionProj X.1))
    (modelledMap (X := resolvedAlgebra Y.1) (Y := Y) (resolutionProj Y.1))
    (isIso_modelledMap_of_isHomologyBijective (X := resolvedAlgebra X.1) (Y := X)
      (isHomologyBijective_resolutionProj hX))
    (isIso_modelledMap_of_isHomologyBijective (X := resolvedAlgebra Y.1) (Y := Y)
      (isHomologyBijective_resolutionProj hY)) ?_).symm
  exact (modelledMap_comp (X := resolvedAlgebra X.1) (Y := resolvedAlgebra Y.1) (Z := Y)
    _ _).symm.trans
    ((congrArg (modelledMap (X := resolvedAlgebra X.1) (Y := Y)) (resolutionMap_proj φ)).trans
      (modelledMap_comp (X := resolvedAlgebra X.1) (Y := X) (Z := Y) _ _))

/-- **The tensor product of a projection of a split extension is injective on deformations.** -/
theorem injectiveTransport_tensor_splitQuotient {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (hW : SSet.leftFibrations W.hom) {m : ℕ} (hinj : InjectiveOnShift W m) (T : Type u)
    [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N] [Module T N]
    [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (B : RanContractible.Algebras k) :
    InjectiveTransport W (modelledMap
      (X := ⟨tensor ((resolutionAlgebras k).obj B) (semifreeResolution (squareZeroShift k T N m)),
        isSemifree_tensor (isSemifree_semifreeResolution _) (isSemifree_semifreeResolution _)⟩)
      (Y := ⟨tensor ((resolutionAlgebras k).obj B)
          (semifreeResolution (commQuotient (splitSquareZero k T N m).isDGIdeal_ann)),
        isSemifree_tensor (isSemifree_semifreeResolution _) (isSemifree_semifreeResolution _)⟩)
      (tensorMap (𝟙 ((resolutionAlgebras k).obj B))
        (resolutionMap (commQuotientMap (splitSquareZero k T N m).isDGIdeal_ann)))) := by
  have := animatedAlgebras.quasicategory k
  let R := (resolutionAlgebras k).obj B
  let A₀ := CommAlgCat.of k T
  let S : StrictSemifree k := ⟨(resolvedObj k A₀).1, (resolvedObj k A₀).2⟩
  let e : S.obj.zeroHomology ≃ₐ[k] T :=
    AlgEquiv.ofBijective (resolvedZeroProj A₀) (bijective_resolvedZeroProj A₀)
  let S' : StrictSemifree k := ⟨tensor R S.obj,
    isSemifree_tensor (isSemifree_semifreeResolution _) S.property⟩
  let g : S ⟶ S' := ObjectProperty.homMk (tensorRight _ S.obj)
  let c : Under S := Under.mk (𝟙 S)
  let c' : Under S := Under.mk g
  let f : c ⟶ c' := Under.homMk g (Category.id_comp g)
  have hg : IsFlatMap f.right.hom :=
    isFlatMap_tensorRight_of_fromGround S.obj (isFlatMap_fromGround_resolution B) S.property
  have hφ : Function.Bijective (underZeroMap e c) :=
    (show Function.Bijective (zeroHomologyMap (𝟙 S.obj)) by
      rw [zeroHomologyMap_id]; exact Function.bijective_id).comp e.symm.bijective
  let φ₀ := underZeroMap e c
  let ψ₀ : N →+ underModule e N c := (ExtendedModule.oneTmul φ₀ N).toAddMonoidHom
  have hψ₀ : ∀ t n, ψ₀ (t • n) = φ₀ t • ψ₀ n := fun t n =>
    (ExtendedModule.oneTmul φ₀ N).map_smulₛₗ t n
  have hψb : Function.Bijective ψ₀ := ExtendedModule.bijective_oneTmul hφ N
  let φi := (AlgEquiv.ofBijective φ₀ hφ).symm.toAlgHom
  let ψi : underModule e N c →+ N := (AddEquiv.ofBijective ψ₀ hψb).symm.toAddMonoidHom
  have hφi : ∀ t, φ₀ (φi t) = t := (AlgEquiv.ofBijective φ₀ hφ).apply_symm_apply
  have hψi' : ∀ n, ψ₀ (ψi n) = n := (AddEquiv.ofBijective ψ₀ hψb).apply_symm_apply
  have hψi : ∀ t n, ψi (t • n) = φi t • ψi n := fun t n => hψb.1 <| by
    rw [hψi', hψ₀, hφi, hψi']
  let Xf := coneFunctor (splitSquareZero k T N (m : ℤ)).squareCone
  let Yf := (splitFamily e N m).obj c'
  let α : Xf ⟶ (splitFamily e N m).obj c := splitConeNat φ₀ ψ₀ hψ₀ m
  have hα : ∀ l, IsHomologyBijective (α.app l) := isHomologyBijective_splitConeNat _ _ _ hφ hψb _
  let u₁ : S.obj ⟶ squareZeroShift k T N m :=
    (splitUnit e N m).app c ≫ shiftNat φi ψi hψi m
  have hu₁ : u₁ ≫ α.app WithInitial.star = (splitUnit e N m).app c := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((splitUnit e N m).app c ≫ ·) ?_).trans (Category.comp_id _)
    exact hom_ext_apply fun x => TrivSqZeroExt.ext
      ((fst_extensionMap φ₀ ψ₀ hψ₀ _).trans ((congrArg φ₀ (fst_extensionMap φi ψi hψi x)).trans
        (hφi _)))
      ((snd_extensionMap φ₀ ψ₀ hψ₀ _).trans ((congrArg ψ₀ (snd_extensionMap φi ψi hψi x)).trans
        (hψi' _)))
  let φ : Xf ⟶ Yf := α ≫ (splitFamily e N m).map f
  let u₂ := (splitUnit e N m).app c'
  have w : tensorRight R S.obj ≫ u₂ = u₁ ≫ φ.app WithInitial.star :=
    ((splitUnit e N m).naturality f).trans
      ((congrArg (· ≫ _) hu₁.symm).trans (Category.assoc _ _ _))
  have hlev : ∀ l, (u₁ ≫ Xf.map (WithInitial.starInitial.to l)) ≫ α.app l =
      (levelUnit (splitUnit e N m) l).app c := fun l =>
    (Category.assoc _ _ _).trans ((congrArg (u₁ ≫ ·) (α.naturality _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hu₁)))
  have hX : ∀ l, ∀ i < 0, (Xf.obj l).obj.deg i = ⊥ := fun l => by
    have h := squareZeroShift_connective k T N (Int.natCast_nonneg m)
    match l with
    | WithInitial.star => exact h
    | WithInitial.of WalkingCospan.left => exact cover_connective _ h
    | WithInitial.of WalkingCospan.right => exact DGQuotient.commQuotient_connective _ h
    | WithInitial.of WalkingCospan.one =>
      exact DGQuotient.commQuotient_connective _ (cover_connective _ h)
  have hκ : ∀ l, IsHomologyBijective (tensorConeComparison φ u₂ l) := fun l => by
    refine isHomologyBijective_tensorDesc (isFlatMap_fromGround_resolution B) S.property (hX l)
      (u₁ ≫ Xf.map (WithInitial.starInitial.to l))
      (u₂ ≫ Yf.map (WithInitial.starInitial.to l)) (φ.app l)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) w).trans ((Category.assoc _ _ _).trans
        ((congrArg (u₁ ≫ ·) (φ.naturality (WithInitial.starInitial.to l)).symm).trans
          (Category.assoc _ _ _).symm))))
      ?_ ((isFlatMap_of_isHomologyBijective (hα l)).comp (isFlatMap_splitFamily e N m l f hg))
    let i := (RingEquiv.ofBijective _
      (bijective_homologyZeroMap_of_isHomologyBijective (hα l))).toCommRingCatIso
    refine (isPushout_splitUnit e N m l f).of_iso (Iso.refl _) i.symm (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_
    · refine (Iso.comp_inv_eq (α := i)).2 ?_
      refine ((congrArg zeroRingMap (hlev l)).symm.trans (zeroRingMap_comp _ _)).trans ?_
      exact congrArg (· ≫ _) (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · refine (Category.comp_id _).trans ?_
      refine (Iso.eq_inv_comp (α := i)).2 ?_
      exact (zeroRingMap_comp _ _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  refine (injectiveTransport_modelledMap_iff hW _).2 ?_
  let l := WithInitial.of WalkingCospan.right
  have hG : ∀ l, ∀ i < 0, (tensor R (semifreeResolution (Xf.obj l))).obj.deg i = ⊥ :=
    fun l i hi => (Submodule.eq_bot_iff _).2 fun a ha => eq_zero_of_isSemifree_of_neg
      (isSemifree_tensor (isSemifree_semifreeResolution _) (isSemifree_semifreeResolution _))
        i hi a ha
  have hi : ∀ l, IsIso (resolvedClass (tensorConeComparison φ u₂ l)) := fun l =>
    isIso_modelledMap_of_isHomologyBijective (X := resolvedAlgebra _) (Y := resolvedAlgebra _)
      (isHomologyBijective_resolutionMap (hG l) (fun i hi => splitFamily_connective e N m l c' i hi)
        (hκ l))
  have := hi WithInitial.star
  have := hi l
  refine (injectiveTransport_iff_of_commSq hW (β := resolvedClass (tensorConeComparison φ u₂ l))
    (α := resolvedClass (tensorConeComparison φ u₂ WithInitial.star))
    (a' := resolvedClass (Yf.map (WithInitial.starInitial.to l))) ?_).2 ?_
  · exact (resolvedClass_comp _ _).symm.trans ((congrArg resolvedClass
      (tensorConeComparison_natural φ u₂ (WithInitial.starInitial.to l))).trans
        (resolvedClass_comp _ _))
  · exact hinj c'.right.obj.zeroHomology (underModule e N c')

variable {X : Over (Spec (CommRingCat.of k))} {J : Type (u + 1)} [Category.{u} J]
  (F : J ⥤ ReductionPoint X) (Z : Prestack k)

section Restriction

variable {D : Type (u + 1)} [Category.{u} D] (Q : D ⥤ CommDGAlgCat.{u} k)
  (hQ : ∀ d, IsSemifree (Q.obj d)) {T T' : Over (animatedAlgebras k : SSet.{u + 1})}
  (t : T.left ⟶ nerve D)

omit [CharZero k] in
/-- Restriction to the product with a left anodyne vertex is a weak equivalence. -/
theorem isWeakEquivalence_precomp_lift_id_const {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (hW : SSet.leftFibrations W.hom) {K : SSet.{u + 1}} {a : K _⦋0⦌}
    (ha : SSet.leftAnodyne (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ K)) {A : SSet.{u + 1}}
    {Φ : A ⊗ K ⟶ animatedAlgebras k} {Ψ : A ⟶ animatedAlgebras k}
    (e : lift (𝟙 A) (SSet.const a : A ⟶ K) ≫ Φ = Ψ) :
    HigherCat.IsWeakEquivalence (mapOver.precomp _ e W.hom) := by
  subst e
  let i : A ⟶ (Δ[0] : SSet.{u + 1}) ⊗ A := lift (SSet.stdSimplex.isTerminalObj₀.from A) (𝟙 A)
  have : IsIso i := ⟨snd _ _, lift_snd _ _, CartesianMonoidalCategory.hom_ext _ _
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [i])⟩
  let c : (Δ[0] : SSet.{u + 1}) ⊗ A ⟶ K ⊗ A := (SSet.const a : Δ[0] ⟶ K) ▷ A
  have : Mono (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ K) :=
    SSet.stdSimplex.isTerminalObj₀.mono_from _
  have hc : HigherCat.IsWeakEquivalence (mapOver.precomp c
      (rfl : c ≫ (β_ K A).hom ≫ Φ = c ≫ (β_ K A).hom ≫ Φ) W.hom) :=
    isWeakEquivalence_precomp_whiskerRight hW _ _ _ fun _ =>
      SSet.isLocalAlong_of_leftAnodyne _ ha hW
  have key : lift (𝟙 A) (SSet.const a : A ⟶ K) = i ≫ c ≫ (β_ K A).hom :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [i, c]) (by simp [i, c, SSet.comp_const])
  have gen : ∀ (l : A ⟶ A ⊗ K), l = i ≫ c ≫ (β_ K A).hom →
      HigherCat.IsWeakEquivalence (mapOver.precomp l (rfl : l ≫ Φ = _) W.hom) := by
    rintro _ rfl
    have h := (((isWeakEquivalence_precomp_leftAnodyne hW (β_ K A).hom
      (MorphismProperty.llp_of_isIso _ _) (rfl : (β_ K A).hom ≫ Φ = _)).comp hc).comp
      (isWeakEquivalence_precomp_leftAnodyne hW i (MorphismProperty.llp_of_isIso _ _)
        (show i ≫ c ≫ (β_ K A).hom ≫ Φ = (i ≫ c ≫ (β_ K A).hom) ≫ Φ by
          simp only [Category.assoc])))
    rwa [SSet.ArrowRetraction.precomp_comp, SSet.ArrowRetraction.precomp_comp] at h
  exact gen _ key

variable (j : T' ⟶ T)

/-- **Over an initial vertex the sections over a diagram are the values at the vertex.** -/
theorem injectiveAlong_whiskerRight_diagramModels {j₀ : J} (hj : IsInitial j₀)
    {Φ : T.left ⊗ (diagramModels F).left ⟶ animatedAlgebras k}
    (hΦ : Φ = pairPoints t (K := diagramModels F) (nerveMap (diagramAlgebras F)) ≫
      modelsPoints (tensorModels Q) (isSemifree_tensorModels Q hQ))
    (h : InjectiveAlong Z.obj j.left
      ((t ≫ nerveMap (Functor.prod' (𝟭 D) ((Functor.const D).obj ((diagramAlgebras F).obj j₀)))) ≫
        modelsPoints (tensorModels Q) (isSemifree_tensorModels Q hQ))) :
    InjectiveAlong Z.obj (j.left ▷ (diagramModels F).left) Φ := by
  subst hΦ
  let a₀ : (nerve J) _⦋0⦌ := ComposableArrows.mk₀ j₀
  have ha := leftAnodyne_const_of_isInitial hj
  have hr : lift (𝟙 T.left) (SSet.const a₀) ≫
      pairPoints t (K := diagramModels F) (nerveMap (diagramAlgebras F)) ≫
        modelsPoints (tensorModels Q) (isSemifree_tensorModels Q hQ) =
      (t ≫ nerveMap (Functor.prod' (𝟭 D) ((Functor.const D).obj ((diagramAlgebras F).obj j₀)))) ≫
        modelsPoints (tensorModels Q) (isSemifree_tensorModels Q hQ) :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (lift_const_pairPoints (K := diagramModels F) t _ a₀ _ (ComposableArrows.ext₀ rfl)))
  exact (injectiveAlong_iff_of_commSq (g := lift (𝟙 T.left) (SSet.const a₀))
    (g' := lift (𝟙 T'.left) (SSet.const a₀))
    (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [SSet.comp_const])) hr
    (isWeakEquivalence_precomp_lift_id_const Z.property ha hr)
    (isWeakEquivalence_precomp_lift_id_const Z.property ha rfl)).2 h

/-- **Restriction of maps out of a diagram over models is injective when that of sections is.** -/
theorem injectiveAlong_diagramStack (ht : t ≫ modelsPoints Q hQ = T.hom)
    (h : InjectiveAlong Z.obj (j.left ▷ (diagramModels F).left)
      (tensorArrowLeft Q hQ t (K := diagramModels F) (nerveMap (diagramAlgebras F)) ≫
        arrowTarget (animatedAlgebras k))) :
    InjectiveAlong (diagramStack F Z).obj j.left T.hom := by
  obtain ⟨ρ, hρ, hρc⟩ :=
    exists_transport (N := diagramSupport F) (leftFibrations_diagramSupport F)
  have hS := isWeakEquivalence_diagramModelSections F Q hQ t ht hρ Z hρc
  have hn := diagramModelSections_natural F Q hQ t ht hρ Z j
  have genZ : ∀ {Ψ : T'.left ⊗ (diagramModels F).left ⟶ animatedAlgebras k}
      (e : (j.left ▷ (diagramModels F).left) ≫ tensorArrowLeft Q hQ t (K := diagramModels F)
        (nerveMap (diagramAlgebras F)) ≫ arrowTarget (animatedAlgebras k) = Ψ),
      Function.Injective (SSet.mapπ₀ (mapOver.precomp _ e Z.obj.hom)) := by
    rintro _ rfl
    exact h
  have gen : ∀ {Ψ : T'.left ⟶ animatedAlgebras k} (e : j.left ≫ T.hom = Ψ),
      Function.Injective (SSet.mapπ₀ (mapOver.precomp _ e (diagramStack F Z).obj.hom)) →
      InjectiveAlong (diagramStack F Z).obj j.left T.hom := by
    rintro _ rfl h'
    exact h'
  refine gen (Over.w j) fun x y hxy => hS.bijective_mapπ₀.1 ?_
  have h' := congrArg (SSet.mapπ₀ (diagramModelSections F Q hQ (j.left ≫ t)
    (by rw [Category.assoc, ht, Over.w j]) hρ Z)) hxy
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, hn, SSet.mapπ₀_comp_apply,
    SSet.mapπ₀_comp_apply] at h'
  exact genZ _ h'

end Restriction

/-- **Maps out of a diagram with an initial vertex have injective transport along a map of models
when their target has along its tensor product with the algebra of the vertex.** -/
theorem injectiveTransport_diagramStack {j₀ : J} (hj : IsInitial j₀) {D : Type (u + 1)}
    [Category.{u} D] (Q : D ⥤ CommDGAlgCat.{u} k) (hQ : ∀ d, IsSemifree (Q.obj d)) {a b : D}
    (f : a ⟶ b)
    (h : InjectiveTransport Z.obj (modelledMap
      (X := ⟨tensor ((resolutionAlgebras k).obj ((diagramAlgebras F).obj j₀)) (Q.obj a),
        isSemifree_tensor (isSemifree_semifreeResolution _) (hQ a)⟩)
      (Y := ⟨tensor ((resolutionAlgebras k).obj ((diagramAlgebras F).obj j₀)) (Q.obj b),
        isSemifree_tensor (isSemifree_semifreeResolution _) (hQ b)⟩)
      (tensorMap (𝟙 ((resolutionAlgebras k).obj ((diagramAlgebras F).obj j₀))) (Q.map f)))) :
    InjectiveTransport (diagramStack F Z).obj
      (modelledMap (X := ⟨Q.obj a, hQ a⟩) (Y := ⟨Q.obj b, hQ b⟩) (Q.map f)) := by
  have := animatedAlgebras.quasicategory k
  let B := (diagramAlgebras F).obj j₀
  let v : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)
  let t : (Δ[1] : SSet.{u + 1}) ⟶ nerve D := SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)
  let T : Over (animatedAlgebras k : SSet.{u + 1}) := Over.mk (t ≫ modelsPoints Q hQ)
  let T' : Over (animatedAlgebras k : SSet.{u + 1}) := Over.mk (v ≫ T.hom)
  let j : T' ⟶ T := Over.homMk v rfl
  -- the edges as maps out of the interval
  have hQedge : T.hom = SSet.yonedaEquiv.symm ((edgeOfHom
      (⟨Q.obj a, hQ a⟩ : (semifreeAlgebras k).Obj)
      ⟨Q.obj b, hQ b⟩ (homOfMap (Q.map f))).map (toAnimated k)).edge := by
    refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
    exact congrArg (fun s => (toAnimated k).app _ ((CoherentNerve.ofNerve _).app _ s))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  refine (injectiveTransport_iff_injectiveAlong (diagramStack F Z).property
    ((edgeOfHom (⟨Q.obj a, hQ a⟩ : (semifreeAlgebras k).Obj)
      ⟨Q.obj b, hQ b⟩ (homOfMap (Q.map f))).map (toAnimated k))).2 ?_
  rw [← hQedge]
  have htensor : (t ≫ nerveMap (Functor.prod' (𝟭 D) ((Functor.const D).obj B))) ≫
      modelsPoints (tensorModels Q) (isSemifree_tensorModels Q hQ) =
      SSet.yonedaEquiv.symm ((edgeOfHom
        (⟨tensor ((resolutionAlgebras k).obj B) (Q.obj a),
          isSemifree_tensor (isSemifree_semifreeResolution _) (hQ a)⟩ : (semifreeAlgebras k).Obj)
        ⟨tensor ((resolutionAlgebras k).obj B) (Q.obj b),
          isSemifree_tensor (isSemifree_semifreeResolution _) (hQ b)⟩
        (homOfMap (tensorMap (𝟙 ((resolutionAlgebras k).obj B)) (Q.map f)))).map
          (toAnimated k)).edge := by
    refine (congrArg (· ≫ _) (SSet.yonedaEquiv_symm_comp _ _)).trans
      ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_))
    refine congrArg (fun s => (toAnimated k).app _ ((CoherentNerve.ofNerve _).app _ s))
      (ComposableArrows.ext₁ rfl rfl ?_)
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact congrArg homOfMap (congrArg (CommDGAlgCat.tensorMap · (Q.map f))
      ((resolutionAlgebras k).map_id B))
  have hZ := (injectiveTransport_iff_injectiveAlong Z.property ((edgeOfHom
      (⟨tensor ((resolutionAlgebras k).obj B) (Q.obj a),
        isSemifree_tensor (isSemifree_semifreeResolution _) (hQ a)⟩ : (semifreeAlgebras k).Obj)
      ⟨tensor ((resolutionAlgebras k).obj B) (Q.obj b),
        isSemifree_tensor (isSemifree_semifreeResolution _) (hQ b)⟩
      (homOfMap (tensorMap (𝟙 ((resolutionAlgebras k).obj B)) (Q.map f)))).map
        (toAnimated k))).1 h
  rw [← htensor] at hZ
  exact injectiveAlong_diagramStack F Z Q hQ (T := T) (T' := T') t j rfl
    (injectiveAlong_whiskerRight_diagramModels F Z Q hQ (T := T) (T' := T') t j hj
      (tensorArrowLeft_target (T := T) (K := diagramModels F) Q hQ t
        (nerveMap (diagramAlgebras F))) hZ)

/-- **Maps out of a diagram with an initial vertex inherit injective deformations.** -/
theorem injectiveOnShift_diagramStack {j₀ : J} (hj : IsInitial j₀) {n : ℕ}
    (hZ : InjectiveOnShift Z.obj n) : InjectiveOnShift (diagramStack F Z).obj n := by
  intro T _ _ N _ _ _ _ _ _
  exact injectiveTransport_diagramStack F Z hj
    (resolvedCone (splitSquareZero k T N (n : ℤ)).squareCone) (isSemifree_resolvedCone _)
    ((coneShapeLift.{u} WalkingCospan).map
      (WithInitial.starInitial.to (WithInitial.of WalkingCospan.right)))
    (injectiveTransport_tensor_splitQuotient Z.property hZ T N _)

end LanglandsSpectral

end
