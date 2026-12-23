import Canon.DerivedGeometry.SchemeStack.Proofs.PointsClauses
import Canon.Lemmas.DerivedGeometry.SchemeStacks.Proofs.Product
import Canon.Lemmas.InfinityCat.BaseProductFibres
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.SchemeStackOpenImages
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.SmoothAffineComparison
import Canon.Lemmas.LanglandsSpectral.LS.CurveGluing
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.Proofs.SchemeStackPoint
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.PointLocusTransports
import Mathlib.AlgebraicGeometry.Group.Abelian

/-!
# Connected deformations of the stack of a smooth separated group

The components of the points of the stack of a group scheme are divided by the shear
`(a, b) ↦ (a b⁻¹, b)`, so two deformations of one point over `T` differ by a deformation of the
unit.  Those lie in one affine open around the unit, whose points over `T ⊕ N[n]`, `n ≥ 1`, are
determined by those over `T` as it is smooth.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* II.1, 7.3.

## Main results

* `LanglandsSpectral.isSeparated_of_grpObj`: groups over a field are separated.
* `LanglandsSpectral.injectiveOnShift_schemeStack_of_group`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
open DerivedGeometry.DGQuotient (commQuotient commQuotientMap)
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]
  {F : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) ⥤ Prestack k}
  {θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _}
  (hθ : ∀ X, SSet.IsUniversalMapTo IsDerivedStack (θ.app X))

include hθ in
/-- Components of the points of the stack of a product are the pairs of components. -/
theorem bijective_mapπ₀_schemeStack_pair
    {A B W : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    (p : W ⟶ A) (q : W ⟶ B) (h : IsPullback p q (toUnit A) (toUnit B))
    (v : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    Function.Bijective fun c =>
      (SSet.mapπ₀ (overFibreMap (F.map p).hom v) c,
        SSet.mapπ₀ (overFibreMap (F.map q).hom v) c) := by
  let c := Prestack.prod.lift (F.map p) (F.map q)
  have hc : HigherCat.IsWeakEquivalence (overFibreMap c.hom v) :=
    isWeakEquivalence_fibre_of_isEquivalence c
      (isEquivalence_schemeStackProductComparison F θ hθ p q h) v
  have h₁ : c.hom ≫ InfinityCat.baseProd.fst (F.obj A).obj (F.obj B).obj = (F.map p).hom :=
    Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have h₂ : c.hom ≫ InfinityCat.baseProd.snd (F.obj A).obj (F.obj B).obj = (F.map q).hom :=
    Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  convert (InfinityCat.baseProd.bijective_mapπ₀ (J := (F.obj A).obj) (O := (F.obj B).obj) v).comp
    hc.bijective_mapπ₀ using 1
  funext x
  refine Prod.ext ?_ ?_
  · exact (congrArg (fun m => SSet.mapπ₀ (overFibreMap m v) x) h₁.symm).trans
      ((congrArg (fun m => SSet.mapπ₀ m x) (pathFibreProduct.overFibreMap_comp_eq _ _)).trans
        (SSet.mapπ₀_comp_apply _ _ _))
  · exact (congrArg (fun m => SSet.mapπ₀ (overFibreMap m v) x) h₂.symm).trans
      ((congrArg (fun m => SSet.mapπ₀ m x) (pathFibreProduct.overFibreMap_comp_eq _ _)).trans
        (SSet.mapπ₀_comp_apply _ _ _))

omit [CharZero k] in
/-- A map of schemes on the components of the points of the stacks. -/
theorem mapπ₀_schemeStack_comp {A B C : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    (f : A ⟶ B) (g : B ⟶ C) (v : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
    (x : SSet.π₀ (pullback (F.obj A).obj.hom (SSet.const (X := Δ[0]) v))) :
    SSet.mapπ₀ (overFibreMap (F.map g).hom v) (SSet.mapπ₀ (overFibreMap (F.map f).hom v) x) =
      SSet.mapπ₀ (overFibreMap (F.map (f ≫ g)).hom v) x := by
  rw [← SSet.mapπ₀_comp_apply, ← pathFibreProduct.overFibreMap_comp_eq, F.map_comp]
  rfl

include hθ in
/-- Every point of the stack of the point lies in every forward closed set containing the unit
point. -/
theorem schemeStack_point_mem {P : Set ((F.obj (𝟙_ _)).points _⦋0⦌)}
    (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P)
    (h₀ : (θ.app (𝟙_ _)).left.app (op ⦋0⦌) (nerveEquiv.symm
      (((Scheme.schemePoints (CommRingCat.of k)).obj (𝟙_ _)).elementsMk (CommAlgCat.of k k)
        (toUnit _))) ∈ P)
    (w : (F.obj (𝟙_ _)).points _⦋0⦌) : w ∈ P := by
  have := animatedAlgebras.quasicategory k
  let e := Over.homMk (U := (schemeOrdinaryPoints k).obj (𝟙_ _)) (V := (point k).obj)
    ((schemeOrdinaryPoints k).obj (𝟙_ _)).hom (Category.comp_id _)
  have he : SSet.IsUniversalMapTo IsDerivedStack e :=
    RankOne.isUniversalMapTo_point_schemeOrdinaryPoints (k := k)
  have : SSet.Quasicategory (point k).obj.left := animatedAlgebras.quasicategory k
  obtain ⟨H, hH, hHe⟩ := he.exists_isEquivalenceOver (hθ (𝟙_ _))
  obtain ⟨K, K₀, K₁, -, hK⟩ := hHe.exists_invertibleTransformation
  let z₀ : ((schemeOrdinaryPoints k).obj (𝟙_ _)).left _⦋0⦌ := nerveEquiv.symm
    (((Scheme.schemePoints (CommRingCat.of k)).obj (𝟙_ _)).elementsMk (CommAlgCat.of k k)
      (toUnit _))
  have : SSet.Quasicategory ((F ⋙ ObjectProperty.ι _).obj (𝟙_ _)).left :=
    quasicategory_of_leftFibrations (F.obj (𝟙_ _)).property
  let d : SSet.Edge ((e ≫ H).left.app _ z₀) ((θ.app (𝟙_ _)).left.app _ z₀) :=
    SSet.Edge.mk
      (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const z₀) (𝟙 Δ[1]) ≫ K))
      (by rw [δ_one_component, K₀]) (by rw [δ_zero_component, K₁])
  obtain ⟨I⟩ := (isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' _) rfl (hK z₀) :
    InfinityCat.IsInvertibleEdge d).nonempty_invStruct
  have hA : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k))) :=
    isStronglyInitial_ofAlgebraFunctor_self (isEquivalence_toAnimated k)
  have hz : e.left.app (op ⦋0⦌) z₀ = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k)) :=
    congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hHi : IsStronglyInitial ((e ≫ H).left.app (op ⦋0⦌) z₀) := by
    change IsStronglyInitial (H.left.app _ (e.left.app _ z₀))
    rw [hz]
    exact hH.isEquivalence.isStronglyInitial_app hA
  obtain ⟨ε⟩ := (hHi.of_invStruct I).nonempty_edge w
  exact hP _ _ ε h₀

omit [CharZero k] in
/-- A group over a field is separated: its diagonal is a base change of its unit. -/
theorem isSeparated_of_grpObj (V : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [GrpObj V] :
    AlgebraicGeometry.IsSeparated V.hom := by
  have h : IsPullback (lift (𝟙 V) (𝟙 V)) (toUnit V) (fst V V * (snd V V)⁻¹) η[V] := by
    refine IsPullback.mk' ?_ (fun W φ φ' h₁ _ => ?_) fun W a b hab => ⟨a ≫ fst V V, ?_,
      toUnit_unique _ _⟩
    · simp [MonObj.comp_mul, GrpObj.comp_inv, MonObj.one_eq_one]
    · simpa [comp_lift] using congrArg (· ≫ fst V V) h₁
    · refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      rw [MonObj.comp_mul, GrpObj.comp_inv, toUnit_unique b (toUnit W),
        show toUnit W ≫ η[V] = (1 : W ⟶ V) from (Hom.one_def (X := W) (M := V)).symm,
        mul_inv_eq_one] at hab
      simpa using hab
  refine ⟨?_⟩
  have hl : IsClosedImmersion (lift (𝟙 V) (𝟙 V)).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (h.map (Over.forget _)).flip (inferInstanceAs (IsClosedImmersion η[V].left))
  rwa [show Limits.pullback.diagonal V.hom = (lift (𝟙 V) (𝟙 V)).left from rfl]

variable {V : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [GrpObj V]
  [AlgebraicGeometry.IsSeparated V.hom] [Smooth V.hom]

omit [CharZero k] [AlgebraicGeometry.IsSeparated V.hom] [Smooth V.hom] in
/-- The division map with the second projection exhibits the square of a group. -/
theorem isPullback_divMap :
    IsPullback (fst V V * (snd V V)⁻¹) (snd V V) (toUnit V) (toUnit V) := by
  refine IsPullback.mk' (toUnit_unique _ _) (fun W φ φ' h₁ h₂ => ?_) fun W a b _ =>
    ⟨lift (a * b) b, ?_, lift_snd _ _⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ h₂
    rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, GrpObj.comp_inv, h₂] at h₁
    exact mul_right_cancel h₁
  · rw [MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, mul_inv_cancel_right]

include hθ in
/-- Deformations of one point of the stack of a group are joined when those of the unit are. -/
theorem π₀_mk_eq_of_transports_schemeStack_group
    (n : ℕ) (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
    [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]
    {x x' : (algebraFibre (F.obj V).obj (squareZeroShift k T N (n + 1 : ℕ))) _⦋0⦌}
    {y : (algebraFibre (F.obj V).obj
      (commQuotient (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) _⦋0⦌}
    (hx : Transports (resolvedClass
      (commQuotientMap (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) x y)
    (hx' : Transports (resolvedClass
      (commQuotientMap (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) x' y) :
    SSet.π₀.mk x = SSet.π₀.mk x' := by
  have := animatedAlgebras.quasicategory k
  let a := resolvedPoint (squareZeroShift k T N (n + 1 : ℕ))
  let b := resolvedPoint (commQuotient (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)
  let D : V ⊗ V ⟶ V := fst V V * (snd V V)⁻¹
  have hVV := (F.obj (V ⊗ V)).property
  have hp : IsPullback (fst V V) (snd V V) (toUnit V) (toUnit V) :=
    IsPullback.of_is_product' (CartesianMonoidalCategory.tensorProductIsBinaryProduct V V)
      isTerminalTensorUnit
  obtain ⟨c, hc⟩ :=
    (bijective_mapπ₀_schemeStack_pair hθ _ _ hp a).2 (SSet.π₀.mk x, SSet.π₀.mk x')
  obtain ⟨c₀, hc₀⟩ :=
    (bijective_mapπ₀_schemeStack_pair hθ _ _ hp a).2 (SSet.π₀.mk x', SSet.π₀.mk x')
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨c₀, rfl⟩ := SSet.π₀.mk_surjective c₀
  simp only [SSet.mapπ₀_mk, Prod.mk.injEq] at hc hc₀
  obtain ⟨q, hq⟩ := Transports.exists_right hVV (resolvedClass
    (commQuotientMap (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) c
  obtain ⟨q₀, hq₀⟩ := Transports.exists_right hVV (resolvedClass
    (commQuotientMap (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) c₀
  have hVh := (F.obj V).property
  -- both pairs transport to the diagonal pair
  let r := (overFibreMap (F.map (lift (𝟙 V) (𝟙 V))).hom b).app _ y
  have hdiag : ∀ {z : (pullback (F.obj (V ⊗ V)).obj.hom (SSet.const (X := Δ[0]) b)) _⦋0⦌},
      SSet.π₀.mk ((overFibreMap (F.map (fst V V)).hom b).app _ z) = SSet.π₀.mk y →
      SSet.π₀.mk ((overFibreMap (F.map (snd V V)).hom b).app _ z) = SSet.π₀.mk y →
      SSet.π₀.mk z = SSet.π₀.mk r := fun {z} h₁ h₂ => by
    refine (bijective_mapπ₀_schemeStack_pair hθ _ _ hp b).1 ?_
    simp only [← SSet.mapπ₀_mk, r, mapπ₀_schemeStack_comp, lift_fst, lift_snd,
      CategoryTheory.Functor.map_id] at h₁ h₂ ⊢
    simp only [SSet.mapπ₀_mk] at h₁ h₂ ⊢
    rw [h₁, h₂]
    simp [overFibreMap]
  have hqr : SSet.π₀.mk q = SSet.π₀.mk r := hdiag
    ((hq.map (F.map (fst V V)).hom).congr hVh hc.1 rfl |>.π₀_mk_eq hVh hx)
    ((hq.map (F.map (snd V V)).hom).congr hVh hc.2 rfl |>.π₀_mk_eq hVh hx')
  have hqr₀ : SSet.π₀.mk q₀ = SSet.π₀.mk r := hdiag
    ((hq₀.map (F.map (fst V V)).hom).congr hVh hc₀.1 rfl |>.π₀_mk_eq hVh hx')
    ((hq₀.map (F.map (snd V V)).hom).congr hVh hc₀.2 rfl |>.π₀_mk_eq hVh hx')
  -- their quotients are deformations of the unit
  let u₁ := (overFibreMap (F.map (toUnit V)).hom b).app _ y
  let z := (overFibreMap (F.map η[V]).hom b).app _ u₁
  have hz : SSet.π₀.mk ((overFibreMap (F.map D).hom b).app _ r) = SSet.π₀.mk z := by
    simp only [← SSet.mapπ₀_mk, r, z, u₁, mapπ₀_schemeStack_comp]
    rw [show lift (𝟙 V) (𝟙 V) ≫ D = toUnit V ≫ η[V] by
      simp [D, MonObj.comp_mul, GrpObj.comp_inv, MonObj.one_eq_one]]
  have hd := (hq.map (F.map D).hom).congr hVh rfl
    ((congrArg (SSet.mapπ₀ (overFibreMap (F.map D).hom b)) hqr).trans
      ((SSet.mapπ₀_mk _ r).trans hz))
  have hd₀ := (hq₀.map (F.map D).hom).congr hVh rfl
    ((congrArg (SSet.mapπ₀ (overFibreMap (F.map D).hom b)) hqr₀).trans
      ((SSet.mapπ₀_mk _ r).trans hz))
  -- the affine open around the unit
  let x₁ := (η[V]).left (IsLocalRing.closedPoint k)
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    (Scheme.isBasis_affineOpens V.left).exists_subset_of_mem_open (Set.mem_univ x₁) isOpen_univ
  have hcl := isEquivalence_schemeOnClassicalPoints (isEquivalence_toAnimated k) _ (hθ V)
  obtain ⟨s, cI, hs, hcn, hst⟩ := exists_pointFunction_schemeOnClassicalPoints (θ.app V) hcl
  obtain ⟨C, j, hj, hrange⟩ := Scheme.exists_algSpec_range_eq hU
  obtain ⟨hmem, hinit⟩ := isStronglyInitial_image_of_isOpenImmersion (hθ V) cI hs hcn hst j
  let P := pointLocus s (Set.range j.left)
  let j₀ : ((Scheme.schemePoints (CommRingCat.of k)).obj (𝟙_ _)).Elements :=
    ((Scheme.schemePoints (CommRingCat.of k)).obj (𝟙_ _)).elementsMk (CommAlgCat.of k k)
      (toUnit _)
  have hzP : (pullback.fst _ _ : _ ⟶ (F.obj V).obj.left).app _ z ∈ P := by
    rw [show (pullback.fst _ _ : _ ⟶ (F.obj V).obj.left).app _ z = _ from
      fst_app_overFibreMap (F.map η[V]).hom u₁]
    refine schemeStack_point_mem hθ (P := (F.map η[V]).hom.left.app _ ⁻¹' P)
      (fun _ _ ε h => pointLocus_edge hs (ε.map _) h) ?_ _
    let j₁ := ((Scheme.schemePoints (CommRingCat.of k)).obj V).elementsMk (CommAlgCat.of k k)
      ((toUnit _ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ 𝟙_ _) ≫ η[V])
    refine Set.mem_of_eq_of_mem (y := (θ.app V).left.app (op ⦋0⦌) (nerveEquiv.symm j₁)) ?_ ?_
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg CommaMorphism.left
        (θ.naturality η[V])) (op ⦋0⦌)) (nerveEquiv.symm j₀)).symm.trans
          (congrArg ((θ.app V).left.app _) (ComposableArrows.ext₀ rfl))
    · change Set.range (s _).left ⊆ _
      refine (congrArg (fun m : _ ⟶ V => Set.range m.left ⊆ Set.range j.left) (hst j₁)).mpr ?_
      rintro _ ⟨t, rfl⟩
      rw [hrange]
      change (η[V]).left _ ∈ U
      exact Set.mem_of_eq_of_mem (s := (U : Set V.left)) (congrArg (η[V]).left
        (Subsingleton.elim (α := AlgebraicGeometry.Spec (CommRingCat.of k)) _ _)) hxU
  have : Algebra.Smooth k C := by
    have : Smooth ((algSpec (CommRingCat.of k)).obj (op C)).hom := by
      rw [← Over.w j]
      infer_instance
    exact RingHom.smooth_algebraMap.1 (HasRingHomProperty.Spec_iff.1 this)
  have hD : SSet.π₀.mk ((overFibreMap (F.map D).hom a).app _ c) =
      SSet.π₀.mk ((overFibreMap (F.map D).hom a).app _ c₀) := by
    refine π₀_mk_eq_of_mem_pointLocus (W := (F.obj V).obj) hs
      (fun i hi => squareZeroShift_connective k T N (Int.natCast_nonneg (n + 1)) i hi)
      (fun i hi => splitSquareZero_quotient_discrete k T N ((n + 1 : ℕ) : ℤ) i hi.ne)
      (bijective_homologyZeroMap_splitQuotient T N n) hVh C hinit ?_ hd hd₀ hzP
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w (θ.app V)) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl))
  have hcc : SSet.π₀.mk c = SSet.π₀.mk c₀ :=
    (bijective_mapπ₀_schemeStack_pair hθ _ _ (isPullback_divMap (V := V)) a).1
      (Prod.ext (by simpa only [SSet.mapπ₀_mk] using hD)
        (by simpa only [SSet.mapπ₀_mk] using hc.2.trans hc₀.2.symm))
  have := congrArg (SSet.mapπ₀ (overFibreMap (F.map (fst V V)).hom a)) hcc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
  exact hc.1.symm.trans (this.trans hc₀.1)

/-- **The stack of a smooth separated group has connected deformations.** -/
theorem injectiveOnShift_schemeStack_of_group {Q : Over (animatedAlgebras k : SSet.{u + 1})}
    {j : (schemeOrdinaryPoints k).obj V ⟶ Q} (hj : SSet.IsUniversalMapTo IsDerivedStack j)
    (n : ℕ) : InjectiveOnShift Q (n + 1 : ℕ) := by
  obtain ⟨F, θ, hθ, -, -⟩ := exists_schemeStacks_points k
  obtain ⟨e, he, -⟩ := hj.exists_isEquivalenceOver (hθ V)
  refine InjectiveOnShift.of_isEquivalenceOver ?_ hj.1 (F.obj V).property e he
  intro T _ _ N _ _ _ _ _ _ x x' y hx hx'
  exact π₀_mk_eq_of_transports_schemeStack_group hθ n T N hx hx'

end LanglandsSpectral

end
