import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.ExteriorProduct
import Canon.InfinityCat.PresentablyStableMonoidal
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.InfinityCat.InitialValuedFunctors
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.MeetFamiliesMonoidal
import Canon.Lemmas.InfinityCat.RelativeTensor.Restriction
import Canon.Lemmas.InfinityCat.SelfTensored
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.TrivialDelta
import Canon.Lemmas.InfinityCat.ZeroStableCategory
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.SSet.ConeSpaceInitial
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits

/-!
# The zero category as a tensor product over any base

For a monoidal infinity-category `q` that is isomorphic to its base, the zero category, and a
coCartesian fibration `a : A ⟶ N(Δᵒᵖ)` whose fibre over `[0]` has only initial objects, the
exterior product exhibits the zero category as the tensor product of two copies of itself over `A`.

## Main results

* `FurtherTheory.ZeroTensor.isPresentablyStableSymmetricMonoidal_id`
* `FurtherTheory.ZeroTensor.exists_isStableRelativeTensor`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat Opposite
  Limits

namespace FurtherTheory.ZeroTensor

/-- A fibre of an isomorphism is terminal. -/
noncomputable def isTerminalFibre {X S : SSet.{u}} (π : X ⟶ S) [IsIso π] (s : S _⦋0⦌) :
    IsTerminal (fibre π s : SSet.{u}) :=
  IsTerminal.ofUniqueHom
    (fun _ => SSet.const ⟨(inv π).app _ s, (vertex_mem_fibre_iff _ _ _).2 (app_app_inv π s)⟩)
    fun _ _ => fibre_iso_hom_ext π s _ _ _

/-- Every map into a terminal simplicial set preserves small colimits. -/
theorem preservesSmallColimits_of_isTerminal {X Y : SSet.{u}} (hY : IsTerminal Y) (F : X ⟶ Y) :
    SSet.PreservesSmallColimits.{w} F := by
  have := (isStableCategory_of_isTerminal hY).quasicategory
  obtain ⟨z, hz⟩ := (isStableCategory_of_isTerminal hY).exists_zero
  rw [hY.hom_ext F (SSet.const z)]
  exact preservesSmallColimits_const_of_isHomInitial hz.1

/-- A terminal simplicial set is presentable. -/
theorem exists_isPresentable_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) :
    ∃ _ : X.Quasicategory, InfinityCat.IsPresentable.{w} X := by
  have := (isStableCategory_of_isTerminal hX).quasicategory
  let e := ZeroCategory.isTerminalPoint.uniqueUpToIso hX
  exact ⟨inferInstance, (isEquivalence_of_isIso e.hom).isPresentable_iff.1 ZeroCategory.isPresentable⟩

/-- The zero category is presentably stable symmetric monoidal. -/
theorem isPresentablyStableSymmetricMonoidal_id :
    SymmetricMonoidalInfinityCategory.IsPresentablyStableSymmetricMonoidal.{w}
      (⟨_, 𝟙 NFin.{u}, inferInstance⟩ : SymmetricMonoidalInfinityCategory.{u}) := by
  have hT : IsTerminal (underlying (𝟙 NFin.{u}) : SSet.{u}) := isTerminalFibre _ _
  exact ⟨⟨exists_isPresentable_of_isTerminal hT,
    fun T _ => ⟨fun _ => preservesSmallColimits_of_isTerminal hT _,
      fun _ => preservesSmallColimits_of_isTerminal hT _⟩⟩, isStableCategory_of_isTerminal hT⟩

/-- A symmetric monoidal functor restricts along the cut functor to a monoidal functor. -/
theorem isMonoidalFunctor_lift {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : W ⟶ NFin.{u}}
    [hV : IsSymmetricMonoidal q] [hW : IsSymmetricMonoidal q'] {F : V ⟶ W}
    (hF : IsSymMonFunctor q q' F) :
    IsMonoidalFunctor (associativeMonoidal q) (associativeMonoidal q')
      (pullback.lift (pullback.fst _ _ ≫ F) (pullback.snd _ _)
        (by rw [Category.assoc, hF.1, pullback.condition])) := by
  have := hW.isCoCartesianFibration.1
  refine ⟨pullback.lift_snd _ _ _, fun e he => ?_⟩
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
  have h := hF.2 _
    ((Straightening.isCoCartesianEdge_app_iff_of_isPullback
      hV.isCoCartesianFibration
      (IsPullback.of_hasPullback q (NDelta.cut 1)) e).2 he)
  exact (congrArg
    (fun φ : associativeMonoidalTotal q ⟶ W => IsCoCartesianEdge q' (φ.app _ e))
    (pullback.lift_fst _ _ _)).mpr h

/-- Over `[0]` the truth values with conjunction have one family, the empty one, and it is
initial. -/
theorem isHomInitial_truthValues_zero
    (z : (fibre (associativeMonoidal (MeetFam.proj Prop)) (NDelta.pt fun _ => ⦋0⦌) :
      SSet.{0}) _⦋0⦌) :
    IsHomInitial (fibre (associativeMonoidal (MeetFam.proj Prop)) (NDelta.pt fun _ => ⦋0⦌) :
      SSet.{0}) z := by
  have hc : (NDelta.cut.{0} 1).app _ (NDelta.pt fun _ => ⦋0⦌) = NFin.pt 0 :=
    ComposableArrows.ext₀ rfl
  have hT : IsTerminal (fibre (MeetFam.proj Prop) (NFin.pt 0) : SSet.{0}) :=
    IsTerminal.ofIso (IsTerminal.ofUniqueHom
      (fun _ => SSet.const (nerveEquiv.symm (⟨fun i => i.elim0⟩ : JoinFam.Fibre Prop 0)))
      fun _ F => by
        refine NatTrans.ext (funext fun n => ?_)
        ext σ : 3
        refine ComposableArrows.ext (fun _ => JoinFam.Fibre.ext (L := Prop) (funext fun j => j.elim0))
          fun _ _ => ?_
        exact Subsingleton.elim _ _)
      (MeetFam.fibreIso (L := Prop) 0)
  rw [← hc] at hT
  exact (isHomInitial_iff_of_iso
    (fibreIsoOfIsPullback (IsPullback.of_hasPullback (MeetFam.proj Prop) (NDelta.cut 1)).flip.flip
      (NDelta.pt fun _ => ⦋0⦌)) z).1 (isZeroVertex_of_isTerminal hT _).1

variable {A Z : SSet.{u}} (q : Z ⟶ NDelta.{u} 1) [IsIso q]

/-- If the edges in `U` are exactly those of a section `a` of the target, the target is an
isomorphism on `U`. -/
theorem isIso_arrowEnd {N : SSet.{u}} (U : ((ihom (Δ[1] : SSet.{u})).obj N).Subcomplex)
    (a : N ⟶ (ihom (Δ[1] : SSet.{u})).obj N) (ha : a ≫ arrowEnd N 1 = 𝟙 N)
    (hU : ∀ d x, x ∈ U.obj d ↔ x = (arrowEnd N 1 ≫ a).app d x) :
    IsIso (U.ι ≫ arrowEnd N 1) := by
  have hle : Subcomplex.range a ≤ U := by
    rintro d _ ⟨t, rfl⟩
    exact (hU d _).2 (congrArg (a.app d)
      (ConcreteCategory.congr_hom (NatTrans.congr_app ha d) t)).symm
  refine ⟨⟨Subcomplex.lift a hle, ?_, ?_⟩⟩
  · rw [← cancel_mono U.ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    ext d x
    exact ((hU d _).1 x.2).symm
  · rw [Subcomplex.lift_ι_assoc, ha]

/-- A section of marked edges over the base gives one for an isomorphism onto the base. -/
theorem isIso_arrows (s : NDelta.{u} 1 ⟶ (ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1))
    (hs : s ≫ arrowEnd _ 1 = 𝟙 _) (U : ((ihom (Δ[1] : SSet.{u})).obj Z).Subcomplex)
    (hU : ∀ d x, x ∈ U.obj d ↔ x ∈ (coCartesianArrows q).obj d ∧
      ((ihom (Δ[1] : SSet.{u})).map q).app d x = (arrowEnd Z 1 ≫ q ≫ s).app d x) :
    IsIso (U.ι ≫ arrowEnd Z 1) := by
  have hm : (ihom (Δ[1] : SSet.{u})).map q ≫ (ihom (Δ[1] : SSet.{u})).map (inv q) = 𝟙 _ := by
    rw [← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
  have hm' : (ihom (Δ[1] : SSet.{u})).map (inv q) ≫ (ihom (Δ[1] : SSet.{u})).map q = 𝟙 _ := by
    rw [← Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
  refine isIso_arrowEnd U (q ≫ s ≫ (ihom (Δ[1] : SSet.{u})).map (inv q)) ?_ fun d x => ?_
  · rw [Category.assoc, Category.assoc, map_arrowEnd, reassoc_of% hs, IsIso.hom_inv_id]
  · rw [hU]
    refine ⟨fun h => ?_, fun h => ⟨fun _ => isCoCartesianEdge_of_isIso q _, ?_⟩⟩
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hm d) x).symm.trans
        (congrArg (((ihom (Δ[1] : SSet.{u})).map (inv q)).app d) h.2)
    · refine (congrArg (((ihom (Δ[1] : SSet.{u})).map q).app d) h).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hm' d) _

/-- A map over the base to the zero category is a monoidal functor. -/
theorem isMonoidalFunctor_of_isIso {p : A ⟶ NDelta.{u} 1} {F : A ⟶ Z} (h : F ≫ q = p) :
    IsMonoidalFunctor p q F :=
  ⟨h, fun _ _ => isCoCartesianEdge_of_isIso q _⟩

/-- The zero category over `N(Fin_*)`, restricted along the cut functor, is the base. -/
theorem isIso_associativeMonoidal_id : IsIso (associativeMonoidal (𝟙 NFin.{u})) := by
  unfold associativeMonoidal
  infer_instance

/-- The marked entry of a family is determined over the zero category. -/
theorem isIso_selfTensored_toOperad : IsIso (selfTensored.toOperad q) := by
  refine isIso_arrows q NDelta.markedArrow ?_ _ fun d x => Iff.rfl
  rw [NDelta.markedArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  exact ι₁_nerveHomotopy _

/-- The marked first entry of a family is determined over the zero category. -/
theorem isIso_rightSelfTensored_toOperad : IsIso (rightSelfTensored.toOperad q) := by
  refine isIso_arrows q NDelta.markedFirstArrow ?_ _ fun d x => Iff.rfl
  rw [NDelta.markedFirstArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  exact ι₁_nerveHomotopy _

/-- The outer edge of `[n + 2]` ends at `[1]`. -/
theorem outerArrow_arrowEnd_one :
    NDelta.outerArrow.{u} ≫ arrowEnd _ 1 = SSet.const (NDelta.corolla 1) := by
  rw [NDelta.outerArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  refine (ι₁_nerveHomotopy _).trans ?_
  exact nerveMap_const (op (DeltaN.corolla.{u} 1))

/-- The tensor product of the entries of a square lies over `[1]`. -/
theorem value_comp {E : SSet.{u}} (qE : E ⟶ NDelta.{u} 1) :
    exteriorSquares.value qE ≫ qE = SSet.const (NDelta.corolla 1) := by
  have h : pullback.fst _ _ ≫ (coCartesianArrows qE).ι ≫ (ihom (Δ[1] : SSet.{u})).map qE =
      (pullback.snd _ _ : exteriorSquares qE ⟶ _) ≫
        rightSelfTensored.toBase (selfTensored.toBase qE) ≫ NDelta.outerArrow := by
    have := (pullback.condition : pullback.fst _ _ ≫ _ = (pullback.snd _ _ :
      exteriorSquares qE ⟶ _) ≫ _) =≫ snd _ _
    simpa only [Category.assoc, lift_snd] using this
  rw [exteriorSquares.value, Category.assoc, Category.assoc, ← map_arrowEnd,
    reassoc_of% h, outerArrow_arrowEnd_one, comp_const, comp_const]

/-- A vertex equivalent to an initial one is initial. -/
theorem isHomInitial_of_invertible {E : SSet.{u}} [Quasicategory E]
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    {f g : Δ[0] ⟶ E} (hf : IsHomInitial E (yonedaEquiv f)) (h : AreNaturallyEquivalent f g) :
    IsHomInitial E (yonedaEquiv g) := by
  have := (isStableCategory_of_isTerminal
    (stdSimplex.isTerminalObj₀ : IsTerminal (Δ[0] : SSet.{u}))).quasicategory
  have hp : SSet.PreservesSmallColimits.{w} f := by
    have e : f = SSet.const (yonedaEquiv f) :=
      yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
    rw [e]
    exact preservesSmallColimits_const_of_isHomInitial hf
  have hq : SSet.PreservesSmallColimits.{w} g := by
    rw [preservesSmallColimits_iff] at hp ⊢
    obtain ⟨W, W₀, W₁, hW⟩ := h
    intro K hK c x hc
    obtain ⟨d, z, hd, hz⟩ := hE K hK (ι₀ ≫ c ≫ ι₁ ≫ W)
    rw [← W₁]
    exact IsColimitCocone.of_invertibleTransformation hc.1 W hW
      (by rw [W₀]; exact hp K hK c x hc) hz hd
  exact isHomInitial_app_of_preservesSmallColimits hq
    (isZeroVertex_of_isTerminal stdSimplex.isTerminalObj₀ _).1

/-- An invertible edge makes the constant maps at its ends naturally equivalent. -/
theorem areNaturallyEquivalent_const {E : SSet.{u}} {x y : E _⦋0⦌} (e : Edge x y)
    (he : IsInvertibleEdge e) :
    AreNaturallyEquivalent (SSet.const x : Δ[0] ⟶ E) (SSet.const y) := by
  refine ⟨snd _ _ ≫ yonedaEquiv.symm e.edge, ?_, ?_, fun k => ?_⟩
  · rw [ι₀_snd_yonedaEquiv_symm, e.src_eq]
  · rw [ι₁_snd_yonedaEquiv_symm, e.tgt_eq]
  · refine isInvertibleEdge_of_edge_eq (f := e) ?_ he
    show e.edge = SSet.yonedaEquiv _
    rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]

/-- Balanced functors on two fibre products over a coCartesian fibration take initial values, if
the fibre over `[0]` of the first has only initial objects. -/
theorem isHomInitial_of_isBalanced {M N : SSet.{u}} {a : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
    {l : N ⟶ A} (hb : IsCoCartesianFibration (barToBase a r l))
    (hM : ∀ z, IsHomInitial (tensoredUnderlying a r : SSet.{u}) z)
    {E : SSet.{u}} [Quasicategory E]
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    {G : pullback r l ⟶ E} (hG : IsBalancedCocontinuous.{w} a r l G)
    (v : (pullback r l) _⦋0⦌) : IsHomInitial E (G.app _ v) := by
  obtain ⟨H, hH, hGH⟩ := hG.2
  let φ := barToBase a r l
  let z₀ : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  let g : nerveEquiv (φ.app _ v) ⟶ nerveEquiv z₀ :=
    (show (nerveEquiv z₀).unop ⟶ (nerveEquiv (φ.app _ v)).unop from fun k =>
      SimplexCategory.const _ _ 0).op
  obtain ⟨y, e, hpe, he⟩ := hb.exists_edge v g
  have hy : φ.app _ y = z₀ := by
    refine (congrArg (φ.app _) e.tgt_eq.symm).trans ((δ_naturality_apply φ 0 e.edge).trans ?_)
    refine (congrArg _ hpe).trans ?_
    exact (nerve.edgeMk g).tgt_eq.trans (nerveEquiv.symm_apply_apply _)
  let w' : (fibre φ z₀ : SSet.{u}) _⦋0⦌ := ⟨y, (vertex_mem_fibre_iff _ _ _).2 hy⟩
  have hw : IsHomInitial E (G.app _ y) := by
    let x := (barEnds a r l).app _ w'
    have h : IsHomInitial E (H.app _ x) := by
      have := isHomInitial_app_of_preservesSmallColimits (hH.1 x.2) (hM x.1)
      convert this using 1
      exact congrArg (H.app _) (Prod.ext rfl
        (SSet.const_app_vertex (Z := (tensoredUnderlying a r : SSet.{u})) x.2 x.1).symm)
    have hc := AreNaturallyEquivalent.comp_left hGH.symm (SSet.const w' : Δ[0] ⟶ _)
    have := isHomInitial_of_invertible hE
      (by rw [const_comp, SSet.yonedaEquiv_const]; exact h) hc
    rw [const_comp, SSet.yonedaEquiv_const] at this
    exact this
  have hi : IsInvertibleEdge (e.map G) :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' (G.app _ e.edge)) rfl (hG.1 _ he)
  have h := isHomInitial_of_invertible hE (f := SSet.const (G.app _ y))
    (by rw [SSet.yonedaEquiv_const]; exact hw) (areNaturallyEquivalent_const _ hi).symm
  rwa [SSet.yonedaEquiv_const] at h

/-- **The zero category is the tensor product of two copies of itself over any base.** -/
theorem exists_isStableRelativeTensor {a : A ⟶ NDelta.{u} 1} (ha : IsCoCartesianFibration a)
    (h₀ : ∀ z, IsHomInitial (fibre a (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) z)
    {f : A ⟶ Z} (hf : IsMonoidalFunctor a q f) {hB hC : Z ⟶ Z}
    (hhB : IsMonoidalFunctor q q hB) (hhC : IsMonoidalFunctor q q hC) :
    ∃ P : functorBar q q f f ⟶ (deltaUnderlying 1 q : SSet.{u}),
      InfinityCat.IsExteriorProduct q q q f f hB hC a P ∧
        IsStableRelativeTensor.{w} a (rightModuleOfFunctor.toAlgebra q f)
          (leftModuleOfFunctor.toAlgebra q f) P := by
  let T : SSet.{u} := deltaUnderlying 1 q
  have hT : IsTerminal T := isTerminalFibre _ _
  refine ⟨hT.from _, ⟨hf, hf, hhB, hhC, ?_, ?_⟩, ?_⟩
  · rw [← cancel_mono q, Category.assoc, Category.assoc, hhB.1, hhC.1]
  · have : pullback.fst (functorBar.sides q q f f hB hC) (exteriorSquares.sides q) ≫
          hT.from (functorBar q q f f) ≫ (deltaUnderlying 1 q).ι =
        pullback.snd (functorBar.sides q q f f hB hC) (exteriorSquares.sides q) ≫
          exteriorSquares.value q := by
      rw [← cancel_mono q, Category.assoc, Category.assoc, Category.assoc, value_comp,
        fibre_ι_comp, comp_const, comp_const, comp_const]
    rw [this]
    exact areNaturallyEquivalent_refl _
  let r := rightModuleOfFunctor.toAlgebra q f
  let l := leftModuleOfFunctor.toAlgebra q f
  have hr : IsIso r := by
    have := isIso_rightSelfTensored_toOperad q
    unfold r rightModuleOfFunctor.toAlgebra; infer_instance
  have hl : IsIso l := by
    have := isIso_selfTensored_toOperad q
    unfold l leftModuleOfFunctor.toAlgebra; infer_instance
  have hb : IsCoCartesianFibration (barToBase a r l) := by
    have : IsIso (pullback.fst r l) := inferInstance
    refine IsCoCartesianFibration.of_isPullback (t := pullback.fst r l ≫ r) (g := 𝟙 _)
      (p := a) ?_ ha
    exact IsPullback.of_horiz_isIso ⟨by rw [barToBase, Category.assoc, Category.comp_id]⟩
  have hM : ∀ z, IsHomInitial (tensoredUnderlying a r : SSet.{u}) z := by
    intro z
    have sq : IsPullback r (r ≫ a) a (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩
    exact (isHomInitial_iff_of_iso (fibreIsoOfIsPullback sq _) z).1 (h₀ _)
  have hst := isStableCategory_of_isTerminal hT
  have := hst.quasicategory
  have hbal : IsBalancedCocontinuous.{w} a r l (hT.from _) := by
    refine ⟨fun s _ => ?_, hT.from _, ⟨fun _ => preservesSmallColimits_of_isTerminal hT _,
      fun _ => preservesSmallColimits_of_isTerminal hT _⟩, ?_⟩
    · refine isInvertibleEdge_of_edge_eq (f := Edge.id (T.δ 1 ((hT.from _).app _ s))) ?_
        (isInvertibleEdge_id _)
      exact SSet.yonedaEquiv.symm.injective (hT.hom_ext _ _)
    · rw [hT.hom_ext (barEnds a r l ≫ hT.from _)]
      exact areNaturallyEquivalent_refl _
  refine (isStableRelativeTensor_iff hbal).2 ⟨exists_isPresentable_of_isTerminal hT, hst,
    fun E _ hEp hEs => ?_⟩
  have hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E :=
    fun _ hK => hasColimitsOfShape_of_isCocomplete hEp.1 hK
  obtain ⟨c, hc, -⟩ := hEs.exists_zero
  let x : (cocontinuousFunctors.{w} T E : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv T E (SSet.const c), (mem_cocontinuousFunctors_iff _).2
      (by rw [Equiv.symm_apply_apply]; exact preservesSmallColimits_const_of_isHomInitial hc)⟩
  refine isEquivalence_of_initialValued ⟨x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2⟩
    ⟨((balancedRestriction hbal E).app _ x).1,
      (vertex_mem_fullSubcomplex_iff _).1 ((balancedRestriction hbal E).app _ x).2⟩
    (fun F hF b => ?_) (fun F hF b => ?_) (balancedRestriction hbal E)
  · exact isHomInitial_app_of_preservesSmallColimits
      ((mem_cocontinuousFunctors_iff F).1 ((vertex_mem_fullSubcomplex_iff _).2 hF))
      (isZeroVertex_of_isTerminal hT b).1
  · exact isHomInitial_of_isBalanced hb hM hE hF b

end FurtherTheory.ZeroTensor
