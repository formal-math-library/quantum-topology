import Canon.Lemmas.InfinityCat.Filtered.ColimitComparison
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ClassifyingColimits
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramFamilies
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.VertexDeformations
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.ChartMap.FamilySections
import Mathlib.CategoryTheory.Filtered.Connected

/-!
# Maps out of a diagram with an initial vertex and filtered colimits of algebras

When a diagram of classical points has an initial vertex with algebra `B`, maps out of it over an
ordinary algebra `A` are the values at `A ⊗ B`.  As tensoring with `B` keeps filtered colimits,
maps out of the diagram into a classifying stack take filtered colimits of ordinary algebras to
colimits.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 1.7.

## Main results

* `LanglandsSpectral.nonempty_isColimit_mapCocone_tensorRight`
* `LanglandsSpectral.isWeakEquivalence_start_diagramStack`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.mappingFibration
open InfinityCat.LeftLocalization SSet.ArrowRetraction LanglandsStatement
open scoped TensorProduct

namespace LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] DivisionRing.toRatAlgebra

/-- **Tensor products with one algebra keep connected colimits.** -/
theorem nonempty_isColimit_mapCocone_tensorRight {k : Type u} [CommRing k] {J : Type (u + 1)}
    [Category.{u} J] [IsConnected J] {G : J ⥤ CommAlgCat.{u} k} {c : Cocone G}
    (hc : IsColimit c) (B : CommAlgCat.{u} k) :
    Nonempty (IsColimit ((MonoidalCategory.tensorRight B).mapCocone c)) := by
  let j₀ : J := Classical.arbitrary J
  let inl := fun A : CommAlgCat.{u} k => CommAlgCat.ofHom
    (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B)
  let inr := fun A : CommAlgCat.{u} k => CommAlgCat.ofHom
    (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B)
  have hl : ∀ {A A' : CommAlgCat.{u} k} (f : A ⟶ A'), inl A ≫ (f ▷ B) = f ≫ inl A' := fun f =>
    CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
  have hr : ∀ {A A' : CommAlgCat.{u} k} (f : A ⟶ A'), inr A ≫ (f ▷ B) = inr A' := fun f =>
    CommAlgCat.hom_ext (AlgHom.ext fun x => by
      change f.hom 1 ⊗ₜ[k] x = (1 : _) ⊗ₜ[k] x
      rw [map_one])
  have hext : ∀ {A T : CommAlgCat.{u} k} {f g : A ⊗ B ⟶ T},
      inl A ≫ f = inl A ≫ g → inr A ≫ f = inr A ≫ g → f = g := fun {A T} f g h₁ h₂ =>
    BinaryCofan.IsColimit.hom_ext (CommAlgCat.binaryCofanIsColimit A B) h₁ h₂
  have hs : ∀ (s : Cocone (G ⋙ MonoidalCategory.tensorRight B)) (j : J),
      inr (G.obj j) ≫ s.ι.app j = inr (G.obj j₀) ≫ s.ι.app j₀ := fun s j =>
    constant_of_preserves_morphisms (fun j => inr (G.obj j) ≫ s.ι.app j) (fun i l f => by
      rw [← s.w f]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ s.ι.app l) (hr (G.map f)))) j j₀
  let left : Cocone (G ⋙ MonoidalCategory.tensorRight B) → Cocone G := fun s =>
    { pt := s.pt
      ι :=
      { app := fun j => inl (G.obj j) ≫ s.ι.app j
        naturality := fun i l f => by
          change G.map f ≫ inl (G.obj l) ≫ s.ι.app l = (inl (G.obj i) ≫ s.ι.app i) ≫ 𝟙 _
          rw [Category.comp_id, ← s.w f, ← Category.assoc, ← hl (G.map f), Category.assoc]
          rfl } }
  choose desc hd₁ hd₂ using fun s : Cocone (G ⋙ MonoidalCategory.tensorRight B) =>
    show ∃ d : c.pt ⊗ B ⟶ s.pt,
        inl c.pt ≫ d = hc.desc (left s) ∧ inr c.pt ≫ d = inr (G.obj j₀) ≫ s.ι.app j₀ from
      ⟨(CommAlgCat.binaryCofanIsColimit c.pt B).desc (BinaryCofan.mk (hc.desc (left s))
          (inr (G.obj j₀) ≫ s.ι.app j₀)),
        (CommAlgCat.binaryCofanIsColimit c.pt B).fac _ ⟨WalkingPair.left⟩,
        (CommAlgCat.binaryCofanIsColimit c.pt B).fac _ ⟨WalkingPair.right⟩⟩
  refine ⟨{ desc := desc, fac := fun s j => hext ?_ ?_, uniq := fun s m hm => hext ?_ ?_ }⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ desc s) (hl (c.ι.app j))).trans ?_)
    rw [Category.assoc, hd₁]
    exact hc.fac (left s) j
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ desc s) (hr (c.ι.app j))).trans ?_)
    rw [hd₂]
    exact (hs s j).symm
  · refine (hc.uniq (left s) _ fun j => ?_).trans (hd₁ s).symm
    change c.ι.app j ≫ inl c.pt ≫ m = inl (G.obj j) ≫ s.ι.app j
    rw [← hm j, ← Category.assoc, ← hl (c.ι.app j), Category.assoc]
    rfl
  · refine Eq.trans ?_ (hd₂ s).symm
    rw [← hm j₀]
    exact (congrArg (· ≫ m) (hr (c.ι.app j₀)).symm).trans (Category.assoc _ _ _)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {J : Type (u + 1)} [Category.{u} J] (F : J ⥤ ReductionPoint X) (Z : Prestack k)

omit [CharZero k] in
/-- The values at pairs of a point of a family and a vertex. -/
theorem lift_const_tensorValuesMap {A : SSet.{u + 1}} (t : A ⟶ nerve (CommAlgCat.{u} k))
    (q : J ⥤ CommAlgCat.{u} k) (j₀ : J) :
    lift (𝟙 A) (SSet.const (nerveEquiv.symm j₀)) ≫ tensorValuesMap t q =
      t ≫ nerveMap (MonoidalCategory.tensorRight (q.obj j₀)) ≫
        animatedAlgebras.ofAlgebraFunctor k := by
  have e : lift (𝟙 A) (SSet.const (nerveEquiv.symm j₀)) ≫ (t ⊗ₘ nerveMap q) =
      lift t (SSet.const (nerveEquiv.symm (q.obj j₀))) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, Category.id_comp, lift_fst]
    · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd, SSet.const_comp]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  have e' : (lift (𝟙 A) (SSet.const (nerveEquiv.symm j₀)) ≫ valuePairs t q) ≫
      nerveMap (MonoidalCategory.tensor (CommAlgCat.{u} k)) =
      t ≫ nerveMap (MonoidalCategory.tensorRight (q.obj j₀)) := by
    refine (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (nerveProdIso _ _).inv) e))).trans ?_
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun σ =>
      ComposableArrows.ext (fun _ => rfl) fun i hi => ?_)
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact tensorHom_id _ _
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm.trans
    ((congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) e').trans (Category.assoc _ _ _))

omit [CharZero k] in
/-- A family of maps out of the point is a weak equivalence exactly when its values, as a map to
the fibre, are. -/
theorem isWeakEquivalence_curry_point_iff {A S Y : SSet.{u + 1}} {q : Y ⟶ S}
    {p₀ : (Δ[0] : SSet.{u + 1}) ⟶ S} (h : (Δ[0] : SSet.{u + 1}) ⊗ A ⟶ Y)
    (hh : h ≫ q = fst _ _ ≫ p₀) {g : A ⟶ pullback q p₀}
    (hg : g ≫ pullback.fst q p₀ = lift (SSet.stdSimplex.isTerminalObj₀.from A) (𝟙 A) ≫ h) :
    HigherCat.IsWeakEquivalence (mapOver.curry p₀ q h hh) ↔ HigherCat.IsWeakEquivalence g := by
  obtain ⟨t, rfl⟩ : ∃ t, p₀ = SSet.const t := ⟨p₀.app _ (SSet.yonedaEquiv (𝟙 Δ[0])),
    SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const]; rfl)⟩
  have e : mapOver.curry _ q h hh ≫ (mapOver.pointIso q t).hom = g := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [hg, Category.assoc, mapOver.pointIso, pullback.lift_fst, ← Category.assoc,
      show mapOver.curry _ q h hh ≫ lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) =
        lift (SSet.stdSimplex.isTerminalObj₀.from A) (𝟙 A) ≫ Δ[0] ◁ mapOver.curry _ q h hh from
        CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
          (by simp),
      Category.assoc, mapOver.whiskerLeft_curry_ev]
  rw [← e]
  exact ⟨fun hc => hc.comp (HigherCat.isWeakEquivalence_of_isIso _), fun hc =>
    HigherCat.IsWeakEquivalence.of_comp_right (HigherCat.isWeakEquivalence_of_isIso _) hc⟩

variable {j₀ : J} (hj : IsInitial j₀)

include hj in
/-- **Over ordinary algebras the maps out of the diagram are the values at the tensor products
with the initial algebra.** -/
theorem exists_map_diagramStack_tensorRight :
    ∃ φ : pullback (diagramStack F Z).proj (animatedAlgebras.ofAlgebraFunctor k) ⟶
        pullback Z.proj (nerveMap (MonoidalCategory.tensorRight
          ((F ⋙ ReductionPoint.forget X).obj j₀)) ≫ animatedAlgebras.ofAlgebraFunctor k),
      ∃ hφ : φ ≫ pullback.snd _ _ = pullback.snd _ _, ∀ b,
        HigherCat.IsWeakEquivalence (SSet.pullbackFibreMap φ hφ (SSet.const (X := Δ[0]) b)) := by
  have hE := isEquivalence_toAnimated k
  have := animatedAlgebras.quasicategory k
  let ofA : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶ animatedAlgebras k :=
    animatedAlgebras.ofAlgebraFunctor k
  let q := F ⋙ ReductionPoint.forget X
  let P := nerveMap (MonoidalCategory.tensorRight (q.obj j₀)) ≫ ofA
  let p := (diagramStack F Z).proj
  let t : pullback p ofA ⟶ nerve (CommAlgCat.{u} k) := pullback.snd _ _
  let T : Over (animatedAlgebras k : SSet.{u + 1}) := Over.mk (t ≫ ofA)
  let f : T ⟶ mappingFibration (diagramSupport F) Z.obj :=
    Over.homMk (pullback.fst _ _) pullback.condition
  let a₀ : (nerve J : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm j₀
  let sec := sectionsAdjunct (diagramTransport F) (diagramTransport_hom F) (diagramUnit F)
    (tensorArrows t q (tensorLeft k)) (tensorArrows t q (tensorRight k))
    (tensorArrows_left_source t q) (tensorArrows_right_source t q)
    (tensorArrows_common_target t q) f
  let φ₀ : pullback p ofA ⟶ Z.obj.left := lift (𝟙 _) (SSet.const a₀) ≫ sec
  have hφ₀ : φ₀ ≫ Z.proj = t ≫ P := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((sectionsAdjunct_hom _ _ _ _ _ _ _ _ f
      ).trans (tensorArrows_target t q _))).trans ?_)
    exact lift_const_tensorValuesMap t q j₀
  let φ := pullback.lift φ₀ t hφ₀
  refine ⟨φ, pullback.lift_snd _ _ _, fun b => ?_⟩
  let cb : (Δ[0] : SSet.{u + 1}) ⟶ nerve (CommAlgCat.{u} k) := SSet.const b
  let A := pullback t cb
  let T₀ : Over (animatedAlgebras k : SSet.{u + 1}) := Over.mk (cb ≫ ofA)
  have hend : fst (Δ[0] : SSet.{u + 1}) A ≫ cb = (snd _ _ ≫ pullback.fst t cb) ≫ t := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ cb) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  let v : cylinderOver T₀ A ⟶ T := Over.homMk (snd _ _ ≫ pullback.fst _ _)
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ofA) hend.symm).trans (Category.assoc _ _ _)))
  have hv : (fst T₀.left A ▷ nerve J) ≫ valuePairs cb q = (v.left ▷ nerve J) ≫ valuePairs t q := by
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ (nerveProdIso _ _).inv) ?_
    rw [whiskerRight_comp_tensorHom, whiskerRight_comp_tensorHom]
    exact congrArg (· ⊗ₘ nerveMap q) hend
  have harr : ∀ {F₁ : CommAlgCat.{u} k × CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
      (σ : F₁ ⟶ MonoidalCategory.tensor (CommAlgCat.{u} k)),
      (fst T₀.left A ▷ nerve J) ≫ tensorArrows cb q σ =
        (v.left ▷ nerve J) ≫ tensorArrows t q σ := fun σ =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ transformationArrows ofA σ) hv).trans
      (Category.assoc _ _ _))
  have key := curry_toSections (T := T) (T₀ := T₀) (diagramTransport F) (diagramTransport_hom F)
    (diagramUnit F) (tensorArrows t q (tensorLeft k)) (tensorArrows t q (tensorRight k))
    (tensorArrows_left_source t q) (tensorArrows_right_source t q)
    (tensorArrows_common_target t q) (tensorArrows cb q (tensorLeft k))
    (tensorArrows cb q (tensorRight k)) (tensorArrows_left_source cb q)
    (tensorArrows_right_source cb q) (tensorArrows_common_target cb q) v
    (harr _) (harr _) f
  have htail : lift (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.const a₀) ≫
      tensorArrows cb q (tensorLeft k) ≫ arrowTarget _ = cb ≫ P :=
    (congrArg (_ ≫ ·) (tensorArrows_target cb q (tensorLeft k))).trans
      (lift_const_tensorValuesMap cb q j₀)
  let i₁ : A ≅ pullback p (cb ≫ ofA) := pullbackLeftPullbackSndIso p ofA cb
  let i₂ : pullback (pullback.snd Z.proj P) cb ≅ pullback Z.proj (cb ≫ P) :=
    pullbackLeftPullbackSndIso Z.proj P cb
  -- the fibre of the diagram stack, as maps out of the point
  have hc : HigherCat.IsWeakEquivalence (mapOver.curry T₀.hom
      (mappingFibration (diagramSupport F) Z.obj).hom (v ≫ f).left (Over.w (v ≫ f))) :=
    (isWeakEquivalence_curry_point_iff (g := i₁.hom) _ _
      ((pullbackLeftPullbackSndIso_hom_fst p ofA cb).trans
        ((congrArg (· ≫ pullback.fst p ofA) ((lift_snd_assoc _ _ _).trans
          (Category.id_comp _)).symm).trans (Category.assoc _ _ _)))).2
      (HigherCat.isWeakEquivalence_of_isIso _)
  have hS := (isWeakEquivalence_toSections_tensor_family cb q (diagramTransport F)
    (diagramTransport_hom F) (diagramUnit F) hE (fun _ => inferInstance)
    (leftFibrations_diagramSupport F) Z.property (constTriple_diagramTransport F)
    fun _ => isLocalAlong_diagramUnit F (leftFibrations_hom Z.property)).comp
    (isWeakEquivalence_precomp_lift_id_const Z.property (leftAnodyne_const_of_isInitial hj) htail)
  have hcS := (congrArg HigherCat.IsWeakEquivalence
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) key))).mp (hc.comp hS)
  -- its values
  let G := (lift (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.const a₀) ▷ A) ≫
    diagramCylinder (Δ[0] : SSet.{u + 1}) (nerve J) A ≫ (v.left ▷ nerve J) ≫ sec
  have hdiag : diagramCylinder (Δ[0] : SSet.{u + 1}) (nerve J) A ≫ (v.left ▷ nerve J) ≫
      tensorArrows t q (tensorLeft k) ≫ arrowTarget _ = fst ((Δ[0] : SSet.{u + 1}) ⊗ nerve J) A ≫
        tensorArrows cb q (tensorLeft k) ≫ arrowTarget _ := by
    refine (congrArg (diagramCylinder _ _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ arrowTarget _) (harr (tensorLeft k)).symm).trans
        (Category.assoc _ _ _)))).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact congrArg (fun g => g ≫ tensorArrows cb q (tensorLeft k) ≫ arrowTarget _)
      (CartesianMonoidalCategory.hom_ext _ _ (by simp [diagramCylinder]; rfl)
        (by simp [diagramCylinder]; rfl))
  have hsec : sec ≫ Z.proj = tensorArrows t q (tensorLeft k) ≫ arrowTarget _ :=
    sectionsAdjunct_hom _ _ _ _ _ _ _ _ f
  have hG₀ : (diagramCylinder (Δ[0] : SSet.{u + 1}) (nerve J) A ≫ (v.left ▷ nerve J) ≫ sec) ≫
      Z.proj = fst ((Δ[0] : SSet.{u + 1}) ⊗ nerve J) A ≫
        tensorArrows cb q (tensorLeft k) ≫ arrowTarget _ := by
    rw [Category.assoc, Category.assoc, hsec]
    exact hdiag
  have hG : lift (SSet.stdSimplex.isTerminalObj₀.from A) (𝟙 A) ≫ G = pullback.fst t cb ≫ φ₀ := by
    simp only [G, φ₀, ← Category.assoc]
    refine congrArg (· ≫ sec) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp [diagramCylinder, v]
      exact (lift_snd_assoc _ _ _).trans (Category.id_comp _)
    · simp [diagramCylinder]
      exact (SSet.comp_const (pullback.fst t cb) _).symm
  have hG₁ : G ≫ Z.proj = fst (Δ[0] : SSet.{u + 1}) A ≫ cb ≫ P :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hG₀).trans
      ((whiskerRight_fst_assoc (Z := A) (lift (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.const a₀)) _).trans
        (congrArg (fun g => fst (Δ[0] : SSet.{u + 1}) A ≫ g) htail)))
  have e : mapOver.curry (tensorArrows cb q (tensorLeft k) ≫ arrowTarget _) Z.obj.hom
      (diagramCylinder (Δ[0] : SSet.{u + 1}) (nerve J) A ≫ (v.left ▷ nerve J) ≫ sec) hG₀ ≫
      mapOver.precomp (lift (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.const a₀)) htail Z.obj.hom =
        mapOver.curry (cb ≫ P) Z.obj.hom G hG₁ := by
    refine mapOver.hom_ext _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, mapOver.whiskerLeft_curry_ev]
  refine HigherCat.IsWeakEquivalence.of_comp_right (g := i₂.hom)
    (HigherCat.isWeakEquivalence_of_isIso _) ((isWeakEquivalence_curry_point_iff G hG₁ ?_).1
      ((congrArg HigherCat.IsWeakEquivalence e).mp hcS))
  rw [Category.assoc, pullbackLeftPullbackSndIso_hom_fst, SSet.pullbackFibreMap_fst_assoc,
    pullback.lift_fst, hG]

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

include hj in
/-- **Maps out of a diagram with an initial vertex into a classifying stack take filtered
colimits of ordinary algebras to colimits.** -/
theorem isWeakEquivalence_start_diagramStack {η : classifyingPoints k H ⟶ Z.obj}
    (hη : IsClassifyingStack k H η) {I : Type (u + 1)} [Category.{u} I] [IsFiltered I]
    [EssentiallySmall.{u} I] {G : I ⥤ CommAlgCat.{u} k} {d : Cocone G} (hd : IsColimit d) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (diagramStack F Z).proj
      (snd (Δ[0] : SSet.{u + 1}) (nerve I) ▷ Δ[1] ≫ nerveCocone d ≫
        animatedAlgebras.ofAlgebraFunctor k)) SSet.ι₀) := by
  have := IsFiltered.isConnected I
  obtain ⟨φ, hφ, hw⟩ := exists_map_diagramStack_tensorRight F Z hj
  let B := (F ⋙ ReductionPoint.forget X).obj j₀
  obtain ⟨hdB⟩ := nonempty_isColimit_mapCocone_tensorRight hd B
  rw [← SSet.Eventual.isWeakEquivalence_start_comp_iff
    (IsPullback.of_hasPullback (diagramStack F Z).proj (animatedAlgebras.ofAlgebraFunctor k))]
  let sq := IsPullback.of_hasPullback Z.proj
    (nerveMap (MonoidalCategory.tensorRight B) ≫ animatedAlgebras.ofAlgebraFunctor k)
  refine SSet.Eventual.isWeakEquivalence_start_of_fibrewise
    (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _
      (diagramStack F Z).property)
    (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ Z.property) φ hφ hw ?_
  rw [SSet.Eventual.isWeakEquivalence_start_comp_iff sq]
  refine (congrArg (fun g => HigherCat.IsWeakEquivalence
    (pullback.fst (pullback.snd Z.proj g) SSet.ι₀)) ?_).mp
    (isWeakEquivalence_start_classifyingStack hη hdB)
  rw [← nerveCocone_comp_nerveMap, Category.assoc]

end LanglandsSpectral

end
