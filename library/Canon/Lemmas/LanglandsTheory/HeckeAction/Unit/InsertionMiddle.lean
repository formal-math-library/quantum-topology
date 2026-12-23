import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.InsertionEdgeValues
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.InsertionPush
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.MiddleValue
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.SupportedUniversal

/-!
# Universal values over the middle of the triangle of stages

In the triangle of stages the value from the start to the end of the output is universal when
that from the middle is, all edges on the first face are coCartesian and pullback along the map of
points from the start to the middle is bijective on arrows, over active maps into one point, out
of the value of the last face into the pullbacks from the end.

## Main results

* `LanglandsTheory.InsertionData.SingleInsertion.isUniversalValue_middle`
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory LanglandsSpectral
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsTheory

/-- Unique lifts of arrows through a functor between equivalences are those through the functor. -/
theorem existsUnique_lift_of_conjugate {Q Q' P' P S : Type*} [Category* Q] [Category* Q']
    [Category* P'] [Category* P] [Category* S] {A : Q ⥤ Q'} [A.Full] [A.Faithful] {M : Q' ⥤ P'}
    {C : P' ⥤ P} [C.Full] [C.Faithful] {R : Q ⥤ P} (hR : R = A ⋙ M ⋙ C) {q : Q ⥤ S}
    {q' : Q' ⥤ S} (hq : A ⋙ q' = q) {r : P ⥤ S} {r' : P' ⥤ S} (hr : C ⋙ r = r') {d d' : S}
    (ψ : d ⟶ d') {x : Q} {a : Q'} (ha : A.obj x = a)
    {v : Q} (h : ∀ g : M.obj a ⟶ M.obj (A.obj v), r'.IsHomLift ψ g →
      ∃! t : a ⟶ A.obj v, q'.IsHomLift ψ t ∧ M.map t = g)
    (g : R.obj x ⟶ R.obj v) (hg : r.IsHomLift ψ g) :
    ∃! t : x ⟶ v, q.IsHomLift ψ t ∧ R.map t = g := by
  subst hR ha hq hr
  obtain ⟨g, rfl⟩ := C.map_surjective g
  have hg' : (C ⋙ r).IsHomLift ψ g := by
    subst_hom_lift r ψ (C.map g)
    exact IsHomLift.map (C ⋙ r) g
  obtain ⟨t, ⟨ht, htg⟩, ht'⟩ := h g hg'
  obtain ⟨t, rfl⟩ := A.map_surjective t
  refine ⟨t, ⟨?_, congrArg C.map htg⟩, fun t₁ ⟨ht₁, ht₁g⟩ => A.map_injective (ht' _ ⟨?_, ?_⟩)⟩
  · subst_hom_lift q' ψ (A.map t)
    exact IsHomLift.map (A ⋙ q') t
  · exact isHomLift_map_of_comp A q' ψ t₁
  · exact C.map_injective ht₁g

section Change

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}} {n m : ℕ} {σ : ComposableArrows O n} {σ' : ComposableArrows O' m}
  {B E W W' : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
  (Φ : partPoints ω σ ⟶ partPoints ω' σ') (F : SubOperation π σ ⥤ SubOperation π' σ')
  (hΦ : Φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap F)
  (hΦβ : Φ ≫ pullback.snd _ _ ≫ β' = pullback.snd _ _ ≫ β) {x y : SubOperation π σ} {f : x ⟶ y}
  (h : PartTransport ω β f) [IsIso (partChange Φ F hΦ x)] [IsIso (partChange Φ F hΦ y)]
  [Quasicategory (B ⊗ NFin.{w})]

/-- Pullbacks along a transport read on the spaces of the images are those along its image. -/
theorem sectionsFunctor_changeTransport_obj (g : partSpace ω x ⟶ partSpace ω' (F.obj x)) [IsIso g]
    (hg : g = partChange Φ F hΦ x)
    (hgi : inv g ≫ partSpace.base ω β x = partSpace.base ω' β' (F.obj x))
    (v : PartSections ω β p y) :
    (sectionsFunctor p (inv g) hgi).obj ((h.pullFunctor p).obj v) =
      ((changeTransport Φ F hΦ hΦβ h).pullFunctor p).obj
        ((sectionsFunctor p (inv (partChange Φ F hΦ y)) (by
          rw [IsIso.inv_comp_eq, partChange_base Φ F hΦ hΦβ])).obj v) := by
  subst hg
  refine congrArg (fun R : PartSections ω β p y ⥤ PartSections ω' β' p (F.obj x) => R.obj v)
    ((sectionsFunctor_comp p h.target h.target_base _ hgi).trans
      (Eq.trans ?_ (sectionsFunctor_comp p _ _ _ _).symm))
  exact sectionsFunctor_congr p (by simp [changeTransport]) _ _

end Change

namespace InsertionData.SingleInsertion

open InsertionStage

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {D : InsertionData π}
  (I : SingleInsertion D) {B E W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} (hW : leftFibrations (lift ω β)) (u : D.forgetPoints ω ⟶ W)
  (hu : u ≫ ω = pullback.fst _ _ ≫ nerveMap (D.AvoidsInsertion.ι ⋙ D.toBaseOperation))
  (hub : u ≫ β = pullback.snd _ _ ≫ β)

/-- The first face of the triangle of stages. -/
abbrev firstFace : ComposableArrows InsertionStage.{w} 1 :=
  triangle.{w}.whiskerLeft (SimplexCategory.δ (n := 1) 2).toOrderHom.monotone.functor

/-- The last face of the triangle of stages. -/
abbrev lastFace : ComposableArrows InsertionStage.{w} 1 :=
  triangle.{w}.whiskerLeft (SimplexCategory.δ (n := 1) 0).toOrderHom.monotone.functor

/-- The inclusion of the parts of a face in those of the triangle. -/
abbrev facePoints {W' : SSet.{w}} (ω' : W' ⟶ nerve (Operation D.positions)) (j : Fin 3) :
    partPoints ω' (triangle.{w}.whiskerLeft (SimplexCategory.δ (n := 1) j).toOrderHom.monotone.functor) ⟶
      partPoints ω' triangle.{w} :=
  partPoints.restrict ω' triangle.{w} (SimplexCategory.δ (n := 1) j).toOrderHom

variable {s : partPoints (I.toStages hW u hu hub) triangle.{w} ⟶ E}
  (hs : IsCorrespondenceSection (I.toStages hW u hu hub) (I.toPoints hW u hu hub ≫ β) p
    triangle.{w} s)

/-- The edges over the leaves are coCartesian when those on the first face are. -/
theorem isCoCartesianEdge_leafPush
    (hfirst : ∀ e, IsCoCartesianEdge p
      ((facePoints (I.toStages hW u hu hub) 2 ≫ s).app (op ⦋1⦌) e))
    (i : Fin (middlePart (π := D.positions) (σ := triangle.{w}) I.output).leaves.card) (b : B _⦋0⦌)
    (e : (partPoints (I.toStages hW u hu hub) triangle.{w}) _⦋1⦌)
    (he : (partsToBase (I.toStages hW u hu hub) (I.toPoints hW u hu hub ≫ β) triangle.{w}).app _ e =
      (ComposableArrows.mk₁ (Hecke.leafPush i), B.σ 0 b)) :
    IsCoCartesianEdge p (s.app _ e) := by
  let f : startPart (π := D.positions) (σ := firstFace.{w}) (Hecke.leafPosition i) ⟶
      endPart (Hecke.leafPosition i) := pushHom _
  have hf : (nerveMap (SubOperation.restrict triangle.{w}
      (SimplexCategory.δ (n := 1) 2).toOrderHom) :
        nerve (SubOperation D.positions firstFace.{w}) ⟶ _).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₁ (Hecke.leafPush i) :=
    ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)
  have he₁ : (pullback.fst (nerveMap (SubOperation.toOperation triangle.{w}))
      (I.toStages hW u hu hub)).app _ e = ComposableArrows.mk₁ (Hecke.leafPush i) :=
    congrArg Prod.fst he
  have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := nerveMap (SubOperation.toOperation (π := D.positions) triangle.{w}))
    (g := I.toStages hW u hu hub)) (op ⦋1⦌)) e
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, he₁, ← hf] at hcond
  obtain ⟨e', h₁, h₂⟩ := exists_app_of_isPullback (Δ := op ⦋1⦌)
    (IsPullback.of_hasPullback (nerveMap (SubOperation.toOperation (π := D.positions) firstFace.{w}))
      (I.toStages hW u hu hub))
    (ComposableArrows.mk₁ f) ((pullback.snd _ _ : partPoints _ _ ⟶ _).app _ e) hcond
  have : (facePoints (I.toStages hW u hu hub) 2).app _ e' = e := by
    refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
    · refine Eq.trans ?_ he₁.symm
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (show
        facePoints (I.toStages hW u hu hub) 2 ≫ pullback.fst _ _ = _ from
          pullback.lift_fst _ _ _) (op ⦋1⦌)) e').trans ?_
      exact (congrArg _ h₁).trans hf
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (show
        facePoints (I.toStages hW u hu hub) 2 ≫ pullback.snd _ _ = _ from
          pullback.lift_snd _ _ _) (op ⦋1⦌)) e').trans ?_
      exact h₂
  exact this ▸ hfirst e'

/-- The end of the output in the triangle of stages. -/
abbrev triangleEnd : SubOperation D.positions triangle.{w} :=
  ⟨2, 2, 2, le_rfl, le_rfl, I.output⟩

/-- The map from the middle to the end of the output sends all positions to the only one. -/
theorem isSome_map_finalPush
    (j : Fin (middlePart (π := D.positions) (σ := triangle.{w}) I.output).leaves.card) :
    (((SubOperation.toFinPtd (π := D.positions) triangle.{w}).map
      (finalPush (π := D.positions) (σ := triangle.{w}) I.output) : Fin _ → Option _) j).isSome := by
  change (SubOperation.leavesMap (finalPush (π := D.positions) (σ := triangle.{w}) I.output) j).isSome
  have hm : I.output ∈ (⟨2, 2, 2, le_rfl, le_rfl, I.output⟩ :
      SubOperation D.positions triangle.{w}).leaves :=
    SubOperation.mem_leaves.2 (positionMap_map_self _ _)
  have e : positionMap D.positions (triangle.{w}.map (homOfLE (finalPush
      (π := D.positions) (σ := triangle.{w}) I.output).level_le))
      ((middlePart (π := D.positions) (σ := triangle.{w}) I.output).leaves.orderEmbOfFin rfl j) =
        some I.output :=
    SubOperation.mem_leaves.1 (Finset.orderEmbOfFin_mem _ rfl j)
  simp only [SubOperation.leavesMap, e]
  exact (congrArg Option.isSome (dif_pos hm)).trans rfl

variable (hp : IsCoCartesianFamily p) [Quasicategory B] [Quasicategory (B ⊗ NFin.{w})]

include hp in
/-- **Universal values over the middle** of the triangle of stages. -/
theorem isUniversalValue_middle
    (hfirst : ∀ e, IsCoCartesianEdge p
      ((facePoints (I.toStages hW u hu hub) 2 ≫ s).app (op ⦋1⦌) e))
    {v : partPoints ω (lastFace.{w} ⋙ D.toBase) ⟶ E}
    (hv : IsCorrespondenceSection ω β p (lastFace.{w} ⋙ D.toBase) v)
    (hlast : D.toBasePoints (I.toPoints_ω hW u hu hub) lastFace.{w} ≫ v =
      facePoints (I.toStages hW u hu hub) 0 ≫ s)
    (hfinal : IsUniversalValue hs (finalPush (π := D.positions) (σ := triangle.{w}) I.output)
      (𝟙 _))
    (hsupp : ∀ (T' : PartTransport ω β ((D.toBaseParts triangle.{w}).map
        (finalPush (π := D.positions) (σ := triangle.{w}) I.output)))
      ⦃b' : PartSections ω β p ((D.toBaseParts triangle.{w}).obj I.triangleEnd)⦄,
      let b : SectionsHo p (operationPoints.base ω β
        (D.toBaseOperation.obj I.upperOperation)) := (T'.pullFunctor p).obj b'
      ∀ (g : (sectionsFunctor p (I.middleMap u hu) (I.middleMap_base u hu hub)).obj
          (valueObj hv (startPart I.output)) ⟶
        (sectionsFunctor p (I.middleMap u hu) (I.middleMap_base u hu hub)).obj b)
      {c c' : FinPtd.{w}} (ψ : c ⟶ c'),
      (∀ j, ((ψ : Fin _ → Option _) j).isSome) → c' = FinPtd.of 1 →
      (sectionsIndex p _).IsHomLift ψ g →
      ∃! t : valueObj hv (startPart I.output) ⟶ b, (sectionsIndex p _).IsHomLift ψ t ∧
        (sectionsFunctor p (I.middleMap u hu) (I.middleMap_base u hu hub)).map t = g) :
    IsUniversalValue hs (initialPush (π := D.positions) (σ := triangle.{w}) I.output ≫
      finalPush (π := D.positions) (σ := triangle.{w}) I.output) (𝟙 _) := by
  have hW' := I.leftFibrations_insertionSpace hW u hu hub
  obtain ⟨T, hT⟩ := I.exists_middleTransport hW u hu hub
  refine isUniversalValue_comp_of_isCoCartesian hs hp.1 hW' T _ (fun z => ?_) hfinal ?_
  · refine isCoCartesianEdge_initialPush hp hW' hs I.output
      (I.isCoCartesianEdge_leafPush hW u hu hub hfirst)
      ((partSpace.base (I.toStages hW u hu hub) (I.toPoints hW u hu hub ≫ β) _).app _ z) _ ?_
    refine Prod.ext ?_ ?_
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (show
        partsPoints (partEdge _) T.path T.path_toOperation ≫ pullback.fst _ _ = _ from
          pullback.lift_fst _ _ _) (op ⦋1⦌)) _).trans ?_
      change (partEdge _).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{w}))) = _
      rw [← SSet.yonedaEquiv_comp, Category.id_comp]
      exact Equiv.apply_symm_apply (SSet.yonedaEquiv
        (X := nerve (SubOperation D.positions triangle.{w})) (n := ⦋1⦌)) _
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ I.toPoints hW u hu hub ≫ β) (pullback.lift_snd _ _ _)).trans
          T.path_base)) (op ⦋1⦌)) _).trans ?_
      exact σ_naturality_apply (partSpace.base (I.toStages hW u hu hub)
        (I.toPoints hW u hu hub ≫ β) _) 0 z
  · let τ : ComposableArrows InsertionStage.{w} 1 := lastFace.{w}
    have hl : ∀ x : SubOperation D.positions τ, D.IsLossless x := fun x =>
      D.isLossless_of_ne (by
        rcases x with ⟨_, l, _⟩
        fin_cases l <;> exact nofun)
    let c : Fin (π.obj (D.baseObj (τ.obj 1))).card := I.output
    let G := partChange (D.toBasePoints (I.toPoints_ω hW u hu hub) τ) (D.toBaseParts τ)
      (D.toBasePoints_fst _ τ) (startPart c)
    have hG : G = I.fibreToPoints hW u hu hub I.upperOperation :=
      I.partChange_toBasePoints hW u hu hub τ (startPart c)
    have : IsIso G := by
      rw [hG]
      exact I.isIso_fibreToPoints hW u hu hub I.upperOperation_ne.1 I.upperOperation_ne.2
    have hGb : G ≫ partSpace.base ω β _ =
        partSpace.base (I.toStages hW u hu hub) (I.toPoints hW u hu hub ≫ β) (startPart c) :=
      partChange_base _ _ _ (I.toBasePoints_base hW u hu hub τ) _
    let F : operationPoints ω (D.toForgetOperation.obj I.longAvoiding) ⟶
        partSpace (I.toStages hW u hu hub)
          (initialPart (π := D.positions) (σ := triangle.{w}) I.output) :=
      I.fibreFromForget hW u hu hub I.longAvoiding
    have : IsIso F := I.isIso_fibreFromForget_long hW u hu hub
    have hGi : inv G ≫ partSpace.base (I.toStages hW u hu hub) (I.toPoints hW u hu hub ≫ β)
        (startPart c) = partSpace.base ω β _ := by
      rw [IsIso.inv_comp_eq, hGb]
    let M : operationPoints ω (D.toForgetOperation.obj I.longAvoiding) ⟶
        partSpace ω ((D.toBaseParts τ).obj (startPart c)) := I.middleMap u hu
    have hM : M ≫ partSpace.base ω β _ =
        operationPoints.base ω β (D.toForgetOperation.obj I.longAvoiding) :=
      I.middleMap_base u hu hub
    have hMG : (M ≫ inv G) ≫
        partSpace.base (I.toStages hW u hu hub) (I.toPoints hW u hu hub ≫ β) (startPart c) =
          operationPoints.base ω β (D.toForgetOperation.obj I.longAvoiding) := by
      rw [Category.assoc, hGi, hM]
    have ht : F ≫ T.target ≫ G = M :=
      (congrArg (fun k => F ≫ T.target ≫ k) hG).trans hT
    have htarget : T.target = inv F ≫ M ≫ inv G := by
      rw [← ht]
      refine Eq.trans ?_ (((congrArg (inv F ≫ ·) (Category.assoc _ _ _)).trans
        (IsIso.inv_hom_id_assoc _ _)).symm)
      exact ((Category.assoc _ _ _).trans ((congrArg (T.target ≫ ·) (IsIso.hom_inv_id G)).trans
        (Category.comp_id _))).symm
    have hFi : inv F ≫ operationPoints.base ω β (D.toForgetOperation.obj I.longAvoiding) =
        partSpace.base (I.toStages hW u hu hub) (I.toPoints hW u hu hub ≫ β)
          (initialPart (π := D.positions) (σ := triangle.{w}) I.output) := by
      rw [← hMG, ← T.target_base, htarget]
      simp only [Category.assoc]
      rfl
    have := isEquivalence_sectionsFunctor_of_isIso (p := p) (inv G) hGi
    have := isEquivalence_sectionsFunctor_of_isIso (p := p) (inv F) hFi
    intro h' v k hk
    let τ₂ : ComposableArrows InsertionStage.{w} 2 := triangle.{w}
    let Φ := D.toBasePoints (I.toPoints_ω hW u hu hub) τ₂
    let mid := middlePart (π := D.positions) (σ := τ₂) I.output
    let last := I.triangleEnd
    have hG₁ : partChange Φ (D.toBaseParts τ₂) (D.toBasePoints_fst _ τ₂) mid =
        I.fibreToPoints hW u hu hub I.upperOperation :=
      I.partChange_toBasePoints hW u hu hub τ₂ mid
    have : IsIso (partChange Φ (D.toBaseParts τ₂) (D.toBasePoints_fst _ τ₂) mid) := by
      rw [hG₁]
      exact I.isIso_fibreToPoints hW u hu hub I.upperOperation_ne.1 I.upperOperation_ne.2
    have : IsIso (partChange Φ (D.toBaseParts τ₂) (D.toBasePoints_fst _ τ₂) last) := by
      rw [I.partChange_toBasePoints hW u hu hub τ₂ last]
      exact I.isIso_fibreToPoints hW u hu hub (fun e => absurd (congrArg Operation.src e) nofun)
        (fun e => absurd (congrArg Operation.src e) nofun)
    let G₂ := partChange Φ (D.toBaseParts τ₂) (D.toBasePoints_fst _ τ₂) last
    have hG₂ : inv G₂ ≫ partSpace.base (I.toStages hW u hu hub) (I.toPoints hW u hu hub ≫ β) last =
        partSpace.base ω β _ := by
      rw [IsIso.inv_comp_eq, partChange_base _ _ _ (I.toBasePoints_base hW u hu hub τ₂)]
    let T' := changeTransport Φ (D.toBaseParts τ₂) (D.toBasePoints_fst _ τ₂)
      (I.toBasePoints_base hW u hu hub τ₂) h'
    have hb : (sectionsFunctor p (inv G) hGi).obj ((h'.pullFunctor p).obj v) =
        (T'.pullFunctor p).obj ((sectionsFunctor p (inv G₂) hG₂).obj v) := by
      let G' : partSpace (I.toStages hW u hu hub) mid ⟶ partSpace ω ((D.toBaseParts τ₂).obj mid) :=
        G
      have : IsIso G' := by
        change IsIso G
        infer_instance
      exact sectionsFunctor_changeTransport_obj Φ (D.toBaseParts τ₂) (D.toBasePoints_fst _ τ₂)
        (I.toBasePoints_base hW u hu hub τ₂) h' G' (hG.trans hG₁.symm) hGi v
    refine existsUnique_lift_of_conjugate
      (A := sectionsFunctor p (inv G) hGi)
      (M := sectionsFunctor p M hM)
      (C := sectionsFunctor p (inv F) hFi) ?_ (sectionsFunctor_index p _ _)
      (sectionsFunctor_index p _ _) _ (a := valueObj hv (startPart c)) ?_ ?_ k hk
    · refine Eq.trans ?_ ((congrArg (sectionsFunctor p (inv G) hGi ⋙ ·)
        (sectionsFunctor_comp p M hM (inv F) hFi)).trans
          (sectionsFunctor_comp p (inv G) hGi _ _)).symm
      exact sectionsFunctor_congr p (htarget.trans (Category.assoc _ _ _).symm) _ _
    · have hr := partValue_restrict (SimplexCategory.δ (n := 1) 0).toOrderHom hs
        (startPart (π := D.positions) (σ := lastFace.{w}) c)
      have hc := partValue_partChange (D.toBasePoints (I.toPoints_ω hW u hu hub) τ)
        (D.toBaseParts τ) (D.toBasePoints_fst _ τ) (I.toBasePoints_base hW u hu hub τ)
        (toBaseParts_toFinPtd hl) (hs.restrict _ _ _ _) hv hlast (startPart c)
      rw [hr] at hc
      exact congrArg (HomotopyCategory.mk : _ → SectionsHo p (operationPoints.base ω β
        (D.toBaseOperation.obj I.upperOperation)))
        ((congrArg ((sectionsPullback p (inv G) hGi).app _) hc.symm).trans
          (sectionsPullback_inv_app G hGb hGi _))
    · rw [hb]
      exact fun g hg => hsupp T' g _
        (by rw [Category.comp_id]; exact I.isSome_map_finalPush)
        (congrArg FinPtd.of (Hecke.card_leaves_of_level_eq rfl)) hg

end InsertionData.SingleInsertion

end LanglandsTheory

end
