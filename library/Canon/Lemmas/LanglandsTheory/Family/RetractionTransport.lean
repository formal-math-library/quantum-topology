import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.LanglandsSpectral.HK.Family.FamilyEdges

/-!
# Transport along an operator through a retraction of its parts

Let `σ` be an operator and let the points over its parts retract, over the base, onto the points
over its start.  Then a coCartesian section over the start gives, by composition with the
retraction, a section over `σ` that sends every edge to a coCartesian one.  If such sections are
coCartesian edges of the family on correspondences, transport along `σ` is restriction of sections
along the retraction at the end.

See more: Lurie, *Higher topos theory*, 5.2.1.

## Main definitions and results

* `LanglandsTheory.retractedFamily`: the sections over `σ` of the sections over its start.
* `LanglandsTheory.areNaturallyEquivalent_toFibre_transport`: transport is restriction.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat
open LanglandsSpectral (constantChain collapse toLevel vertexBase vertexSections vertexFamily
  tupleFibre toFamily toFibre)

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w})
  (σ : ComposableArrows O 1) {n m : ℕ}

/-- The tuple at a level of an operator. -/
abbrev levelTuple (i : Fin 2) : ComposableArrows O 0 :=
  σ.whiskerLeft (OrderHom.const (Fin 1) i).monotone.functor

/-- The points over a level among those over the parts of the operator. -/
abbrev levelPoints (i : Fin 2) :
    partPoints ω (constantChain (levelTuple σ i) 0) ⟶ partPoints ω σ :=
  partPoints.restrict ω σ (OrderHom.const (Fin 1) i)

variable {σ} (ret : partPoints ω σ ⟶ partPoints ω (constantChain (levelTuple σ 0) 0))
  (hret : ret ≫ vertexBase ω β (levelTuple σ 0) = partPoints.base ω β σ)

/-- A point over the parts of a restriction of the operator, retracted and with its level. -/
abbrev retractLevel (t : Fin (n + 1) →o Fin 2) :
    partPoints ω (σ.whiskerLeft t.monotone.functor) ⟶
      partPoints ω (constantChain (levelTuple σ 0) 0) ⊗ Δ[n] :=
  lift (partPoints.restrict ω σ t ≫ ret) (pullback.fst _ _ ≫ SubOperation.levelMap _)

include hret in
/-- A simplex of sections over the start gives a section over each restriction of the operator. -/
theorem isCorrespondenceSection_retractLevel (t : Fin (n + 1) →o Fin 2)
    (z : Δ[n] ⟶ vertexSections ω β p (levelTuple σ 0)) :
    IsCorrespondenceSection ω β p (σ.whiskerLeft t.monotone.functor)
      (retractLevel ω ret t ≫ _ ◁ z ≫ vertexFamily ω β p (levelTuple σ 0)) := by
  refine ⟨?_, fun e he => ?_⟩
  · rw [Category.assoc, LanglandsSpectral.whiskerLeft_vertexFamily_comp, lift_fst_assoc,
      Category.assoc, hret, partPoints.restrict_base]
  · let l := (((pullback.fst (nerveMap (SubOperation.toOperation (σ.whiskerLeft
      t.monotone.functor))) ω).app _ e).obj 0).level
    let u : (partPoints ω (constantChain (levelTuple σ 0) 0) ⊗ Δ[n] : SSet.{w}) _⦋1⦌ :=
      ((partPoints.restrict ω σ t ≫ ret).app _ e,
        (Δ[n] : SSet.{w}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm l))
    have hu : u = (retractLevel ω ret t).app (op ⦋1⦌) e := Prod.ext rfl (Eq.trans
      (b := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋n⦌ l))
      (SSet.stdSimplex.ext _ _ fun _ => rfl) (SubOperation.levelMap_eq_of_isLevelEdge _ he).symm)
    have h : IsCoCartesianEdge p ((partPoints ω (constantChain (levelTuple σ 0) 0) ◁ z ≫
        vertexFamily ω β p (levelTuple σ 0)).app _ u) :=
      (MarkedPair.whiskerLeft_sectionFamily_spec z).2 _ _
    rw [hu] at h
    exact h

/-- Retracting commutes with restriction. -/
theorem restrict_retractLevel (t : Fin (n + 1) →o Fin 2) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    partPoints.restrict ω (σ.whiskerLeft t.monotone.functor) θ.toOrderHom ≫
        retractLevel ω ret t =
      retractLevel ω ret (t.comp θ.toOrderHom) ≫ _ ◁ SSet.stdSimplex.map θ := by
  rw [comp_lift, lift_whiskerLeft]
  refine congrArg₂ lift ?_ ?_
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ret)
      (partPoints.restrict_comp ω σ θ.toOrderHom t).symm)
  · refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ SubOperation.levelMap _) (pullback.lift_fst _ _ _)).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (pullback.fst _ _ ≫ ·) (SubOperation.restrict_levelMap _ θ)

/-- **The sections over the operator** of the sections over its start. -/
def retractedFamily :
    vertexSections ω β p (levelTuple σ 0) ⊗ (Δ[1] : SSet.{w}) ⟶ correspondenceFamily ω β p where
  app d := ↾fun x => ⟨_, _, isCorrespondenceSection_retractLevel ω β p ret hret
    (SSet.stdSimplex.asOrderHom x.2) (SSet.yonedaEquiv.symm x.1)⟩
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine CorrespondenceSimplex.mk_congr ?_ _ _
    change retractLevel ω ret ((SSet.stdSimplex.asOrderHom x.2).comp θ.unop.toOrderHom) ≫
        _ ◁ SSet.yonedaEquiv.symm ((vertexSections ω β p (levelTuple σ 0)).map θ x.1) ≫ _ =
      partPoints.restrict ω _ θ.unop.toOrderHom ≫ retractLevel ω ret _ ≫ _ ◁ _ ≫ _
    rw [← Category.assoc (partPoints.restrict ω _ _), restrict_retractLevel]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (retractLevel ω ret _ ≫ ·) ?_
    exact (congrArg (fun f => partPoints ω (constantChain (levelTuple σ 0) 0) ◁ f ≫
      vertexFamily ω β p (levelTuple σ 0))
        (SSet.yonedaEquiv_symm_naturality_left θ.unop x.1).symm).trans
        (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _)

/-- They lie over the operator. -/
theorem retractedFamily_proj :
    retractedFamily ω β p ret hret ≫ correspondenceFamily.proj ω β p =
      snd _ _ ≫ SSet.yonedaEquiv.symm (σ : (nerve O) _⦋1⦌) :=
  rfl

/-- At a vertex of an interval the levels are constant. -/
theorem retractLevel_const (i : Fin 2) :
    retractLevel (n := n) ω ret (OrderHom.const _ i) =
      toLevel ω (levelTuple σ i) n ≫ (levelPoints ω σ i ≫ ret) ▷ Δ[n] := by
  rw [retractLevel, toLevel, lift_whiskerRight]
  refine congrArg (lift · _) ?_
  rw [← Category.assoc]
  exact congrArg (· ≫ ret) (partPoints.restrict_comp ω σ
    (OrderHom.const (Fin (n + 1)) (0 : Fin 1)) (OrderHom.const (Fin 1) i))

/-- The two readings of a simplex of sections over the start at an end of the interval agree.  The
simplices are taken with any proofs that they are sections, so that comparing them with the values
of the two maps unfolds nothing else. -/
private theorem retractedSimplex_eq (i : Fin 2)
    {G : vertexSections ω β p (levelTuple σ 0) ⟶ vertexSections ω β p (levelTuple σ i)}
    (hG : partPoints ω (constantChain (levelTuple σ i) 0) ◁ G ≫
        vertexFamily ω β p (levelTuple σ i) =
      (levelPoints ω σ i ≫ ret) ▷ _ ≫ vertexFamily ω β p (levelTuple σ 0))
    {d : SimplexCategoryᵒᵖ} (x : (vertexSections ω β p (levelTuple σ 0)).obj d)
    (h₁ : IsCorrespondenceSection ω β p
      (σ.whiskerLeft (OrderHom.const (Fin (d.unop.len + 1)) i).monotone.functor)
      (retractLevel ω ret (OrderHom.const _ i) ≫ _ ◁ SSet.yonedaEquiv.symm x ≫
        vertexFamily ω β p (levelTuple σ 0)))
    (h₂ : IsCorrespondenceSection ω β p (constantChain (levelTuple σ i) d.unop.len)
      (toLevel ω (levelTuple σ i) _ ≫ _ ◁ SSet.yonedaEquiv.symm (G.app d x) ≫
        vertexFamily ω β p (levelTuple σ i))) :
    (⟨_, _, h₁⟩ : CorrespondenceSimplex ω β p d) = ⟨_, _, h₂⟩ := by
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  change retractLevel ω ret (OrderHom.const _ i) ≫ _ ◁ SSet.yonedaEquiv.symm x ≫ _ =
    toLevel ω (levelTuple σ i) _ ≫ _ ◁ SSet.yonedaEquiv.symm (G.app d x) ≫ _
  rw [retractLevel_const, ← SSet.yonedaEquiv_symm_comp]
  refine (Category.assoc _ _ _).trans (congrArg (toLevel ω (levelTuple σ i) d.unop.len ≫ ·) ?_)
  exact (MarkedPair.whiskerLeft_restrict_sectionFamily hG _).symm

variable {p} in
/-- At an end of the interval the sections are those of a map of sections along the retraction. -/
theorem retractedFamily_end (i : Fin 2)
    {G : vertexSections ω β p (levelTuple σ 0) ⟶ vertexSections ω β p (levelTuple σ i)}
    (hG : partPoints ω (constantChain (levelTuple σ i) 0) ◁ G ≫
        vertexFamily ω β p (levelTuple σ i) =
      (levelPoints ω σ i ≫ ret) ▷ _ ≫ vertexFamily ω β p (levelTuple σ 0)) :
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ retractedFamily ω β p ret hret =
      G ≫ toFamily ω β p (levelTuple σ i) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  exact retractedSimplex_eq ω β p ret i hG x
    (isCorrespondenceSection_retractLevel ω β p ret hret _ _)
    (LanglandsSpectral.isCorrespondenceSection_toLevel ω β p _ _)

variable {p} in
/-- A section over the start retracts to an edge whose section is coCartesian on all edges. -/
theorem isCoCartesianEdge_retractedFamily (k : (vertexSections ω β p (levelTuple σ 0)) _⦋0⦌)
    (x : (partPoints ω ((lift (SSet.const k) (𝟙 Δ[1]) ≫ retractedFamily ω β p ret hret).app
      (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _))).1) _⦋1⦌) :
    IsCoCartesianEdge p (((lift (SSet.const k) (𝟙 Δ[1]) ≫ retractedFamily ω β p ret hret).app
      (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _))).2.1.app (op ⦋1⦌) x) := by
  change IsCoCartesianEdge p ((retractLevel ω ret _ ≫ _ ◁ SSet.yonedaEquiv.symm
    ((SSet.const k : (Δ[1] : SSet.{w}) ⟶ _).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) ≫
      vertexFamily ω β p (levelTuple σ 0)).app _ x)
  have hz : SSet.yonedaEquiv.symm ((SSet.const k : (Δ[1] : SSet.{w}) ⟶ _).app _
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{w}) ≫
        (SSet.const k : (Δ[0] : SSet.{w}) ⟶ vertexSections ω β p (levelTuple σ 0)) := by
    rw [SSet.comp_const]
    exact (Equiv.symm_apply_eq _).2 rfl
  rw [hz, MonoidalCategory.whiskerLeft_comp]
  change IsCoCartesianEdge p ((_ ◁ (SSet.const k : (Δ[0] : SSet.{w}) ⟶ _) ≫
    vertexFamily ω β p (levelTuple σ 0)).app _
      ((retractLevel ω ret _ ≫ _ ◁ SSet.stdSimplex.isTerminalObj₀.from
        (Δ[1] : SSet.{w})).app (op ⦋1⦌) x))
  obtain ⟨a, b⟩ := (retractLevel ω ret _ ≫
    _ ◁ SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{w})).app (op ⦋1⦌) x
  obtain rfl : b = (Δ[0] : SSet.{w}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm 0) :=
    SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  exact (MarkedPair.whiskerLeft_sectionFamily_spec _).2 a _

include hret in
/-- **Transport along the operator is restriction along the retraction.**  The hypothesis `hcc`
is that sections sending every edge to a coCartesian one are coCartesian edges. -/
theorem areNaturallyEquivalent_toFibre_transport
    (hq : IsCoCartesianFibration (correspondenceFamily.proj ω β p))
    (hsect : levelPoints ω σ 0 ≫ ret = 𝟙 _)
    (hcc : ∀ e : (correspondenceFamily ω β p) _⦋1⦌, e.1 = σ →
      (∀ x, IsCoCartesianEdge p (e.2.1.app (op ⦋1⦌) x)) →
        IsCoCartesianEdge (correspondenceFamily.proj ω β p) e)
    {G : vertexSections ω β p (levelTuple σ 0) ⟶ vertexSections ω β p (levelTuple σ 1)}
    (hG : partPoints ω (constantChain (levelTuple σ 1) 0) ◁ G ≫
        vertexFamily ω β p (levelTuple σ 1) =
      (levelPoints ω σ 1 ≫ ret) ▷ _ ≫ vertexFamily ω β p (levelTuple σ 0))
    {f : Edge (X := nerve O) (levelTuple σ 0) (levelTuple σ 1)} (hf : f.edge = σ)
    {T : tupleFibre ω β p (levelTuple σ 0) ⟶ tupleFibre ω β p (levelTuple σ 1)}
    (hT : IsAssociatedFunctor (correspondenceFamily.proj ω β p) f T) :
    AreNaturallyEquivalent (toFibre ω β p (levelTuple σ 0) ≫ T)
      (G ≫ toFibre ω β p (levelTuple σ 1)) := by
  obtain ⟨h, ⟨hp, hc⟩, h₀, h₁⟩ := hT
  refine hq.areNaturallyEquivalent_transport f
    (h := toFibre ω β p (levelTuple σ 0) ▷ Δ[1] ≫ h) (h' := retractedFamily ω β p ret hret)
    ⟨by rw [Category.assoc, hp, whiskerRight_snd_assoc], fun k => ?_⟩
    ⟨(retractedFamily_proj ω β p ret hret).trans
      (congrArg (fun e => snd _ _ ≫ SSet.yonedaEquiv.symm e) hf.symm), fun k => ?_⟩ ?_ ?_ ?_
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hc _
  · refine hcc _ ?_ fun x => ?_
    · exact congrArg (fun t : Fin 2 →o Fin 2 => σ.whiskerLeft t.monotone.functor)
        (show SSet.stdSimplex.asOrderHom.{w} (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = OrderHom.id
          from rfl)
    · exact isCoCartesianEdge_retractedFamily ω β ret hret k x
  · have h0 : partPoints ω (constantChain (levelTuple σ 0) 0) ◁
        𝟙 (vertexSections ω β p (levelTuple σ 0)) ≫ vertexFamily ω β p (levelTuple σ 0) =
        (levelPoints ω σ 0 ≫ ret) ▷ _ ≫ vertexFamily ω β p (levelTuple σ 0) := by
      rw [hsect, MonoidalCategory.whiskerLeft_id]
      exact congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _).symm
    refine (ι₀_comp_assoc _ _).trans ((congrArg (toFibre ω β p _ ≫ ·) h₀).trans ?_)
    rw [show toFibre ω β p (levelTuple σ 0) ≫
      (fibre (correspondenceFamily.proj ω β p) _).ι = toFamily ω β p (levelTuple σ 0) from
        Subcomplex.lift_ι _ _]
    exact ((retractedFamily_end ω β ret hret 0 h0).trans (Category.id_comp _)).symm
  · rw [ι₁_comp_assoc, h₁, Category.assoc]
  · refine (retractedFamily_end ω β ret hret 1 hG).trans ?_
    rw [Category.assoc, show toFibre ω β p (levelTuple σ 1) ≫
      (fibre (correspondenceFamily.proj ω β p) _).ι = toFamily ω β p (levelTuple σ 1) from
        Subcomplex.lift_ι _ _]

end LanglandsTheory

end
