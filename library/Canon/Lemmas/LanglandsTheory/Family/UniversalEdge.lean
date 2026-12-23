import Canon.Lemmas.LanglandsTheory.Family.RaiseSquare

/-!
# Edges of a family on correspondences with universal values

Let the spaces over the operations be covariant in them and let, along every transport from the
part of an output at the start of an operator to its part at the end, each tuple of sections have a
universal arrow to a pullback.  Then an object over the start of the operator extends to a section
over it whose value is universal at every output.

## Main results

* `LanglandsTheory.exists_section_isUniversalValue`
* `LanglandsTheory.exists_edge_isUniversalValue`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- Every tuple of sections at the start of an operator has along every transport to the end an
arrow to a pullback that is universal over every map of pointed sets that hits every point.  (Over
other maps universality would say that the left adjoint of pullback preserves the unit.) -/
def HasUniversalPushes (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w})
    (σ : ComposableArrows O 1) : Prop :=
  ∀ (c : Fin (π.obj (σ.obj 1)).card) (h : PartTransport ω β (pushHom c))
    (x : (sectionsOn p (partSpace.base ω β (startPart c))) _⦋0⦌),
    pointedSetAt p _ x = positionsVertex (startPart c) →
    ∃ (y : (sectionsOn p (partSpace.base ω β (endPart c))) _⦋0⦌)
      (θ : HomotopyCategory.mk x ⟶ (h.pullFunctor p).obj (HomotopyCategory.mk y)),
      pointedSetAt p _ y = positionsVertex (endPart c) ∧
      (PartSections.index ω β p (startPart c)).IsHomLift
        ((SubOperation.toFinPtd σ).map (pushHom c)) θ ∧
      ∀ ⦃m : FinPtd.{w}⦄ (ψ : (SubOperation.toFinPtd σ).obj (endPart c) ⟶ m),
        (∀ i, ∃ j, ψ j = some i) → IsUniversalOver (PartSections.index ω β p (startPart c))
          (PartSections.index ω β p (endPart c)) (h.pullFunctor p)
          ((SubOperation.toFinPtd σ).map (pushHom c)) ψ θ

variable {n : ℕ} {σ' : ComposableArrows O n} {s' : partPoints ω σ' ⟶ E}
  (hs' : IsCorrespondenceSection ω β p σ' s')

/-- A value whose arrow of sections is a universal arrow is universal. -/
theorem isUniversalValue_of_eq {a b : SubOperation π σ'} {f : a ⟶ b} (h : PartTransport ω β f)
    {x : (sectionsOn p (partSpace.base ω β a)) _⦋0⦌}
    {y : (sectionsOn p (partSpace.base ω β b)) _⦋0⦌}
    (hx : SSet.yonedaEquiv (partValue a hs') = x) (hy : SSet.yonedaEquiv (partValue b hs') = y)
    (e : Edge x ((h.restrict p).app _ y)) (he : (h.valueEdge hs').edge = e.edge)
    {θ : HomotopyCategory.mk x ⟶ (h.pullFunctor p).obj (HomotopyCategory.mk y)}
    (hθ : HomotopyCategory.homMk e.toTruncated = θ) {m : FinPtd.{w}}
    {ψ : (SubOperation.toFinPtd σ').obj b ⟶ m}
    (hu : IsUniversalOver (PartSections.index ω β p a) (PartSections.index ω β p b)
      (h.pullFunctor p) ((SubOperation.toFinPtd σ').map f) ψ θ) :
    IsUniversalValue hs' f ψ := by
  subst hx hy hθ
  obtain rfl : e = h.valueEdge hs' := Edge.ext he.symm
  exact ⟨h, hu⟩

variable {σ : ComposableArrows O 1}

/-- Tuples of sections on the spaces of the parts at the end give values on the points over
them. -/
theorem exists_endValues
    (y : ∀ c : Fin (π.obj (σ.obj 1)).card,
      (sectionsOn p (partSpace.base ω β (endPart c))) _⦋0⦌)
    (hy : ∀ c, pointedSetAt p _ (y c) = positionsVertex (endPart c)) :
    ∃ F : (((partsIn σ (Set.range endPart)).preimage (pullback.fst _ ω) :
        (partPoints ω σ).Subcomplex) : SSet.{w}) ⟶ E,
      F ≫ p = Subfunctor.ι _ ≫ partPoints.base ω β σ ∧
      (∀ e, IsCoCartesianEdge p (F.app (op ⦋1⦌) e)) ∧
      ∀ (c : _) (d : SimplexCategoryᵒᵖ) (v : (partSpace ω (endPart c)).obj d) (hm : _),
        F.app d ⟨(toPoints ω σ (endPart c)).app d v, hm⟩ = (familyAt (y c)).app d v := by
  obtain ⟨F', hF'⟩ := exists_desc_parts (ω := ω)
    (x := fun c : ULift.{w} _ => endPart (π := π) (σ := σ) c.down)
    (fun i j f => ULift.ext _ _ (eq_of_endPart_hom f)) (T := (Δ[0] : SSet.{w}))
    fun c => fst _ _ ≫ familyAt (y c.down)
  let ZP : (partPoints ω σ).Subcomplex :=
    (partsIn σ (Set.range endPart)).preimage (pullback.fst _ ω)
  let F : (ZP : SSet.{w}) ⟶ E := lift (Subcomplex.lift ZP.ι (by
    rintro d _ ⟨z, rfl⟩ i
    exact ⟨⟨(z.2 i).choose⟩, (z.2 i).choose_spec⟩)) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ F'
  have hFv : ∀ (c : _) (d : SimplexCategoryᵒᵖ) (v : (partSpace ω (endPart c)).obj d) (hm : _),
      F.app d ⟨(toPoints ω σ (endPart c)).app d v, hm⟩ = (familyAt (y c)).app d v :=
    fun c d v hm => hF' ⟨c⟩ d v _ _
  have hZ : ∀ {d : SimplexCategoryᵒᵖ} (z : (ZP : SSet.{w}).obj d), ∃ (c : _)
      (v : (partSpace ω (endPart (π := π) c)).obj d),
      (toPoints ω σ (endPart c)).app d v = z.1 := fun {d} z => by
    obtain ⟨c, hc⟩ := z.2 0
    refine ⟨c, exists_toPoints_eq z.1 fun k => ?_⟩
    obtain ⟨c', hc'⟩ := z.2 k
    exact hc'.symm.trans (congrArg endPart (eq_of_endPart_hom (eqToHom hc ≫
      ((pullback.fst _ ω).app d z.1).map (homOfLE (Fin.zero_le k)) ≫ eqToHom hc'.symm)).symm)
  refine ⟨F, NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_),
    fun e => ?_, hFv⟩
  · obtain ⟨z, hz⟩ := z
    obtain ⟨c, v, rfl⟩ := hZ ⟨z, hz⟩
    refine (congrArg (p.app d) (hFv c d v hz)).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (familyAt_comp (y c)) d) v).trans ?_
    rw [hy]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (toPoints_base (endPart c)) d) v).symm
  · obtain ⟨e, he⟩ := e
    obtain ⟨c, v, rfl⟩ := hZ ⟨e, he⟩
    rw [hFv]
    exact isCoCartesianEdge_familyAt _ v

variable [Quasicategory B] (hp : IsCoCartesianFibration p)
  {H : (pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}) ⊗ Δ[1] ⟶ partPoints ω σ}
  (hH : IsMoveLift (partsToBase ω β σ) (isMove_raiseMap (k := 1)) H)

include hp hH in
/-- The edges of an output: the loops along a transport of the raising and an edge over the map of
positions whose composite with the first is a given arrow followed by the second. -/
theorem exists_outputEdges (c : Fin (π.obj (σ.obj 1)).card) (h : PartTransport ω β (pushHom c))
    (ht : h.target ≫ toPoints ω σ (endPart c) = ι₁ ≫ movedSpace H (x := startPart c) le_rfl)
    {x : (sectionsOn p (partSpace.base ω β (startPart c))) _⦋0⦌}
    {y : (sectionsOn p (partSpace.base ω β (endPart c))) _⦋0⦌}
    (hy : pointedSetAt p _ y = positionsVertex (endPart c))
    (θ : HomotopyCategory.mk x ⟶ (h.pullFunctor p).obj (HomotopyCategory.mk y))
    (hθ : (PartSections.index ω β p (startPart c)).IsHomLift
      ((SubOperation.toFinPtd σ).map (pushHom c)) θ) :
    ∃ (b : (sectionsOn p (partSpace.base ω β (startPart c))) _⦋0⦌)
      (T : Edge x ((h.restrict p).app _ y)) (J : Edge ((h.restrict p).app _ y) b)
      (K : Edge ((h.restrict p).app _ y) b),
      HomotopyCategory.homMk T.toTruncated ≫ HomotopyCategory.homMk J.toTruncated =
        θ ≫ HomotopyCategory.homMk K.toTruncated ∧
      IsIso (HomotopyCategory.homMk K.toTruncated) ∧
      (coCartesianSectionsProj p (partSpace.base ω β (startPart c) ▷ NFin.{w})).app _ T.edge =
        SSet.yonedaEquiv (partsPositions (partEdge (pushHom c))) ∧
      (coCartesianSectionsProj p (partSpace.base ω β (startPart c) ▷ NFin.{w})).app _ J.edge =
        SSet.yonedaEquiv
          (SSet.const (positionsVertex (endPart c)) : (Δ[1] : SSet.{w}) ⟶ NFin.{w}) ∧
      (coCartesianSectionsProj p (partSpace.base ω β (startPart c) ▷ NFin.{w})).app _ K.edge =
        SSet.yonedaEquiv
          (SSet.const (positionsVertex (endPart c)) : (Δ[1] : SSet.{w}) ⟶ NFin.{w}) ∧
      (∃ γ : partSpace ω (startPart c) ⊗ Δ[1] ⟶ partSpace ω (endPart c),
        γ ≫ toPoints ω σ (endPart c) =
          lift (movedHigh hH c) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ H ∧
        edgeFamily J.edge = γ ≫ familyAt y) ∧
      ∃ L : partSpace ω (endPart c) ⊗ Δ[1] ⟶ partSpace ω (endPart c),
        L ≫ toPoints ω σ (endPart c) = movedSpace H (x := endPart c) le_rfl ∧
        edgeFamily K.edge = h.target ▷ Δ[1] ≫ L ≫ familyAt y := by
  obtain ⟨L, hL, hLb, hL₀⟩ := exists_raiseLoop hH c
  obtain ⟨γ, hγ, hγb, hγ₀, hγ₁⟩ := exists_raiseAgain hH c h ht L hL
  have hrb : (h.target ≫ ι₁ ≫ L) ≫ partSpace.base ω β (endPart c) =
      partSpace.base ω β (startPart c) := by
    rw [← hγ₁, Category.assoc, hγb, ι₁_fst_assoc]
  obtain ⟨J, hJn, hJ, hJi⟩ :=
    exists_edge_of_homotopy hp.1 γ hγb h.target_base hrb hγ₀ hγ₁ y
  obtain ⟨K, hKn, hK, hKi⟩ :=
    exists_edge_of_homotopy hp.1 (h.target ▷ Δ[1] ≫ L)
      (by rw [Category.assoc, hLb, whiskerRight_fst_assoc, h.target_base]) h.target_base hrb
      (by
        rw [← Category.assoc, show (ι₀ : partSpace ω (startPart c) ⟶ _) ≫ h.target ▷ Δ[1] =
          h.target ≫ ι₀ from by ext : 1 <;> simp, Category.assoc, hL₀, Category.comp_id])
      (by
        rw [← Category.assoc, show (ι₁ : partSpace ω (startPart c) ⟶ _) ≫ h.target ▷ Δ[1] =
          h.target ≫ ι₁ from by ext : 1 <;> simp, Category.assoc]) y
  rw [hy] at hJn hKn
  let θ' : (HomotopyCategory.mk x : SectionsHo p (partSpace.base ω β (startPart c))) ⟶
      HomotopyCategory.mk ((h.restrict p).app _ y) := θ
  have : (sectionsIndex p (partSpace.base ω β (startPart c))).IsHomLift
      ((SubOperation.toFinPtd σ).map (pushHom c)) θ' := hθ
  have := isHomLift_id_of_proj_eq J
    (hJn.trans (congrArg (fun v => SSet.yonedaEquiv (SSet.const v)) (positionsVertex_eq _)))
  have := isHomLift_id_of_proj_eq K
    (hKn.trans (congrArg (fun v => SSet.yonedaEquiv (SSet.const v)) (positionsVertex_eq _)))
  obtain ⟨T, hT, hTn⟩ := exists_edge_comp_eq hp.1 ((SubOperation.toFinPtd σ).map (pushHom c)) θ'
    (HomotopyCategory.homMk K.toTruncated) (HomotopyCategory.homMk J.toTruncated)
  exact ⟨_, T, J, K, hT, hKi, hTn.trans (yonedaEquiv_partsPositions _).symm, hJn, hKn,
    ⟨γ, hγ, hJ⟩, L, hL, hK.trans (Category.assoc _ _ _)⟩

omit hp hH

variable (hW : leftFibrations (lift ω β)) (hpart : HasPartitionExtensions p)
  (hU : HasUniversalPushes ω β p σ)

include hW hp hpart hU

/-- **Sections with universal values.** An object over the start of an operator extends to a
section over the operator whose value is universal at every output. -/
theorem exists_section_isUniversalValue
    {s₀ : partPoints ω (σ.whiskerLeft (SimplexCategory.δ (1 : Fin 2)).toOrderHom.monotone.functor) ⟶
      E}
    (hs₀ : IsCorrespondenceSection ω β p _ s₀) :
    ∃ (s : partPoints ω σ ⟶ E) (hs : IsCorrespondenceSection ω β p σ s),
      partPoints.restrict ω σ (SimplexCategory.δ 1).toOrderHom ≫ s = s₀ ∧
      ∀ (c : Fin (π.obj (σ.obj 1)).card) ⦃m : FinPtd.{w}⦄
        (ψ : (SubOperation.toFinPtd σ).obj (endPart c) ⟶ m),
        (∀ i, ∃ j, ψ j = some i) → IsUniversalValue hs (pushHom c) ψ := by
  obtain ⟨g, hgp, hgM, hg⟩ := exists_section_start σ hs₀
  obtain ⟨G, hGp, hGM, hGg⟩ := exists_section_levelZero hW hp hpart σ g hgp hgM
  obtain ⟨H, hH⟩ := exists_lift_move (partsToBase ω β σ) (leftFibrations_partsToBase σ hW)
    (isMove_raiseMap (k := (1 : Fin 2)) (π := π) (σ := σ))
  choose h hh ht using exists_raiseTransport hH
  -- the values at the start and at the end
  let inStart : ∀ c, partSpace ω (startPart (π := π) (σ := σ) c) ⟶ (startPoints ω σ : SSet.{w}) :=
    fun c => Subcomplex.lift (toPoints ω σ (startPart c)) (by
      rintro d _ ⟨v, rfl⟩
      exact Or.inr fun i => (congrArg SubOperation.level (fst_toPoints_obj _ v i)).le)
  choose x hx₁ hx using fun c => exists_familyAt_eq (p := p)
    (a := partSpace.base ω β (startPart c)) (inStart c ≫ G) (positionsVertex (startPart c))
    ((Category.assoc _ _ _).trans ((congrArg (inStart c ≫ ·) hGp).trans
      ((Subcomplex.lift_ι_assoc _ _ _).trans (toPoints_base _))))
    fun e => hGM ((inStart c).app _ e)
  choose y θ hy₁ hθ hθu using fun c => hU c (h c) (x c) (hx₁ c)
  obtain ⟨F, hFp, hFe, hFv⟩ := exists_endValues y hy₁
  choose b T J K hT hKi hTn hJn hKn γ L using fun c =>
    exists_outputEdges hp hH c (h c) (ht c) (hy₁ c) (θ c) (hθ c)
  -- the section
  have hT₁ : ∀ c, ι₁ ≫ edgeFamily (T c).edge = (h c).target ≫ familyAt (y c) := fun c => by
    refine (lift_const_edgeFamily _ 1).trans ?_
    rw [yonedaEquiv_symm_app_one, (T c).tgt_eq, familyAt_sectionsPullback]
  have hT₀ : ∀ c, ι₀ ≫ edgeFamily (T c).edge = familyAt (x c) := fun c => by
    refine (lift_const_edgeFamily _ 0).trans ?_
    rw [yonedaEquiv_symm_app_zero, (T c).src_eq]
  obtain ⟨l, hl, hlT, hlZ, hl₁, hlE⟩ := exists_raisedValues hH hp.1 F hFp hFe
    (fun c => edgeFamily (T c).edge)
    (fun c => by
      rw [← hh c, partsPoints_base _ _ (h c).path_toOperation _ (h c).path_base, edgeFamily,
        Category.assoc, familiesMap_comp, ← whiskerLeft_comp_assoc]
      refine congrArg (fun k => _ ◁ k ≫ _) ?_
      rw [SSet.yonedaEquiv_symm_comp, hTn, Equiv.symm_apply_apply])
    fun c d v hm => by
      dsimp only
      have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (hT₁ c) d) v
      rw [e₁]
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app (ht c) d) v
      exact (hFv c d ((h c).target.app d v) (e ▸ hm)).symm.trans
        (congrArg (F.app d) (Subtype.ext e))
  have hl₁e : ∀ z, IsCoCartesianEdge p
      ((lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫ l).app (op ⦋1⦌) z) :=
    fun z => (congrArg (IsCoCartesianEdge p) (hl₁ _ z _ fun _ => rfl)).mpr (hFe _)
  obtain ⟨s, hs, hsG, hsl⟩ := exists_section_of_raisedValues hH hp.1 G hGp hGM l hl
    (fun c d v hm => by
      refine (hlT c d v _).trans ?_
      have e₀ := ConcreteCategory.congr_hom (NatTrans.congr_app (hT₀ c) d) v
      have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (hx c) d) v
      exact Eq.trans e₀ e₁)
    hl₁e hlE
  refine ⟨s, hs, ?_, fun c m ψ hψ => ?_⟩
  · ext d z
    obtain ⟨hz, hz'⟩ := hg d z
    exact ((hsG d _ (Or.inl hz)).trans (hGg d _ hz)).trans hz'
  have hval : SSet.yonedaEquiv (partValue (startPart c) hs) = x c := by
    refine familyAt_ext ((pointedSetAt_partValue hs _).trans (hx₁ c).symm)
      ((familyAt_partValue hs _).trans (Eq.trans ?_ (hx c).symm))
    ext d v
    exact hsG d _ ((inStart c).app d v).2
  have hend : SSet.yonedaEquiv (partValue (endPart c) hs) = y c := by
    refine familyAt_ext ((pointedSetAt_partValue hs _).trans (hy₁ c).symm)
      ((familyAt_partValue hs _).trans ?_)
    ext d v
    let z := (toEndingPoints ω (x := endPart (π := π) (σ := σ) c) le_rfl ≫
      toHighPoints β).app d v
    have hm : z.1 ∈ ((partsIn σ (Set.range endPart)).preimage (pullback.fst _ ω)).obj d :=
      fun i => ⟨c, (fst_toPoints_obj _ v i).symm⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hsl d) z).trans ?_
    let t₀ := (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
      (pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}) ⟶ Δ[1]).app d z
    have hz : H.app d (z, t₀) = z.1 := hH.app_zero (z, t₀) fun _ => rfl
    refine (hlZ d z t₀ hm (hz.symm ▸ hm)).trans ?_
    exact (congrArg (F.app d) (Subtype.ext hz)).trans (hFv c d v hm)
  obtain ⟨γ, hγ, hJ⟩ := γ c
  obtain ⟨L, hL, hK⟩ := L c
  obtain ⟨left, hleft⟩ : ∃ e : Edge (x c) (((h c).restrict p).app _ (y c)),
      e.edge = ((h c).valueEdge hs).edge :=
    ⟨Edge.mk ((h c).valueEdge hs).edge (((h c).valueEdge hs).src_eq.trans hval)
      (((h c).valueEdge hs).tgt_eq.trans (congrArg _ hend)), Edge.mk_edge _ _ _⟩
  have hsq := homMk_comp_eq_of_raisedValues hH hs c l hl hsl hl₁e (T c) (J c) left (K c) (hTn c)
    (hJn c) ((congrArg _ hleft).trans (proj_valueEdge hs _)) (hKn c) (by
      ext d z
      exact (hlT c d z.1 z.2).symm)
    (by
      rw [hJ]
      ext d z
      refine Eq.trans ?_ (hl₁ d ((movedHigh hH c).app d z) _ fun _ => rfl).symm
      refine (hFv c d (γ.app d z) fun i => ⟨c, (fst_toPoints_obj _ _ i).symm⟩).symm.trans
        (congrArg (F.app d) (Subtype.ext ?_))
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hγ d) z)
    ((congrArg edgeFamily hleft).trans
      ((edgeFamily_valueEdge hs _).trans (congrArg (· ≫ s) (hh c))))
    (by
      rw [hK]
      ext d z
      let v : (partSpace ω (startPart c)).obj d := z.1
      let u := (h c).target.app d v
      let w₁ := (ι₁ ≫ movedHigh hH c).app d v
      have e₀ := ConcreteCategory.congr_hom (NatTrans.congr_app (ht c) d) v
      have e₁ : w₁.1 = (toPoints ω σ (endPart c)).app d u := e₀.symm
      have e₂ : (toPoints ω σ (endPart c)).app d (L.app d (u, z.2)) = H.app d (w₁, z.2) :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app hL d)
          ((u, z.2) : (partSpace ω (endPart c) ⊗ Δ[1]).obj d)).trans
          (congrArg (fun a => H.app d (a, z.2)) (Subtype.ext e₁.symm))
      have hm₁ : w₁.1 ∈ ((partsIn σ (Set.range endPart)).preimage (pullback.fst _ ω)).obj d :=
        e₁ ▸ fun i => ⟨c, (fst_toPoints_obj _ u i).symm⟩
      have hm₂ : H.app d (w₁, z.2) ∈
          ((partsIn σ (Set.range endPart)).preimage (pullback.fst _ ω)).obj d :=
        e₂ ▸ fun i => ⟨c, (fst_toPoints_obj _ _ i).symm⟩
      refine Eq.trans ?_ (hlZ d w₁ z.2 hm₁ hm₂).symm
      exact (hFv c d (L.app d (u, z.2)) (e₂ ▸ hm₂)).symm.trans
        (congrArg (F.app d) (Subtype.ext e₂)))
  have := hKi c
  refine isUniversalValue_of_eq hs (h c) hval hend left hleft.symm (θ := θ c) ?_ (hθu c ψ hψ)
  exact (cancel_mono (HomotopyCategory.homMk (K c).toTruncated)).1 (hsq.trans (hT c))

/-- **Edges with universal values.** Every operator has, at every object over its start, an edge
from that object over it with universal values at its outputs. -/
theorem exists_edge_isUniversalValue (x : (correspondenceFamily ω β p) _⦋0⦌)
    (hx : x.1 = σ.whiskerLeft (SimplexCategory.δ (1 : Fin 2)).toOrderHom.monotone.functor) :
    ∃ (s : partPoints ω σ ⟶ E) (hs : IsCorrespondenceSection ω β p σ s),
      (correspondenceFamily ω β p).δ 1 (⟨σ, s, hs⟩ : (correspondenceFamily ω β p) _⦋1⦌) = x ∧
      ∀ (c : Fin (π.obj (σ.obj 1)).card) ⦃m : FinPtd.{w}⦄
        (ψ : (SubOperation.toFinPtd σ).obj (endPart c) ⟶ m),
        (∀ i, ∃ j, ψ j = some i) → IsUniversalValue hs (pushHom c) ψ := by
  obtain ⟨σ₀, s₀, hs₀⟩ := x
  obtain rfl : σ₀ = _ := hx
  obtain ⟨s, hs, h₀, hu⟩ := exists_section_isUniversalValue hp hW hpart hU hs₀
  exact ⟨s, hs, congrArg (Sigma.mk _) (Subtype.ext h₀), hu⟩

end LanglandsTheory
